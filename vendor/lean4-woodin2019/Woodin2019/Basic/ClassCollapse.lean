module

public import SetModel.Embeddings.ClassEmbeddings
public import SetModel.SetTheory.Mostowski
public import SetModel.SetTheory.ModelsOfZFC

/-!
# The transitive collapse of a definable class of representatives

An ultrapower is given by a class of representatives, an equivalence relation `Q` and a well-founded
relation `E` that respects `Q`. This file constructs the transitive collapse of such a class. The class
is the union of sets `D β`, which increase with the ordinal `β`, and a representative that is `E`-below
an element of `D β` is equivalent to an element of `D β`.

* `IsRepSys D E Q`: the assumptions on the class of representatives.
* `IsRepSys.exists_collapse`: there is a definable function `cl` on the representatives, with a
  transitive range, such that `cl f ∈ cl g` if and only if `E f g`, and `cl f = cl g` if and only if
  `Q f g`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The union of the sets `D β` is a class of representatives with the equivalence relation `Q` and
the relation `E`, which is well-founded and extensional up to `Q`. -/
structure IsRepSys (D : V → V) (E Q : V → V → Prop) : Prop where
  dt : DT fun c : Fin 1 → V => D (c 0)
  dpE : DP fun c : Fin 2 → V => E (c 0) (c 1)
  dpQ : DP fun c : Fin 2 → V => Q (c 0) (c 1)
  mono : ∀ α β, IsOrd α → IsOrd β → α ⊆ β → D α ⊆ D β
  refl : ∀ β f, IsOrd β → f ∈ D β → Q f f
  symm : ∀ β f g, IsOrd β → f ∈ D β → g ∈ D β → Q f g → Q g f
  trans : ∀ β f g h, IsOrd β → f ∈ D β → g ∈ D β → h ∈ D β → Q f g → Q g h → Q f h
  congr : ∀ β f f' g g', IsOrd β → f ∈ D β → f' ∈ D β → g ∈ D β → g' ∈ D β → Q f f' → Q g g' →
    E f g → E f' g'
  norm : ∀ β α f g, IsOrd β → IsOrd α → f ∈ D β → g ∈ D α → E g f → ∃ g', g' ∈ D β ∧ Q g' g
  minimal : ∀ β B, IsOrd β → B ⊆ D β → (∃ f, f ∈ B) → ∃ f, f ∈ B ∧ ∀ g, g ∈ B → ¬ E g f
  ext : ∀ β f g, IsOrd β → f ∈ D β → g ∈ D β → ¬ Q f g →
    ∃ k, k ∈ D β ∧ ((E k f ∧ ¬ E k g) ∨ (E k g ∧ ¬ E k f))

namespace IsRepSys

variable {D : V → V} {E Q : V → V → Prop} (hD : IsRepSys D E Q)

/-- `c` is a collapsing function for the relation `E` on the set `X`. -/
def IsCl (E : V → V → Prop) (c X : V) : Prop :=
  ∀ f, f ∈ X → ∀ z, z ∈ app c f ↔ ∃ g, g ∈ X ∧ E g f ∧ z = app c g

include hD

theorem exists_isCl {β : V} (hβ : IsOrd β) : ∃ c, IsCl E c (D β) := by
  obtain ⟨c, hc⟩ := SetModel.exists_collapse (S := D β) (R := fun g f => f ∈ D β ∧ E g f)
    ((DP.mem (.var 1) (.const _)).and hD.dpE) fun B hB hne => by
      obtain ⟨f, hf, h⟩ := hD.minimal β B hβ hB hne
      exact ⟨f, hf, fun g hg h1 => h g hg h1.2⟩
  exact ⟨c, fun f hf z => (hc f hf z).trans (exists_congr fun g => and_congr_right fun _ =>
    and_congr_left fun _ => and_iff_right hf)⟩

/-- On one level, a collapsing function is an isomorphism up to `Q`. -/
theorem app_eq_iff {β c f g : V} (hβ : IsOrd β) (hc : IsCl E c (D β)) (hf : f ∈ D β) (hg : g ∈ D β) :
    app c f = app c g ↔ Q f g := by
  have hE' : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DP fun c => E (f c) (g c) :=
    fun hf hg => DP.comp₂ hD.dpE hf hg
  have hQ' : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
    fun hf hg => DP.comp₂ hD.dpQ hf hg
  constructor
  · intro h
    by_contra hne
    obtain ⟨f, hf, hmin⟩ := hD.minimal β
      (sep (D β) fun f => ∃ g, g ∈ D β ∧ app c f = app c g ∧ ¬ Q f g) hβ
      (fun f hf => ((mem_sep).1 hf).1) ⟨f, (mem_sep).2 ⟨hf, g, hg, h, hne⟩⟩
    obtain ⟨hf, g, hg, h, hne⟩ := (mem_sep).1 hf
    -- an element below `f` is equivalent to every element with the same value
    have key : ∀ a b, a ∈ D β → b ∈ D β → E a f → app c a = app c b → Q a b :=
      fun a b ha hb haf hab => by
        by_contra h1
        exact hmin a ((mem_sep).2 ⟨ha, b, hb, hab, h1⟩) haf
    obtain ⟨k, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hD.ext β f g hβ hf hg hne
    · obtain ⟨b, hb, h3, h4⟩ := (hc g hg _).1 (h ▸ (hc f hf _).2 ⟨k, hk, h1, rfl⟩)
      exact h2 (hD.congr β b k g g hβ hb hk hg hg
        (hD.symm β _ _ hβ hk hb (key k b hk hb h1 h4)) (hD.refl β g hβ hg) h3)
    · obtain ⟨b, hb, h3, h4⟩ := (hc f hf _).1 (h ▸ (hc g hg _).2 ⟨k, hk, h1, rfl⟩)
      exact h2 (hD.congr β b k f f hβ hb hk hf hf (key b k hb hk h3 h4.symm)
        (hD.refl β f hβ hf) h3)
  · intro h
    refine SetModel.ext fun z => ?_
    rw [hc f hf, hc g hg]
    exact exists_congr fun k => and_congr_right fun hk => and_congr_left fun _ =>
      ⟨hD.congr β k k f g hβ hk hk hf hg (hD.refl β k hβ hk) h,
        hD.congr β k k g f hβ hk hk hg hf (hD.refl β k hβ hk) (hD.symm β _ _ hβ hf hg h)⟩

/-- Two collapsing functions agree at the representatives at which both are defined. -/
theorem isCl_unique {β β' c c' f : V} (hβ : IsOrd β) (hβ' : IsOrd β') (h : β ⊆ β')
    (hc : IsCl E c (D β)) (hc' : IsCl E c' (D β')) (hf : f ∈ D β) : app c f = app c' f := by
  have hs := hD.mono β β' hβ hβ' h
  by_contra hne
  obtain ⟨f, h1, hmin⟩ := hD.minimal β (sep (D β) fun f => app c f ≠ app c' f) hβ
    (fun f hf => ((mem_sep).1 hf).1) ⟨f, (mem_sep).2 ⟨hf, hne⟩⟩
  obtain ⟨hf, hne⟩ := (mem_sep).1 h1
  have key : ∀ g, g ∈ D β → E g f → app c g = app c' g := fun g hg h2 => by
    by_contra h3
    exact hmin g ((mem_sep).2 ⟨hg, h3⟩) h2
  refine hne (SetModel.ext fun z => ?_)
  rw [hc f hf, hc' f (hs f hf)]
  constructor
  · rintro ⟨g, hg, h2, rfl⟩
    exact ⟨g, hs g hg, h2, key g hg h2⟩
  · rintro ⟨g, hg, h2, rfl⟩
    obtain ⟨g', h3, h4⟩ := hD.norm β β' f g hβ hβ' hf hg h2
    have h5 := hD.congr β' g g' f f hβ' hg (hs g' h3) (hs f hf) (hs f hf)
      (hD.symm β' _ _ hβ' (hs g' h3) hg h4) (hD.refl β' f hβ' (hs f hf)) h2
    exact ⟨g', h3, h5, by
      rw [key g' h3 h5, (hD.app_eq_iff hβ' hc' (hs g' h3) hg).2 h4]⟩

/-- **The transitive collapse of a class of representatives.** -/
theorem exists_collapse : ∃ cl : V → V, (DT fun c : Fin 1 → V => cl (c 0)) ∧
    (∀ β f, IsOrd β → f ∈ D β → ∀ z, z ∈ cl f ↔ ∃ g, g ∈ D β ∧ E g f ∧ z = cl g) ∧
    (∀ β f g, IsOrd β → f ∈ D β → g ∈ D β → (cl f = cl g ↔ Q f g)) ∧
    ∀ β f g, IsOrd β → f ∈ D β → g ∈ D β → (cl f ∈ cl g ↔ E f g) := by
  classical
  have hE' : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DP fun c => E (f c) (g c) :=
    fun hf hg => DP.comp₂ hD.dpE hf hg
  have hd' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => D (f c) :=
    fun hf => hD.dt.subst (t := fun _ => _) fun _ => hf
  let R : V → V → Prop := fun f y => ∃ β c, IsOrd β ∧ f ∈ D β ∧ IsCl E c (D β) ∧ y = app c f
  have hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by
    change DP fun c : Fin 2 → V => ∃ β d, IsOrd β ∧ c 0 ∈ D β ∧
      (∀ f, f ∈ D β → ∀ z, z ∈ app d f ↔ ∃ g, g ∈ D β ∧ E g f ∧ z = app d g) ∧ c 1 = app d (c 0)
    prove_def
  have hu : ∀ f y y', R f y → R f y' → y = y' := by
    rintro f _ _ ⟨β, c, hβ, hf, hc, rfl⟩ ⟨β', c', hβ', hf', hc', rfl⟩
    rcases hβ.mem_or_subset hβ' with h | h
    · exact hD.isCl_unique hβ hβ' (hβ'.1 _ h) hc hc' hf
    · exact (hD.isCl_unique hβ' hβ h hc' hc hf').symm
  let cl : V → V := fun f => if h : ∃ y, R f y then h.choose else ∅
  have hcl : ∀ β c f, IsOrd β → IsCl E c (D β) → f ∈ D β → cl f = app c f := fun β c f hβ hc hf => by
    have h : ∃ y, R f y := ⟨_, β, c, hβ, hf, hc, rfl⟩
    have h1 : cl f = h.choose := dite_eq_left h
    rw [h1]
    exact hu f _ _ h.choose_spec ⟨β, c, hβ, hf, hc, rfl⟩
  have hR' : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  refine ⟨cl, ?_, fun β f hβ hf z => ?_, fun β f g hβ hf hg => ?_, fun β f g hβ hf hg => ?_⟩
  · refine DT.of_graph ((by prove_def : DP fun c : Fin 2 → V => R (c 0) (c 1) ∨
      (¬ ∃ y, R (c 0) y) ∧ c 1 = ∅).congr fun c => ?_)
    change c 1 = cl (c 0) ↔ _
    by_cases h : ∃ y, R (c 0) y
    · have h1 : cl (c 0) = h.choose := dite_eq_left h
      rw [h1]
      exact ⟨fun h3 => .inl (h3 ▸ h.choose_spec), fun h3 => h3.elim
        (fun h3 => hu _ _ _ h3 h.choose_spec) fun h3 => absurd h h3.1⟩
    · have h1 : cl (c 0) = ∅ := dite_eq_right h
      rw [h1]
      exact ⟨fun h3 => .inr ⟨h, h3⟩, fun h3 => h3.elim (fun h3 => absurd ⟨_, h3⟩ h) fun h3 => h3.2⟩
  · obtain ⟨c, hc⟩ := hD.exists_isCl hβ
    rw [hcl β c f hβ hc hf, hc f hf]
    exact exists_congr fun g => and_congr_right fun hg => by rw [hcl β c g hβ hc hg]
  · obtain ⟨c, hc⟩ := hD.exists_isCl hβ
    rw [hcl β c f hβ hc hf, hcl β c g hβ hc hg, hD.app_eq_iff hβ hc hf hg]
  · obtain ⟨c, hc⟩ := hD.exists_isCl hβ
    rw [hcl β c f hβ hc hf, hcl β c g hβ hc hg, hc g hg]
    constructor
    · rintro ⟨k, hk, h1, h2⟩
      exact hD.congr β k f g g hβ hk hf hg hg
        (hD.symm β _ _ hβ hf hk ((hD.app_eq_iff hβ hc hf hk).1 h2)) (hD.refl β g hβ hg) h1
    · exact fun h => ⟨f, hf, h, rfl⟩

end IsRepSys

end Woodin2019
