module

public import SetModel.SetTheory.Mostowski
public import SetModel.SetTheory.ConstructibleChoice
public import SetModel.UniversallyBaire.TreeAbsoluteness
public import SetModel.Reflection.CompareTrees

/-!
# Well-orderable sets and the axiom of choice

* `isZFC_of_wellOrderable`: a model of ZF in which every set is well-orderable satisfies the axiom of choice.
* `wellOrderable_of_surj`: the image of a well-orderable set is well-orderable, without the axiom of choice.
* `wellOrderable_union`: the union of two well-orderable sets is well-orderable.
* `wellOrderable_of_inL`: if the transitive closure of `{X}` is well-orderable, then every element of `L(X)` is
  well-orderable. A relation `E` on an ordinal codes `X`, and `L(E)` is a model of ZFC that contains `X`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The image of a well-orderable set is well-orderable. -/
theorem wellOrderable_of_surj {X Y : V} (hX : WellOrderable X) {F : V → V}
    (hF : DT fun c : Fin 1 → V => F (c 0)) (h : ∀ y, y ∈ Y → ∃ x, x ∈ X ∧ y = F x) : WellOrderable Y := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨α, hα, f, hf, hfi⟩ := hX
  let P : V → V → Prop := fun y ξ => ∃ x, x ∈ X ∧ y = F x ∧ ξ = app f x
  have hP : ∀ {n : ℕ} {g h : (Fin n → V) → V}, DT g → DT h → DP fun c => P (g c) (h c) := fun hg hh => by
    simp only [P]; prove_def
  have h1 : ∀ y, y ∈ Y → P y (lst (P y)) ∧ lst (P y) ∈ α := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := h y hy
    obtain ⟨-, h2, h3⟩ := lst_spec (P := P (F x)) (hα.mem (hf.app_mem hx)) ⟨x, hx, rfl, rfl⟩
    exact ⟨h2, by obtain ⟨x', hx', -, h4⟩ := h2; rw [h4]; exact hf.app_mem hx'⟩
  have h2 : ∀ y, y ∈ Y → app (lam Y fun y => lst (P y)) y = lst (P y) := fun y hy => app_lam hy
  refine ⟨α, hα, lam Y fun y => lst (P y), (isFn_lam _).isFunc fun y hy => ?_, fun y y' hy hy' he => ?_⟩
  · rw [h2 y hy]; exact (h1 y hy).2
  · rw [h2 y hy, h2 y' hy'] at he
    obtain ⟨x, hx, h3, h4⟩ := (h1 y hy).1
    obtain ⟨x', hx', h5, h6⟩ := (h1 y' hy').1
    rw [h3, h5, hfi x x' hx hx' (by rw [← h4, he, h6])]

/-- The union of two well-orderable sets is well-orderable. -/
theorem wellOrderable_union {X Y : V} (hX : WellOrderable X) (hY : WellOrderable Y) :
    WellOrderable (X ∪ Y) := by
  classical
  obtain ⟨γ, hγ, hω, ⟨f, hf, hfi⟩, g, hg, hgi⟩ := hX.exists_large hY
  let F : V → V := fun z => if z ∈ X then opair ∅ (app f z) else opair (succ ∅) (app g z)
  have hF : ∀ {n : ℕ} {h : (Fin n → V) → V}, DT h → DT fun c => F (h c) := fun {n h} hh => by
    change DT fun c => if h c ∈ X then opair ∅ (app f (h c)) else opair (succ ∅) (app g (h c))
    prove_def
  have h1 : ∀ z, z ∈ X ∪ Y → app (lam (X ∪ Y) F) z = F z := fun z hz => app_lam hz (hF (.var 0))
  refine WellOrderable.mono ⟨lam (X ∪ Y) F, (isFn_lam _ (hF (.var 0))).isFunc fun z hz => ?_,
    fun z z' hz hz' he => ?_⟩ ((WellOrderable.of_ord isOrd_omega).prod (.of_ord hγ))
  · rw [h1 z hz]
    simp only [F]
    split_ifs with h
    · exact opair_mem_prod.2 ⟨empty_mem_omega, hf.app_mem h⟩
    · exact opair_mem_prod.2 ⟨succ_mem_omega empty_mem_omega, hg.app_mem ((mem_union.1 hz).resolve_left h)⟩
  · rw [h1 z hz, h1 z' hz'] at he
    simp only [F] at he
    split_ifs at he with h h' h'
    · exact hfi z z' h h' (opair_inj.1 he).2
    · exact (succ_ne_empty _ (opair_inj.1 he).1.symm).elim
    · exact (succ_ne_empty _ (opair_inj.1 he).1).elim
    · exact hgi z z' ((mem_union.1 hz).resolve_left h) ((mem_union.1 hz').resolve_left h') (opair_inj.1 he).2

/-- If every set is well-orderable, then the axiom of choice holds. -/
theorem isZFC_of_wellOrderable (h : ∀ x : V, WellOrderable x) : IsZFC V where
  choice a hne hdis := by
    obtain ⟨α, hα, f, hf, hfi⟩ := h (sUnion a)
    have hU : ∀ {x z}, x ∈ a → z ∈ x → z ∈ sUnion a := fun hx hz => mem_sUnion.2 ⟨_, hx, hz⟩
    refine ⟨sep (sUnion a) fun z => ∀ x, x ∈ a → z ∈ x → ∀ w, w ∈ x → app f z ⊆ app f w, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := hne x hx
    obtain ⟨ξ, hξ, ⟨z, hz, h1⟩, h2⟩ := (hα.mem (hf.app_mem (hU hx hy))).exists_least
      (P := fun ξ => ∃ z, z ∈ x ∧ app f z = ξ) ⟨y, hy, rfl⟩
    have h3 : ∀ w, w ∈ x → app f z ⊆ app f w := fun w hw => by
      rw [h1]
      exact ((hα.mem (hf.app_mem (hU hx hw))).mem_or_subset hξ).resolve_left fun h => h2 _ h ⟨w, hw, rfl⟩
    refine ⟨z, fun w => ⟨fun ⟨h4, h5⟩ => ?_, fun h4 => ?_⟩⟩
    · exact hfi _ _ (hU hx h5) (hU hx hz)
        (Subset.antisymm (((mem_sep).1 h4).2 x hx h5 z hz) (h3 w h5))
    · subst h4
      refine ⟨(mem_sep).2 ⟨hU hx hz, fun x' hx' hz' => ?_⟩, hz⟩
      rw [hdis x' x hx' hx ⟨w, hz', hz⟩]; exact h3

/-- If the transitive closure of `{X}` is well-orderable, then the elements of `L(X)` are well-orderable. -/
theorem wellOrderable_of_inL {X y : V} (hX : WellOrderable (tc (upair X X))) (hy : InL X y) :
    WellOrderable y := by
  obtain ⟨ν, hν, f, hf, hfi⟩ := hX
  let D : V := tc (upair X X)
  have hD : IsTrans D := isTrans_tc _
  have hXD : X ∈ D := subset_tc _ _ (by simp)
  let E : V := sep (prod ν ν) fun z => ∃ a b, a ∈ D ∧ b ∈ D ∧ a ∈ b ∧ z = opair (app f a) (app f b)
  have hE : ∀ {ξ b}, b ∈ D → (opair ξ (app f b) ∈ E ↔ ∃ a, a ∈ b ∧ ξ = app f a) := fun {ξ b} hb => by
    simp only [E]
    rw [mem_sep]
    constructor
    · rintro ⟨-, a, b', ha, hb', hab, h⟩
      obtain ⟨rfl, h1⟩ := opair_inj.1 h
      exact ⟨a, by rwa [hfi b b' hb hb' h1], rfl⟩
    · rintro ⟨a, ha, rfl⟩
      have ha' := hD b hb a ha
      exact ⟨opair_mem_prod.2 ⟨hf.app_mem ha', hf.app_mem hb⟩, a, b, ha', hb, ha, rfl⟩
  have hEf : ∀ {ξ η}, opair ξ η ∈ E → ∃ b, b ∈ D ∧ η = app f b := fun h => by
    obtain ⟨-, a, b, -, hb, -, h⟩ := (mem_sep).1 h
    exact ⟨b, hb, (opair_inj.1 h).2⟩
  have hZ : IsZFC (classSub (InL E)) := isZFC_inL_of_subset_prod hν fun z hz => ((mem_sep).1 hz).1
  let i := InL.emb E
  let E₀ : classSub (InL E) := InL.base E
  have hE₀ : i E₀ = E := rfl
  obtain ⟨ν₀, hν₀⟩ := InL.exists_ord E hν
  -- the collapse of `E` in `L(E)`
  obtain ⟨c, hc⟩ := exists_collapse (S := ν₀) (R := fun y x => opair y x ∈ E₀) (by prove_def)
    fun B _ ⟨x, hx⟩ => by
      by_cases h : ∃ b, b ∈ D ∧ app f b ∈ i B
      · obtain ⟨b, hb, hbB⟩ := h
        obtain ⟨b, hbD, hbB, h1⟩ := exists_minimal (P := fun b => app f b ∈ i B) ⟨b, hb, hbB⟩
        obtain ⟨z, hz, h2⟩ := i.mem_map.1 hbB
        refine ⟨z, hz, fun y hy hyz => ?_⟩
        rw [← i.mem_iff, i.map_opair, hE₀, ← h2] at hyz
        obtain ⟨a, ha, h3⟩ := (hE hbD).1 hyz
        exact h1 a ha (hD b hbD a ha) (h3 ▸ i.mem_iff.2 hy)
      · refine ⟨x, hx, fun y hy hyx => h ?_⟩
        rw [← i.mem_iff, i.map_opair] at hyx
        obtain ⟨b, hb, h1⟩ := hEf hyx
        exact ⟨b, hb, h1 ▸ i.mem_iff.2 hx⟩
  have key : ∀ a, a ∈ D → app (i c) (app f a) = a := fun a => by
    refine mem_induction (P := fun a => a ∈ D → app (i c) (app f a) = a) (by prove_def) (fun a ih ha => ?_) a
    obtain ⟨ξ, hξν, hξ⟩ := i.mem_map.1 (show app f a ∈ i ν₀ from hν₀ ▸ hf.app_mem ha)
    rw [hξ, ← i.map_app]
    refine i.eq_of fun u => ⟨fun hu => ?_, ?_⟩
    · have huD := hD a ha u hu
      obtain ⟨η, hη, h1⟩ := i.mem_map.1 (show app f u ∈ i ν₀ from hν₀ ▸ hf.app_mem huD)
      refine ⟨app c η, (hc ξ hξν _).2 ⟨η, hη, ?_, rfl⟩, by rw [i.map_app, ← h1, ih u hu huD]⟩
      rw [← i.mem_iff, i.map_opair, ← hξ, ← h1]
      exact (hE ha).2 ⟨u, hu, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨η, -, h1, rfl⟩ := (hc ξ hξν z).1 hz
      rw [← i.mem_iff, i.map_opair, ← hξ] at h1
      obtain ⟨b, hb, h2⟩ := (hE ha).1 h1
      rw [i.map_app, h2, ih b hb (hD a ha b hb)]; exact hb
  obtain ⟨ξ, -, hξ⟩ := i.mem_map.1 (show app f X ∈ i ν₀ from hν₀ ▸ hf.app_mem hXD)
  have hXE : InL E X := by
    have h1 := key X hXD
    rw [hξ, ← i.map_app] at h1
    exact h1 ▸ (app c ξ).property
  obtain ⟨β, hβ, h1, -⟩ := exists_card (⟨y, InL.trans hXE hy⟩ : classSub (InL E))
  exact WellOrderable.map ⟨β, hβ.1, h1⟩ i

end Woodin2019
