module

public import Woodin2019.Section1.InftyBorelCollapse

/-!
# Witnesses in generic extensions (Section 1.6)

Let `V` be countable and let `Ψ` be defined by one formula in all models.

* `ib_forall_gen_iff`: the property of `y` that for all generic filters `G` there is some `t ∈ V` in
  a definable class `D` with `V[G] ⊨ Ψ(G, y, t, a)` is definable in `V`.
* `ib_exists_bound`: for the elements `y` of a set, the witnesses `t` can be taken in a set of `V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Witnesses for all generic filters -/

section Witness

variable {ℙ : ForcingNotion V} {D : V → Prop} {Ψ : ∀ A : ZModel.{u}, A → A → A → A → Prop} {a : V}

/-- The names of the generic filter, of `y`, `t` and `a`. -/
noncomputable def wtN (P y t a : V) : Fin 4 → V := ![genN P, chk y, chk t, chk a]

theorem ib_dp_forces {m : ℕ} (φ : L.BoundedFormula Empty 4) (P R a : V)
    {f g h : (Fin m → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => Forces P R φ (f c) (wtN P (g c) (h c) a) := by
  refine DP.forces φ (.const _) (.const _) hf (v := fun i c => wtN P (g c) (h c) a i) fun i => ?_
  fin_cases i
  · exact .const _
  · exact (by prove_def : DT fun c => chk (g c))
  · exact (by prove_def : DT fun c => chk (h c))
  · exact .const _

theorem ib_realize_iff (hΨ : UP fun A (c : Fin 4 → A) => Ψ A (c 0) (c 1) (c 2) (c 3)) :
    ∃ φ : L.BoundedFormula Empty 4, ∀ (G : Generic ℙ) (y t a : V),
      Ψ ⟨G.Ext⟩ G.gen (G.chkEmb y) (G.chkEmb t) (G.chkEmb a) ↔
        ∃ p, p ∈ G ∧ Forces ℙ.P ℙ.R φ p (wtN ℙ.P y t a) := by
  obtain ⟨φ, hφ⟩ := hΨ
  refine ⟨φ, fun G y t a => ?_⟩
  rw [← G.realize_iff]
  exact (hφ ⟨G.Ext⟩ fun i => G.val (wtN ℙ.P y t a i)).trans Iff.rfl

variable [Countable V]

theorem ib_forall_gen_iff (hD : DP fun c : Fin 1 → V => D (c 0)) {φ : L.BoundedFormula Empty 4}
    (hφ : ∀ (G : Generic ℙ) (y t a : V), Ψ ⟨G.Ext⟩ G.gen (G.chkEmb y) (G.chkEmb t) (G.chkEmb a) ↔
      ∃ p, p ∈ G ∧ Forces ℙ.P ℙ.R φ p (wtN ℙ.P y t a)) (y : V) :
    (∀ G : Generic ℙ, ∃ t, D t ∧ Ψ ⟨G.Ext⟩ G.gen (G.chkEmb y) (G.chkEmb t) (G.chkEmb a)) ↔
      ∀ p, p ∈ ℙ.P → ∃ q t, Le ℙ.P ℙ.R q p ∧ D t ∧ Forces ℙ.P ℙ.R φ q (wtN ℙ.P y t a) := by
  have hD' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => D (f c) := DP.comp₁ hD
  have hF := fun {m : ℕ} {f g h : (Fin m → V) → V} => @ib_dp_forces V _ _ m φ ℙ.P ℙ.R a f g h
  constructor
  · intro h p hp
    obtain ⟨G, hG⟩ := exists_generic ℙ hp
    obtain ⟨t, ht, h1⟩ := h G
    obtain ⟨q, hq, h2⟩ := (hφ G y t a).1 h1
    obtain ⟨r, -, h3, h4⟩ := G.dir hG hq
    exact ⟨r, t, h3, ht, h2.mono ℙ.isPoset h4⟩
  · intro h G
    obtain ⟨q, hq, t, ht, h1⟩ := G.meets' (D := fun q => ∃ t, D t ∧
      Forces ℙ.P ℙ.R φ q (wtN ℙ.P y t a))
        (DP.ex ((hD' (.var _)).and (hF (.var 0) (.const y) (.var 1)))) fun p hp => by
          obtain ⟨q, t, h1, h2⟩ := h p hp; exact ⟨q, h1, t, h2⟩
    exact ⟨t, ht, (hφ G y t a).2 ⟨q, hq, h1⟩⟩

/-- The existence of a witness for all generic filters is definable. -/
theorem ib_dp_forall_gen (hΨ : UP fun A (c : Fin 4 → A) => Ψ A (c 0) (c 1) (c 2) (c 3))
    (hD : DP fun c : Fin 1 → V => D (c 0)) :
    DP fun c : Fin 1 → V => ∀ G : Generic ℙ, ∃ t, D t ∧
      Ψ ⟨G.Ext⟩ G.gen (G.chkEmb (c 0)) (G.chkEmb t) (G.chkEmb a) := by
  have hD' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => D (f c) := DP.comp₁ hD
  obtain ⟨φ, hφ⟩ := ib_realize_iff (ℙ := ℙ) hΨ
  have hF := fun {m : ℕ} {f g h : (Fin m → V) → V} => @ib_dp_forces V _ _ m φ ℙ.P ℙ.R a f g h
  have key : DP fun c : Fin 1 → V => ∀ p, p ∈ ℙ.P → ∃ q t, Le ℙ.P ℙ.R q p ∧ D t ∧
      Forces ℙ.P ℙ.R φ q (wtN ℙ.P (c 0) t a) := by
    refine DP.all (DP.imp (by prove_def) (DP.ex (DP.ex (DP.and (by prove_def)
      (DP.and (hD' ?_) (hF ?_ ?_ ?_)))))) <;> prove_def
  exact key.congr fun c => ib_forall_gen_iff hD hφ (c 0)

/-- **Bounds for witnesses.** If for all `y ∈ x` and all generic filters there is a witness, then
there is a set of witnesses for all `y ∈ x` and all generic filters. -/
theorem ib_exists_bound (hΨ : UP fun A (c : Fin 4 → A) => Ψ A (c 0) (c 1) (c 2) (c 3))
    (hD : DP fun c : Fin 1 → V => D (c 0)) {x : V} (h : ∀ y, y ∈ x → ∀ G : Generic ℙ, ∃ t, D t ∧
      Ψ ⟨G.Ext⟩ G.gen (G.chkEmb y) (G.chkEmb t) (G.chkEmb a)) :
    ∃ b : V, ∀ y, y ∈ x → ∀ G : Generic ℙ, ∃ t, t ∈ b ∧ D t ∧
      Ψ ⟨G.Ext⟩ G.gen (G.chkEmb y) (G.chkEmb t) (G.chkEmb a) := by
  have hD' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => D (f c) := DP.comp₁ hD
  obtain ⟨φ, hφ⟩ := ib_realize_iff (ℙ := ℙ) hΨ
  have hF := fun {m : ℕ} {f g h : (Fin m → V) → V} => @ib_dp_forces V _ _ m φ ℙ.P ℙ.R a f g h
  have hF' : ∀ {m : ℕ} {f g h : (Fin m → V) → V}, DT f → DT g → DT h → DP fun c =>
      Forces ℙ.P ℙ.R φ (f c) (wtN ℙ.P (g c) (h c) a) := fun hf hg hh => hF hf hg hh
  obtain ⟨b, hb⟩ := exists_collection (F := fun z w => Le ℙ.P ℙ.R (pfst w) (psnd z) ∧
    D (psnd w) ∧ Forces ℙ.P ℙ.R φ (pfst w) (wtN ℙ.P (pfst z) (psnd w) a)) (prod x ℙ.P)
      fun z hz => by
        obtain ⟨y, p, hy, hp, rfl⟩ := mem_prod.1 hz
        obtain ⟨q, t, h1, h2, h3⟩ := (ib_forall_gen_iff hD hφ y).1 (h y hy) p hp
        exact ⟨opair q t, by
          rw [pfst_opair, psnd_opair, psnd_opair, pfst_opair]; exact ⟨h1, h2, h3⟩⟩
  refine ⟨repl b psnd, fun y hy G => ?_⟩
  obtain ⟨q, hq, w, hw, rfl, ht, h1⟩ := G.meets' (D := fun q => ∃ w, w ∈ b ∧ pfst w = q ∧
      D (psnd w) ∧ Forces ℙ.P ℙ.R φ q (wtN ℙ.P y (psnd w) a)) (by prove_def) fun p hp => by
    obtain ⟨w, hw, h1, h2, h3⟩ := hb (opair y p) (opair_mem_prod.2 ⟨hy, hp⟩)
    rw [psnd_opair] at h1
    rw [pfst_opair] at h3
    exact ⟨pfst w, h1, w, hw, rfl, h2, h3⟩
  exact ⟨_, mem_repl_of_mem hw, ht, (hφ G y (psnd w) a).2 ⟨_, hq, h1⟩⟩

end Witness

end Woodin2019
