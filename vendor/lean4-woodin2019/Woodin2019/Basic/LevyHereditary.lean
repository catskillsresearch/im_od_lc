module

public import Woodin2019.Basic.ElementaryHulls
public import Woodin2019.Basic.Hereditary
public import SetModel.SetTheory.LevyLevels

/-!
# Lévy's theorem for the sets `H(γ)`

For every uncountable cardinal `γ`, the set `H(γ)` is a `Σ₁`-elementary submodel of the universe.

* `rIn_of_isPi1`, `rIn_mono_of_isPi1`: `Π₁` formulas are preserved from the universe, and from a transitive
  set, to a transitive set.
* `rIn_Hc_iff_of_isPi1`: **Lévy's theorem**, for `Π₁` formulas.
* `realize_of_rIn_Hc`: a `Σ₂` formula that is true in `H(γ)` is true in the universe.
* `exists_rIn_Hc_of_isSigma2`: a `Σ₂` formula that is true in the universe is true in `H(γ)` for all large
  cardinals `γ`.

References: A. Lévy, *A hierarchy of formulas in set theory*, Memoirs of the American Mathematical Society 57
(1965); T. Jech, *Set Theory*, third millennium edition, Chapter 13.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

theorem snoc_mem {N x : V} {c : Fin n → V} (hc : ∀ i, c i ∈ N) (hx : x ∈ N) :
    ∀ i, (Fin.snoc c x : Fin (n + 1) → V) i ∈ N := fun i => by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa using hx
  · simpa using hc i

/-! ### `Π₁` formulas in transitive sets -/

/-- A `Π₁` formula that is true in the universe is true in every transitive set that contains the
parameters. -/
theorem rIn_of_isPi1 {φ : L.BoundedFormula Empty n} (hφ : IsPi1 φ) : ∀ {N : V} {c : Fin n → V},
    IsTrans N → (∀ i, c i ∈ N) → φ.Realize Empty.elim c → RIn N φ c := by
  induction hφ with
  | delta0 h => exact fun hN hc h1 => (rIn_iff_of_delta0 hN h hc).2 h1
  | all _ ih =>
    intro N c hN hc h1 x hx
    exact ih hN (snoc_mem hc hx) (BoundedFormula.realize_all.1 h1 x)

/-- A `Π₁` formula that is true in a transitive set `H` is true in every transitive subset of `H` that
contains the parameters. -/
theorem rIn_mono_of_isPi1 {φ : L.BoundedFormula Empty n} (hφ : IsPi1 φ) : ∀ {N H : V} {c : Fin n → V},
    IsTrans N → IsTrans H → N ⊆ H → (∀ i, c i ∈ N) → RIn H φ c → RIn N φ c := by
  induction hφ with
  | delta0 h =>
    exact fun hN hH hNH hc h1 => (rIn_iff_of_delta0 hN h hc).2
      ((rIn_iff_of_delta0 hH h fun i => hNH _ (hc i)).1 h1)
  | all _ ih => exact fun hN hH hNH hc h1 x hx => ih hN hH hNH (snoc_mem hc hx) (h1 x (hNH x hx))

section ZF

variable [IsZF V]

/-- A `Π₁` formula that is false in the universe is false in all large transitive sets. -/
theorem exists_not_rIn_of_isPi1 {φ : L.BoundedFormula Empty n} (hφ : IsPi1 φ) : ∀ {c : Fin n → V},
    ¬ φ.Realize Empty.elim c → ∃ α, IsOrd α ∧ ∀ H, IsTrans H → Vs α ⊆ H → (∀ i, c i ∈ H) → ¬ RIn H φ c := by
  induction hφ with
  | delta0 h => exact fun h1 => ⟨∅, isOrd_empty, fun H hH _ hc h2 => h1 ((rIn_iff_of_delta0 hH h hc).1 h2)⟩
  | all _ ih =>
    intro c h1
    obtain ⟨x, hx⟩ : ∃ x, ¬ _ := not_forall.1 fun h => h1 (BoundedFormula.realize_all.2 h)
    obtain ⟨α, hα, h2⟩ := ih hx
    have hr := (isOrd_rk x).succ
    have hO := hα.union hr
    refine ⟨α ∪ succ (rk x), hO, fun H hH hVH hc h3 => ?_⟩
    have hxH : x ∈ H := hVH x (Vs_mono hr hO (fun z hz => mem_union.2 (.inr hz)) x (mem_Vs_succ_rk x))
    exact h2 H hH (fun z hz => hVH z (Vs_mono hα hO (fun w hw => mem_union.2 (.inl hw)) z hz))
      (snoc_mem hc hxH) (h3 x hxH)

end ZF

/-! ### Lévy's theorem -/

variable [IsZFC V] {γ : V}

/-- Finitely many elements of `H(γ)` belong to one nonempty transitive set of size less than `γ`. -/
theorem exists_isTrans_of_mem_Hc (hγ : IsCard γ) (hω : omega ∈ γ) : ∀ {n : ℕ} (c : Fin n → V),
    (∀ i, c i ∈ Hc γ) → ∃ T, IsTrans T ∧ SizeLt T γ ∧ (∃ x, x ∈ T) ∧ ∀ i, c i ∈ T
  | 0, _, _ => ⟨upair ∅ ∅, fun x hx y hy => by
      rw [mem_upair, or_self] at hx
      exact (notMem_empty y (hx ▸ hy)).elim, ⟨omega, hω, leC_of (F := fun _ => ∅)
        (fun _ _ => empty_mem_omega) fun a b ha hb _ => by
          rw [mem_upair, or_self] at ha hb; rw [ha, hb]⟩,
      ⟨∅, mem_upair.2 (.inl rfl)⟩, fun i => i.elim0⟩
  | n + 1, c, hc => by
      obtain ⟨T, h1, h2, ⟨x, hx⟩, h3⟩ := exists_isTrans_of_mem_Hc hγ hω (fun i : Fin n => c i.castSucc)
        fun i => hc _
      obtain ⟨S, h4, h5, h6⟩ := (mem_Hc hγ).1 (hc (Fin.last n))
      refine ⟨T ∪ S, fun y hy z hz => ?_, sizeLt_union hγ hω h2 h5, ⟨x, mem_union.2 (.inl hx)⟩, fun i => ?_⟩
      · rcases mem_union.1 hy with hy | hy
        · exact mem_union.2 (.inl (h1 y hy z hz))
        · exact mem_union.2 (.inr (h4 y hy z hz))
      · refine Fin.lastCases (mem_union.2 (.inr h6)) (fun i => mem_union.2 (.inl (h3 i))) i

/-- **Lévy's theorem.** For every uncountable cardinal `γ`, a `Π₁` formula has the same truth value in `H(γ)`
as in the universe, for parameters in `H(γ)`.

Suppose that the formula is false in the universe. Then it is false in a level `V_β`. The parameters belong to
a transitive set `T` of size less than `γ`. An elementary submodel of `V_β` that contains `T` and has size less
than `γ` is collapsed to a transitive set `N ⊆ H(γ)`. The collapse fixes the elements of `T`, and so the
formula is false in `N` and in `H(γ)`. -/
theorem rIn_Hc_iff_of_isPi1 {φ : L.BoundedFormula Empty n} (hφ : IsPi1 φ) (hγ : IsCard γ) (hω : omega ∈ γ)
    {c : Fin n → V} (hc : ∀ i, c i ∈ Hc γ) : RIn (Hc γ) φ c ↔ φ.Realize Empty.elim c := by
  refine ⟨fun h => ?_, rIn_of_isPi1 hφ (isTrans_Hc hγ) hc⟩
  by_contra hcon
  obtain ⟨α, hα, h1⟩ := exists_not_rIn_of_isPi1 hφ hcon
  obtain ⟨T, hT, hTγ, hT0, hcT⟩ := exists_isTrans_of_mem_Hc hγ hω c hc
  -- a level of the cumulative hierarchy in which the formula is false
  have hr := isOrd_rk T
  have hβ := hα.union hr
  have hTV : T ⊆ Vs (α ∪ rk T) := fun x hx =>
    (mem_Vs hβ).2 (mem_union.2 (.inr (rk_mem hx)))
  have h2 := h1 _ (isTrans_Vs hβ) (Vs_mono hα hβ fun z hz => mem_union.2 (.inl hz)) fun i => hTV _ (hcT i)
  -- a small transitive set in which the formula is false
  obtain ⟨μ, hμ, hTμ⟩ := hTγ
  have hωμ : omega ≼ᶜ μ ∪ omega := leC_of_subset fun z hz => mem_union.2 (.inr hz)
  obtain ⟨hS, hS'⟩ := cardSucc_spec hωμ
  have hμO := hγ.1.union_mem hμ hω
  have hμS : μ ∪ omega ∈ cardSucc (μ ∪ omega) := (hS' _).2 ⟨hγ.1.mem hμO, .refl _⟩
  obtain ⟨N, h3, ⟨ν, hν, h4⟩, h5, h6⟩ := exists_transitive_hull hS (isTrans_Vs hβ) hT (Subset.refl _) hTV hT0
    ⟨_, hμS, hTμ.trans (leC_of_subset fun z hz => mem_union.2 (.inl hz))⟩
  have h7 : SizeLt N γ := ⟨_, hμO, h4.trans ((hS' ν).1 hν).2⟩
  have hNH : N ⊆ Hc γ := fun x hx => (mem_Hc hγ).2 ⟨N, h3, h7, hx⟩
  have hcT' : ∀ i, c i ∈ T ∧ c i ⊆ T := fun i => ⟨hcT i, hT _ (hcT i)⟩
  exact h2 ((h6 φ c hcT').1 (rIn_mono_of_isPi1 hφ h3 (isTrans_Hc hγ) hNH
    (fun i => h5 _ (hcT i) (hcT' i).2) h))

/-- A `Σ₂` formula that is true in `H(γ)`, for an uncountable cardinal `γ`, is true in the universe. -/
theorem realize_of_rIn_Hc {φ : L.BoundedFormula Empty n} (hφ : IsSigma2 φ) (hγ : IsCard γ)
    (hω : omega ∈ γ) : ∀ {c : Fin n → V}, (∀ i, c i ∈ Hc γ) → RIn (Hc γ) φ c →
      φ.Realize Empty.elim c := by
  induction hφ with
  | pi1 h => exact fun hc => (rIn_Hc_iff_of_isPi1 h hγ hω hc).1
  | ex _ ih =>
    intro c hc h
    obtain ⟨x, hx, h1⟩ := rIn_ex.1 h
    exact BoundedFormula.realize_ex.2 ⟨x, ih (snoc_mem hc hx) h1⟩

/-- Every set belongs to `H(γ)` for all large cardinals `γ`. -/
theorem exists_forall_mem_Hc (x : V) : ∃ α : V, IsOrd α ∧ ∀ γ : V, IsCard γ → α ∈ γ → x ∈ Hc γ :=
  ⟨_, (isCard_crd (tc (upair x x))).1, fun _ hγ h => (mem_Hc hγ).2 ⟨_, isTrans_tc _, ⟨_, h, leC_crd _⟩,
    subset_tc _ _ (mem_upair.2 (.inl rfl))⟩⟩

/-- A `Σ₂` formula that is true in the universe is true in `H(γ)` for all large cardinals `γ`. -/
theorem exists_rIn_Hc_of_isSigma2 {φ : L.BoundedFormula Empty n} (hφ : IsSigma2 φ) : ∀ {c : Fin n → V},
    φ.Realize Empty.elim c → ∃ α, IsOrd α ∧ ∀ γ, IsCard γ → omega ∈ γ → α ∈ γ → (∀ i, c i ∈ Hc γ) →
      RIn (Hc γ) φ c := by
  induction hφ with
  | pi1 h => exact fun h1 => ⟨∅, isOrd_empty, fun γ hγ hω _ hc => (rIn_Hc_iff_of_isPi1 h hγ hω hc).2 h1⟩
  | ex _ ih =>
    intro c h
    obtain ⟨x, hx⟩ := BoundedFormula.realize_ex.1 h
    obtain ⟨α, hα, h1⟩ := ih hx
    obtain ⟨β, hβ, h2⟩ := exists_forall_mem_Hc x
    refine ⟨α ∪ β, hα.union hβ, fun γ hγ hω hγ' hc => ?_⟩
    have h3 := h2 γ hγ (hβ.mem_of_subset_of_mem hγ.1 (fun z hz => mem_union.2 (.inr hz)) hγ')
    exact rIn_ex.2 ⟨x, h3, h1 γ hγ hω (hα.mem_of_subset_of_mem hγ.1 (fun z hz => mem_union.2 (.inl hz)) hγ')
      (snoc_mem hc h3)⟩

end Woodin2019
