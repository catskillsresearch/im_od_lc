module

public import Woodin2019.Section6.WeakExtenderReflection
public import Woodin2019.Section6.Cover

/-!
# Cover and approximation for weak extender models

Let `N` be a weak extender model for the supercompactness of `δ`.

* `theorem6_26`: `N` has the `δ`-cover and the `δ`-approximation property.
* `theorem6_27`, `theorem6_28`: singular cardinals and successors of regular cardinals in `N`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop} {δ : V}

/-- The cover part of Theorem 6.26: for `σ ⊆ Y ∈ N` of size less than `δ`, almost every element of
`P_δ(Y) ∩ N` contains `σ`. -/
theorem _root_.Woodin2019.IsWeakExtenderModel.hasCover (hN : IsWeakExtenderModel N δ) :
    HasCover N δ := fun σ hσ hs => by
  have hI := hN.toIsInnerModel
  have hω := hN.supercompact.2.1
  by_cases h0 : ∃ y, y ∈ σ
  · obtain ⟨y₀, hy₀⟩ := h0
    obtain ⟨Y, hY, hσY⟩ := hI.exists_superset hσ
    obtain ⟨U, hU, h1, -⟩ := hN.exists_measure_mem hY (hσY y₀ hy₀)
    obtain ⟨τ, hτ, h2, h3⟩ := hU.ae_exists (hI.definable.and (by prove_def)) (hU.ae_and hω
      hI.definable (by prove_def) h1 (hU.ae_ball hs (R := fun x s => x ∈ s) (by prove_def)
        fun x hx => hU.ae_fine (hσY x hx)))
    exact ⟨τ, h2, h3, (mem_Pk.1 hτ).2⟩
  · exact ⟨∅, hI.empty, fun x hx => (h0 ⟨x, hx⟩).elim, ⟨∅, isOrd_empty.mem_of_subset_of_mem
      hN.supercompact.1 (fun z hz => (notMem_empty z hz).elim) hω, .refl _⟩⟩

/-- The approximation part of Theorem 6.26. -/
theorem _root_.Woodin2019.IsWeakExtenderModel.hasApprox (hN : IsWeakExtenderModel N δ) :
    HasApprox N δ := fun X hX h => by
  have hI := hN.toIsInnerModel
  have hδ := hN.supercompact
  obtain ⟨Λ, hΛ, hδΛ, hXΛ⟩ : ∃ Λ, IsOrd Λ ∧ δ ∈ Λ ∧ X ∈ Vs Λ := by
    have h1 := isOrd_rk X
    rcases h1.mem_or_subset hδ.1 with h2 | h2
    · refine ⟨succ δ, hδ.1.succ, mem_succ.2 (.inr rfl), (mem_Vs hδ.1.succ).2 (mem_succ.2 (.inl h2))⟩
    · refine ⟨succ (rk X), h1.succ, hδ.1.mem_of_subset_of_mem h1.succ h2 (mem_succ.2 (.inr rfl)),
        (mem_Vs h1.succ).2 (mem_succ.2 (.inr rfl))⟩
  obtain ⟨δ', Λ', X', π, hδΛ', hΛδ, hX', hπ, -, -, h1, h2, h3⟩ := theorem6_25 hN hΛ hδΛ hXΛ
  have hΛ' : IsOrd Λ' := hδ.1.mem hΛδ
  have hM := isTrans_Vs hΛ'.succ
  have hM' := isTrans_Vs hΛ.succ
  have hE := hπ.setEmb
  set S := sep (Vs Λ') N with hS
  have hSm : ∀ x, x ∈ S ↔ x ∈ Vs Λ' ∧ N x := fun x => mem_sep hI.definable
  have hsub : ∀ {x}, x ∈ Vs Λ' → x ∈ Vs (succ Λ') := fun {x} hx =>
    hM _ (Vs_mem_Vs_of_mem (mem_succ.2 (.inr rfl))) x hx
  have hSV : S ∈ Vs (succ Λ') := by
    rw [Vs_succ hΛ']; exact mem_power.2 fun x hx => ((hSm x).1 hx).1
  -- `σ = π[N ∩ V_{Λ'}]` is an element of `N` of size less than `δ`
  set r := lam S (app π) with hr
  have hrF : IsFn r S := isFn_lam _
  have hσN : N (ran r) := hI.ran h3
  have hσs : SizeLt (ran r) δ := by
    have h4 : ran r = repl S (app π) := SetModel.ext fun z => by
      rw [hrF.mem_ran_iff, mem_repl]
      exact exists_congr fun x => and_congr_right fun hx => by rw [app_lam hx]; exact eq_comm
    rw [h4]
    exact SizeLt.mono ((repl_leC _).trans (leC_of_subset fun x hx => ((hSm x).1 hx).1))
      (hδ.isInacc.sizeLt_Vs hΛδ)
  have h4 := h _ hσN hσs
  -- `X'` is computed in `N` from `π ↾ (N ∩ V_{Λ'})` and `X ∩ σ`
  have hXS : X' ⊆ S := (hE.d0_iff hM hM' (P := fun _ c => ∀ x, x ∈ c 0 → x ∈ c 1) (by prove_d0)
    ![X', S] fun i => by fin_cases i <;> [exact hsub hX'; exact hSV]).1 (by
      change ∀ x, x ∈ app π X' → x ∈ app π S
      rw [h1, h2]
      exact fun x hx => (mem_sep hI.definable).2 ⟨isTrans_Vs hΛ X hXΛ x hx, hX x hx⟩)
  have h5 : X' = sep (dom r) fun x => app r x ∈ X ∩ ran r := SetModel.ext fun x => by
    rw [mem_sep, hrF.dom_eq]
    constructor
    · intro hx
      have hxS := hXS x hx
      refine ⟨hxS, mem_inter.2 ⟨?_, hrF.mem_ran_iff.2 ⟨x, hxS, rfl⟩⟩⟩
      rw [app_lam hxS, ← h1]
      exact (hE.mem_iff_mem hM hM' (hsub ((hSm x).1 hxS).1) (hsub hX')).2 hx
    · rintro ⟨hxS, hx⟩
      have h6 := (mem_inter.1 hx).1
      rw [app_lam hxS, ← h1] at h6
      exact (hE.mem_iff_mem hM hM' (hsub ((hSm x).1 hxS).1) (hsub hX')).1 h6
  have h6 : N X' := by
    rw [h5]
    exact hI.s1T_mem₄ (F := fun _ a b _ _ => sep (dom a) fun x => app a x ∈ b) (by prove_s1) h3 h4
      h4 h4
  have h7 := (hE.mem_iff_mem hM hM' (hsub hX') hSV).2 ((hSm X').2 ⟨hX', h6⟩)
  rw [h1, h2] at h7
  exact ((mem_sep hI.definable).1 h7).2

/-- **Theorem 6.26** (`thm:6.26`). A weak extender model for the supercompactness of `δ` has the
`δ`-approximation property and the `δ`-cover property. -/
theorem theorem6_26 (hN : IsWeakExtenderModel N δ) : HasApprox N δ ∧ HasCover N δ :=
  ⟨hN.hasApprox, hN.hasCover⟩

/-- **Theorem 6.27** (`thm:6.27`). Let `N` be a weak extender model for the supercompactness of `δ`,
and `γ > δ` a singular cardinal. Then `γ` is a singular cardinal in `N` and `γ⁺ = (γ⁺)^N`. -/
theorem theorem6_27 (hN : IsWeakExtenderModel N δ) {γ : V} (hγ : IsSing γ) (hδγ : δ ∈ γ) :
    (IsCardIn N γ ∧ ¬ IsRegIn N γ) ∧ cardSucc γ = cardSuccIn N γ :=
  theorem6_8 hN.toIsInnerModel hN.supercompact.isInacc.1 hN.supercompact.2.1 (theorem6_26 hN).2
    (theorem6_26 hN).1 hγ hδγ

/-- **Theorem 6.28** (`thm:6.28`). Let `N` be a weak extender model for the supercompactness of `δ`,
and `γ ≥ δ` a regular cardinal with `γ⁺ ≠ (γ⁺)^N`. Then `cof((γ⁺)^N) = γ`. -/
theorem theorem6_28 (hN : IsWeakExtenderModel N δ) {γ : V} (hγ : IsReg γ) (hδγ : δ ⊆ γ)
    (hne : cardSucc γ ≠ cardSuccIn N γ) : cof (cardSuccIn N γ) = γ :=
  theorem6_9 hN.toIsInnerModel hN.supercompact.isInacc.1 hN.supercompact.2.1 (theorem6_26 hN).2
    (theorem6_26 hN).1 hγ hδγ hne

end Woodin2019
