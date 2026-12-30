module

public import Woodin2019.Basic.LevyHereditary

/-!
# `Σ₃`-elementary levels of the cumulative hierarchy

The proofs of Theorems 6.33 and 6.34 fix an ordinal `λ` such that `V_λ ≺_{Σ₃} V`.

* `IsSigma3`: the `Σ₃` formulas, in prenex form.
* `IsSigma3Elem lam`: `V_λ` is a `Σ₃`-elementary submodel of the universe.
* `exists_isSigma3Elem`: such ordinals `λ` are unbounded.

The formulas are those of the metatheory, and there are infinitely many of them, so the reflection theorem
for one formula does not suffice. The proof goes up the levels of formulas. A definable class `K` of limit
ordinals is given such that all `V_Θ` with `Θ ∈ K` reflect the formulas of one level (`Level`). The formulas
of the next level are the existential formulas over it, and such a formula is true in the universe if and
only if it is true in some `V_Θ` with `Θ ∈ K` (`Lifts`). So truth for the next level is definable by the
satisfaction relations of the sets `V_Θ`, and `V_λ` reflects the next level if `λ ∈ K` is closed under a
definable operation (`Next`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

/-- The `Σ₃` formulas. -/
inductive IsSigma3 : ∀ {n : ℕ}, L.BoundedFormula Empty n → Prop
  | pi2 {n : ℕ} {φ : L.BoundedFormula Empty n} : IsPi2 φ → IsSigma3 φ
  | ex {n : ℕ} {φ : L.BoundedFormula Empty (n + 1)} : IsSigma3 φ → IsSigma3 (∃' φ)

theorem _root_.SetModel.IsPi1.isPi2 {n : ℕ} {φ : L.BoundedFormula Empty n} (h : IsPi1 φ) : IsPi2 φ := by
  induction h with
  | delta0 h => exact .sigma1 (.delta0 h)
  | all _ ih => exact .all ih

theorem _root_.SetModel.IsSigma2.isSigma3 {n : ℕ} {φ : L.BoundedFormula Empty n} (h : IsSigma2 φ) :
    IsSigma3 φ := by
  induction h with
  | pi1 h => exact .pi2 h.isPi2
  | ex _ ih => exact .ex ih

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `V_λ ≺_{Σ₃} V`: the `Σ₃` formulas have the same truth value in `V_λ` as in the universe, for parameters in
`V_λ`. -/
def IsSigma3Elem (lam : V) : Prop :=
  IsOrd lam ∧ ∀ {n : ℕ} (φ : L.BoundedFormula Empty n), IsSigma3 φ → Reflects φ lam

section Levels

variable {K : V → Prop} {Θ Ξ : V}

/-- The formula `φ` is preserved upwards by the inclusions between the sets `V_Θ`, `Θ ∈ K`, and the
universe, and if it is true in the universe, then it is true in `V_Θ` for all large `Θ ∈ K`. -/
structure Lifts (K : V → Prop) (φ : L.BoundedFormula Empty n) : Prop where
  mono : ∀ Ξ Θ c, K Ξ → K Θ → Ξ ∈ Θ → (∀ i, c i ∈ Vs Ξ) → RIn (Vs Ξ) φ c → RIn (Vs Θ) φ c
  up : ∀ Θ c, K Θ → (∀ i, c i ∈ Vs Θ) → RIn (Vs Θ) φ c → φ.Realize Empty.elim c
  down : ∀ c, φ.Realize Empty.elim c →
    ∃ α, IsOrd α ∧ ∀ Θ, K Θ → α ∈ Θ → (∀ i, c i ∈ Vs Θ) → RIn (Vs Θ) φ c

theorem Vs_subset_of_mem (hΘ : IsOrd Θ) (h : Ξ ∈ Θ) : Vs Ξ ⊆ Vs Θ := Vs_mono (hΘ.mem h) hΘ (hΘ.1 _ h)

theorem Lifts.of_reflects (hK : ∀ Θ, K Θ → IsLim Θ) {φ : L.BoundedFormula Empty n} (h : ∀ Θ, K Θ → Reflects φ Θ) :
    Lifts K φ where
  mono Ξ Θ c h1 h2 h3 hc h4 :=
    (h Θ h2 c fun i => Vs_subset_of_mem (hK Θ h2).1 h3 _ (hc i)).2 ((h Ξ h1 c hc).1 h4)
  up Θ c h1 hc := (h Θ h1 c hc).1
  down c h1 := ⟨∅, isOrd_empty, fun Θ h2 _ hc => (h Θ h2 c hc).2 h1⟩

theorem Lifts.of_reflects_not (hK : ∀ Θ, K Θ → IsLim Θ) {φ : L.BoundedFormula Empty n}
    (h : ∀ Θ, K Θ → Reflects φ Θ) : Lifts K φ.not :=
  .of_reflects hK fun Θ hΘ c hc => not_congr (h Θ hΘ c hc)

/-- The step from a formula `φ` to a formula `ψ` that is equivalent to `∃ x φ`, in the universe and in all
sets. -/
theorem Lifts.step (hK : ∀ Θ, K Θ → IsLim Θ) {φ : L.BoundedFormula Empty (n + 1)} (h : Lifts K φ)
    {ψ : L.BoundedFormula Empty n} (h1 : ∀ (N : V) c, RIn N ψ c ↔ ∃ x, x ∈ N ∧ RIn N φ (Fin.snoc c x))
    (h2 : ∀ c : Fin n → V, ψ.Realize Empty.elim c ↔ ∃ x, φ.Realize Empty.elim (Fin.snoc c x)) : Lifts K ψ where
  mono Ξ Θ c hΞ hΘ h3 hc h4 := by
    obtain ⟨x, hx, h4⟩ := (h1 _ _).1 h4
    exact (h1 _ _).2 ⟨x, Vs_subset_of_mem (hK Θ hΘ).1 h3 _ hx, h.mono _ _ _ hΞ hΘ h3 (snoc_mem hc hx) h4⟩
  up Θ c hΘ hc h3 := by
    obtain ⟨x, hx, h4⟩ := (h1 _ _).1 h3
    exact (h2 _).2 ⟨x, h.up _ _ hΘ (snoc_mem hc hx) h4⟩
  down c h3 := by
    obtain ⟨x, hx⟩ := (h2 _).1 h3
    obtain ⟨α, hα, h4⟩ := h.down _ hx
    have hr := (isOrd_rk x).succ
    refine ⟨α ∪ succ (rk x), hα.union hr, fun Θ hΘ h5 hc => ?_⟩
    have hO := (hK Θ hΘ).1
    have hx' : x ∈ Vs Θ := Vs_subset_of_mem hO (hr.mem_of_subset_of_mem hO
      (fun z hz => mem_union.2 (.inr hz)) h5) _ (mem_Vs_succ_rk x)
    exact (h1 _ _).2 ⟨x, hx', h4 Θ hΘ (hα.mem_of_subset_of_mem hO (fun z hz => mem_union.2 (.inl hz)) h5)
      (snoc_mem hc hx')⟩

theorem Lifts.ex (hK : ∀ Θ, K Θ → IsLim Θ) {φ : L.BoundedFormula Empty (n + 1)} (h : Lifts K φ) :
    Lifts K (∃' φ) :=
  h.step hK (fun _ _ => rIn_ex) fun _ => BoundedFormula.realize_ex

theorem Lifts.not_all (hK : ∀ Θ, K Θ → IsLim Θ) {φ : L.BoundedFormula Empty (n + 1)} (h : Lifts K φ.not) :
    Lifts K (∀' φ).not :=
  h.step hK (fun N c => by
    change ¬ (∀ x, x ∈ N → RIn N φ (Fin.snoc c x)) ↔ ∃ x, x ∈ N ∧ ¬ RIn N φ (Fin.snoc c x)
    push Not; rfl) fun c => by
    rw [BoundedFormula.realize_not, BoundedFormula.realize_all]
    push Not; rfl

/-- The elements `Θ` of `K` such that every existential statement about elements of `V_Θ` that is true in some
`V_Ξ` with `Ξ ∈ K` is true in some `V_Ξ` with `Ξ ∈ K` and `Ξ < Θ`. -/
def Next (K : V → Prop) (Θ : V) : Prop := K Θ ∧ ∀ s, s ∈ Vs Θ → ∀ e, e ∈ Vs (omega : V) →
  (∃ Ξ, K Ξ ∧ s ∈ Sat (Vs Ξ) e) → ∃ Ξ, Ξ ∈ Θ ∧ K Ξ ∧ s ∈ Sat (Vs Ξ) e

/-- `K` is a definable class of limit ordinals that contains all limit ordinals closed under a definable
operation, and the sets `V_Θ`, `Θ ∈ K`, reflect the formulas in `S`. -/
structure Level (K : V → Prop) (S : ∀ {n : ℕ}, L.BoundedFormula Empty n → Prop) : Prop where
  dp : DP fun c : Fin 1 → V => K (c 0)
  lim : ∀ Θ, K Θ → IsLim Θ
  reflects : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n), S φ → ∀ Θ, K Θ → Reflects φ Θ
  closed : ∃ G : V → V, (DT fun c : Fin 1 → V => G (c 0)) ∧ (∀ α, IsOrd α → IsOrd (G α)) ∧
    ∀ Θ, IsLim Θ → (∀ α, α ∈ Θ → G α ∈ Θ) → K Θ

theorem Level.exists_mem {S : ∀ {n : ℕ}, L.BoundedFormula Empty n → Prop} (h : Level K S) {α : V} (hα : IsOrd α) :
    ∃ Θ, K Θ ∧ α ∈ Θ := by
  obtain ⟨G, hG, hGo, h1⟩ := h.closed
  obtain ⟨Θ, hΘ, hα, h2, -⟩ := exists_closed_stage isReg_omega hα hG hGo
  exact ⟨Θ, h1 Θ hΘ h2, hα⟩

theorem sq_mem_Vs (hΘ : IsLim Θ) {c : Fin n → V} (hc : ∀ i, c i ∈ Vs Θ) : sq c ∈ Vs Θ := by
  obtain ⟨α, hα, h1⟩ := exists_common_stage hΘ c hc
  exact isTrans_mem_Vs hΘ (isFunc_sq h1).1 (prod_mem_Vs hΘ (ord_mem_Vs hΘ
    (omega_subset_of_isLim hΘ _ (num_mem_omega n))) (Vs_mem_Vs hΘ hα))

theorem Next.reflects {S : ∀ {n : ℕ}, L.BoundedFormula Empty n → Prop} (h : Level K S)
    {φ : L.BoundedFormula Empty n} (hφ : Lifts K φ) (hΘ : Next K Θ) : Reflects φ Θ := by
  intro c hc
  refine ⟨hφ.up Θ c hΘ.1 hc, fun h1 => ?_⟩
  have hL := h.lim Θ hΘ.1
  obtain ⟨α, hα, h2⟩ := hφ.down c h1
  obtain ⟨Ξ, hΞ, h3⟩ := h.exists_mem (hα.union hL.1)
  have hΞO := (h.lim Ξ hΞ).1
  have hcΞ : ∀ i, c i ∈ Vs Ξ := fun i => Vs_subset_of_mem hΞO
    (hL.1.mem_of_subset_of_mem hΞO (fun z hz => mem_union.2 (.inr hz)) h3) _ (hc i)
  have h4 := h2 Ξ hΞ (hα.mem_of_subset_of_mem hΞO (fun z hz => mem_union.2 (.inl hz)) h3) hcΞ
  obtain ⟨Ξ', h5, h6, h7⟩ := hΘ.2 _ (sq_mem_Vs hL hc) _ (code_mem_Vs φ) ⟨Ξ, hΞ, (sq_mem_Sat φ hcΞ).2 h4⟩
  have hcΞ' : ∀ i, c i ∈ Vs Ξ' := fun i => by
    obtain ⟨k, hk, h8⟩ := mem_FinSeq.1 (Sat_subset _ _ _ h7)
    have h9 := isFunc_sq hc
    rw [← app_sq hc i]
    refine h8.app_mem ?_
    rw [← h8.dom_eq, h9.dom_eq]
    exact num_mem_num i.isLt
  exact hφ.mono Ξ' Θ c h6 hΘ.1 h5 hcΞ' ((sq_mem_Sat φ hcΞ').1 h7)

theorem Level.next {S S' : ∀ {n : ℕ}, L.BoundedFormula Empty n → Prop} (h : Level K S)
    (hS : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n), S' φ → Lifts K φ ∨ Lifts K φ.not) : Level (Next K) S' := by
  have hK : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => K (f c) := fun hf => DP.comp₁ h.dp hf
  refine ⟨by unfold Next; prove_def, fun Θ hΘ => h.lim Θ hΘ.1, fun φ hφ Θ hΘ => ?_, ?_⟩
  · rcases hS φ hφ with h1 | h1
    · exact hΘ.reflects h h1
    · exact fun c hc => not_iff_not.1 (hΘ.reflects h h1 c hc)
  · obtain ⟨G, hG, hGo, h1⟩ := h.closed
    have hG' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => G (f c) := fun hf =>
      hG.subst (t := fun _ => _) fun _ => hf
    let F : V → V := fun z => succ (lst fun Ξ => K Ξ ∧ pfst z ∈ Sat (Vs Ξ) (psnd z))
    have hF : ∀ z, IsOrd (F z) := fun z => (isOrd_lst _).succ
    have hF' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => F (f c) := fun hf => by prove_def
    have hB : ∀ α, IsOrd (bigU (prod (Vs α) (Vs omega)) F) := fun α => isOrd_sUnion fun x hx => by
      obtain ⟨z, -, rfl⟩ := (mem_repl).1 hx
      exact hF z
    refine ⟨fun α => G α ∪ bigU (prod (Vs α) (Vs omega)) F, by prove_def, fun α hα => (hGo α hα).union (hB α),
      fun Θ hΘ hcl => ⟨h1 Θ hΘ fun α hα => (hGo α (hΘ.1.mem hα)).mem_of_subset_of_mem hΘ.1
        (fun z hz => mem_union.2 (.inl hz)) (hcl α hα), fun s hs e he ⟨Ξ, hΞ, h2⟩ => ?_⟩⟩
    obtain ⟨h3, ⟨h4, h5⟩, -⟩ := lst_spec (P := fun Ξ => K Ξ ∧ s ∈ Sat (Vs Ξ) e) (h.lim Ξ hΞ).1 ⟨hΞ, h2⟩
    refine ⟨_, ?_, h4, h5⟩
    have hr := hΘ.2.2 _ ((mem_Vs hΘ.1).1 hs)
    refine hΘ.1.trans ?_ (hcl _ hr)
    refine mem_union.2 (.inr ((mem_bigU (hF' (.var 0))).2 ⟨opair s e, opair_mem_prod.2 ⟨mem_Vs_succ_rk s, he⟩, ?_⟩))
    simp only [F, pfst_opair, psnd_opair]
    exact mem_succ.2 (.inr rfl)

theorem level_delta0 : Level (IsLim (V := V)) IsDelta0 where
  dp := by prove_def
  lim _ h := h
  reflects _ hφ _ hΘ _ hc := rIn_iff_of_delta0 (isTrans_Vs hΘ.1) hφ hc
  closed := ⟨fun α => α, .var 0, fun _ h => h, fun _ h _ => h⟩

theorem level_sigma1 : Level (Next (IsLim (V := V))) IsSigma1 :=
  level_delta0.next fun φ hφ => .inl (by
    induction hφ with
    | delta0 h => exact .of_reflects level_delta0.lim (level_delta0.reflects _ h)
    | ex _ ih => exact ih.ex level_delta0.lim)

theorem level_pi2 : Level (Next (Next (IsLim (V := V)))) IsPi2 :=
  level_sigma1.next fun φ hφ => .inr (by
    induction hφ with
    | sigma1 h => exact .of_reflects_not level_sigma1.lim (level_sigma1.reflects _ h)
    | all _ ih => exact ih.not_all level_sigma1.lim)

theorem level_sigma3 : Level (Next (Next (Next (IsLim (V := V))))) IsSigma3 :=
  level_pi2.next fun φ hφ => .inl (by
    induction hφ with
    | pi2 h => exact .of_reflects level_pi2.lim (level_pi2.reflects _ h)
    | ex _ ih => exact ih.ex level_pi2.lim)

end Levels

/-- For every ordinal `α` there is an ordinal `λ > α` such that `V_λ ≺_{Σ₃} V`. -/
theorem exists_isSigma3Elem {α : V} (hα : IsOrd α) : ∃ lam : V, IsSigma3Elem lam ∧ α ∈ lam := by
  obtain ⟨lam, h1, h2⟩ := level_sigma3.exists_mem hα
  exact ⟨lam, ⟨(level_sigma3.lim _ h1).1, fun φ hφ => level_sigma3.reflects φ hφ _ h1⟩, h2⟩

end Woodin2019
