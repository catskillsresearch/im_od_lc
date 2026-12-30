module

public import Woodin2019.Basic.Hereditary
public import Woodin2019.Basic.InnerModels
public import Woodin2019.Section1.InnerModelsHereditary
public import Woodin2019.Section1.InnerModelsEmbeddings
public import Woodin2019.Section1.InnerModelsCounterexample

/-!
# Inner models and first order formulations (Section 1.4)

Definition 1.28 is `Hc` and Definition 1.30 is `IsInnerModel`: a definable transitive class
that contains the ordinals and satisfies ZFC.

* `mem_Hc_iff`: for an infinite cardinal `γ`, the set `H(γ)` is the union of the transitive sets of
  size less than `γ`.
* `lemma1_29`: the theory of `H(γ⁺)`. The theories ZF\Powerset and ZFC\Powerset are `ZFmP` and
  `ZFCmP`, and `axWO` is the Wellordering Principle.
* `lemma1_31`, `lemma1_31_rank`: the first order characterization of inner models.
* `lemma1_33`, `lemma1_33_rank`: the first order characterization of the elementary embeddings of
  inner models. `lemma1_33_counterexample`: the characterization fails without the condition on power
  sets.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-! ### The sets `H(γ)` -/

section Hc

variable [IsZF V]

/-- **Definition 1.28** (`def:1.28`). For an infinite cardinal `γ`, the set `H(γ)` is the union of
the transitive sets of size less than `γ`. The definition of `Hc γ` bounds the union by `V_γ`, which
contains every transitive set of size less than `γ`. -/
theorem mem_Hc_iff {γ : V} (hγ : IsCard γ) (_ : omega ⊆ γ) {x : V} :
    x ∈ Hc γ ↔ ∃ M, IsTrans M ∧ SizeLt M γ ∧ x ∈ M :=
  mem_Hc hγ

end Hc

section ZFC

variable [IsZFC V]

/-- **Lemma 1.29** (`lem:1.29`). For an infinite cardinal `γ`:

1. `H(γ⁺)` satisfies ZF\Powerset;
2. `H(γ⁺)` satisfies the Wellordering Principle. -/
theorem lemma1_29 {γ : V} (_ : IsCard γ) (hω : omega ⊆ γ) :
    setSub (Hc (cardSucc γ)) ⊨ ZFmP ∧ setSub (Hc (cardSucc γ)) ⊨ axWO := by
  obtain ⟨h1, h2⟩ := isReg_cardSucc hω
  obtain ⟨h3, h4⟩ := models_Hc h1 h2
  exact ⟨(models_ZFCmP_iff.1 h3).1.models, h4⟩

/-- **Lemma 1.31** (`lem:1.31`). Let `M` be a transitive class that contains the ordinals. Then `M`
is an inner model of ZFC exactly if `M ∩ H(γ⁺)` satisfies ZFC\Powerset for every infinite cardinal
`γ`, and `M` satisfies the axiom of the power set.

The notes state the lemma without the condition on power sets, which fails, see
`lemma1_31_counterexample`: in the extension of a model by `ω₁` Cohen reals there is a transitive class
`M ⊇ Ord` such that `M ∩ H(γ⁺)` satisfies ZFC\Powerset for every infinite cardinal `γ`, and no element of
`M` contains all the subsets of `ω₁ × ω` that belong to `M`. The condition on power sets is a part of the
first statement, so that no weaker condition gives the equivalence. -/
theorem lemma1_31 {M : V → Prop} (hd : DP fun c : Fin 1 → V => M (c 0))
    (ht : ∀ x y, M x → y ∈ x → M y) (ho : ∀ α, IsOrd α → M α) :
    IsInnerModel M ↔
      (∀ γ : V, IsCard γ → omega ⊆ γ → classSub (fun x => M x ∧ x ∈ Hc (cardSucc γ)) ⊨ ZFCmP) ∧
        ∀ x, M x → M (sep (power x) M) :=
  ⟨fun h => ⟨fun _ _ hω => (ld_models_inter h hω).1, fun _ => h.power_mem⟩, fun ⟨h1, h2⟩ =>
    ld_isInnerModel hd ht ho h1 fun _ => ld_rank_mem hd ht ho h1 h2⟩

/-- **Lemma 1.31** (`lem:1.31`), with the levels of the cumulative hierarchy: a transitive class `M`
that contains the ordinals is an inner model of ZFC exactly if `M ∩ H(γ⁺)` satisfies ZFC\Powerset for
every infinite cardinal `γ`, and `M ∩ V_α ∈ M` for every ordinal `α`. -/
theorem lemma1_31_rank {M : V → Prop} (hd : DP fun c : Fin 1 → V => M (c 0))
    (ht : ∀ x y, M x → y ∈ x → M y) (ho : ∀ α, IsOrd α → M α) :
    IsInnerModel M ↔
      (∀ γ : V, IsCard γ → omega ⊆ γ → classSub (fun x => M x ∧ x ∈ Hc (cardSucc γ)) ⊨ ZFCmP) ∧
        ∀ α, IsOrd α → M (sep (Vs α) M) :=
  ⟨fun h => ⟨fun _ _ hω => (ld_models_inter h hω).1, fun _ => h.Vs_mem⟩, fun ⟨h1, h2⟩ =>
    ld_isInnerModel hd ht ho h1 h2⟩

/-- **Lemma 1.33** (`lem:1.33`). Let `N` and `M` be inner models of ZFC and let `j : N → M` be a class
function. Then `j` is an elementary embedding exactly if, for every `X ∈ N`, the function `j ↾ X` is an
elementary embedding of `(X, ∈)` in `(j(X), ∈)`, and `j(P(X) ∩ N) = P(j(X)) ∩ M`. The elementarity of
`j ↾ X` is the internal notion `IsElemEmb`, so that the right side is first order.

The notes state the lemma without the condition on power sets, and with `X ∈ M` in the place of
`X ∈ N`. The statement fails then, see `lemma1_33_counterexample`. The condition on power sets is a
part of the first statement, and it is equivalent to the condition `j(V_α ∩ N) = V_{j(α)} ∩ M` for all
ordinals `α`, see `lemma1_33_rank`. -/
theorem lemma1_33 {N M : V → Prop} (hN : IsInnerModel N) (hM : IsInnerModel M) {j : V → V}
    (hj : DT fun c : Fin 1 → V => j (c 0)) (hjm : ∀ x, N x → M (j x)) :
    IsClassEmb j N M ↔ (∀ X, N X → IsElemEmb (lam X j) X (j X)) ∧
      ∀ x, N x → j (sep (power x) N) = sep (power (j x)) M :=
  ⟨fun h => ⟨fun _ hX => ld_isElemEmb_lam hN hM h hX, fun _ hx => ld_emb_power hN hM h hx⟩,
    fun ⟨h1, h2⟩ => ld_isClassEmb hN hM hj h1 hjm fun _ hα =>
      ld_rank_of_power hN hM hj h1 hjm h2 hα⟩

/-- **Lemma 1.33** (`lem:1.33`), with the levels of the cumulative hierarchy: a class function
`j : N → M` between inner models of ZFC is an elementary embedding exactly if, for every `X ∈ N`, the
function `j ↾ X` is an elementary embedding of `(X, ∈)` in `(j(X), ∈)`, and
`j(V_α ∩ N) = V_{j(α)} ∩ M` for every ordinal `α`. -/
theorem lemma1_33_rank {N M : V → Prop} (hN : IsInnerModel N) (hM : IsInnerModel M) {j : V → V}
    (hj : DT fun c : Fin 1 → V => j (c 0)) (hjm : ∀ x, N x → M (j x)) :
    IsClassEmb j N M ↔ (∀ X, N X → IsElemEmb (lam X j) X (j X)) ∧
      ∀ α, IsOrd α → j (sep (Vs α) N) = sep (Vs (j α)) M :=
  ⟨fun h => ⟨fun _ hX => ld_isElemEmb_lam hN hM h hX, fun _ hα => ld_emb_Vs hN hM h hα⟩,
    fun ⟨h1, h2⟩ => ld_isClassEmb hN hM hj h1 hjm h2⟩

end ZFC

/-- The statement of Lemma 1.33 in the notes fails for `N = M = V`: there is a class function `j`
such that `j ↾ X : (X, ∈) → (j(X), ∈)` is an elementary embedding for every set `X`, and such that `j`
is not an elementary embedding.

Let `a = {{n, ω} : n < ω}` and `b = a ∪ {{a}}`, and let `j(a) = b` and `j(x) = {j(y) : y ∈ x}` for
`x ≠ a`. The function `j` is the identity on the transitive closure of `a`. It is injective and
preserves membership in both directions, since `a` is not one of its values. Thus `j ↾ X` is an
isomorphism of `X` with `j(X)` for `X ≠ a`. The sets `a` and `b` are infinite, and no element of `b` is
an element of `b`, so that the identity is an elementary embedding of `(a, ∈)` in `(b, ∈)`. But `a` is
definable without parameters and `j(a) ≠ a`. -/
theorem lemma1_33_counterexample [IsZF V] :
    ∃ j : V → V, (DT fun c : Fin 1 → V => j (c 0)) ∧ (∀ X, IsElemEmb (lam X j) X (j X)) ∧
      ¬ IsClassEmb j (fun _ => True) fun _ => True :=
  ⟨ldJ, by prove_def, ld_isElemEmb_ldJ, ld_not_isClassEmb_ldJ⟩

end Woodin2019
