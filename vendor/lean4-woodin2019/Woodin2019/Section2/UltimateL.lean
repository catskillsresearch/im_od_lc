module

public import Woodin2019.Section1.ConstructibleHOD
public import Woodin2019.Section2.UniversallyBaire
public import Woodin2019.Section2.Continuum
public import Woodin2019.Section2.LeastDataFormula
public import Woodin2019.Basic.LevyHereditary
public import Woodin2019.Section1.InnerModelsHereditary

/-!
# The axiom `V = Ultimate-L` (Section 2)

* `definition2_5`: the axiom `V = Ultimate-L`, which is `IsUltimateL V`.
* `theorem2_6_1`: under `V = Ultimate-L`, CH holds. The other two parts of Theorem 2.6 are the propositions
  `Theorem2_6_2` and `Theorem2_6_3` of `Woodin2019.OpenClaims`.
* `theorem2_7_1`: under `V = Ultimate-L`, every real belongs to `HOD^{L(A, ℝ)}` for some universally
  Baire set `A`.
* `LP`, `strP M P`: the language of set theory with a unary predicate, and the structure `(M, P, ∈)`.
* `ub_exists_sigma1P`: the conjunction of the predicate and a `Σ₁` formula of the language of set theory is a
  `Σ₁` formula of the language with a predicate.
* `theorem2_7_2`: under `V = Ultimate-L` there is a `Σ₁`-definable wellordering of the reals over
  `(H(c⁺), Γ^∞, ∈)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-- **Definition 2.5** (`def:2.5`). The axiom **`V = Ultimate-L`**:

1. there is a proper class of Woodin cardinals;
2. for each `Σ₂`-sentence `φ`, if `φ` holds in `V` then there is a universally Baire set `A ⊆ ℝ` with
   `HOD^{L(A, ℝ)} ⊨ φ`.

The second clause is a schema over the `Σ₂`-sentences of the language of set theory. -/
theorem definition2_5 [IsZF V] : IsUltimateL V ↔ ManyWoodin V ∧
    ∀ φ : L.Sentence, IsSigma2 φ → V ⊨ φ →
      ∃ A : V, IsUB A ∧ classSub (IsHODL (opair A (Rl V))) ⊨ φ :=
  ⟨fun h => ⟨h.manyWoodin, h.reflects⟩, fun h => ⟨h.1, h.2⟩⟩

/-! ### Theorem 2.6(1) -/

/-- **Theorem 2.6(1)** (`thm:2.6(1)`). Assume `V = Ultimate-L`. Then CH holds: there is a bijection of
`ω₁` with `ℝ`.

The notes do not give a proof. By Theorem 2.7(1) the set `ℝ` is the union of the sets
`ℝ ∩ HOD^{L(A, ℝ)}` for the universally Baire sets `A`. These sets form a chain, and each of them is
countable, since AD holds in `L(A, ℝ)` and `HOD^{L(A, ℝ)}` has a wellordering of its reals in `L(A, ℝ)`
(`ub_countable_hodl`). The union of a chain of countable sets has at most `ω₁` elements (`ub_ch`). -/
theorem theorem2_6_1 [IsZFC V] (h : IsUltimateL V) :
    ∃ f : V, IsBij f (cardSucc omega) (Rl V) := ub_bij_of_leC (ub_ch h)

/-! ### Theorem 2.7 -/

/-- **Theorem 2.7(1)** (`thm:2.7(1)`). Assume `V = Ultimate-L` and let `x ∈ ℝ`. Then
`x ∈ HOD^{L(A, ℝ)}` for some universally Baire set `A ⊆ ℝ`.

The notes do not give a proof. The statement that some real is not coded by data of a universally Baire
set reflects to a model `HOD^{L(A, ℝ)}` by `V = Ultimate-L`, and it fails there because every real of this
model is coded in `L(A, ℝ)` by data of a set that is Suslin and co-Suslin in `L(A, ℝ)`
(`ub_not_hasUncoded`, `ub_exists_lvDat`). A real with such data is ordinal definable in `L(A, ℝ)`
(`ub_isHODL_of_lvDat`). -/
theorem theorem2_7_1 [IsZFC V] (h : IsUltimateL V) {x : V} (hx : x ∈ Rl V) :
    ∃ A : V, IsUB A ∧ IsHODL (opair A (Rl V)) x := ub_exists_isHODL h hx

/-- The relation symbols of the language of set theory with a unary predicate. -/
inductive RelP : ℕ → Type
  | mem : RelP 2
  | pred : RelP 1

/-- The language of set theory with a unary predicate. -/
def LP : Language.{0, 0} := ⟨fun _ => Empty, RelP⟩

/-- The structure `(M, P, ∈)`: the predicate holds of the elements of `M` that belong to `P`. -/
@[instance_reducible] def strP (M P : V) : LP.Structure {x : V // x ∈ M} where
  funMap f := f.elim
  RelMap {_} r v := match r, v with
    | .mem, v => (v 0 : V) ∈ (v 1 : V)
    | .pred, v => (v 0 : V) ∈ P

/-- The atomic formula `s ∈ t` of the language with a predicate. -/
def memP {n : ℕ} (s t : LP.Term (Empty ⊕ Fin n)) : LP.BoundedFormula Empty n :=
  Relations.boundedFormula₂ (L := LP) RelP.mem s t

/-- The atomic formula `P(t)`. -/
def predP {n : ℕ} (t : LP.Term (Empty ⊕ Fin n)) : LP.BoundedFormula Empty n :=
  Relations.boundedFormula₁ (L := LP) RelP.pred t

/-- The bounded formulas of the language with a predicate: all quantifiers are of the form
`∀ x ∈ y`. -/
inductive IsDelta0P : ∀ {n : ℕ}, LP.BoundedFormula Empty n → Prop
  | falsum {n : ℕ} : IsDelta0P (⊥ : LP.BoundedFormula Empty n)
  | equal {n : ℕ} (s t : LP.Term (Empty ⊕ Fin n)) : IsDelta0P (s =' t)
  | mem {n : ℕ} (s t : LP.Term (Empty ⊕ Fin n)) : IsDelta0P (memP s t)
  | pred {n : ℕ} (t : LP.Term (Empty ⊕ Fin n)) : IsDelta0P (predP t)
  | imp {n : ℕ} {φ ψ : LP.BoundedFormula Empty n} :
      IsDelta0P φ → IsDelta0P ψ → IsDelta0P (φ ⟹ ψ)
  | ball {n : ℕ} (i : Fin n) {φ : LP.BoundedFormula Empty (n + 1)} : IsDelta0P φ →
      IsDelta0P (∀' ((memP (Term.var (Sum.inr (Fin.last n))) (Term.var (Sum.inr i.castSucc))) ⟹ φ))

/-- The `Σ₁` formulas of the language with a predicate. -/
inductive IsSigma1P : ∀ {n : ℕ}, LP.BoundedFormula Empty n → Prop
  | delta0 {n : ℕ} {φ : LP.BoundedFormula Empty n} : IsDelta0P φ → IsSigma1P φ
  | ex {n : ℕ} {φ : LP.BoundedFormula Empty (n + 1)} : IsSigma1P φ → IsSigma1P (∃' φ)

/-- A bounded formula of the language of set theory as a bounded formula of the language with a predicate. -/
theorem ub_exists_delta0P [IsZF V] {φ : L.BoundedFormula Empty n} (hφ : IsDelta0 φ) :
    ∃ ψ : LP.BoundedFormula Empty n, IsDelta0P ψ ∧ ∀ (M P : V) (c : Fin n → {x : V // x ∈ M}),
      (letI := strP M P; ψ.Realize Empty.elim c) ↔ RIn M φ fun i => c i := by
  induction hφ with
  | falsum => exact ⟨⊥, .falsum, fun _ _ _ => Iff.rfl⟩
  | equal s t =>
    refine ⟨(Term.var (Sum.inr (RF.tix s))) =' (Term.var (Sum.inr (RF.tix t))), .equal _ _, fun M P c => ?_⟩
    let := strP M P
    change _ ↔ tv s (fun i => (c i : V)) = tv t fun i => (c i : V)
    rw [RF.tv_eq, RF.tv_eq, Subtype.coe_inj]
    exact BoundedFormula.realize_bdEqual _ _
  | mem s t =>
    refine ⟨memP (Term.var (Sum.inr (RF.tix s))) (Term.var (Sum.inr (RF.tix t))), .mem _ _, fun M P c => ?_⟩
    change _ ↔ tv s (fun i => (c i : V)) ∈ tv t fun i => (c i : V)
    rw [RF.tv_eq, RF.tv_eq]
    exact Iff.rfl
  | imp _ _ ih ih' =>
    obtain ⟨ψ, h, h1⟩ := ih
    obtain ⟨ψ', h', h1'⟩ := ih'
    exact ⟨ψ ⟹ ψ', h.imp h', fun M P c => imp_congr (h1 M P c) (h1' M P c)⟩
  | @ball n i φ _ ih =>
    obtain ⟨ψ, h, h1⟩ := ih
    refine ⟨_, h.ball i, fun M P c => ?_⟩
    let := strP M P
    change (∀ x : {x : V // x ∈ M}, _ → ψ.Realize Empty.elim (Fin.snoc c x)) ↔ ∀ x, x ∈ M → _ → RIn M φ _
    rw [Subtype.forall]
    refine forall₂_congr fun x hx => imp_congr ?_ ((h1 M P _).trans (iff_of_eq (congrArg _ (funext fun j => ?_))))
    · change ((Fin.snoc c ⟨x, hx⟩ : Fin (n + 1) → {x : V // x ∈ M}) (Fin.last n) : V) ∈
        ((Fin.snoc c ⟨x, hx⟩ : Fin (n + 1) → {x : V // x ∈ M}) i.castSucc : V) ↔
          (Fin.snoc (fun i => (c i : V)) x : Fin (n + 1) → V) (Fin.last n) ∈
            (Fin.snoc (fun i => (c i : V)) x : Fin (n + 1) → V) i.castSucc
      simp
    · refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

/-- For a `Σ₁` formula `φ` of the language of set theory, the conjunction of `P(x_i)` and `φ` is given by a `Σ₁`
formula of the language with a predicate. -/
theorem ub_exists_sigma1P [IsZF V] {φ : L.BoundedFormula Empty n} (hφ : IsSigma1 φ) : ∀ i : Fin n,
    ∃ ψ : LP.BoundedFormula Empty n, IsSigma1P ψ ∧ ∀ (M P : V) (c : Fin n → {x : V // x ∈ M}),
      (letI := strP M P; ψ.Realize Empty.elim c) ↔ (c i : V) ∈ P ∧ RIn M φ fun i => c i := by
  induction hφ with
  | delta0 h =>
    intro i
    obtain ⟨ψ, h, h1⟩ := ub_exists_delta0P (V := V) h
    refine ⟨(predP (Term.var (Sum.inr i)) ⟹ ψ ⟹ ⊥) ⟹ ⊥,
      .delta0 (.imp (.imp (.pred _) (.imp h .falsum)) .falsum), fun M P c => ?_⟩
    let := strP M P
    change (((c i : V) ∈ P → ψ.Realize Empty.elim c → False) → False) ↔ _
    rw [h1 M P c]; tauto
  | @ex n φ _ ih =>
    intro i
    obtain ⟨ψ, h, h1⟩ := ih i.castSucc
    refine ⟨∃' ψ, .ex h, fun M P c => ?_⟩
    let := strP M P
    rw [BoundedFormula.realize_ex, rIn_ex, Subtype.exists, ← exists_and_left]
    refine exists_congr fun x => ⟨?_, ?_⟩
    · rintro ⟨hx, h2⟩
      obtain ⟨h3, h4⟩ := (h1 M P _).1 h2
      refine ⟨by simpa using h3, hx, ?_⟩
      convert h4 using 1
      funext j; refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
    · rintro ⟨h3, hx, h4⟩
      refine ⟨hx, (h1 M P _).2 ⟨by simpa using h3, ?_⟩⟩
      convert h4 using 1
      funext j; refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

/-- The negation of a `Σ₁` formula as a `Π₁` formula. -/
theorem ub_exists_isPi1_not [IsZF V] {φ : L.BoundedFormula Empty n} (hφ : IsSigma1 φ) :
    ∃ ψ : L.BoundedFormula Empty n, IsPi1 ψ ∧ (∀ c : Fin n → V, ψ.Realize Empty.elim c ↔ ¬ φ.Realize Empty.elim c) ∧
      ∀ (M : V) (c : Fin n → V), RIn M ψ c ↔ ¬ RIn M φ c := by
  induction hφ with
  | @delta0 _ φ h => exact ⟨φ ⟹ ⊥, .delta0 (.imp h .falsum), fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  | ex _ ih =>
    obtain ⟨ψ, h, h1, h2⟩ := ih
    refine ⟨∀' ψ, .all h, fun c => ?_, fun M c => ?_⟩
    · rw [BoundedFormula.realize_all, BoundedFormula.realize_ex, not_exists]
      exact forall_congr' fun x => h1 _
    · rw [rIn_ex]
      push Not
      exact forall₂_congr fun x _ => h2 M _

/-- **Lévy's theorem** for `Σ₁` formulas: for an uncountable cardinal `γ` they have the same truth value in
`H(γ)` as in the universe. -/
theorem ub_rIn_Hc_iff_of_isSigma1 [IsZFC V] {γ : V} {φ : L.BoundedFormula Empty n} (hφ : IsSigma1 φ)
    (hγ : IsCard γ) (hω : omega ∈ γ) {c : Fin n → V} (hc : ∀ i, c i ∈ Hc γ) :
    RIn (Hc γ) φ c ↔ φ.Realize Empty.elim c := by
  obtain ⟨ψ, h, h1, h2⟩ := ub_exists_isPi1_not (V := V) hφ
  have h3 := rIn_Hc_iff_of_isPi1 h hγ hω hc
  rw [h1, h2] at h3
  exact not_iff_not.1 h3

/-- The sets of reals belong to `H(c⁺)`, where `c = |ℝ|`. -/
theorem ub_mem_Hc_of_subset_Rl [IsZFC V] {B : V} (hB : B ⊆ Rl V) : B ∈ Hc (cardSucc (crd (Rl V))) := by
  have hC := isCard_crd (Rl V)
  have hω : omega ⊆ crd (Rl V) := (hC.1.mem_or_subset isOrd_omega).resolve_left fun h =>
    isCard_omega.2 _ h (omega_leC_Rl.trans (leC_crd _))
  obtain ⟨hr, hω'⟩ := isReg_cardSucc hω
  have hs := mem_cardSucc_self hC.1 hω
  have hωs : omega ⊆ cardSucc (crd (Rl V)) := hr.isCard.1.1 _ hω'
  have hR : ∀ x, x ∈ Rl V → x ∈ Hc (cardSucc (crd (Rl V))) := fun x hx => by
    have h1 : x ⊆ prod omega omega := (mem_Rl.1 hx).1
    refine mem_Hc_of_subset hr hω' (fun z hz => ?_)
      ⟨omega, hω', (leC_of_subset h1).trans omega_prod_leC⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (h1 z hz)
    exact opair_mem_Hc hr hω' (ord_mem_Hc hr.isCard hωs (hωs _ ha)) (ord_mem_Hc hr.isCard hωs (hωs _ hb))
  exact mem_Hc_of_subset hr hω' (fun x hx => hR x (hB x hx)) ⟨_, hs, (leC_of_subset hB).trans (leC_crd _)⟩

/-- **Theorem 2.7(2)** (`thm:2.7(2)`). Assume `V = Ultimate-L`. Then there is a wellordering `W` of `ℝ`
that is `Σ₁`-definable from `ℝ` in the structure `(H(c⁺), Γ^∞, ∈)`, where `c = |ℝ|` and `Γ^∞` is the set
of all the universally Baire sets `A ⊆ ℝ`: for a `Σ₁`-formula `φ` of the language with a predicate for
`Γ^∞`, the pair `(x, y)` belongs to `W` exactly if `φ[x, y, ℝ]` holds in the structure.

The notes do not give a proof. By the proof of Theorem 2.7(1) every real `x` is coded by a universally Baire set
`E`, and it is defined from ordinals in a level `L_β(P)` over a family `P` that is coded by an element of the least
closed family `Fam E` that contains `E`. The closed families of universally Baire sets are well-ordered by the
inclusion. So the reals are well-ordered by their least data: first by the least family `Fam E` whose elements code
`x`, then by the least tuple `(β, P, α, ξ, m)` that defines `x`, for the families `P` that are coded in `Fam E`
(`ub_isWellOn_ubWO`). That the least data of `x` precede those of `y` is a `Σ₁`-statement about `x`, `y`, `ℝ` and
some `E ∈ Γ^∞`, because the reals that define the elements of `Fam E` and the ordinals up to `β` bound the
quantifiers over the data of `y` (`S1.ubBeforeR`). By Lévy's theorem the statement has the same truth value in
`H(c⁺)`. -/
theorem theorem2_7_2 [IsZFC V] (h : IsUltimateL V) :
    ∃ φ : LP.BoundedFormula Empty 3, IsSigma1P φ ∧ ∃ W : V, IsWellOn W (Rl V) ∧
      ∀ x y r : {x : V // x ∈ Hc (cardSucc (crd (Rl V)))}, (r : V) = Rl V →
        (opair (x : V) y ∈ W ↔ (x : V) ∈ Rl V ∧ (y : V) ∈ Rl V ∧
          letI := strP (Hc (cardSucc (crd (Rl V)))) (uBs V)
          φ.Realize Empty.elim ![x, y, r]) := by
  obtain ⟨φ, hφ, h1⟩ := S1.ubBeforeR.{u}
  obtain ⟨ψ, hψ, h2⟩ := ub_exists_sigma1P (V := V) hφ 3
  refine ⟨∃' ψ, .ex hψ, ubWO V, ub_isWellOn_ubWO h, fun x y r hr => ?_⟩
  have hC := isCard_crd (Rl V)
  have hω : omega ⊆ crd (Rl V) := (hC.1.mem_or_subset isOrd_omega).resolve_left fun h =>
    isCard_omega.2 _ h (omega_leC_Rl.trans (leC_crd _))
  obtain ⟨hreg, hω'⟩ := isReg_cardSucc hω
  rw [mem_ubWO]
  refine and_congr_right fun hx => and_congr_right fun hy => ?_
  let := strP (Hc (cardSucc (crd (Rl V)))) (uBs V)
  rw [BoundedFormula.realize_ex, Subtype.exists]
  have h3 : ∀ E (hE : E ∈ Hc (cardSucc (crd (Rl V)))),
      ψ.Realize Empty.elim (Fin.snoc ![x, y, r] ⟨E, hE⟩ : Fin 4 → _) ↔ E ∈ uBs V ∧ UbBefore E x y :=
    fun E hE => by
      rw [h2 _ _ _, ub_rIn_Hc_iff_of_isSigma1 hφ hreg.isCard hω' fun i => Subtype.property _]
      refine and_congr Iff.rfl (((h1 ⟨V⟩ _).symm).trans ?_)
      change UbBeforeR (x : V) y r E ↔ _
      rw [hr, ubBeforeR_iff hx hy]
  constructor
  · rintro ⟨E, hE, h4⟩
    exact ⟨E, ub_mem_Hc_of_subset_Rl hE.1, (h3 E _).2 ⟨mem_uBs.2 hE, h4⟩⟩
  · rintro ⟨E, hE, h4⟩
    obtain ⟨h5, h6⟩ := (h3 E hE).1 h4
    exact ⟨E, mem_uBs.1 h5, h6⟩

end Woodin2019
