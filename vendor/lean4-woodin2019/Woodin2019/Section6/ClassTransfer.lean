module

public import Woodin2019.Section6.ClassMaps
public import SetModel.Embeddings.ClassEmbeddings
public import SetModel.OrdinalDefinability.HOD

/-!
# The image of an inner model under an elementary embedding

Let `j : V → M` be an elementary embedding of the universe and let `N` be an inner model. The class
`j(N) = ⋃ {j(N ∩ V_α) : α ∈ Ord}` is defined in `M` by the formula that defines `N` in `V`, with the
image of the parameter.

* `inCls θ A p x`: the formula `θ` is true of the parameter `p` and of `x` in the model `A`.
* `exists_inCls`: every definable class is of this form in `V`.
* `imCls_iff`: `j(N)` is the class that `θ` defines in `M` from `j(p)`.
* `isClassEmb_imCls`, `isInnerModel_imCls`: the restriction `j : N → j(N)` is an
  elementary embedding, and `j(N)` is an inner model.
* `hasCoverIn_imCls`, `hasApproxIn_imCls`: `j(N)` has the `j(δ)`-cover and the `j(δ)`-approximation
  property in `M`, if `N` has them for `δ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

/-! ### Classes with one parameter -/

/-- The formula `θ` is true of the parameter `p` and of `x` in the model `A`. -/
def inCls (θ : L.BoundedFormula Empty 2) (A : ZModel.{u}) (p x : A) : Prop :=
  θ.Realize Empty.elim ![p, x]

@[defnu] protected theorem UP.inCls {n : ℕ} (θ : L.BoundedFormula Empty 2)
    {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UP fun A c => inCls θ A (f A c) (g A c) :=
  (UP.subst (P := fun A c => θ.Realize Empty.elim c) ⟨θ, fun _ _ => Iff.rfl⟩ (t := ![f, g])
    fun i => by fin_cases i <;> assumption).congr fun A c => iff_of_eq (congrArg _
      (funext fun i => by fin_cases i <;> rfl))

section Code

variable {V : Type u} [L.Structure V] [IsZF V]

/-- Component number `i` of a finite list that is coded by iterated pairs. -/
noncomputable def lsti {V : Type u} [L.Structure V] [IsZF V] : ℕ → V → V
  | 0, p => pfst p
  | i + 1, p => lsti i (psnd p)

theorem UT.lsti {n : ℕ} : ∀ (i : ℕ) {f : ∀ A : ZModel.{u}, (Fin n → A) → A}, UT f →
    UT fun A c => lsti i (f A c)
  | 0, _, hf => by unfold Woodin2019.lsti; prove_up
  | i + 1, _, hf => UT.lsti i (by prove_up)

theorem exists_lsti : ∀ {n : ℕ} (a : Fin n → V), ∃ p : V, ∀ i : Fin n, lsti (i : ℕ) p = a i
  | 0, _ => ⟨∅, fun i => i.elim0⟩
  | n + 1, a => by
    obtain ⟨p, hp⟩ := exists_lsti fun i : Fin n => a i.succ
    refine ⟨opair (a 0) p, fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [lsti]
    · simpa [lsti] using hp i

/-- Every definable class is defined by a formula with one parameter. -/
theorem exists_inCls {N : V → Prop} (hN : DP fun c : Fin 1 → V => N (c 0)) :
    ∃ (θ : L.BoundedFormula Empty 2) (p : V), ∀ x, N x ↔ inCls θ ⟨V⟩ p x := by
  obtain ⟨n, φ, a, h⟩ := hN.exists_formula
  obtain ⟨p, hp⟩ := exists_lsti a
  have h1 : UP.{u} fun A (c : Fin 2 → A) => φ.Realize Empty.elim
      (Fin.append (fun i : Fin n => lsti (i : ℕ) (c 0)) fun _ : Fin 1 => c 1) := by
    refine (UP.subst (P := fun A c => φ.Realize Empty.elim c) ⟨φ, fun _ _ => Iff.rfl⟩
      (t := Fin.append (α := ∀ A : ZModel.{u}, (Fin 2 → A) → A)
        (fun (i : Fin n) A c => lsti (i : ℕ) (c 0)) fun (_ : Fin 1) A c => c 1) fun i => ?_).congr
      fun A c => iff_of_eq (congrArg _ (funext fun i => ?_))
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]; exact UT.lsti i (.var 0)
      · rw [Fin.append_right]; exact .var 1
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left, Fin.append_left]
      · rw [Fin.append_right, Fin.append_right]
  obtain ⟨θ, hθ⟩ := h1
  refine ⟨θ, p, fun x => (h fun _ => x).trans (Iff.trans ?_ (hθ ⟨V⟩ ![p, x]))⟩
  exact iff_of_eq (congrArg _ (congrArg₂ _ (funext fun i => (hp i).symm) rfl))

end Code

/-- Truth in a class of the structure `(M, ∈)`, and truth in the same class of `V`. -/
theorem rC_classSub {V : Type u} [L.Structure V] {M : V → Prop} {N : classSub M → Prop} {n : ℕ}
    (ψ : L.BoundedFormula Empty n) (c : Fin n → classSub M) :
    RC N ψ c ↔ RC (fun v => ∃ h : M v, N ⟨v, h⟩) ψ fun i => (c i : V) := by
  have htv : ∀ {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) (c : Fin n → classSub M),
      ((tv t c : classSub M) : V) = tv t fun i => (c i : V) := fun t c => by
    rcases t with (x | i) | ⟨f, -⟩
    exacts [x.elim, rfl, nomatch f]
  induction ψ with
  | falsum => exact Iff.rfl
  | equal s t =>
    change tv s c = tv t c ↔ tv s _ = tv t _
    rw [← htv, ← htv]; exact Subtype.ext_iff
  | rel r ts =>
    cases r
    change tv (ts 0) c ∈ tv (ts 1) c ↔ tv (ts 0) _ ∈ tv (ts 1) _
    rw [← htv, ← htv]; exact coe_mem_coe.symm
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ c) (ih₂ c)
  | all φ ih =>
    have h1 : ∀ x : classSub M, (fun i => ((Fin.snoc c x : Fin _ → classSub M) i : V)) =
        Fin.snoc (fun i => (c i : V)) (x : V) := fun x =>
      funext fun i => Fin.lastCases (by simp) (fun i => by simp) i
    constructor
    · rintro h x ⟨hx, hNx⟩
      have h2 := (ih (Fin.snoc c ⟨x, hx⟩)).1 (h ⟨x, hx⟩ hNx)
      rwa [h1] at h2
    · intro h x hx
      refine (ih (Fin.snoc c x)).2 ?_
      rw [h1]
      exact h x ⟨x.property, hx⟩

section Image

variable {V : Type u} [L.Structure V] [IsZFC V] {j : V → V} {M N : V → Prop}
  {θ : L.BoundedFormula Empty 2} {p δ : V}

/-- The class `j(N)` is defined in `M` by the formula that defines `N` in `V`. -/
theorem imCls_iff (hj : IsEmbedding j M) (hθ : ∀ x, N x ↔ inCls θ ⟨V⟩ p x) :
    have := hj.isZFC
    ∀ {y : V}, imCls j N y ↔ ∃ h : M y, inCls θ ⟨classSub M⟩ (hj.toFun p) ⟨y, h⟩ := by
  intro _ y
  have hNd : DP fun c : Fin 1 → V => N (c 0) :=
    (UP.dp (P := fun A (c : Fin 2 → A) => inCls θ A (c 0) (c 1)) (by prove_up) ⟨V⟩).subst
      (t := ![fun _ => p, fun c => c 0]) (fun i => by
        fin_cases i
        exacts [.const _, .var _]) |>.congr fun c => hθ _
  constructor
  · rintro ⟨α, hα, hy⟩
    have hM : M y := hj.trans _ _ (hj.mem _) hy
    refine ⟨hM, ?_⟩
    have h1 := (hj.up_iff (P := fun A (c : Fin 2 → A) => ∀ x, x ∈ c 1 → inCls θ A (c 0) x)
      (by prove_up) ![p, sep (Vs α) N]).2 fun x hx => (hθ x).1 ((mem_sep hNd).1 hx).2
    exact h1 ⟨y, hM⟩ (coe_mem_coe.1 hy)
  · rintro ⟨hM, hy⟩
    have hα : IsOrd (succ (rk y)) := (isOrd_rk y).succ
    refine ⟨_, hα, ?_⟩
    have h1 := (hj.up_iff (P := fun A (c : Fin 3 → A) => ∀ x, x ∈ Vs (c 1) → inCls θ A (c 0) x →
      x ∈ c 2) (by prove_up) ![p, succ (rk y), sep (Vs (succ (rk y))) N]).2 fun x hx hx' =>
        (mem_sep hNd).2 ⟨hx, (hθ x).2 hx'⟩
    refine coe_mem_coe.2 (h1 ⟨y, hM⟩ ?_ hy)
    have h2 : IsOrd (hj.toFun (succ (rk y))) := (hj.up_iff (P := fun A (c : Fin 1 → A) => IsOrd (c 0))
      (by prove_up) ![succ (rk y)]).2 hα
    refine ((classEmb hj.trans).mem_Vs_iff (x := ⟨y, hM⟩) h2).1 ?_
    exact (mem_Vs (hj.isOrd_iff.2 hα)).2 (hj.subset_map hα _ (mem_succ.2 (.inr rfl)))

theorem imCls_subset (hj : IsEmbedding j M) {y : V} (hy : imCls j N y) : M y := by
  obtain ⟨α, -, h⟩ := hy
  exact hj.trans _ _ (hj.mem _) h

/-- The restriction of an elementary embedding `j : V → M` to an inner model `N` is an elementary
embedding of `N` in `j(N)`. -/
theorem isClassEmb_imCls (hj : IsEmbedding j M) (hN : IsInnerModel N) :
    IsClassEmb j N (imCls j N) := by
  have := hj.isZFC
  obtain ⟨θ, p, hθ⟩ := exists_inCls hN.definable
  refine ⟨hj.def_j, fun x hx => ⟨succ (rk x), (isOrd_rk x).succ, hj.mem_iff.2
    ((mem_sep hN.definable).2 ⟨(mem_Vs (isOrd_rk x).succ).2 (mem_succ.2 (.inr rfl)), hx⟩)⟩,
    fun {n} φ c hc => ?_⟩
  have h1 : UP.{u} fun A (d : Fin (1 + n) → A) =>
      RC (inCls θ A (d (Fin.castAdd n 0))) φ fun i => d (Fin.natAdd 1 i) :=
    UP.rC (N := fun A p x => inCls θ A p x) (UP.inCls θ (.var 0) (.var 1)) φ (.var _) fun i => .var _
  have h2 := hj.up_iff h1 (Fin.append (fun _ => p) c)
  simp only [Fin.append_left, Fin.append_right] at h2
  rw [rC_classSub] at h2
  have h3 : N = inCls θ ⟨V⟩ p := funext fun x => propext (hθ x)
  have h4 : imCls j N = fun v => ∃ h : M v, inCls θ ⟨classSub M⟩ (hj.toFun p) ⟨v, h⟩ :=
    funext fun x => propext (imCls_iff hj hθ)
  rw [h4]
  conv_rhs => rw [h3]
  exact h2

theorem isInnerModel_imCls (hj : IsEmbedding j M) (hN : IsInnerModel N) :
    IsInnerModel (imCls j N) := by
  have hd := hj.dt (f := fun c : Fin 2 → V => sep (Vs (c 1)) N)
    (DT.sep (by prove_def) (hN.dp (.var _)))
  refine (isClassEmb_imCls hj hN).isInnerModel hN ?_ fun x y ⟨α, hα, hx⟩ hy => ⟨α, hα, ?_⟩
  · exact DP.ex (P := fun c α => IsOrd α ∧ c 0 ∈ j (sep (Vs α) N))
      ((by prove_def : DP fun c : Fin 2 → V => IsOrd (c 1)).and (DP.mem (.var 0) hd))
  · have h1 : IsTrans (sep (Vs α) N) := fun x hx y hy => (mem_sep hN.definable).2
      ⟨isTrans_Vs hα x ((mem_sep hN.definable).1 hx).1 y hy, hN.trans _ _ ((mem_sep hN.definable).1 hx).2 hy⟩
    have := hj.isZFC
    have h2 := (hj.up_iff (P := fun A (c : Fin 1 → A) => IsTrans (c 0)) (by prove_up)
      ![sep (Vs α) N]).2 h1
    exact (classEmb hj.trans).isTrans_iff.2 h2 x hx y hy

/-- If `N` has the `δ`-cover property, then `j(N)` has the `j(δ)`-cover property in `M`. -/
theorem hasCoverIn_imCls (hj : IsEmbedding j M) (hN : IsInnerModel N) (hc : HasCover N δ) :
    HasCoverIn M (imCls j N) (j δ) := by
  have := hj.isZFC
  obtain ⟨θ, p, hθ⟩ := exists_inCls hN.definable
  have h1 := (hj.up_iff (P := fun A (c : Fin 2 → A) => ∀ σ, (∀ x, x ∈ σ → inCls θ A (c 0) x) →
    SizeLt σ (c 1) → ∃ τ, inCls θ A (c 0) τ ∧ σ ⊆ τ ∧ SizeLt τ (c 1)) (by prove_up) ![p, δ]).2
    fun σ hσ hs => by
      obtain ⟨τ, h1, h2⟩ := hc σ (fun x hx => (hθ x).2 (hσ x hx)) hs
      exact ⟨τ, (hθ τ).1 h1, h2⟩
  intro σ hσ hσN hs
  obtain ⟨τ, h2, h3, h4⟩ := h1 ⟨σ, hσ⟩ (fun x hx => by
    obtain ⟨h, h'⟩ := (imCls_iff hj hθ).1 (hσN x (coe_mem_coe.2 hx))
    exact h') ((sizeLtIn_iff hj.trans ⟨σ, hσ⟩ (hj.toFun δ)).1 hs)
  exact ⟨τ, (imCls_iff hj hθ).2 ⟨τ.2, h2⟩, fun x hx => coe_mem_coe.2
    (h3 ⟨x, hj.trans _ _ hσ hx⟩ (coe_mem_coe.1 hx)), (sizeLtIn_iff hj.trans τ (hj.toFun δ)).2 h4⟩

/-- If `N` has the `δ`-approximation property, then `j(N)` has the `j(δ)`-approximation property in
`M`. -/
theorem hasApproxIn_imCls (hj : IsEmbedding j M) (hN : IsInnerModel N) (ha : HasApprox N δ) :
    HasApproxIn M (imCls j N) (j δ) := by
  have := hj.isZFC
  obtain ⟨θ, p, hθ⟩ := exists_inCls hN.definable
  have h1 := (hj.up_iff (P := fun A (c : Fin 2 → A) => ∀ X, (∀ x, x ∈ X → inCls θ A (c 0) x) →
    (∀ τ, inCls θ A (c 0) τ → SizeLt τ (c 1) → inCls θ A (c 0) (X ∩ τ)) → inCls θ A (c 0) X)
    (by prove_up) ![p, δ]).2 fun X hX h => (hθ X).1 (ha X (fun x hx => (hθ x).2 (hX x hx))
      fun τ hτ hs => (hθ _).2 (h τ ((hθ τ).1 hτ) hs))
  intro X hX hXN h
  refine (imCls_iff hj hθ).2 ⟨hX, h1 ⟨X, hX⟩ (fun x hx => ?_) fun τ hτ hs => ?_⟩
  · obtain ⟨h, h'⟩ := (imCls_iff hj hθ).1 (hXN x (coe_mem_coe.2 hx))
    exact h'
  · obtain ⟨h2, h3⟩ := (imCls_iff hj hθ).1 (h τ ((imCls_iff hj hθ).2 ⟨τ.2, hτ⟩)
      ((sizeLtIn_iff hj.trans τ (hj.toFun δ)).2 hs))
    have h4 : (⟨X ∩ (τ : V), h2⟩ : classSub M) = (⟨X, hX⟩ : classSub M) ∩ τ :=
      Subtype.ext ((classEmb hj.trans).map_inter (⟨X, hX⟩ : classSub M) τ).symm
    rwa [h4] at h3

end Image

end Woodin2019
