module

public import Woodin2019.Section1.LargeCardinals
public import SetModel.Embeddings.Cofinality
public import SetModel.SetTheory.Measures
public import SetModel.Forcing.SmallForcing

/-!
# Ultrapowers by normal fine ultrafilters

## Transfer along an elementary embedding `j : V → M`

* `IsEmbedding.lc_d0_iff`: a bounded formula holds at `j(c)` exactly if it holds at `c`.
* `IsEmbedding.lc_mem_map`: `j(Z) = j[Z]` for a set `Z` of size less than the critical point.
* `lc_isClosedSeq_iff`: `M` is closed under `λ`-sequences exactly if every subset of `M` of size at
  most `λ` is an element of `M`.
* `IsEmbedding.lc_col_image`, `IsEmbedding.lc_otp_image`: the transitive collapse of `j[λ]` is the
  inverse of `j ↾ λ`, and the order type of `j[λ]` is `λ`.

## The ultrapower embedding `jUlt U S` of an `ω₁`-complete ultrafilter `U` on `S`

* `IsUF.isCompleteUltrafilter`, `lc_ae_ball`, `lc_ae_const`: `δ`-complete ultrafilters.
* `isEmbedding_jUlt`: `j_U : V → Ult U S` is elementary.
* `cl_mem_jUlt_iff`, `cl_eq_jUlt_iff`, `jUlt_mem_cl_iff`: Łoś's theorem for the atomic formulas with
  one function `f` and one constant function.
* `lc_mem_iff_id_mem`: `A ∈ U` exactly if `[id] ∈ j_U(A)`.
* `lc_app_cl`, `lc_app_jUlt_id`: application in the ultrapower, and `[f] = j_U(f)([id])`.
* `lc_jUlt_fix`: `j_U(α) = α` for `α < δ`, if `U` is `δ`-complete.

## Normal fine ultrafilters

Let `hU : IsNormalMeasure U κ X`, where `omega ∈ κ`: `U` is a `κ`-complete, normal, fine ultrafilter
on `S = P_κ(X)` (`isNormalMeasure_iff_isUF`). Let `j = jUlt U S` and `M = Ult U S`.

* `hU.lc_isEmbedding`: `j : V → M` is elementary.
* `hU.lc_id_eq`: `[id] = j[X]`, and `hU.lc_image_mem`: `j[X] ∈ M`.
* `hU.lc_mem_iff`: `A ∈ U` exactly if `j[X] ∈ j(A)`.
* `hU.lc_exists_rep`: every element of `M` is `j(f)(j[X])`.
* `hU.lc_mem_of_subset`: every subset of `M` of size at most `|X|` is an element of `M`, and
  `hU.lc_isClosedSeq`: `M` is closed under `λ`-sequences, if `X = λ` is an ordinal.
* `hU.lc_fix`: `j(α) = α` for `α < κ`, and `hU.lc_isCritP`: `κ` is the critical point of `j`, if `κ`
  is regular and `κ ⊆ X`.
* `hU.lc_sizeLtIn`: `|j[X]| < j(κ)` in `M`, and `hU.lc_mem_map`: `λ < j(κ)`, if `X = λ` is an
  ordinal.

## Ultrafilters derived from an elementary embedding `j : V → M`

* `derUF j S a = {A ⊆ S | a ∈ j(A)}` for `a ∈ j(S)`: `IsEmbedding.isUF_derUF`,
  `IsEmbedding.isCompl_derUF`.
* `IsEmbedding.lc_sizeLtIn_image`: `|j[λ]| < j(κ)` in `M`, if `λ < j(κ)` and `j[λ] ∈ M`.
* `IsEmbedding.isNormalMeasure_derUF`: if `κ` is the critical point of `j`, `j[X] ∈ M` and
  `|j[X]| < j(κ)` in `M`, then `{A ⊆ P_κ(X) | j[X] ∈ j(A)}` is a normal fine ultrafilter.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-! ### Transfer along an elementary embedding of the universe -/

section Transfer

variable [IsZFC V] {j : V → V} {M : V → Prop} (hj : IsEmbedding j M)

include hj

/-- A bounded formula holds at the images of some sets exactly if it holds at the sets. -/
theorem _root_.SetModel.IsEmbedding.lc_d0_iff {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop}
    (hP : D0 P) (c : Fin n → V) : P ⟨V⟩ (fun i => j (c i)) ↔ P ⟨V⟩ c := by
  have := hj.isZFC
  exact (hP.endEmb (classEmb hj.trans) fun i => hj.toFun (c i)).trans (hj.up_iff hP.up c)

theorem _root_.SetModel.IsEmbedding.lc_isOrd_map {α : V} (hα : IsOrd α) : IsOrd (j α) :=
  hj.isOrd_iff.2 hα

theorem _root_.SetModel.IsEmbedding.lc_isInj_iff {f x y : V} :
    IsInj (j f) (j x) (j y) ↔ IsInj f x y := by
  have := hj.isZFC
  exact ((classEmb hj.trans).isInj_iff (f := hj.toFun f) (x := hj.toFun x) (y := hj.toFun y)).trans
    (hj.up_iff (P := fun _ c => IsInj (c 0) (c 1) (c 2)) (by prove_up) ![f, x, y])

/-- The critical point of `j` is moved upwards. -/
theorem _root_.SetModel.IsEmbedding.lc_crit_mem {κ : V} (h : IsCritP j κ) : κ ∈ j κ := by
  obtain ⟨h1, -, h3⟩ := h
  exact h1.mem_of_subset (hj.lc_isOrd_map h1) (hj.subset_map h1) fun h => h3 h.symm

/-- The image of a set of size less than the critical point consists of the images of its elements.
-/
theorem _root_.SetModel.IsEmbedding.lc_mem_map {κ Z z : V} (hκ : IsOrd κ)
    (hfix : ∀ α, α ∈ κ → j α = α) (hZ : SizeLt Z κ) : z ∈ j Z ↔ ∃ x, x ∈ Z ∧ z = j x := by
  refine ⟨fun hz => ?_, fun ⟨x, hx, h⟩ => h ▸ hj.mem_iff.2 hx⟩
  obtain ⟨α, hα, g, hg, hinj⟩ := hZ
  have h1 := hj.isFunc_iff.2 hg
  rw [hfix α hα] at h1
  have h2 := h1.app_mem hz
  have hξ := hκ.trans h2 hα
  -- the value of `j(g)` at `z` is the value of `g` at some `x ∈ Z`
  obtain ⟨x, hx, h3⟩ := (hj.lc_d0_iff (P := fun _ c => ∃ x, x ∈ c 1 ∧ c 2 = app (c 0) x)
    (by prove_d0) ![g, Z, app (j g) z]).1 ⟨z, hz, hfix _ hξ⟩
  change x ∈ Z at hx
  change app (j g) z = app g x at h3
  exact ⟨x, hx, (hj.lc_isInj_iff.2 ⟨hg, hinj⟩).2 z (j x) hz (hj.mem_iff.2 hx) (by
    rw [← hj.map_app, ← h3, hfix _ hξ])⟩

/-- `M` contains the image of a small set. -/
theorem _root_.SetModel.IsEmbedding.lc_repl_eq {κ Z : V} (hκ : IsOrd κ)
    (hfix : ∀ α, α ∈ κ → j α = α) (hZ : SizeLt Z κ) : repl Z j = j Z :=
  SetModel.ext fun z => by rw [mem_repl hj.def_j, hj.lc_mem_map hκ hfix hZ]

/-- The class `M` is closed under `λ`-sequences if and only if every subset of `M` of size at most
`λ` belongs to `M`. -/
theorem lc_isClosedSeq_iff {lam : V} (hl : IsOrd lam) :
    IsClosedSeq M lam ↔ ∀ Y, (∀ y, y ∈ Y → M y) → Y ≼ᶜ lam → M Y := by
  have := hj.isZFC
  have hMd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => M (f c) := hj.dp
  constructor
  · intro h Y hY hs
    by_cases h0 : ∃ y, y ∈ Y
    · obtain ⟨y₀, hy₀⟩ := h0
      obtain ⟨i, hi, hinj⟩ := hs
      obtain ⟨F, hF, hF'⟩ := exists_fn (R := fun ξ y => y ∈ Y ∧ ∀ x, x ∈ Y → app i x = ξ → y = x)
        lam fun ξ _ => by
          by_cases hx : ∃ x, x ∈ Y ∧ app i x = ξ
          · obtain ⟨x, hx, h1⟩ := hx
            exact ⟨x, hx, fun x' hx' h2 => hinj _ _ hx hx' (h1.trans h2.symm)⟩
          · exact ⟨y₀, hy₀, fun x hx' h1 => (hx ⟨x, hx', h1⟩).elim⟩
      have h1 : M F := h F hF fun ξ hξ => hY _ (hF' ξ hξ).1
      have h2 : Y = ran F := SetModel.ext fun y => by
        rw [mem_ran]
        constructor
        · intro hy
          refine ⟨app i y, (IsFunc.opair_mem_iff hF (hi.app_mem hy)).2 ?_⟩
          exact ((hF' _ (hi.app_mem hy)).2 y hy rfl).symm
        · rintro ⟨ξ, h3⟩
          have hξ := (opair_mem_prod.1 (hF.1 _ h3)).1
          rw [(IsFunc.opair_mem_iff hF hξ).1 h3]
          exact (hF' ξ hξ).1
      rw [h2]
      exact ((classEmb hj.trans).map_ran ⟨F, h1⟩) ▸ (ran (⟨F, h1⟩ : classSub M)).property
    · rw [show Y = ∅ from eq_empty_iff.2 fun y hy => h0 ⟨y, hy⟩]
      exact hj.ord_mem isOrd_empty
  · intro h F hF hv
    refine h F (fun p hp => ?_) ?_
    · obtain ⟨ξ, hξ, rfl⟩ := hF.mem_iff.1 hp
      exact ((classEmb hj.trans).map_opair ⟨ξ, hj.ord_mem (hl.mem hξ)⟩ ⟨_, hv ξ hξ⟩) ▸
        (opair (⟨ξ, hj.ord_mem (hl.mem hξ)⟩ : classSub M) ⟨_, hv ξ hξ⟩).property
    · refine leC_of (F := fun p => pfst p) (fun p hp => ?_) fun p q hp hq h1 => ?_
      · obtain ⟨ξ, hξ, rfl⟩ := hF.mem_iff.1 hp
        simpa using hξ
      · obtain ⟨ξ, hξ, rfl⟩ := hF.mem_iff.1 hp
        obtain ⟨η, hη, rfl⟩ := hF.mem_iff.1 hq
        simp only [pfst_opair] at h1
        rw [h1]

end Transfer

/-! ### Ultrafilters -/

section Ultrafilter

variable [IsZFC V] {U S δ : V}

/-- An ultrafilter that is `δ`-complete, for an uncountable ordinal `δ`, is `ω₁`-complete. -/
theorem IsUF.isCompleteUltrafilter (hU : IsUF U S) (hc : IsCompl U S δ) (hω : omega ∈ δ) :
    IsCompleteUltrafilter U S := by
  refine ⟨hU.1, hU.2, hU.4, hU.5, fun f hf => ?_⟩
  refine hU.mono _ _ (hc (repl omega (app f)) (fun z hz => ?_) ⟨omega, hω, repl_leC _⟩)
    (fun s hs => ?_) fun s hs => ((mem_sep).1 hs).1
  · obtain ⟨k, hk, rfl⟩ := (mem_repl).1 hz
    exact hf.app_mem hk
  · obtain ⟨h1, h2⟩ := mem_interIn.1 hs
    exact (mem_sep).2 ⟨h1, fun k hk => h2 _ ((mem_repl).2 ⟨k, hk, rfl⟩)⟩

/-- Almost all `s ∈ S` have all the properties of a small family, if each property holds almost
everywhere. -/
theorem lc_ae_ball (hc : IsCompl U S δ) (hU : IsUF U S) {I : V} (hI : SizeLt I δ)
    {R : V → V → Prop} (hR : DP fun c : Fin 2 → V => R (c 0) (c 1))
    (h : ∀ i, i ∈ I → AE U S (R i)) : AE U S fun s => ∀ i, i ∈ I → R i s := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  refine hU.mono _ _ (hc (repl I fun i => sep S (R i)) (fun z hz => ?_)
    (SizeLt.mono (repl_leC _) hI)) (fun s hs => ?_) fun s hs => ((mem_sep).1 hs).1
  · obtain ⟨i, hi, rfl⟩ := (mem_repl).1 hz
    exact h i hi
  · obtain ⟨h1, h2⟩ := mem_interIn.1 hs
    exact (mem_sep).2 ⟨h1, fun i hi => ((mem_sep).1 (h2 _ ((mem_repl).2 ⟨i, hi, rfl⟩))).2⟩

/-- A function with values almost everywhere in a small set is constant almost everywhere. -/
theorem lc_ae_const (hc : IsCompl U S δ) (hU : IsUF U S) (hω : omega ∈ δ) {I : V}
    (hI : SizeLt I δ) {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0))
    (h : AE U S fun s => F s ∈ I) : ∃ i, i ∈ I ∧ AE U S fun s => F s = i := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  have hU' := hU.isCompleteUltrafilter hc hω
  by_contra hcon
  push Not at hcon
  have h1 := lc_ae_ball hc hU hI (R := fun i s => ¬ F s = i) (by prove_def) fun i hi =>
    (hU'.ae_not (P := fun s => F s = i)).2 (hcon i hi)
  obtain ⟨s, -, h2, h3⟩ := hU'.ae_exists (hU'.ae_and h h1)
  exact h3 _ h2 rfl

/-! ### The ultrapower embedding -/

variable (hU : IsCompleteUltrafilter U S)

include hU

theorem isEmbedding_jUlt : IsEmbedding (jUlt U S) (Ult U S) := isEmbedding_ultrapower hU

/-- The element represented by `f` belongs to `j_U(A)` if and only if `f(s) ∈ A` for almost all `s`.
-/
theorem cl_mem_jUlt_iff {f A : V} (hf : IsFn f S) :
    cl U S f ∈ jUlt U S A ↔ AE U S fun s => app f s ∈ A := by
  refine (cl_mem_cl_iff hU (isFn_constFn S A) hf).trans
    ⟨fun h => hU.ae_mono h fun s hs h1 => ?_, fun h => hU.ae_mono h fun s hs h1 => ?_⟩
  · rwa [app_constFn hs] at h1
  · rwa [app_constFn hs]

/-- The element represented by `f` is `j_U(x)` if and only if `f(s) = x` for almost all `s`. -/
theorem cl_eq_jUlt_iff {f x : V} (hf : IsFn f S) :
    cl U S f = jUlt U S x ↔ AE U S fun s => app f s = x := by
  refine (cl_eq_iff hU hf (isFn_constFn S x)).trans
    ⟨fun h => hU.ae_mono h fun s hs h1 => ?_, fun h => hU.ae_mono h fun s hs h1 => ?_⟩
  · rwa [app_constFn hs] at h1
  · rwa [app_constFn hs]

/-- `j_U(x)` belongs to the element represented by `f` if and only if `x ∈ f(s)` for almost all `s`.
-/
theorem jUlt_mem_cl_iff {f x : V} (hf : IsFn f S) :
    jUlt U S x ∈ cl U S f ↔ AE U S fun s => x ∈ app f s := by
  refine (cl_mem_cl_iff hU hf (isFn_constFn S x)).trans
    ⟨fun h => hU.ae_mono h fun s hs h1 => ?_, fun h => hU.ae_mono h fun s hs h1 => ?_⟩
  · rwa [app_constFn hs] at h1
  · rwa [app_constFn hs]

omit hU in
/-- The element `[id]` of the ultrapower that the identity function represents. -/
theorem lc_ult_id : Ult U S (cl U S (lam S fun s => s)) := ⟨_, isFn_lam _, rfl⟩

/-- `A ∈ U` if and only if `[id] ∈ j_U(A)`. -/
theorem lc_mem_iff_id_mem {A : V} (hA : A ⊆ S) :
    A ∈ U ↔ cl U S (lam S fun s => s) ∈ jUlt U S A := by
  rw [cl_mem_jUlt_iff hU (isFn_lam _), AE]
  refine iff_of_eq (congrArg (· ∈ U) (SetModel.ext fun s => ?_))
  rw [mem_sep]
  constructor
  · intro h; exact ⟨hA s h, by rwa [app_lam (hA s h)]⟩
  · rintro ⟨h1, h2⟩; rwa [app_lam h1] at h2

/-- Application in the ultrapower: `[f]([g]) = [h]` if `f(s)(g(s)) = h(s)` for almost all `s`. -/
theorem lc_app_cl {f g h : V} (hf : IsFn f S) (hg : IsFn g S) (hh : IsFn h S)
    (he : AE U S fun s => app (app f s) (app g s) = app h s) :
    app (cl U S f) (cl U S g) = cl U S h := by
  have hj := isEmbedding_jUlt hU
  have := hj.isZFC
  have h1 := (los_up hU (P := fun _ c => app (c 0) (c 1) = c 2) (by prove_up) ![f, g, h]
    fun i => by fin_cases i <;> [exact hf; exact hg; exact hh]).2 he
  let e := classEmb hj.trans
  have h2 := e.map_app ⟨cl U S f, f, hf, rfl⟩ ⟨cl U S g, g, hg, rfl⟩
  exact h2.symm.trans (congrArg e h1)

/-- Every element of the ultrapower is `j_U(f)([id])` for a function `f` on `S`. -/
theorem lc_app_jUlt_id {f : V} (hf : IsFn f S) :
    app (jUlt U S f) (cl U S (lam S fun s => s)) = cl U S f :=
  lc_app_cl hU (isFn_constFn S f) (isFn_lam _) hf (hU.ae_of_forall fun s hs => by
    rw [app_constFn hs, app_lam hs])

omit hU in
/-- The ultrapower embedding by a `δ`-complete ultrafilter fixes the ordinals below `δ`. -/
theorem lc_jUlt_fix (hUF : IsUF U S) (hc : IsCompl U S δ) (hω : omega ∈ δ) (hδ : IsOrd δ) {α : V}
    (hα : α ∈ δ) : jUlt U S α = α := by
  have hU := hUF.isCompleteUltrafilter hc hω
  have hj := isEmbedding_jUlt hU
  have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => jUlt U S (f c) := hj.dt
  refine (IsOrd.induction (P := fun α => α ∈ δ → jUlt U S α = α) (fun α _ ih hα => ?_)
    (hδ.mem hα)) hα
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨f, hf, -, rfl⟩ := (mem_cl hU (isFn_constFn S α)).1 hz
    obtain ⟨β, hβ, h1⟩ := lc_ae_const hc hUF hω ⟨α, hα, .refl _⟩ (F := app f) (by prove_def)
      ((cl_mem_jUlt_iff hU hf).1 hz)
    rw [(cl_eq_jUlt_iff hU hf).2 h1, ih β hβ (hδ.trans hβ hα)]
    exact hβ
  · rw [← ih z hz (hδ.trans hz hα)]
    exact hj.mem_iff.2 hz

end Ultrafilter

/-! ### The image of an ordinal -/

section Image

variable [IsZFC V] {j : V → V} {M : V → Prop} (hj : IsEmbedding j M)

include hj

/-- The transitive collapse of `j[λ]` sends `j(ξ)` to `ξ`. -/
theorem _root_.SetModel.IsEmbedding.lc_col_image {lam ξ : V} (hl : IsOrd lam) (hξ : ξ ∈ lam) :
    col (repl lam j) (j ξ) = ξ := by
  have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := hj.dt
  have hm : ∀ z, z ∈ repl lam j ↔ ∃ ξ, ξ ∈ lam ∧ z = j ξ := fun z => mem_repl hj.def_j
  refine (IsOrd.induction (P := fun ξ => ξ ∈ lam → col (repl lam j) (j ξ) = ξ) (fun ξ _ ih hξ => ?_)
    (hl.mem hξ)) hξ
  refine SetModel.ext fun z => ?_
  rw [mem_col]
  constructor
  · rintro ⟨y, hy, hyl, rfl⟩
    obtain ⟨η, hη, rfl⟩ := (hm y).1 hyl
    have h1 := hj.mem_iff.1 hy
    rwa [ih η h1 hη]
  · intro hz
    exact ⟨j z, hj.mem_iff.2 hz, (hm _).2 ⟨z, hl.trans hz hξ, rfl⟩, (ih z hz (hl.trans hz hξ)).symm⟩

/-- The order type of `j[λ]` is `λ`. -/
theorem _root_.SetModel.IsEmbedding.lc_otp_image {lam : V} (hl : IsOrd lam) :
    col (repl lam j) (repl lam j) = lam := by
  have hm : ∀ z, z ∈ repl lam j ↔ ∃ ξ, ξ ∈ lam ∧ z = j ξ := fun z => mem_repl hj.def_j
  refine SetModel.ext fun z => ?_
  rw [mem_col]
  constructor
  · rintro ⟨y, hy, -, rfl⟩
    obtain ⟨η, hη, rfl⟩ := (hm y).1 hy
    rwa [hj.lc_col_image hl hη]
  · intro hz
    exact ⟨j z, (hm _).2 ⟨z, hz, rfl⟩, (hm _).2 ⟨z, hz, rfl⟩, (hj.lc_col_image hl hz).symm⟩

end Image

/-! ### Normal fine ultrafilters on `P_κ(X)` -/

section Normal

variable [IsZFC V] {U κ X : V}

/-- `IsNormalMeasure U κ X` says that `U` is a `κ`-complete, normal, fine ultrafilter on `P_κ(X)`. -/
theorem isNormalMeasure_iff_isUF (hω : omega ∈ κ) : IsNormalMeasure U κ X ↔
    IsUF U (Pk κ X) ∧ IsCompl U (Pk κ X) κ ∧ IsNormal U κ X ∧ IsFine U κ X := by
  constructor
  · intro hU
    refine ⟨⟨hU.1, hU.2, fun A B hA hB => ?_, hU.3, hU.4⟩, fun Z hZ hs => ?_, fun f hf h => ?_, hU.6⟩
    · have hm : ∀ {A}, A ∈ U → AEs U κ X fun s => s ∈ A := fun {A} hA =>
        hU.mono _ _ hA (fun s hs => (mem_sep).2 ⟨hU.1 A hA s hs, hs⟩) fun s hs => ((mem_sep).1 hs).1
      refine hU.mono _ _ (hU.ae_and hω (by prove_def) (by prove_def) (hm hA) (hm hB))
        (fun s hs => mem_inter.2 ((mem_sep).1 hs).2) fun s hs => hU.1 A hA s (mem_inter.1 hs).1
    · exact hU.ae_ball hs (R := fun A s => s ∈ A) (by prove_def) fun A hA =>
        hU.mono _ _ (hZ A hA) (fun s hs => (mem_sep).2 ⟨hU.1 A (hZ A hA) s hs, hs⟩)
          fun s hs => ((mem_sep).1 hs).1
    · obtain ⟨x, hx⟩ := hU.normal f hf h
      obtain ⟨s, hs, h1⟩ := hU.ae_exists (P := fun s => app f s = x) (by prove_def) hx
      exact ⟨x, h1 ▸ hf.app_mem hs, hx⟩
  · rintro ⟨hU, hc, hn, hf⟩
    refine ⟨hU.1, hU.2, hU.4, hU.5, fun α f hα hfα => ?_, hf, fun f hf h =>
      (hn f hf h).imp fun _ h => h.2⟩
    refine hU.mono _ _ (hc (repl α (app f)) (fun z hz => ?_) ⟨α, hα, repl_leC _⟩)
      (fun s hs => ?_) fun s hs => ((mem_sep).1 hs).1
    · obtain ⟨k, hk, rfl⟩ := (mem_repl).1 hz
      exact hfα.app_mem hk
    · obtain ⟨h1, h2⟩ := mem_interIn.1 hs
      exact (mem_sep).2 ⟨h1, fun k hk => h2 _ ((mem_repl).2 ⟨k, hk, rfl⟩)⟩

variable (hU : IsNormalMeasure U κ X) (hω : omega ∈ κ)

include hU hω

theorem _root_.SetModel.IsNormalMeasure.lc_isUF : IsUF U (Pk κ X) :=
  ((isNormalMeasure_iff_isUF hω).1 hU).1

theorem _root_.SetModel.IsNormalMeasure.lc_isCompl : IsCompl U (Pk κ X) κ :=
  ((isNormalMeasure_iff_isUF hω).1 hU).2.1

theorem _root_.SetModel.IsNormalMeasure.lc_isCompleteUltrafilter :
    IsCompleteUltrafilter U (Pk κ X) :=
  (hU.lc_isUF hω).isCompleteUltrafilter (hU.lc_isCompl hω) hω

/-- The ultrapower embedding of a normal fine ultrafilter on `P_κ(X)`. -/
theorem _root_.SetModel.IsNormalMeasure.lc_isEmbedding :
    IsEmbedding (jUlt U (Pk κ X)) (Ult U (Pk κ X)) :=
  isEmbedding_jUlt (hU.lc_isCompleteUltrafilter hω)

/-- For a normal fine ultrafilter on `P_κ(X)`, the identity function represents `j_U[X]`. -/
theorem _root_.SetModel.IsNormalMeasure.lc_id_eq :
    cl U (Pk κ X) (lam (Pk κ X) fun s => s) = repl X (jUlt U (Pk κ X)) := by
  have hc := hU.lc_isCompleteUltrafilter hω
  have hid : IsFn (lam (Pk κ X) fun s => s) (Pk κ X) := isFn_lam _
  refine SetModel.ext fun z => ?_
  rw [mem_repl (isEmbedding_jUlt hc).def_j]
  constructor
  · intro hz
    obtain ⟨f, hf, h1, rfl⟩ := (mem_cl hc hid).1 hz
    obtain ⟨x, hx, h2⟩ := hU.ae_eq_of_mem hω (F := app f) (by prove_def)
      (hc.ae_mono h1 fun s hs h => by rwa [app_lam hs] at h)
    exact ⟨x, hx, (cl_eq_jUlt_iff hc hf).2 h2⟩
  · rintro ⟨x, hx, rfl⟩
    refine (jUlt_mem_cl_iff hc hid).2 (hc.ae_mono (hU.fine x hx) fun s hs h => ?_)
    rwa [app_lam hs]

/-- The ultrapower by a normal fine ultrafilter on `P_κ(X)` contains `j_U[X]`. -/
theorem _root_.SetModel.IsNormalMeasure.lc_image_mem :
    Ult U (Pk κ X) (repl X (jUlt U (Pk κ X))) := hU.lc_id_eq hω ▸ lc_ult_id

/-- A set `A ⊆ P_κ(X)` belongs to the normal fine ultrafilter `U` if and only if
`j_U[X] ∈ j_U(A)`. -/
theorem _root_.SetModel.IsNormalMeasure.lc_mem_iff {A : V} (hA : A ⊆ Pk κ X) :
    A ∈ U ↔ repl X (jUlt U (Pk κ X)) ∈ jUlt U (Pk κ X) A := by
  rw [lc_mem_iff_id_mem (hU.lc_isCompleteUltrafilter hω) hA, hU.lc_id_eq hω]

/-- Every element of the ultrapower by a normal fine ultrafilter on `P_κ(X)` is `j_U(f)(j_U[X])` for
a function `f` on `P_κ(X)`. -/
theorem _root_.SetModel.IsNormalMeasure.lc_exists_rep {y : V} (hy : Ult U (Pk κ X) y) :
    ∃ f, IsFn f (Pk κ X) ∧ y = app (jUlt U (Pk κ X) f) (repl X (jUlt U (Pk κ X))) := by
  obtain ⟨f, hf, rfl⟩ := hy
  refine ⟨f, hf, ?_⟩
  rw [← hU.lc_id_eq hω, lc_app_jUlt_id (hU.lc_isCompleteUltrafilter hω) hf]

/-- The ultrapower by a normal fine ultrafilter on `P_κ(X)` contains all its subsets of size at most
`|X|`: if the elements of `Y` are represented by the functions `f_x` for `x ∈ X`, then `Y` is
represented by the function `σ ↦ {f_x(σ) | x ∈ σ}`. -/
theorem _root_.SetModel.IsNormalMeasure.lc_mem_of_subset {Y : V}
    (hY : ∀ y, y ∈ Y → Ult U (Pk κ X) y) (hs : Y ≼ᶜ X) : Ult U (Pk κ X) Y := by
  have hc := hU.lc_isCompleteUltrafilter hω
  have hcd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => cl U (Pk κ X) (f c) := dt_cl hc
  by_cases h0 : ∃ y, y ∈ Y
  swap
  · rw [show Y = ∅ from eq_empty_iff.2 fun y hy => h0 ⟨y, hy⟩]
    exact (isEmbedding_jUlt hc).ord_mem isOrd_empty
  obtain ⟨y₀, hy₀⟩ := h0
  obtain ⟨i, hi, hinj⟩ := hs
  -- functions that represent the elements of `Y`, with indices in `X`
  obtain ⟨T, hT, hT'⟩ := exists_fn (R := fun x f => IsFn f (Pk κ X) ∧ cl U (Pk κ X) f ∈ Y ∧
      ∀ y, y ∈ Y → app i y = x → y = cl U (Pk κ X) f) X fun x _ => by
    by_cases hx : ∃ y, y ∈ Y ∧ app i y = x
    · obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨f, hf, h1⟩ := hY y hy
      exact ⟨f, hf, h1 ▸ hy, fun y' hy' h2 => by rw [← h1]; exact hinj _ _ hy' hy h2⟩
    · obtain ⟨f, hf, h1⟩ := hY y₀ hy₀
      exact ⟨f, hf, h1 ▸ hy₀, fun y hy h2 => (hx ⟨y, hy, h2⟩).elim⟩
  have hg : IsFn (lam (Pk κ X) fun s => repl s fun x => app (app T x) s) (Pk κ X) := isFn_lam _
  have hgm : ∀ s, s ∈ Pk κ X → ∀ z, z ∈ app (lam (Pk κ X) fun s => repl s fun x => app (app T x) s) s ↔
      ∃ x, x ∈ s ∧ z = app (app T x) s := fun s hs z => by rw [app_lam hs, mem_repl]
  refine ⟨_, hg, SetModel.ext fun y => ?_⟩
  constructor
  · intro hy
    have hx := hi.app_mem hy
    obtain ⟨h1, -, h2⟩ := hT' _ hx
    rw [h2 y hy rfl]
    refine (cl_mem_cl_iff hc hg h1).2 (hc.ae_mono (hU.fine _ hx) fun s hs h => ?_)
    exact (hgm s hs _).2 ⟨_, h, rfl⟩
  · intro hy
    obtain ⟨f, hf, h1, rfl⟩ := (mem_cl hc hg).1 hy
    obtain ⟨x, hx, h2⟩ := hU.ae_normal hω (R := fun x s => app f s = app (app T x) s) (by prove_def)
      (hc.ae_mono h1 fun s hs h => (hgm s hs _).1 h)
    obtain ⟨h3, h4, -⟩ := hT' x hx
    rwa [(cl_eq_iff hc hf h3).2 h2]

/-- The ultrapower by a normal fine ultrafilter on `P_κ(λ)` is closed under `λ`-sequences. -/
theorem _root_.SetModel.IsNormalMeasure.lc_isClosedSeq (hX : IsOrd X) :
    IsClosedSeq (Ult U (Pk κ X)) X :=
  (lc_isClosedSeq_iff (hU.lc_isEmbedding hω) hX).2 fun _ => hU.lc_mem_of_subset hω

/-- The ultrapower embedding fixes the ordinals below `κ`. -/
theorem _root_.SetModel.IsNormalMeasure.lc_fix (hκ : IsOrd κ) {α : V} (hα : α ∈ κ) :
    jUlt U (Pk κ X) α = α :=
  lc_jUlt_fix (hU.lc_isUF hω) (hU.lc_isCompl hω) hω hκ hα

/-- The size of `j_U[X]` in the ultrapower is less than `j_U(κ)`. -/
theorem _root_.SetModel.IsNormalMeasure.lc_sizeLtIn :
    SizeLtIn (Ult U (Pk κ X)) (repl X (jUlt U (Pk κ X))) (jUlt U (Pk κ X) κ) := by
  have hc := hU.lc_isCompleteUltrafilter hω
  have hj := isEmbedding_jUlt hc
  have := hj.isZFC
  have hid : IsFn (lam (Pk κ X) fun s => s) (Pk κ X) := isFn_lam _
  rw [← hU.lc_id_eq hω]
  refine (sizeLtIn_iff hj.trans ⟨_, _, hid, rfl⟩ ⟨_, _, isFn_constFn _ κ, rfl⟩).2 ?_
  refine (los_up hc (P := fun _ c => SizeLt (c 0) (c 1)) (by unfold SizeLt; prove_up)
    ![lam (Pk κ X) fun s => s, constFn (Pk κ X) κ] fun i => ?_).2 ?_
  · fin_cases i
    · exact hid
    · exact isFn_constFn _ _
  · refine hc.ae_of_forall (P := fun s => SizeLt (app (lam (Pk κ X) fun s => s) s)
      (app (constFn (Pk κ X) κ) s)) fun s hs => ?_
    rw [app_constFn hs, app_lam hs]
    exact (mem_Pk.1 hs).2

/-- If `κ` is regular and `κ ⊆ X`, then `κ` is the critical point of the ultrapower embedding: the
function `σ ↦ sup {α + 1 | α ∈ σ ∩ κ}` represents an ordinal between `κ` and `j_U(κ)`. -/
theorem _root_.SetModel.IsNormalMeasure.lc_isCritP (hκ : IsReg κ) (hX : κ ⊆ X) :
    IsCritP (jUlt U (Pk κ X)) κ := by
  have hc := hU.lc_isCompleteUltrafilter hω
  have hj := isEmbedding_jUlt hc
  have hκO := hκ.1.1
  have hκs := hκ.smallCard hω
  refine ⟨hκO, fun α hα => hU.lc_fix hω hκO hα, fun he => ?_⟩
  have hg : IsFn (lam (Pk κ X) fun s => bigU (s ∩ κ) fun x => succ x) (Pk κ X) := isFn_lam _
  have h1 : cl U (Pk κ X) (lam (Pk κ X) fun s => bigU (s ∩ κ) fun x => succ x) ∈
      jUlt U (Pk κ X) κ := (cl_mem_jUlt_iff hc hg).2 (hc.ae_of_forall fun s hs => by
    rw [app_lam hs]
    exact hκs.sup_mem (SmallCard.subset (fun z hz => (mem_inter.1 hz).1) (mem_Pk.1 hs).2)
      (F := fun x => x) (.var 0) fun x hx => (mem_inter.1 hx).2)
  have h2 : ∀ α, α ∈ κ → α ∈ cl U (Pk κ X) (lam (Pk κ X) fun s => bigU (s ∩ κ) fun x => succ x) :=
    fun α hα => by
      have h3 := (jUlt_mem_cl_iff hc hg (x := α)).2 (hc.ae_mono (hU.fine α (hX α hα)) fun s hs h => by
        rw [app_lam hs, mem_bigU]
        exact ⟨α, mem_inter.2 ⟨h, hα⟩, mem_succ.2 (.inr rfl)⟩)
      rwa [hU.lc_fix hω hκO hα] at h3
  rw [he] at h1
  exact mem_irrefl _ (h2 _ h1)

/-- For an ordinal `λ`, the ultrapower embedding of a normal fine ultrafilter on `P_κ(λ)` satisfies
`λ < j_U(κ)`: the order types of the sets `σ ∈ P_κ(λ)` represent `λ`. -/
theorem _root_.SetModel.IsNormalMeasure.lc_mem_map (hκ : IsCard κ) (hX : IsOrd X) :
    X ∈ jUlt U (Pk κ X) κ := by
  have hc := hU.lc_isCompleteUltrafilter hω
  have hj := isEmbedding_jUlt hc
  have := hj.isZFC
  have hid : IsFn (lam (Pk κ X) fun s => s) (Pk κ X) := isFn_lam _
  have hg : IsFn (lam (Pk κ X) fun s => col s s) (Pk κ X) := isFn_lam _
  have h1 : cl U (Pk κ X) (lam (Pk κ X) fun s => col s s) ∈ jUlt U (Pk κ X) κ :=
    (cl_mem_jUlt_iff hc hg).2 (hc.ae_of_forall fun s hs => by
      rw [app_lam hs]
      exact otp_mem hκ (fun α hα => hX.mem ((mem_Pk.1 hs).1 α hα)) (mem_Pk.1 hs).2)
  have h2 := (los_up hc (P := fun _ c => c 0 = col (c 1) (c 1)) (by prove_up)
    ![lam (Pk κ X) fun s => col s s, lam (Pk κ X) fun s => s] fun i => by
      fin_cases i <;> [exact hg; exact hid]).2 (hc.ae_of_forall (P := fun s =>
        app (lam (Pk κ X) fun s => col s s) s = col (app (lam (Pk κ X) fun s => s) s)
          (app (lam (Pk κ X) fun s => s) s)) fun s hs => by rw [app_lam hs, app_lam hs])
  have h3 := (congrArg (classEmb hj.trans) h2).trans (EndEmb.map_col _ _ _)
  have h4 : cl U (Pk κ X) (lam (Pk κ X) fun s => col s s) =
      col (cl U (Pk κ X) (lam (Pk κ X) fun s => s)) (cl U (Pk κ X) (lam (Pk κ X) fun s => s)) := h3
  rw [hU.lc_id_eq hω, hj.lc_otp_image hX] at h4
  rwa [h4] at h1

end Normal

/-! ### Ultrafilters derived from an embedding -/

section Derived

variable [IsZFC V] {j : V → V} {M : V → Prop} (hj : IsEmbedding j M)

/-- The ultrafilter `{A ⊆ S | a ∈ j(A)}` on `S` derived from `j` and an element `a` of `j(S)`. -/
noncomputable def derUF (j : V → V) (S a : V) : V := sep (power S) fun A => a ∈ j A

include hj

theorem _root_.SetModel.IsEmbedding.mem_derUF {S a A : V} :
    A ∈ derUF j S a ↔ A ⊆ S ∧ a ∈ j A := by
  have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := hj.dt
  rw [derUF, mem_sep, mem_power]

theorem _root_.SetModel.IsEmbedding.isUF_derUF {S a : V} (ha : a ∈ j S) :
    IsUF (derUF j S a) S := by
  refine ⟨fun A hA => (hj.mem_derUF.1 hA).1, fun h => ?_, fun A B hA hB => ?_,
    fun A B hA hAB hB => hj.mem_derUF.2 ⟨hB, hj.subset_iff.2 hAB _ (hj.mem_derUF.1 hA).2⟩,
    fun A hA => ?_⟩
  · have h1 := (hj.mem_derUF.1 h).2
    rw [hj.map_empty] at h1
    exact notMem_empty _ h1
  · obtain ⟨h1, h2⟩ := hj.mem_derUF.1 hA
    refine hj.mem_derUF.2 ⟨fun z hz => h1 z (mem_inter.1 hz).1, ?_⟩
    rw [hj.map_inter]
    exact mem_inter.2 ⟨h2, (hj.mem_derUF.1 hB).2⟩
  · by_cases h : a ∈ j A
    · exact .inl (hj.mem_derUF.2 ⟨hA, h⟩)
    · refine .inr (hj.mem_derUF.2 ⟨fun z hz => (mem_sdiff.1 hz).1, ?_⟩)
      rw [hj.map_sdiff]
      exact mem_sdiff.2 ⟨ha, h⟩

/-- The derived ultrafilter is `κ`-complete, if `j` fixes the ordinals below `κ`. -/
theorem _root_.SetModel.IsEmbedding.isCompl_derUF {S a κ : V} (ha : a ∈ j S) (hκ : IsOrd κ)
    (hfix : ∀ α, α ∈ κ → j α = α) : IsCompl (derUF j S a) S κ := fun Z hZ hs => by
  refine hj.mem_derUF.2 ⟨fun x hx => (mem_interIn.1 hx).1, ?_⟩
  refine (hj.lc_d0_iff (P := fun _ c => ∀ x, x ∈ c 0 → (∀ A, A ∈ c 1 → x ∈ A) → x ∈ c 2)
    (by prove_d0) ![S, Z, interIn S Z]).2 (fun x hx h => mem_interIn.2 ⟨hx, h⟩) a ha fun A hA => ?_
  obtain ⟨B, hB, rfl⟩ := (hj.lc_mem_map hκ hfix hs).1 hA
  exact (hj.mem_derUF.1 (hZ B hB)).2

/-- If `M` contains `j[λ]` and `λ < j(κ)`, then `j[λ]` has size less than `j(κ)` in `M`. -/
theorem _root_.SetModel.IsEmbedding.lc_sizeLtIn_image {κ lam : V} (hl : IsOrd lam)
    (hlκ : lam ∈ j κ) (hM : M (repl lam j)) : SizeLtIn M (repl lam j) (j κ) := by
  have := hj.isZFC
  let e := classEmb hj.trans
  let a : classSub M := ⟨repl lam j, hM⟩
  have hm : ∀ z, z ∈ repl lam j ↔ ∃ ξ, ξ ∈ lam ∧ z = j ξ := fun z => mem_repl hj.def_j
  have h1 : col a a = (⟨lam, hj.ord_mem hl⟩ : classSub M) :=
    Subtype.ext ((e.map_col a a).trans (hj.lc_otp_image hl))
  refine (sizeLtIn_iff hj.trans a (hj.toFun κ)).2 ⟨⟨lam, hj.ord_mem hl⟩, coe_mem_coe.1 hlκ, ?_⟩
  rw [← h1]
  refine leC_of (F := fun x => col a x) (fun x hx => col_mem_col hx hx) fun x y hx hy h => ?_
  refine IsExt.col_inj (isExt_of_isOrd fun z hz => ?_) hx hy h
  obtain ⟨ξ, hξ, h2⟩ := (hm _).1 (coe_mem_coe.2 hz)
  refine e.isOrd_iff.1 ?_
  rw [show e z = j ξ from h2]
  exact hj.lc_isOrd_map (hl.mem hξ)

/-- A subset of `j(X)` in `M` that has size less than `j(κ)` in `M` is an element of
`j(P_κ(X))`. -/
theorem _root_.SetModel.IsEmbedding.lc_mem_map_Pk {κ X a : V} (hM : M a) (hs : a ⊆ j X)
    (h : SizeLtIn M a (j κ)) : a ∈ j (Pk κ X) := by
  have := hj.isZFC
  have h1 := hj.ut_eq (f := fun _ c => Pk (c 0) (c 1)) (by unfold SetModel.Pk; prove_up) ![κ, X]
  have h2 : (⟨a, hM⟩ : classSub M) ∈ Pk (hj.toFun κ) (hj.toFun X) :=
    mem_Pk.2 ⟨fun z hz => coe_mem_coe.1 (hs _ (coe_mem_coe.2 hz)),
      (sizeLtIn_iff hj.trans ⟨a, hM⟩ (hj.toFun κ)).1 h⟩
  exact coe_mem_coe.2 (h1 ▸ h2)

/-- Let `j : V → M` have critical point `κ`. If `M` contains `j[X]` and the size of this set in `M`
is less than `j(κ)`, then `{A ⊆ P_κ(X) | j[X] ∈ j(A)}` is a normal fine ultrafilter. -/
theorem _root_.SetModel.IsEmbedding.isNormalMeasure_derUF {κ X : V} (hω : omega ∈ κ)
    (hκ : IsCritP j κ) (hM : M (repl X j)) (hs : SizeLtIn M (repl X j) (j κ)) :
    IsNormalMeasure (derUF j (Pk κ X) (repl X j)) κ X := by
  have hm : ∀ z, z ∈ repl X j ↔ ∃ x, x ∈ X ∧ z = j x := fun z => mem_repl hj.def_j
  have ha : repl X j ∈ j (Pk κ X) := hj.lc_mem_map_Pk hM (fun z hz => by
    obtain ⟨x, hx, rfl⟩ := (hm z).1 hz
    exact hj.mem_iff.2 hx) hs
  refine (isNormalMeasure_iff_isUF hω).2 ⟨hj.isUF_derUF ha, hj.isCompl_derUF ha hκ.1 hκ.2.1,
    fun f hf h => ?_, fun x hx => ?_⟩
  · -- the value of `j(f)` at `j[X]` is `j(x)` for some `x ∈ X`
    have hm1 : ∀ σ, σ ∈ sep (Pk κ X) (fun σ => app f σ ∈ σ) ↔ σ ∈ Pk κ X ∧ app f σ ∈ σ :=
      fun σ => mem_sep
    have h1 := (hj.lc_d0_iff (P := fun _ c => ∀ σ, σ ∈ c 0 → app (c 1) σ ∈ σ) ?_
      ![sep (Pk κ X) fun σ => app f σ ∈ σ, f]).2 (fun σ hσ => ((hm1 σ).1 hσ).2) _
        (hj.mem_derUF.1 h).2
    swap
    · refine (D0.ball ⟨_, fun _ _ => rfl⟩ (.bex (P := fun A (c : Fin 3 → A) y =>
        y = app (c 1) (c 2)) (f := fun A (c : Fin 3 → A) => c 2) ⟨_, fun _ _ => rfl⟩
          (by prove_d0)) : D0 fun A (c : Fin 2 → A) => ∀ σ, σ ∈ c 0 → ∃ y, y ∈ σ ∧ y = app (c 1) σ).congr
          fun A c => by simp
    obtain ⟨x, hx, h2⟩ := (hm _).1 h1
    have hm2 : ∀ σ, σ ∈ sep (Pk κ X) (fun σ => app f σ = x) ↔ σ ∈ Pk κ X ∧ app f σ = x :=
      fun σ => mem_sep
    refine ⟨x, hx, hj.mem_derUF.2 ⟨fun σ hσ => ((hm2 σ).1 hσ).1, ?_⟩⟩
    exact (hj.lc_d0_iff (P := fun _ c => ∀ σ, σ ∈ c 0 → c 2 = app (c 1) σ → σ ∈ c 3) (by prove_d0)
      ![Pk κ X, f, x, sep (Pk κ X) fun σ => app f σ = x]).2
        (fun σ hσ h => (hm2 σ).2 ⟨hσ, h.symm⟩) _ ha h2.symm
  · have hm3 : ∀ σ, σ ∈ sep (Pk κ X) (fun σ => x ∈ σ) ↔ σ ∈ Pk κ X ∧ x ∈ σ := fun σ => mem_sep
    refine hj.mem_derUF.2 ⟨fun σ hσ => ((hm3 σ).1 hσ).1, ?_⟩
    exact (hj.lc_d0_iff (P := fun _ c => ∀ σ, σ ∈ c 0 → c 1 ∈ σ → σ ∈ c 2) (by prove_d0)
      ![Pk κ X, x, sep (Pk κ X) fun σ => x ∈ σ]).2 (fun σ hσ h => (hm3 σ).2 ⟨hσ, h⟩) _ ha
        ((hm _).2 ⟨x, hx, rfl⟩)

end Derived

end Woodin2019
