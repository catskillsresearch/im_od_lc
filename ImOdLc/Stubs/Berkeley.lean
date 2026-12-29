module
public import ImOdLc.Berkeley.Assumptions

/-!
# Stubs for external results used in the Berkeley paper
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Stubs

noncomputable section

open Berkeley

/-- **Stub.** The fact behind Proposition 3.1: for almost all `σ ∈ P_{ω₁}(C_η ∪ β^N(η))` and
every `α < η`, some `U ∈ σ` agrees on `σ` with the principal ultrafilter at `α`.
Source: Martin–Woodin, *Weakly homogeneous trees* (not available).
Inferred: the hypotheses are those under which the paper applies it. -/
theorem martin_woodin (_h : ClassOfSC.{u}) (_h7 : Stmt27.{u}) (η : Ordinal.{u}) : MartinWoodin η := sorry

/-- **Stub.** `(λ⁺)^N` exists and is regular in `N`. Source: Woodin, *Suitable extender
models I*, Theorem 227 (not available), as cited in the proof of Proposition 3.13. -/
theorem woodin_227 (_h : ClassOfSC.{u}) {lam : Cardinal.{u}} (_hl : SingLimExt lam)
    (_he : ∀ α < lam.ord, ∃ δ, α < δ ∧ δ < lam.ord ∧ ExtIn (N : ZFClass.{u}) δ) :
    ∃ μ, SuccIn (N : ZFClass.{u}) lam.ord μ ∧ RegIn N μ := sorry

/-- **Stub.** Woodin's weakly homogeneous class iteration of collapse forcings over `N`
yields a model `W` of ZFC with `HOD^W ⊆ N`. Source: Woodin, *Suitable extender models I*,
Definition 223, Remark 224(2), Theorem 226(3) and its proof (not available); compare
Aguilera–Bagaria–Lücke, Theorem 6.6.
Inferred: unboundedly many extendible cardinals of `V` that are extendible in `N` remain
extendible in `W`; `W` is
realized as an actual outer model in the next universe. -/
theorem woodin_226 (_h : ClassOfExt.{u}) (_hz : ZFInner (N : ZFClass.{u}))
    (_he : ClassOfExtIn (N : ZFClass.{u})) (_hw : ∀ δ : Cardinal.{u}, IsExtendible δ → WeakExt N δ) :
    ∃ W : ZFClass.{u+1}, OuterModel.{u} W := sorry

end

end ImOdLc.Stubs
