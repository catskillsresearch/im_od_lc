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
Inferred: the hypotheses are those under which the paper applies it, namely that `N` is an
inner model of ZF closed under countable sequences in which the club filters are normal
fine ultrafilters. -/
theorem martin_woodin (_h : ClassOfSC.{u}) (_hz : ZFInner (N : ZFClass.{u})) (_h4 : Stmt24.{u})
    (_h7 : Stmt27.{u}) (_h8 : Stmt28.{u}) (η : Ordinal.{u}) : MartinWoodin η := sorry

/-- **Stub.** `(λ⁺)^N` exists and is regular in `N`. Source: Woodin, *Suitable extender
models I*, Theorem 227 (not available), as cited in the proof of Proposition 3.13.
Inferred: the context of Proposition 3.13, in which `N` is a weak extender model for an
extendible cardinal below `λ`. -/
theorem woodin_227 (_h : ClassOfSC.{u}) (_hz : ZFInner (N : ZFClass.{u})) {lam : Cardinal.{u}}
    (_hl : SingLimExt lam) (_hw : ∃ δ < lam, IsExtendible δ ∧ WeakExt N δ)
    (_he : ∀ α < lam.ord, ∃ δ, α < δ ∧ δ < lam.ord ∧ ExtIn (N : ZFClass.{u}) δ) :
    ∃ μ, SuccIn (N : ZFClass.{u}) lam.ord μ ∧ RegIn N μ := sorry

/-- **Stub.** Woodin's weakly homogeneous class iteration of collapse forcings over `N`
yields a model `W` of ZFC with `HOD^W ⊆ N`. Source: Woodin, *Suitable extender models I*,
Definition 223, Remark 224(2), Theorem 226(3) and its proof (not available); compare
Aguilera–Bagaria–Lücke, Theorem 6.6.
Inferred: the configuration `MeasSuccAt` established in `N` persists at limits of such cardinals.
Realization: an actual generic for a collapse iteration over the whole of `N` need not exist
in any universe, so the pair is realized by a transitive ground model `M` carrying the
established properties of `N` (for instance the collapse of a countable elementary
substructure of a suitable stage) together with an extension `W` of `M`. -/
theorem woodin_226 (_h : ClassOfExt.{u}) (_hz : ZFInner (N : ZFClass.{u}))
    (_he : ClassOfExtIn (N : ZFClass.{u})) (_hw : ∀ δ : Cardinal.{u}, IsExtendible δ → WeakExt N δ)
    (_hm : ∀ α, ∃ lam μ, α < lam ∧ MeasSuccAt (N : ZFClass.{u}) (ExtIn N) lam μ) :
    ∃ M W : ZFClass.{u}, OuterModel M W := sorry

end

end ImOdLc.Stubs
