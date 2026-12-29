module

public import BerkeleyCanonical.Canonical
public import Woodin2019.Section6.WeakExtenderCover
public import Woodin2019.Section1.LargeCardinalsExtendible
public import SetModel.Embeddings.SingularCardinals
public import SetModel.Embeddings.InnerModels

/-!
# Covering and weak extender models

Section 3 of the Berkeley Inner Model Theory Group, *A canonical model of set theory*
(December 28, 2026).

The predicate `Woodin2019.IsWeakExtenderModel` requires `IsInnerModel`, and `IsInnerModel`
requires `IsZFC (classSub N)`. Definition 3.5 of the paper is choiceless: the model `N` of
Definition 2.2 is a model of ZF, and is not assumed to satisfy choice. The upstream predicate
therefore does not apply to that `N`. The theorems below are statements about the upstream
ZFC predicate only.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace BerkeleyCanonical

open SetModel Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- A proper class of extendible cardinals. -/
def ClassOfExt (V : Type u) [L.Structure V] [IsZFC V] : Prop :=
  ∀ α : V, IsOrd α → ∃ κ : V, α ∈ κ ∧ IsExtendible κ

/-- `λ` is a singular limit of extendible cardinals. -/
def SingLimExt (lam : V) : Prop :=
  IsSing lam ∧ ∀ α, α ∈ lam → ∃ δ, α ∈ δ ∧ δ ∈ lam ∧ IsExtendible δ

theorem SizeLt.of_mem {x δ lam : V} (h : SizeLt x δ) (hδ : δ ∈ lam) (hlam : IsOrd lam) :
    SizeLt x lam :=
  let ⟨α, hα, hle⟩ := h
  ⟨α, hlam.trans hα hδ, hle⟩

/-- Woodin 2019, Theorem 6.26, for the upstream ZFC weak extender models: such a model has
the `δ`-cover and `δ`-approximation properties. This is not a theorem about the choiceless
model of Definition 2.2. -/
theorem theorem6_26_cover {N : V → Prop} {δ : V} (hN : IsWeakExtenderModel N δ) :
    HasCover N δ ∧ HasApprox N δ :=
  ⟨(theorem6_26 hN).2, (theorem6_26 hN).1⟩

/-- Cover at cofinally many cardinals below `λ` yields the `λ`-cover property. -/
theorem hasCover_of_cofinal {N : V → Prop} {lam : V} (hlam : IsOrd lam)
    (h : ∀ α, α ∈ lam → ∃ δ, α ∈ δ ∧ δ ∈ lam ∧ HasCover N δ) : HasCover N lam := by
  intro σ hσ hs
  obtain ⟨α, hα, hσα⟩ := hs
  obtain ⟨δ, hαδ, hδlam, hc⟩ := h α hα
  obtain ⟨τ, hτ, hστ, hτδ⟩ := hc σ hσ ⟨α, hαδ, hσα⟩
  exact ⟨τ, hτ, hστ, SizeLt.of_mem hτδ hδlam hlam⟩

/-- If a class is an upstream weak extender model at every extendible cardinal, then it has
the `λ`-cover property at every singular limit `λ` of extendibles. The hypothesis uses the
upstream ZFC predicate `IsWeakExtenderModel`. -/
theorem hasCover_of_singLimExt {N : V → Prop}
    (hN : ∀ δ, IsExtendible δ → IsWeakExtenderModel N δ) {lam : V} (hl : SingLimExt lam) :
    HasCover N lam :=
  hasCover_of_cofinal hl.1.1.1 fun α hα =>
    let ⟨δ, hαδ, hδlam, hδ⟩ := hl.2 α hα
    ⟨δ, hαδ, hδlam, (theorem6_26_cover (hN δ hδ)).1⟩

end BerkeleyCanonical
