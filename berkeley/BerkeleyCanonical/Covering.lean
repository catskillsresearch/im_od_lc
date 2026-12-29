module

public import BerkeleyCanonical.Model
public import Woodin2019.Section6.WeakExtenderCover
public import Woodin2019.Section1.LargeCardinalsExtendible
public import SetModel.Embeddings.SingularCardinals
public import SetModel.Embeddings.InnerModels

/-!
# Covering, weak extender models, and Proposition 3.13

Section 3 of the Berkeley Inner Model Theory Group, *A canonical model of set theory*
(December 28, 2026). Weak extender models, the cover and approximation properties, and Woodin's
Theorem 6.26 are those of The-Anh Vu-Le's `Woodin2019` library, following Woodin's notes.

Woodin's Theorem 227 is not assumed as a stub. The substitutes used for the surrounding
mathematics are John Spoerl, *Cardinals Beyond Choice and the HOD-Dichotomy* (2020), Theorem 41
and Lemma 40; Toshimichi Usuba, *Choiceless Löwenheim–Skolem property and uniform definability of
grounds* (2021), Corollary 2; and Gabriel Goldberg, *Even ordinals and the Kunen inconsistency*,
arXiv:2006.01084, Theorem 6.18.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace BerkeleyCanonical

open SetModel Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- A proper class of supercompact cardinals. -/
def ClassOfSC (V : Type u) [L.Structure V] [IsZFC V] : Prop :=
  ∀ α : V, IsOrd α → ∃ κ : V, α ∈ κ ∧ IsSupercompact κ

/-- A proper class of extendible cardinals. -/
def ClassOfExt (V : Type u) [L.Structure V] [IsZFC V] : Prop :=
  ∀ α : V, IsOrd α → ∃ κ : V, α ∈ κ ∧ IsExtendible κ

theorem classOfSC_of_classOfExt (h : ClassOfExt V) : ClassOfSC V := fun α hα =>
  let ⟨κ, hακ, hκ⟩ := h α hα
  ⟨κ, hακ, (lemma1_27 hκ).1⟩

/-- `λ` is a singular limit of extendible cardinals. -/
def SingLimExt (lam : V) : Prop :=
  IsSing lam ∧ ∀ α, α ∈ lam → ∃ δ, α ∈ δ ∧ δ ∈ lam ∧ IsExtendible δ

theorem SizeLt.of_mem {x δ lam : V} (h : SizeLt x δ) (hδ : δ ∈ lam) (hlam : IsOrd lam) :
    SizeLt x lam :=
  let ⟨α, hα, hle⟩ := h
  ⟨α, hlam.trans hα hδ, hle⟩

/-- **Theorem 3.6**, from Woodin 2019, Theorem 6.26: a weak extender model for the
supercompactness of `δ` has the `δ`-cover and `δ`-approximation properties. -/
theorem theorem_3_6 {N : V → Prop} {δ : V} (hN : IsWeakExtenderModel N δ) :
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

/-- If `N` is a weak extender model at every extendible cardinal, then `N` has the `λ`-cover
property at every singular limit `λ` of extendibles. This is the covering input to
Proposition 3.13. -/
theorem hasCover_of_singLimExt {N : V → Prop}
    (hN : ∀ δ, IsExtendible δ → IsWeakExtenderModel N δ) {lam : V} (hl : SingLimExt lam) :
    HasCover N lam :=
  hasCover_of_cofinal hl.1.1.1 fun α hα =>
    let ⟨δ, hαδ, hδlam, hδ⟩ := hl.2 α hα
    ⟨δ, hαδ, hδlam, (theorem_3_6 (hN δ hδ)).1⟩

/-- Woodin's Theorem 227, in the form used by Proposition 3.13: if `λ` is a singular limit of
extendible cardinals, then `(λ⁺)^N` is regular in `N`. This is an explicit hypothesis. Spoerl's
Theorem 41 and Usuba's Corollary 2 are the available substitutes for the paywalled source. -/
def Woodin227 (N : V → Prop) : Prop :=
  ∀ lam, SingLimExt lam → IsRegIn N (cardSuccIn N lam)

/-- Theorem 3.7, first sentence: if `δ` is extendible then `N` is a weak extender model for the
supercompactness of `δ`. This is an explicit hypothesis. -/
def Theorem37 (N : V → Prop) : Prop :=
  ∀ δ, IsExtendible δ → IsWeakExtenderModel N δ

/-- Proposition 3.13, as a named statement. The covering input is proved in
`hasCover_of_singLimExt` from `Theorem37`. The successor computation uses `Woodin227`. -/
def Proposition313 (N : V → Prop) : Prop :=
  ∀ lam, SingLimExt lam →
    ¬ IsRegIn N lam ∧ cardSuccIn N lam = cardSucc lam

end BerkeleyCanonical
