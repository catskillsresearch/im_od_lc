module

public import Woodin2019.Section6.ElementaryChains

/-!
# Uniqueness of inner models with the cover and approximation properties

Theorem 6.13 of the notes, by Lemma 6.12 for `M = V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop} {δ : V}

/-! ### The uniqueness theorem -/

/-- The universe is an inner model of itself. -/
theorem isInnerModel_true : IsInnerModel (fun _ : V => True) where
  definable := DP.const True
  trans := fun _ _ _ _ => trivial
  ord := fun _ _ => trivial
  zfc := by
    have h1 : classSub (fun _ : V => True) = ⊤ :=
      SetLike.ext fun x => iff_of_true trivial (Substructure.mem_top x)
    have h2 : (⊤ : L.Substructure V) ⊨ ZFC :=
      (Substructure.topEquiv.toElementaryEmbedding.theory_model_iff ZFC).2 (models_ZFC : V ⊨ ZFC)
    have h3 : classSub (fun _ : V => True) ⊨ ZFC := h1 ▸ h2
    infer_instance

/-- Lemma 6.12 for `M = V`: if `N₀` and `N` have the `δ`-cover and the `δ`-approximation property and
`H(δ⁺) ∩ N₀ ⊆ N`, then `N₀ ⊆ N`. -/
theorem subset_of_Hc_subset {N₀ : V → Prop} (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ)
    (hc : HasCover N δ) (ha : HasApprox N δ) (hN₀ : IsInnerModel N₀) (hc₀ : HasCover N₀ δ)
    (ha₀ : HasApprox N₀ δ) (h : ∀ x, x ∈ Hc (cardSucc δ) → N₀ x → N x) : ∀ x, N₀ x → N x :=
  lemma6_12 hN hδ hω hc ha isInnerModel_true (fun _ _ _ => trivial) hN₀ (fun _ _ => trivial)
    (fun σ _ h1 h2 => by
      obtain ⟨τ, h3, h4, h5⟩ := hc₀ σ h1 h2.sizeLt
      exact ⟨τ, h3, h4, (isInnerModel_true.sizeLtIn_iff_sizeLt trivial hδ.isCard).2 h5⟩)
    (fun X _ h1 h2 => ha₀ X h1 fun τ h3 h4 =>
      h2 τ h3 ((isInnerModel_true.sizeLtIn_iff_sizeLt trivial hδ.isCard).2 h4)) h

/-- **Theorem 6.13, the Hamkins Uniqueness Theorem** (`thm:6.13`). Let `δ` be an uncountable regular
cardinal, and let `N₀` and `N₁` be inner models with the `δ`-cover and the `δ`-approximation property.
If `N₀ ∩ H(δ⁺) = N₁ ∩ H(δ⁺)`, then `N₀ = N₁`. -/
theorem theorem6_13 {N₀ N₁ : V → Prop} (hδ : IsReg δ) (hω : omega ∈ δ) (hN₀ : IsInnerModel N₀)
    (hc₀ : HasCover N₀ δ) (ha₀ : HasApprox N₀ δ) (hN₁ : IsInnerModel N₁) (hc₁ : HasCover N₁ δ)
    (ha₁ : HasApprox N₁ δ) (h : ∀ x, x ∈ Hc (cardSucc δ) → (N₀ x ↔ N₁ x)) : ∀ x, N₀ x ↔ N₁ x :=
  fun x => ⟨subset_of_Hc_subset hN₁ hδ hω hc₁ ha₁ hN₀ hc₀ ha₀ (fun x hx => (h x hx).1) x,
    subset_of_Hc_subset hN₀ hδ hω hc₀ ha₀ hN₁ hc₁ ha₁ (fun x hx => (h x hx).2) x⟩

end Woodin2019
