module

public import Woodin2019.Section4.InterpretationGeneric
public import Woodin2019.Section4.ProjectiveExtensions
public import Woodin2019.Section4.SealingTruthForms
public import Woodin2019.Section4.WeakSealingFormulas

/-!
# The embedding `π_GH` for generic extensions (Section 4)

* `cs_interp_equiv`: the interpretation is compatible with isomorphisms of the extension.
* `cs_isFmlEmb_ext`: let `V[G] ⊆ V[H]` be generic extensions of `V`, let `Γ^∞ = P(ℝ) ∩ L(Γ^∞, ℝ)` in both, and let
  `(L(Γ^∞_G, ℝ_G), A : A ∈ Γ^∞_G) ≡ (L(Γ^∞_H, ℝ_H), A_H : A ∈ Γ^∞_G)`. Then `π_GH` preserves all formulas.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

/-! ### Isomorphisms of the extension -/

section Equiv

variable {V W W' : Type u} [L.Structure V] [L.Structure W] [L.Structure W'] [IsZFC V] [IsZFC W] [IsZFC W']
  {E : EndEmb V W} {E' : EndEmb V W'}

/-- An isomorphism of two extensions of `V` over `V` carries interpretations to interpretations. -/
theorem IsInterp.cs_equiv (F : W ≃[L] W') (hF : ∀ x, F (E x) = E' x) {A : V} {B : W} (h : IsInterp E A B) :
    IsInterp E' A (F B) := by
  obtain ⟨l, S, T, hl, hS, hT, h1, h2, h3, rfl⟩ := h
  have h4 : ∀ T, F (proj (E T) (E l)) = proj (E' T) (E' l) := fun T => by
    rw [← hF, ← hF]
    exact UT.map_eq (f := fun _ c => proj (c 0) (c 1)) (by prove_up) F.toElementaryEmbedding ![E T, E l]
  refine ⟨l, S, T, hl, hS, hT, h1, h2, ?_, h4 S⟩
  rw [← h4, ← h4, h3]
  exact UT.map_eq (f := fun A c => Rl A \ c 0) (by prove_up) F.toElementaryEmbedding ![proj (E T) (E l)]

/-- The interpretation is compatible with isomorphisms of the extension. -/
theorem cs_interp_equiv (F : W ≃[L] W') (hF : ∀ x, F (E x) = E' x) (A : V) : interp E' A = F (interp E A) := by
  have hF' : ∀ x, F.symm (E' x) = E x := fun x => by rw [← hF]; exact F.symm_apply_apply _
  by_cases h : ∃ B, IsInterp E A B
  · have h1 : IsInterp E A (interp E A) := by rw [interp, dite_eq_left h]; exact h.choose_spec
    have h2 := h1.cs_equiv F hF
    have h3 : IsInterp E' A (interp E' A) := by
      have h : ∃ B, IsInterp E' A B := ⟨_, h2⟩
      rw [interp, dite_eq_left h]; exact h.choose_spec
    exact h3.unique h2
  · rw [interp, dite_eq_right fun ⟨B, h1⟩ => h ⟨_, h1.cs_equiv F.symm hF'⟩, interp, dite_eq_right h]
    exact (UT.map_eq (f := fun _ (_ : Fin 0 → _) => ∅) (by prove_up) F.toElementaryEmbedding ![]).symm

/-- The truth in `L(Γ^∞, ℝ)` at interpretations is the same for isomorphic extensions. -/
theorem cs_rC_interp_equiv (F : W ≃[L] W') (hF : ∀ x, F (E x) = E' x) {n : ℕ} (φ : L.BoundedFormula Empty n)
    (A : Fin n → V) :
    RC (LGam W') φ (fun i => interp E' (A i)) ↔ RC (LGam W) φ fun i => interp E (A i) := by
  simp only [cs_interp_equiv F hF]
  exact se_rc_lGam_elem F.toElementaryEmbedding φ _

theorem cs_sealed_equiv {W W' : Type u} [L.Structure W] [L.Structure W'] [IsZF W] [IsZF W'] (F : W ≃[L] W') :
    Sealed W' ↔ Sealed W :=
  Seal.UP.sealed.map_iff F.toElementaryEmbedding ![]

end Equiv

/-! ### Generic extensions -/

section Generic

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {ℙ : ForcingNotion V}

/-- Let `V[G] ⊆ V[H]` be generic extensions of `V` with `Γ^∞ = P(ℝ) ∩ L(Γ^∞, ℝ)`, and let
`(L(Γ^∞_G, ℝ_G), A : A ∈ Γ^∞_G) ≡ (L(Γ^∞_H, ℝ_H), A_H : A ∈ Γ^∞_G)`. Then `π_GH` is elementary for all
formulas. -/
theorem cs_isFmlEmb_ext (hW : ManyWoodin V) (G : Generic ℙ) {ℙ' : ForcingNotion V} (H : Generic ℙ')
    (E : EndEmb G.Ext H.Ext) (hE : ∀ x, E (G.chkEmb x) = H.chkEmb x) (hG : Sealed G.Ext) (hH : Sealed H.Ext)
    (hT : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (A : Fin n → G.Ext), (∀ i, IsUB (A i)) →
      (RC (LGam G.Ext) φ A ↔ RC (LGam H.Ext) φ fun i => interp E (A i))) {π : H.Ext} (hπ : IsPiGH E π) :
    IsFmlEmb (fun _ => True) π (E (LTh G.Ext)) (LTh H.Ext) :=
  cs_isFmlEmb_of_truth (ld_manyWoodin_ext hW G) (ld_manyWoodin_ext hW H)
    (fun _ => ld_exists_interp_ext G H E hE) hG hH hT hπ

end Generic

end Woodin2019
