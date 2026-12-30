module

public import Woodin2019.Section4.Interpretation
import Woodin2019.Section4.WeakSealingExtensions

/-!
# The elementarity of the embeddings `π_GH` (Section 4)

The statements whose proofs are in the files `WeakSealing*.lean` of this folder.

* `cs_isFmlEmb_of_seals`: the second claim of Remark 4.7.
* `cs_isFmlEmb_chk`: suppose that `Γ^∞ = P(ℝ) ∩ L(Γ^∞, ℝ)` in all generic extensions of `V`, and that
  `(L(Γ^∞_G, ℝ_G), A : A ∈ Γ^∞_G) ≡ (L(Γ^∞_H, ℝ_H), A_H : A ∈ Γ^∞_G)` for all generic extensions `V[H]` of `V`
  that contain `V[G]`. Then `π_GH` is elementary for all formulas, for all generic extensions of `V[G]`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {ℙ ℙ' : ForcingNotion V}

/-- **The embedding `π_GH` is elementary if `V[G]` seals `Γ^∞`.** Suppose that `Γ^∞ = P(ℝ) ∩ L(Γ^∞, ℝ)` in `V[G]`
and in its generic extensions `V[G][K]`, and that there are elementary embeddings
`j : L(Γ^∞_G, ℝ_G) → L(Γ^∞_K, ℝ_K)` with `j(A) = A_K` for all `A ∈ Γ^∞_G`. Then `π_GH` is elementary for all
formulas.

The set `L_{Θ_G}(Γ^∞_G, ℝ_G)` is defined in `L(Γ^∞_G, ℝ_G)`, since each of its elements is given by a real and a
universally Baire set that codes a transitive set. The embedding `j` carries the codes to their interpretations,
and `π_GH` carries the sets to the sets with the interpreted codes. -/
theorem cs_isFmlEmb_of_seals (hW : ManyWoodin V) {G : Generic ℙ} {H : Generic ℙ'} {E : EndEmb G.Ext H.Ext}
    (hE : ∀ x, E (G.chkEmb x) = H.chkEmb x) (hG : Sealed G.Ext)
    (hK : ∀ (𝕋 : ForcingNotion G.Ext) (K : Generic 𝕋), Sealed K.Ext ∧ ∃ j : K.Ext → K.Ext,
      IsClassEmb j (fun y => ∃ x, LGam G.Ext x ∧ y = K.chkEmb x) (LGam K.Ext) ∧
        ∀ A, IsUB A → j (K.chkEmb A) = interp K.chkEmb A) {π : H.Ext} (hπ : IsPiGH E π) :
    IsFmlEmb (fun _ => True) π (E (LTh G.Ext)) (LTh H.Ext) := by
  obtain ⟨𝕋, K, F, hF⟩ := ld_exists_quotient_equiv G H E hE
  obtain ⟨hK, j, hj, hjA⟩ := hK 𝕋 K
  refine cs_isFmlEmb_ext hW G H E hE hG ((cs_sealed_equiv F).1 hK) (fun φ A hA => ?_) hπ
  have h1 := cs_rC_emb K.chkEmb (N := LGam G.Ext) (M := fun y => ∃ x, LGam G.Ext x ∧ y = K.chkEmb x)
    (fun x => ⟨fun ⟨x', hx', h⟩ => K.chkEmb.inj h ▸ hx', fun h => ⟨x, h, rfl⟩⟩)
    (fun y ⟨x, _, h⟩ => ⟨x, h.symm⟩) φ A
  have h2 := hj.elem φ (fun i => K.chkEmb (A i)) fun i =>
    ⟨A i, (inL_right _ _).mem (mem_uBs.2 (hA i)), rfl⟩
  rw [← h1, ← h2, ← cs_rC_interp_equiv F hF]
  simp only [hjA _ (hA _)]

/-- Suppose that `Γ^∞ = P(ℝ) ∩ L(Γ^∞, ℝ)` in all generic extensions of `V`, and that
`(L(Γ^∞_G, ℝ_G), A : A ∈ Γ^∞_G) ≡ (L(Γ^∞_H, ℝ_H), A_H : A ∈ Γ^∞_G)` for all generic extensions `V[H]` of `V`
that contain `V[G]`. Then `π_GH` is elementary for all formulas, for all generic extensions of `V[G]`. -/
theorem cs_isFmlEmb_chk (hW : ManyWoodin V)
    (hS : ∀ {ℙ' : ForcingNotion V} (H : Generic ℙ'), Sealed H.Ext) (G : Generic ℙ)
    (hT : ∀ {ℙ' : ForcingNotion V} (H : Generic ℙ') (E : EndEmb G.Ext H.Ext),
      (∀ x, E (G.chkEmb x) = H.chkEmb x) → ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (A : Fin n → G.Ext),
        (∀ i, IsUB (A i)) → (RC (LGam G.Ext) φ A ↔ RC (LGam H.Ext) φ fun i => interp E (A i)))
    {𝕋 : ForcingNotion G.Ext} (K : Generic 𝕋) {π : K.Ext} (hπ : IsPiGH K.chkEmb π) :
    IsFmlEmb (fun _ => True) π (K.chkEmb (LTh G.Ext)) (LTh K.Ext) := by
  obtain ⟨ℙ', H, F, hF⟩ := pr_exists_iteration K
  let F' : EndEmb K.Ext H.Ext := EndEmb.mk F (fun _ _ => mem_equiv F) F.injective fun _ u _ =>
    ⟨F.symm u, (F.apply_symm_apply u).symm⟩
  refine cs_isFmlEmb_of_truth (ld_manyWoodin_ext hW G) (ld_manyWoodin_ext (ld_manyWoodin_ext hW G) K)
    (fun _ => ld_exists_interp_chk K) (hS G) ((cs_sealed_equiv F).1 (hS H)) (fun φ A hA => ?_) hπ
  rw [hT H (F'.comp K.chkEmb) hF φ A hA]
  exact cs_rC_interp_equiv F (fun _ => rfl) φ A

end Woodin2019
