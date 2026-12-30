module

public import Woodin2019.Section4.Interpretation
public import Woodin2019.Section4.TowerSealing
import Woodin2019.Section4.SealingTruth

/-!
# The truth lemma for `L(Γ^∞, ℝ)` (Section 4)

The statement whose proof is in the files `SealingTruth*.lean`, `SealingFixed.lean` and `SealingUltrapower.lean` of
this folder.

* `se_truth`: the classes `L(Γ^∞, ℝ)` of `V[G] ⊆ V[H]` satisfy the same formulas of universally Baire sets of
  `V[G]` and their interpretations. Theorem 4.9(3) is a case of this.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ : V} {ℙ : ForcingNotion V}

/-- **The truth in `L(Γ^∞, ℝ)` and generic extensions.** Let `δ` be supercompact, let there be a proper class of
Woodin cardinals, and let `V[G] ⊆ V[H]` be generic extensions of `V`. Then
`(L(Γ^∞_G, ℝ_G), A : A ∈ Γ^∞_G) ≡ (L(Γ^∞_H, ℝ_H), A_H : A ∈ Γ^∞_G)`. It is not needed that `V_{δ+1}` is countable
in one of the extensions.

Let `V → N` be a supercompact ultrapower embedding such that the image of `δ` is larger than both forcing notions. The
classes `L(Γ^∞, ℝ)` of `N[G]` and `V[G]` satisfy the same formulas, and so do those of `N[H]` and `V[H]`. The model
`N[H]` is an extension of `N[G]` by a forcing notion that is small with respect to a supercompact cardinal. For such
extensions the claim follows from Tower Sealing in `N[G]` and in `N[H]`. The hypothesis `hTS` is Tower Sealing at
supercompact cardinals (`TowerSealingAtSupercompacts`). -/
theorem se_truth (hTS : TowerSealingAtSupercompacts.{u}) {ℙ' : ForcingNotion V} {G : Generic ℙ} {H : Generic ℙ'} 
    {E : EndEmb G.Ext H.Ext} (hE : ∀ x, E (G.chkEmb x) = H.chkEmb x) (hδ : IsSupercompact δ) (hW : ManyWoodin V)
    {n : ℕ} (φ : FirstOrder.Language.BoundedFormula SetModel.L Empty n) {A : Fin n → G.Ext} (hA : ∀ i, IsUB (A i)) :
    RC (LGam G.Ext) φ A ↔ RC (LGam H.Ext) φ (fun i => interp E (A i)) :=
  se_rc_interp hE hTS hδ hW φ hA

end Woodin2019
