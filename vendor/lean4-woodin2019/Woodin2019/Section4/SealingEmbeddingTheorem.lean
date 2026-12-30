module

public import Woodin2019.Section4.Interpretation
public import Woodin2019.Section4.TowerSealing
import Woodin2019.Section4.SealingEmbedding

/-!
# The embedding theorem for `L(Γ^∞, ℝ)` (Section 4)

The statement whose proof is in the files `SealingHull.lean`, `SealingCollapse.lean` and `SealingEmbedding.lean` of
this folder.

* `se_sealEmb`: for generic extensions `V[G] ⊆ V[H]` the map `A ↦ A_H` on the universally Baire sets of `V[G]`
  extends to an elementary embedding of `L(Γ^∞_G, ℝ_G)` in `L(Γ^∞_H, ℝ_H)`. This is Theorem 4.3(4).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ : V} {ℙ ℙ' : ForcingNotion V} {G : Generic ℙ}
  {H : Generic ℙ'} {E : EndEmb G.Ext H.Ext}

/-- **The embedding of `L(Γ^∞, ℝ)`.** Let `δ` be supercompact, let there be a proper class of Woodin cardinals, and
let `V[G] ⊆ V[H]` be generic extensions of `V`. In `V[H]` there is a definable elementary embedding of
`L(Γ^∞_G, ℝ_G)` in `L(Γ^∞_H, ℝ_H)` that takes every `A ∈ Γ^∞_G` to its interpretation. It is not needed that
`V_{δ+1}` is countable in one of the extensions.

The two models satisfy the same formulas of the sets `A ∈ Γ^∞_G`, their interpretations, and the ordinals that are
closed under enough operations (`se_exists_truth`). The class `K` of the elements of `L(Γ^∞_G, ℝ_G)` with a definition
from such parameters is an elementary submodel that contains `Γ^∞_G`, because every set of reals of `L(Γ^∞_G, ℝ_G)` is
in `Γ^∞_G`. Its transitive collapse is `L(Γ^∞_G, ℝ_G)`, and the embedding takes the collapse of an element of `K` to
the set with the same definition in `L(Γ^∞_H, ℝ_H)`. The hypothesis `hTS` is Tower Sealing at supercompact cardinals
(`TowerSealingAtSupercompacts`). -/
theorem se_sealEmb (hTS : TowerSealingAtSupercompacts.{u}) (hE : ∀ x, E (G.chkEmb x) = H.chkEmb x)
    (hδ : IsSupercompact δ) (hW : ManyWoodin V) :
    ∃ j : H.Ext → H.Ext, IsClassEmb j (fun y => ∃ x, LGam G.Ext x ∧ y = E x) (LGam H.Ext) ∧
      ∀ A, IsUB A → j (E A) = interp E A :=
  se_exists_sealEmb hTS hE hδ hW

end Woodin2019
