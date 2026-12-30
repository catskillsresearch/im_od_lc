module

public import Woodin2019.Section4.SealingFromTowers
public import Woodin2019.Section4.NotSealed
public import Woodin2019.Basic.WeakExtenderModels

/-!
# Tower Sealing (Section 4)

* `TowerSealing δ` (Definition 4.12): Tower Sealing holds at `δ`.
* `TowerSealingAtSupercompacts`: Tower Sealing holds at every supercompact cardinal, if there is a proper class of
  Woodin cardinals. The notes do not state this. It is a hypothesis of the theorems of this library that use it.
* `TowerSealingAtSupercompacts.sealed`: under this hypothesis, `Γ^∞ = P(ℝ) ∩ L(Γ^∞, ℝ)` if there are a supercompact
  cardinal and a proper class of Woodin cardinals.
* `TowerSealingAtSupercompacts.not_isUltimateL`: under this hypothesis, `V = Ultimate-L` refutes supercompact
  cardinals, in `V` and in the weak extender models.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Definition

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **Definition 4.12** (`def:4.12`). Suppose that there is a proper class of Woodin cardinals and that
`δ` is a Woodin cardinal. **Tower Sealing** holds at `δ` if `j(Γ^∞) = Γ^∞_J` for every `V`-generic filter
`J` on one of the stationary towers `ℙ_{<δ}`, `ℚ_{<δ}`, where `j : V → M ⊆ V[J]` is the generic elementary
embedding given by `J`. -/
def TowerSealing (δ : V) : Prop :=
  ∀ (ℙ : ForcingNotion V) (hℙ : IsTower δ ℙ) (J : Generic ℙ) (π : (J.uf hℙ).Ult → J.Ext),
    J.IsCollapse hℙ π → π ((J.uf hℙ).j (uBs V)) = uBs J.Ext

end Definition

/-- **Tower Sealing at supercompact cardinals**: if `δ` is supercompact and there is a proper class of Woodin
cardinals, then `j(Γ^∞) = Γ^∞_J` for every generic filter `J` on one of the stationary towers at `δ`.

The notes do not state this. The theorems that use it have it as a hypothesis. It is Theorem 3.4 of A. Poveda,
*The failure of the Ultimate-L conjecture*, arXiv:2612.36019. -/
def TowerSealingAtSupercompacts : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V] (δ : V), IsSupercompact δ → ManyWoodin V → TowerSealing δ

namespace TowerSealingAtSupercompacts

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ : V}

/-- **Sealing from Tower Sealing at a supercompact cardinal.** If `δ` is supercompact and there is a proper class of
Woodin cardinals, then `Γ^∞ = P(ℝ) ∩ L(Γ^∞, ℝ)`. The hypothesis `hTS` is Tower Sealing at supercompact cardinals
(`TowerSealingAtSupercompacts`). -/
theorem sealed (hTS : TowerSealingAtSupercompacts.{u}) (hδ : IsSupercompact δ) (hW : ManyWoodin V) : Sealed V :=
  Seal.sealed_of_towerSealing hδ hW hδ.isInacc.1.1 fun J π hπ => hTS V δ hδ hW _ (.countable _) J π hπ

/-- If `V = Ultimate-L`, then there is no supercompact cardinal. The hypothesis `hTS` is Tower Sealing at supercompact
cardinals (`TowerSealingAtSupercompacts`). -/
theorem not_isSupercompact (hTS : TowerSealingAtSupercompacts.{u}) (hU : IsUltimateL V) : ¬ IsSupercompact δ :=
  fun hδ => Seal.notSealed V hU (hTS.sealed hδ hU.manyWoodin)

/-- No weak extender model for the supercompactness of a cardinal satisfies `V = Ultimate-L`. The hypothesis `hTS` is
Tower Sealing at supercompact cardinals (`TowerSealingAtSupercompacts`). -/
theorem not_isUltimateL {N : V → Prop} (hTS : TowerSealingAtSupercompacts.{u}) (h : IsWeakExtenderModel N δ) :
    haveI := h.zfc
    ¬ IsUltimateL (classSub N) := by
  have := h.zfc
  have : Countable (classSub N) := inferInstanceAs (Countable {x // N x})
  exact fun hU => hTS.not_isSupercompact hU h.isSupercompact

end TowerSealingAtSupercompacts

end Woodin2019
