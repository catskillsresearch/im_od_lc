module

public import Woodin2019.DefsUltimateL
public import Woodin2019.Section4.ReflectedSentence
public import Woodin2019.Section4.TowerSealing
import Woodin2019.Section4.SealingBelow
import Woodin2019.Section4.SealingExtensions

/-!
# The parts of the Sealing Theorem (Section 4)

The statements of Theorem 4.3 whose proofs are in the files `Sealing*.lean` of this folder.

* `se_sealed`: Theorem 4.3(1) and Theorem 4.3(3).
* `se_ubBelow_iff`: Theorem 4.3(2).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ : V} {ℙ : ForcingNotion V}

/-- **The Sealing Theorem**, from Tower Sealing at supercompact cardinals. Let `δ` be supercompact and let there be a
proper class of Woodin cardinals. Then `Γ^∞ = P(ℝ) ∩ L(Γ^∞, ℝ)` in every generic extension of `V`. It is not needed
that `V_{δ+1}` is countable in the extension.

The proof reflects a failure in `V[G]` to an extension `M[G]` of an elementary submodel `M` of `V` that is
contained in an extension `V[K]` by a forcing notion in `V_δ` (Magidor's reflection). The two models have the
same universally Baire sets. The cardinal `δ` is supercompact in `V[K]`, and there the equality follows from Tower
Sealing (`TowerSealingAtSupercompacts.sealed`). -/
theorem se_sealed (hTS : TowerSealingAtSupercompacts.{u}) (G : Generic ℙ) (hδ : IsSupercompact δ)
    (hW : ManyWoodin V) : Sealed G.Ext :=
  G.se_sealed hTS hδ hW

/-- **The universally Baire sets of `V_γ[G]`.** Let `δ` be supercompact, let there be a proper class of Woodin
cardinals, and let `V_{δ+1}` be countable in `V[G]`. Let `γ` be a limit of Woodin cardinals with `ℙ ∈ V_γ`. The
sets of reals that are universally Baire in `V_γ[G]` are the universally Baire sets of `V[G]`.

The proof takes measures for the set in `V_μ[G]`, where `μ < γ` is inaccessible above a Woodin cardinal, and
applies Magidor's reflection of the supercompact cardinal `δ` to these measures. -/
theorem se_ubBelow_iff (G : Generic ℙ) (hδ : IsSupercompact δ) (hW : ManyWoodin V)
    (hG : G.chkEmb (Vs (succ δ)) ≼ᶜ omega) {γ : V} (hγ : IsLim γ)
    (hγW : ∀ α, α ∈ γ → ∃ κ, κ ∈ γ ∧ α ∈ κ ∧ IsWoodin κ) (hℙ : ℙ.P ∈ Vs γ) (A : G.Ext) :
    A ⊆ Rl G.Ext ∧ UBBelow (G.chkEmb γ) A ↔ IsUB A :=
  se_ubBelow_iff_isUB G hδ hW hG hγ hγW hℙ A

end Woodin2019
