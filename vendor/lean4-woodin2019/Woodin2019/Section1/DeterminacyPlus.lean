module

public import Woodin2019.Section1.Determinacy
public import Woodin2019.Section1.InftyBorel

/-!
# The axiom AD⁺ (Section 1.7)

* `ADPlus V` (Definition 1.73): the axiom AD⁺.
* `not_isDet_empty`: there is no strategy in a game on the empty set.
* `ADPlus.ad`: AD⁺ implies AD.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

variable (V) in
/-- **Definition 1.73** (`def:1.73`). The axiom **AD⁺** is the conjunction of the following:

1. if `A ⊆ ω^ω`, `0 < λ < Θ`, and `π : λ^ω → ω^ω` is a continuous function, then the game on `λ` given
   by `π⁻¹[A]` is determined;
2. every set `A ⊆ ω^ω` is `∞`-Borel.

The function `π` is continuous if each digit of `π(p)` depends on finitely many elements of `p`. The
notes define AD⁺ under ZF + DC_ℝ, and DC_ℝ is `DCon (Rl V)`. The condition `0 < λ` is implicit in the
notes: there is no strategy in a game on the empty set, see `not_isDet_empty`. -/
def ADPlus : Prop :=
  (∀ A lam π, A ⊆ Rl V → lam ∈ Tht V → lam ≠ ∅ → IsCtsM lam π →
    IsDet lam evs (pre (funcs omega lam) π A)) ∧
  ∀ A : V, A ⊆ Rl V → IsInftyBorel A

/-- No game on the empty set is determined, because there is no function from the set of the finite
sequences of elements of `∅`, which has the element `∅`, to `∅`. -/
theorem not_isDet_empty (E A : V) : ¬ IsDet ∅ E A := by
  rintro (⟨σ, hσ, -⟩ | ⟨σ, hσ, -⟩) <;>
    exact notMem_empty _ (hσ.app_mem (empty_mem_FinSeq ∅))

/-- The axiom AD⁺ implies AD: take the identity function of `ω^ω` in the first part. -/
theorem ADPlus.ad (h : ADPlus V) : AD V := fun A hA => by
  have h1 := h.1 A omega (lam (Rl V) fun x => x) hA isTheta_Tht.omega_mem
    (fun h0 => notMem_empty ∅ (h0 ▸ empty_mem_omega))
    ⟨(isFn_lam _).isFunc fun x hx => by rwa [app_lam hx], fun p k hp hk =>
      ⟨succ k, succ_mem_omega hk, fun q hq h2 => by
        rw [app_lam (show q ∈ Rl V from hq), app_lam (show p ∈ Rl V from hp)]
        exact app_eq_of_rst hp hq hk h2⟩⟩
  have h2 : pre (funcs omega omega) (lam (Rl V) fun x => x) A = A := ext fun x => by
    rw [mem_pre]
    refine ⟨fun ⟨hx, h3⟩ => by rwa [app_lam (show x ∈ Rl V from hx)] at h3, fun hx => ?_⟩
    exact ⟨hA x hx, by rwa [app_lam (hA x hx)]⟩
  rwa [h2] at h1

end Woodin2019
