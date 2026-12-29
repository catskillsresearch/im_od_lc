module

public import UltimateL.Section3.Conjecture

/-!
# Poveda's corollaries on the Ultimate-L conjecture

The two results exported here are The-Anh Vu-Le's Lean formalization of
Alejandro Poveda's *The failure of the Ultimate-L conjecture*
(arXiv:2612.36019). The mathematics is Poveda's. The Lean proofs, the
supporting libraries `lean4-set-model`, `lean4-steel2009`, `lean4-woodin2019`
and `lean4-larson2012`, and the accompanying audit are Vu-Le's work, not this
repository's.

* Corollary 3.8 (`corollary_3_8`): in a countable model of ZFC, if
  `V = Ultimate-L`, then the model has no supercompact cardinal.
* Corollary 3.9 (`corollary_3_9`): if ZFC with an extendible cardinal is
  consistent, the Ultimate-L conjecture fails. Consistency is expressed by the
  existence of a countable model.

These statements are over countable models of first-order ZFC in Vu-Le's
`SetModel` development. This repository's set theory is built on Mathlib's
`ZFSet`, with satisfaction, large cardinals and inner models defined for that
universe. The two foundations are different, and this module does not
translate one into the other.

Upstream documents departures from the paper in its README and report, and
states that no person has reviewed the definitions. The proofs depend only on
Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace ImOdLc

open SetModel
open Woodin2019 (IsUltimateL UltimateLConjecture)

universe u

/-- **Corollary 3.8** (Poveda; Lean formalization by The-Anh Vu-Le). In a
countable model of ZFC, `V = Ultimate-L` implies that there is no supercompact
cardinal. -/
theorem corollary_3_8 {V : Type u} [L.Structure V] [Countable V] [IsZFC V]
    (hU : IsUltimateL V) : ¬ ∃ δ : V, IsSupercompact δ :=
  UltimateL.corollary3_8 hU

/-- **Corollary 3.9** (Poveda; Lean formalization by The-Anh Vu-Le). If ZFC
with an extendible cardinal is consistent, the Ultimate-L conjecture fails.
The consistency hypothesis is the existence of a countable model of that
theory. -/
theorem corollary_3_9
    (hcon : ∃ (W : Type u) (_ : L.Structure W) (_ : Countable W) (_ : IsZFC W),
      ∃ κ : W, IsExtendible κ) :
    ¬ UltimateLConjecture.{u} :=
  UltimateL.corollary3_9 hcon

/--
info: 'ImOdLc.corollary_3_8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms corollary_3_8

/--
info: 'ImOdLc.corollary_3_9' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms corollary_3_9

end ImOdLc
