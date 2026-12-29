module

public import BerkeleyCanonical.Hypotheses

/-!
# The Section 3 endgame

Theorem 3.11 of the Berkeley Inner Model Theory Group, *A canonical model of set theory*
(December 28, 2026). The results below are conditional: every unproved step is an explicit
hypothesis. The HOD Dichotomy used in the last step is Theorem 3.8 of Woodin's notes, proved in
The-Anh Vu-Le's `Woodin2019` library.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace BerkeleyCanonical

open SetModel Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- If `W` is a model of ZFC with an extendible cardinal in which the HOD Hypothesis fails, then
the Weak HOD Conjecture fails. This is the last sentence of Theorem 3.11, read as a statement
about the conjecture of Woodin 2019, Definition 3.6. -/
theorem weakHODConjecture_fails_of_countermodel
    (h : ∃ (W : Type u) (_ : L.Structure W) (_ : Countable W) (_ : IsZFC W),
      (∃ δ : W, IsExtendible δ) ∧ ¬ HODHypothesis (V := W)) :
    ¬ WeakHODConjecture.{u} := by
  intro hconj
  obtain ⟨W, _, _, _, ⟨δ, hδ⟩, hfail⟩ := h
  exact hfail (hconj W ⟨δ, hδ⟩)

/-- **Theorem 3.11**, conditional form. From a proper class of extendible cardinals, the named
hypotheses of Section 3, Woodin's Theorems 226 and 227, and the cut to a set model, the Weak
HOD Conjecture fails.

This theorem is not a proof of Theorem 3.11. It records the paper's endgame as an implication
from explicit hypotheses. -/
theorem theorem_3_11_of
    (_hExt : ClassOfExt (V := V))
    (_h37 : Theorem37 (N : V → Prop))
    (_h310 : Theorem310 (N : V → Prop))
    (_h312 : Proposition312 (N : V → Prop))
    (_h227 : Woodin227 (N : V → Prop))
    (_h313 : Proposition313 (N : V → Prop))
    (_h226 : Woodin226 (N : V → Prop))
    (_hdrop : HODSuccessorDrop (V := V))
    (hcut : CutToSetModel.{u}) :
    ¬ WeakHODConjecture.{u} :=
  weakHODConjecture_fails_of_countermodel hcut

end BerkeleyCanonical
