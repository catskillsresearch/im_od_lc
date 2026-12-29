module

public import BerkeleyCanonical.Covering
public import Woodin2019.Section3.HODDichotomy
public import Woodin2019.Section3.HODHypothesis

/-!
# Named hypotheses for the Section 3 endgame

Unproved steps in the derivation of Theorem 3.11 of the Berkeley Inner Model Theory Group,
*A canonical model of set theory* (December 28, 2026), are collected here as explicit
hypotheses. None of these hypotheses is presented as a proved theorem.

Woodin's Theorems 226 and 227 are cited from *Suitable extender models I*, which is paywalled.
The substitutes used to state and, where possible, to approach those results are:

* John Spoerl, *Cardinals Beyond Choice and the HOD-Dichotomy*, master's thesis, University of
  Barcelona, 2020: Lemma 40 (Woodin 225), Theorem 41 (Woodin 227), Definition 21, Lemma 22,
  Proposition 23 (Woodin 220 and 222), Definition 43, Theorem 44, Lemma 45, Theorem 46
  (iteration for Woodin 226);
* Toshimichi Usuba, *Choiceless Löwenheim–Skolem property and uniform definability of grounds*,
  2021, Corollary 2;
* Juan Aguilera, Joan Bagaria and Philipp Lücke, *Large cardinals, structural reflection, and
  the HOD Conjecture*, 2024, Theorem 6.6;
* Gabriel Goldberg, *Even ordinals and the Kunen inconsistency*, arXiv:2006.01084, Theorem 6.18.

The HOD Hypothesis, the HOD Dichotomy, and weak extender models are those of The-Anh Vu-Le's
`Woodin2019` library.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace BerkeleyCanonical

open SetModel Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- Theorem 3.10, specialised to extendibility: every extendible cardinal of `V` remains
extendible in `N`. The internal reading of extendibility in `N` is recorded as a hypothesis
on the class `N`. -/
def Theorem310 (N : V → Prop) : Prop :=
  ∀ δ, IsExtendible δ → N δ

/-- Proposition 3.12: every uncountable regular cardinal is measurable in `N`. -/
def Proposition312 (N : V → Prop) : Prop :=
  ∀ κ, IsReg κ → omega ∈ κ → ∃ U, N U ∧ IsNormalMeasure U omega κ

/-- Woodin's Theorem 226, in the form used by Theorem 3.11: a weakly homogeneous class
iteration of collapse forcings over a transitive model carrying the established properties of
`N` yields an outer model of ZFC whose HOD is contained in that ground. An actual generic over
the whole of `N` need not exist as a set. -/
def Woodin226 (N : V → Prop) : Prop :=
  ∃ M W : V → Prop,
    IsInnerModel M ∧ (∀ x, M x → N x) ∧ (∀ x, M x → W x) ∧ IsZFC (classSub W)

/-- The HOD computation in the proof of Theorem 3.11: if `HOD ⊆ N` and `λ⁺` is measurable in
`N`, then `(λ⁺)^{HOD} < λ⁺`. -/
def HODSuccessorDrop : Prop :=
  ∀ lam, SingLimExt lam → cardSuccIn (HD (∅ : V)) lam ∈ cardSucc lam

/-- The cut in the last sentence of Theorem 3.11 produces a set model of ZFC with an extendible
cardinal in which the HOD Hypothesis fails. -/
def CutToSetModel : Prop :=
  ∃ (W : Type u) (_ : L.Structure W) (_ : Countable W) (_ : IsZFC W),
    (∃ δ : W, IsExtendible δ) ∧ ¬ HODHypothesis (V := W)

end BerkeleyCanonical
