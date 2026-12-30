module

public import Woodin2019.Section2.CountableTransfer
public import Woodin2019.Section6.HODWeakExtender

/-!
# The HOD Dichotomy Theorem (Section 3)

* `theorem3_8`: if `δ` is an extendible cardinal, then either every regular cardinal `κ ≥ δ` is
  `ω`-strongly measurable in HOD, or no regular cardinal `κ ≥ δ` is.
* `text3_far`: the Weak HOD Conjecture excludes the first alternative.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **Theorem 3.8, the HOD Dichotomy Theorem** (`thm:3.8`). Let `δ` be an extendible cardinal. Then
one of the following holds:

1. every regular cardinal `κ ≥ δ` is `ω`-strongly measurable in HOD;
2. no regular cardinal `κ ≥ δ` is `ω`-strongly measurable in HOD.

As in the notes, this is a part of Theorem 6.34 (`theorem6_34`).

Departure from the notes: the notes do not treat the case `κ = δ` of the second alternative. Their
argument uses that a normal ultrafilter on `κ` in HOD does not contain `{α < κ | cof(α) < δ}`, which
needs `κ > δ`. For `κ = δ` the proof uses a supercompact cardinal `μ < δ`. -/
theorem theorem3_8 {δ : V} (hδ : IsExtendible δ) :
    (∀ κ : V, IsReg κ → δ ⊆ κ → IsOmegaStronglyMeasurable κ) ∨
      ∀ κ : V, IsReg κ → δ ⊆ κ → ¬ IsOmegaStronglyMeasurable κ :=
  (theorem6_34 hδ).imp And.left And.left

/-- **Section 3** (`txt:3-far`). If one of the HOD Conjectures is true, then the first alternative of the
HOD Dichotomy Theorem is vacuous: if `δ` is an extendible cardinal, then some regular cardinal `κ ≥ δ`
is not `ω`-strongly measurable in HOD, and so no regular cardinal `κ ≥ δ` is. By `text3_conjectures` the
Weak HOD Conjecture is the weakest of the conjectures. It is a statement on all countable models of ZFC,
and the claim follows for all models by an elementary submodel (`ub_transfer`). -/
theorem text3_far (h : WeakHODConjecture.{u}) {δ : V} (hδ : IsExtendible δ) :
    (¬ ∀ κ : V, IsReg κ → δ ⊆ κ → IsOmegaStronglyMeasurable κ) ∧
      ∀ κ : V, IsReg κ → δ ⊆ κ → ¬ IsOmegaStronglyMeasurable κ := by
  have hE : UP.{u} fun A (c : Fin 1 → A) => ∃ κ : A, c 0 ∈ κ ∧ IsReg κ ∧ ¬ IsOmegaStronglyMeasurable κ := by
    prove_up
  obtain ⟨κ, hδκ, hκ, hn⟩ := ub_transfer (UP.isExtendible.imp hE)
    (fun W _ _ _ c hc => h W ⟨_, hc⟩ _ hc.1.1.1) ![δ] hδ
  have h1 : ¬ ∀ κ : V, IsReg κ → δ ⊆ κ → IsOmegaStronglyMeasurable κ := fun h1 =>
    hn (h1 κ hκ (hκ.1.1.1 δ hδκ))
  exact ⟨h1, (theorem3_8 hδ).resolve_left h1⟩

end Woodin2019
