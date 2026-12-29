module
public import ImOdLc.Poveda.Scenario

/-!
# Stub for Lemma 2.17 of Poveda (2026)

This file contains a deliberate placeholder. It is the only unproved step of Section 2.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Stubs

noncomputable section

open Tower Forcing Forcing.Poset Poveda
open Classical

/-- **Stub.** Poveda (2026), Lemma 2.17, together with the arrangement of Section 2.1 that
it completes.

Source content: for transitive `M̄ ∈ X̄`, the generic ultrapower `Ult(M̄, G)` collapses to
`σ(M̄)` via `k_G`, and consequently `X̄[G]_{λ̄⁺⁺} = V[H]_{λ̄⁺⁺}` (property (Υ)).

Inferred or adapted parts:
* The collapsed model is not built. `X̄[G]` is read through the forcing relation of the tower
  along the induced filter `G`, in uncollapsed coordinates.
* The first part of the lemma appears as `b = f(z)`, the identification used in Section 2.1.
* (Υ) appears as a correspondence between the objects of the two stages, in the two
  directions used in Section 2.1, with agreement on the absolute matrix.
* The choice of a reflecting stage `λ`, the correctness of `λ̄` in `V[H]`, the capture of
  `q` and the directedness of `G` (Lemma 2.15) are bundled into the same scenario.
* Stages are measured by ranks of names and sizes of posets and trees. -/
theorem lemma_2_17 {k : Kind} {δ : Cardinal.{u}} (_hδ : IsSupercompact δ) (φ : Form)
    {c q : (tower k δ.ord).C} (f : ZFSet.{u} → φ.Par.{u}) (_hq : (tower k δ.ord).le q c)
    (x₀ : (φ.ultra c f).X) (_hx : neg ((φ.ultra c f).wit x₀) q) :
    Nonempty (Scenario k δ φ c f q x₀) := sorry

end

end ImOdLc.Stubs
