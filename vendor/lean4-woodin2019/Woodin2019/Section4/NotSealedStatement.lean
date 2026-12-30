module

public import Woodin2019.DefsUltimateL

/-!
# The statement of Remark 4.4 for countable models

`NotSealed` says that `Γ^∞ ≠ L(ℝ, Γ^∞) ∩ P(ℝ)` in every countable model of `V = Ultimate-L`. The proof is
`Seal.notSealed`.
-/

@[expose] public section

namespace Woodin2019.Seal

open SetModel

universe u

/-- **Remark 4.4**, for countable models: if `V = Ultimate-L`, then `Γ^∞ ≠ L(ℝ, Γ^∞) ∩ P(ℝ)`. The reflection clause of
`IsUltimateL` is a schema over the sentences of the language. It follows from the formulation inside the theory, so
this statement is at least as strong as the one for that formulation. Goldberg and Hathaway (arXiv:2505.01393, Lemmas
9.3 and 9.4) derive the main point, that each real is ordinal definable in `L(A, ℝ)` for some universally Baire `A`,
from one instance of the clause, for a standard sentence. The proof is `Seal.notSealed`. -/
def NotSealed : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V], IsUltimateL V → ¬ Sealed V

end Woodin2019.Seal
