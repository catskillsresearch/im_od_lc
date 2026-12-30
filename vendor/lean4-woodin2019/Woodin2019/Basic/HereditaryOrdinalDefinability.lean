module

public import SetModel.HODWoodin.Vopenka
public import Woodin2019.DefsUltimateL

/-!
# The hereditarily ordinal definable sets

* `isInnerModel_HD`: the class of the sets that are hereditarily definable from ordinals and a set `P` is an
  inner model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The class HOD, relative to a set `P`, is an inner model. -/
theorem isInnerModel_HD (P : V) : IsInnerModel (HD P) :=
  ⟨by prove_def, fun _ _ hx hy => hx.mem hy, fun _ hα => .ord hα, isZFC_HM P⟩

end Woodin2019
