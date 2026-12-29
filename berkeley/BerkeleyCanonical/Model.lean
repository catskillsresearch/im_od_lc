module

public import BerkeleyCanonical.Canonical
public import SetModel.SetTheory.ConstructibleChoice

/-!
# The canonical model `N`

Definition 2.2 of the Berkeley Inner Model Theory Group, *A canonical model of set theory*
(December 28, 2026). The paper defines `N` as the smallest inner model containing every canonical
set of ordinals and closed under the club filters on `P_{ω₁}(X)` for `X ∈ N`, and records the
equivalent presentation `N = ⋃_η L(C_η)[F_η]`.

The club filter `F_η` is a set, since it is a subset of `P(P_{ω₁}(C_η))`. The relative
constructible hierarchy `L(X)` is that of The-Anh Vu-Le's `SetModel` library.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace BerkeleyCanonical

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- `A` belongs to the club filter on `P_{ω₁}(X)`. -/
def InClubFilter (X A : V) : Prop :=
  A ⊆ Pomega1 X ∧ ClubOn X A

/-- The club filter `F_η` on `P_{ω₁}(C_η)`, as a set. -/
noncomputable def Fset (η : V) : V :=
  sep (power (Pomega1 (C η))) fun A => ClubOn (C η) A

theorem mem_Fset {η A : V} : A ∈ Fset η ↔ A ⊆ Pomega1 (C η) ∧ ClubOn (C η) A := by
  rw [Fset, mem_sep, mem_power]

/-- The parameter coding `C_η` together with `F_η`. -/
noncomputable def NCode (η : V) : V :=
  opair (C η) (Fset η)

/-- Membership in `L(C_η)[F_η]`. -/
def NPart (η x : V) : Prop :=
  InL (NCode η) x

/-- Definition 2.2, equivalent form: `N = ⋃_η L(C_η)[F_η]`. -/
def N (x : V) : Prop :=
  ∃ η, IsOrd η ∧ NPart η x

/-- The predicate `F⃗ = {(η, A) : A ∈ F_η}`. -/
def Fvec (x : V) : Prop :=
  ∃ η A, IsOrd η ∧ x = opair η A ∧ A ∈ Fset η

theorem N.ord {α : V} (hα : IsOrd α) : N α :=
  ⟨∅, isOrd_empty, InL.ord (NCode ∅) hα⟩

theorem NPart.ord {η α : V} (hα : IsOrd α) : NPart η α :=
  InL.ord (NCode η) hα

theorem C_mem_N (η : V) (hη : IsOrd η) : N (C η) :=
  ⟨η, hη, inL_left (C η) (Fset η)⟩

theorem Fset_mem_N (η : V) (hη : IsOrd η) : N (Fset η) :=
  ⟨η, hη, inL_right (C η) (Fset η)⟩

/-- Sanity check: if a supercompact exists, then `C_η` is nonempty and belongs to `N`. -/
theorem C_mem_N_of_supercompact {η κ : V} (hη : IsOrd η) (hκ : IsSupercompact κ) :
    N (C η) ∧ ∃ S, S ∈ C η :=
  ⟨C_mem_N η hη, C_nonempty_of_supercompact hη hκ⟩

end BerkeleyCanonical
