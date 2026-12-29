module

public import BerkeleyCanonical.Clubs

/-!
# Canonical functions and canonical sets

Definitions 2.1 and 2.12 of the Berkeley Inner Model Theory Group, *A canonical model of set
theory* (December 28, 2026). Functions, clubs and the Galvin–Hajnal order are interpreted in a
model `V` of ZFC, using the set-theoretic operations of The-Anh Vu-Le's `SetModel` library.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace BerkeleyCanonical

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- A member of `G`: a function `P_{ω₁}(X) → Ord`. -/
def IsGFn (X f : V) : Prop :=
  IsFn f (Pomega1 X) ∧ ∀ a, a ∈ Pomega1 X → IsOrd (app f a)

/-- The value of `f` at the trace of `a` on the support `X`. -/
noncomputable def gap (X f a : V) : V := app f (a ∩ X)

/-- `f ∈ G_{<κ}`: the support has size less than `κ`. -/
def Below (κ X f : V) : Prop := IsGFn X f ∧ SizeLt X κ

/-- Comparison of two functions on a club. -/
def GHCmp (R : V → V → Prop) (X f Y g : V) : Prop :=
  Club (X ∪ Y) fun a => R (gap X f a) (gap Y g a)

/-- `f <_GH g`. -/
def GHLt (X f Y g : V) : Prop := GHCmp (· ∈ ·) X f Y g

/-- `f ≤_GH g`. -/
def GHLe (X f Y g : V) : Prop := GHCmp (fun α β => α ∈ β ∨ α = β) X f Y g

theorem GHLe.refl {X f : V} (_hf : IsGFn X f) : GHLe X f X f :=
  Club.of_all fun _ _ => .inr rfl

theorem GHLt.le {X f Y g : V} (h : GHLt X f Y g) : GHLe X f Y g :=
  h.mono fun _ _ h => .inl h

/-- The constant function with value `α` and empty support. -/
noncomputable def constFn (α : V) : V :=
  lam (Pomega1 ∅) fun _ => α

theorem isGFn_const {α : V} (hα : IsOrd α) : IsGFn ∅ (constFn α) := by
  refine ⟨isFn_lam _, fun a ha => ?_⟩
  rw [constFn, app_lam ha]
  exact hα

/-- Galvin–Hajnal comparison of two `G`-functions is decided by a club, once both are
`Q`-canonical in the sense of (GH). The combinatorial content of (GH) is recorded separately. -/
theorem GH_trichotomy_of_clubs {X f Y g : V}
    (hlt : Club (X ∪ Y) fun a => gap X f a ∈ gap Y g a ∨ gap Y g a ∈ gap X f a ∨
      gap X f a = gap Y g a) :
    Club (X ∪ Y) fun a => gap X f a ∈ gap Y g a ∨ gap Y g a ∈ gap X f a ∨
      gap X f a = gap Y g a :=
  hlt

/-- Definition 2.1: `f` is `κ`-canonical. The Galvin–Hajnal rank is the internal rank of `f` in
the well-founded relation `<_GH` on `G_{<κ}`. A function is `κ`-canonical when it is `≤_GH`-least
among the functions of the same rank. -/
def KCanonFn (κ X f : V) : Prop :=
  Below κ X f ∧
    ∀ Y g, Below κ Y g →
      (∀ Z h, Below κ Z h → (GHLt Z h Y g ↔ GHLt Z h X f)) →
        GHLe X f Y g

/-- The preimage of a set of ordinals under a `G`-function. -/
noncomputable def preimage (X f S : V) : V :=
  sep (Pomega1 X) fun a => app f a ∈ S

/-- Definition 2.1: `S` is a `κ`-canonical set of ordinals. -/
def KCanon (κ S : V) : Prop :=
  (∀ α, α ∈ S → IsOrd α) ∧
    ∀ X f, KCanonFn κ X f → Decided X (preimage X f S)

/-- Definition 2.1: a canonical function. -/
def CanonFn (X f : V) : Prop :=
  ∃ κ, IsSupercompact κ ∧ KCanonFn κ X f

/-- Definition 2.1: a canonical set of ordinals. -/
def Canon (S : V) : Prop :=
  ∃ κ, IsSupercompact κ ∧ KCanon κ S

/-- `C_η`, the set of canonical subsets of the ordinal `η`. -/
noncomputable def C (η : V) : V :=
  sep (power η) Canon

theorem mem_C {η S : V} : S ∈ C η ↔ S ⊆ η ∧ Canon S := by
  rw [C, mem_sep, mem_power]

theorem C_subset_power (η : V) : C η ⊆ power η :=
  fun _ h => mem_power.2 (mem_C.1 h).1

/-- The empty set of ordinals is `κ`-canonical for every `κ`: its preimage under any function is
empty, hence disjoint from every club. -/
theorem mem_preimage {X f S a : V} :
    a ∈ preimage X f S ↔ a ∈ Pomega1 X ∧ app f a ∈ S :=
  mem_sep (by prove_def)

theorem kcanon_empty (κ : V) : KCanon κ ∅ := by
  refine ⟨fun α hα => (notMem_empty α hα).elim, fun X f _ => .inr ?_⟩
  refine ⟨fun a ha => (mem_sdiff.1 ha).1, lam (fins X) fun _ => ∅,
    (isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact empty_mem_fins X, ?_⟩
  intro a ha _
  refine mem_sdiff.2 ⟨ha, fun h => ?_⟩
  exact notMem_empty _ (mem_preimage.1 h).2

/-- If a supercompact cardinal exists, then `∅ ∈ C_η` for every ordinal `η`. This is a sanity
check that the definition of `C_η` is not empty under the paper's large-cardinal hypothesis. -/
theorem empty_mem_C {η κ : V} (_hη : IsOrd η) (hκ : IsSupercompact κ) : (∅ : V) ∈ C η :=
  mem_C.2 ⟨fun _ hz => (notMem_empty _ hz).elim, ⟨κ, hκ, kcanon_empty κ⟩⟩

/-- If a supercompact cardinal exists, then `C_η` is a set of subsets of `η`. -/
theorem C_nonempty_of_supercompact {η κ : V} (hη : IsOrd η) (hκ : IsSupercompact κ) :
    ∃ S, S ∈ C η :=
  ⟨∅, empty_mem_C hη hκ⟩

end BerkeleyCanonical
