module

public import BerkeleyCanonical.Rank

/-!
# Canonical functions and canonical sets

Definition 2.1 of the Berkeley Inner Model Theory Group, *A canonical model of set theory*
(December 28, 2026). A function in `G_{<κ}` is `κ`-canonical when it is `≤_GH`-least among the
functions of the same Galvin–Hajnal rank. The rank is the internal rank in `(G_{<κ}, <_GH)`.

The ambient theory is ZFC, matching Section 2 of the paper.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace BerkeleyCanonical

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- Definition 2.1: `f` is `κ`-canonical. It belongs to `G_{<κ}` and is `≤_GH`-least among the
functions of the same Galvin–Hajnal rank. -/
def KCanonFn (κ X f : V) : Prop :=
  Below κ X f ∧
    ∀ Y g, Below κ Y g → SameGHRank κ X f Y g → GHLe X f Y g

/-- The preimage of a set of ordinals under a `G`-function. -/
noncomputable def preimage (X f S : V) : V :=
  sep (Pomega1 X) fun a => app f a ∈ S

theorem mem_preimage {X f S a : V} :
    a ∈ preimage X f S ↔ a ∈ Pomega1 X ∧ app f a ∈ S :=
  mem_sep (by prove_def)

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

/-- Membership in `C_η`, the class of canonical subsets of the ordinal `η`. The set
`C_η = {S ⊆ η | Canon S}` is formed by separation only after `Canon` is known to be first-order
definable. The present development records the class and does not apply `sep` to an unproved
definability claim. -/
def InC (η S : V) : Prop :=
  S ⊆ η ∧ Canon S

/-- The empty set of ordinals is `κ`-canonical for every `κ`: its preimage under any function is
empty, hence disjoint from every club. -/
theorem kcanon_empty (κ : V) : KCanon κ ∅ := by
  refine ⟨fun α hα => (notMem_empty α hα).elim, fun X f _ => .inr ?_⟩
  refine ⟨fun a ha => (mem_sdiff.1 ha).1, lam (fins X) fun _ => ∅,
    (isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact empty_mem_fins X, ?_⟩
  intro a ha _
  refine mem_sdiff.2 ⟨ha, fun h => ?_⟩
  exact notMem_empty _ (mem_preimage.1 h).2

/-- If a supercompact cardinal exists, then `∅` is a canonical subset of every ordinal `η`. -/
theorem empty_inC {η κ : V} (_hη : IsOrd η) (hκ : IsSupercompact κ) : InC η ∅ :=
  ⟨fun _ hz => (notMem_empty _ hz).elim, ⟨κ, hκ, kcanon_empty κ⟩⟩

end BerkeleyCanonical
