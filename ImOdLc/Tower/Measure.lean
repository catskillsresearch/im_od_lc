module

public import ImOdLc.Tower.Basic

/-!
# Supercompactness measures on `P_δ(X)`

The fine normal `δ`-complete ultrafilter `U` on `P_δ(V_Θ)` fixed in Poveda's Notation 2.3.
-/

@[expose] public section

universe u v

open Order Cardinal

namespace ImOdLc.Tower

noncomputable section


/-- A `δ`-complete fine normal measure whose points are subsets of `X` of size `< δ`. -/
structure Measure (δ : Cardinal.{u}) (X : ZFSet.{u}) where
  I : Type u
  pt : I → ZFSet.{u}
  U : Ultrafilter I
  complete : IsCompleteFilter δ (U : Filter I)
  sub : ∀ i, pt i ⊆ X
  small : ∀ i, (pt i).card < δ
  fine : ∀ x ∈ X, ∀ᶠ i in U, x ∈ pt i
  press : ∀ f : I → ZFSet.{u}, (∀ᶠ i in U, f i ∈ pt i) → ∃ x ∈ X, ∀ᶠ i in U, f i = x

namespace Measure
variable {δ : Cardinal.{u}} {X : ZFSet.{u}} (U : Measure δ X)

theorem inter {ι : Type u} (hι : #ι < δ) {P : ι → U.I → Prop} (h : ∀ j, ∀ᶠ i in U.U, P j i) :
    ∀ᶠ i in U.U, ∀ j, P j i := by
  have := ultrafilter_iInter_mem U.complete hι (fun j => {i | P j i}) h
  exact Filter.mem_of_superset this fun i hi j => Set.mem_iInter.1 hi j

/-- All elements of a small set lie in almost every point. -/
theorem covers {ι : Type u} (hι : #ι < δ) (f : ι → ZFSet.{u}) (hf : ∀ j, f j ∈ X) :
    ∀ᶠ i in U.U, ∀ j, f j ∈ U.pt i := U.inter hι fun j => U.fine _ (hf j)

/-- A function into a small ground set is almost constant. -/
theorem const {ι : Type u} (hι : #ι < δ) (g : ι → ZFSet.{u}) (f : U.I → ZFSet.{u})
    (h : ∀ᶠ i in U.U, ∃ j, g j = f i) : ∃ x, (∃ j, g j = x) ∧ ∀ᶠ i in U.U, f i = x := by
  by_contra hn
  have := U.inter hι (P := fun j i => f i ≠ g j) fun j =>
    Ultrafilter.eventually_not.2 fun e => hn ⟨g j, ⟨j, rfl⟩, e⟩
  obtain ⟨i, ⟨j, hj⟩, hne⟩ := (h.and this).exists
  exact hne j hj.symm

end Measure

theorem card_range_le {α : Type u} (f : α → ZFSet.{u}) : (ZFSet.range f).card ≤ #α :=
  Cardinal.lift_le.1 (ZFSet.lift_card_range_le.{u, u} (f := f))

/-- Every supercompact `δ` carries a measure on `P_δ(X)` for each nonempty `X`. -/
theorem exists_measure {δ : Cardinal.{u}} (h : IsSupercompact δ) {X : ZFSet.{u}}
    (hX : ∃ x, x ∈ X) : Nonempty (Measure δ X) := by
  obtain ⟨U, hc, hf, hn⟩ := h.supercompact (max δ X.card) (le_max_left _ _)
  obtain ⟨e⟩ : Nonempty (Shrink.{u} X ↪ CardinalType (max δ X.card)) := by
    rw [← Cardinal.le_def, card_cardinalType]; exact le_max_right _ _
  obtain ⟨x0, hx0⟩ := hX
  have : Nonempty (Shrink.{u} X) := ⟨equivShrink X ⟨x0, hx0⟩⟩
  have : Nonempty (CardinalType (max δ X.card)) := ⟨e (Classical.arbitrary _)⟩
  let val : Shrink.{u} X → ZFSet.{u} := fun a => ((equivShrink X).symm a).1
  let inv := Function.invFun e
  have inj : Function.Injective val := fun a b h =>
    (equivShrink X).symm.injective (Subtype.ext h)
  let pt := fun (s : SmallSubsets δ (CardinalType (max δ X.card))) =>
    ZFSet.range fun c : s.1 => val (inv c.1)
  have mem : ∀ s y, y ∈ pt s ↔ ∃ c ∈ s.1, val (inv c) = y := fun s y => by simp [pt]
  refine ⟨⟨_, pt, U, hc, fun s y hy => ?_, fun s => ?_, fun y hy => ?_, fun f hf' => ?_⟩⟩
  · obtain ⟨c, _, rfl⟩ := (mem s y).1 hy; exact ((equivShrink X).symm _).2
  · exact (card_range_le _).trans_lt s.2
  · refine Filter.mem_of_superset (hf (e (equivShrink X ⟨y, hy⟩))) fun s hs => (mem s y).2 ⟨_, hs, ?_⟩
    simp [val, inv, Function.leftInverse_invFun e.injective _]
  · obtain ⟨c, hc'⟩ := hn (fun s => Classical.epsilon fun c => c ∈ s.1 ∧ val (inv c) = f s)
      (Filter.mem_of_superset hf' fun s hs =>
        (Classical.epsilon_spec (p := fun c => c ∈ s.1 ∧ val (inv c) = f s) ((mem s _).1 hs)).1)
    refine ⟨val (inv c), ((equivShrink X).symm _).2, ?_⟩
    filter_upwards [hf', Filter.eventually_mem_set.2 hc'] with s hs (hcs : _ = c)
    rw [← hcs]
    exact ((Classical.epsilon_spec (p := fun c => c ∈ s.1 ∧ val (inv c) = f s) ((mem s _).1 hs)).2).symm

end

end ImOdLc.Tower
