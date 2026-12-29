module
public import ImOdLc.Berkeley.Clubs

/-!
# Canonical functions and canonical sets

Definitions 2.1 and 2.12 of the Berkeley paper.

The tower semantics uses `Tower.tower .countable δ`. A support of size less than `δ` outside
`V_δ` is recoded by an ordinal below `δ`. The collapsed value of a representative in the
generic ultrapower is defined by recursion on ordinals.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Berkeley

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

/-- A proper class of supercompact cardinals, the standing assumption of the paper. -/
abbrev ClassOfSC : Prop := IsProperClassOfCardinals (IsSupercompact : Cardinal.{u} → Prop)

/-- A member of `G`: a function `P_{ω₁}(X) → Ord`. -/
structure GFn where
  X : ZFSet.{u}
  val : ZFSet.{u} → Ordinal.{u}

namespace GFn

/-- The value at the trace of `a` on the support. -/
def ap (f : GFn.{u}) (a : ZFSet.{u}) : Ordinal.{u} := f.val (a ∩ f.X)

theorem ap_inter (f : GFn.{u}) {Y : ZFSet.{u}} (h : f.X ⊆ Y) (a : ZFSet.{u}) : f.ap (a ∩ Y) = f.ap a := by
  rw [ap, ap, inter_inter_of_sub h]

theorem ap_self (f : GFn.{u}) {a : ZFSet.{u}} (h : a ⊆ f.X) : f.ap a = f.val a := by rw [ap, inter_self' h]

/-- `f ∈ G_<κ`. -/
def Below (κ : Cardinal.{u}) (f : GFn.{u}) : Prop := f.X.card < κ

/-- `f ↾ P_{ω₁}(Y)`. -/
def restr (f : GFn.{u}) (Y : ZFSet.{u}) : GFn.{u} := ⟨Y, f.val⟩

/-- The constant function with value `α`. -/
def const (α : Ordinal.{u}) : GFn.{u} := ⟨∅, fun _ => α⟩

theorem sub_l (X Y : ZFSet.{u}) : X ⊆ X ∪ Y := fun _ m => ZFSet.mem_union.2 (Or.inl m)
theorem sub_r (X Y : ZFSet.{u}) : Y ⊆ X ∪ Y := fun _ m => ZFSet.mem_union.2 (Or.inr m)
theorem union_sub {X Y Z : ZFSet.{u}} (h : X ⊆ Z) (k : Y ⊆ Z) : X ∪ Y ⊆ Z :=
  fun _ m => (ZFSet.mem_union.1 m).elim (@h _) (@k _)

/-- Comparison of two functions on a club. -/
def Cmp (R : Ordinal.{u} → Ordinal.{u} → Prop) (f g : GFn.{u}) : Prop :=
  Club (f.X ∪ g.X) fun a => R (f.ap a) (g.ap a)

theorem Cmp.on {R : Ordinal.{u} → Ordinal.{u} → Prop} {f g : GFn.{u}} (h : Cmp R f g) {Z : ZFSet.{u}}
    (hf : f.X ⊆ Z) (hg : g.X ⊆ Z) : Club Z fun a => R (f.ap a) (g.ap a) :=
  (Club.lift (union_sub hf hg) h).mono fun a _ k => by rwa [ap_inter f (sub_l _ _), ap_inter g (sub_r _ _)] at k

theorem Cmp.of_on {R : Ordinal.{u} → Ordinal.{u} → Prop} {f g : GFn.{u}} {Z : ZFSet.{u}}
    (hf : f.X ⊆ Z) (hg : g.X ⊆ Z) (h : Club Z fun a => R (f.ap a) (g.ap a)) : Cmp R f g :=
  Club.proj (union_sub hf hg) (h.mono fun a _ k => by rwa [ap_inter f (sub_l _ _), ap_inter g (sub_r _ _)])

theorem Cmp.trans {R S T : Ordinal.{u} → Ordinal.{u} → Prop} {f g h : GFn.{u}} (a : Cmp R f g)
    (b : Cmp S g h) (t : ∀ x y z, R x y → S y z → T x z) : Cmp T f h :=
  have hf := sub_l (f.X ∪ h.X) g.X
  have hg := sub_r (f.X ∪ h.X) g.X
  Cmp.of_on (fun _ m => hf (sub_l _ _ m)) (fun _ m => hf (sub_r _ _ m))
    ((a.on (fun _ m => hf (sub_l _ _ m)) hg).imp (b.on hg fun _ m => hf (sub_r _ _ m))
      fun _ _ x y => t _ _ _ x y)

/-- `f <_GH g`. -/
abbrev lt : GFn.{u} → GFn.{u} → Prop := Cmp (· < ·)
/-- `f ≤_GH g`. -/
abbrev le : GFn.{u} → GFn.{u} → Prop := Cmp (· ≤ ·)

theorem le.refl (f : GFn.{u}) : le f f := Club.of_all fun _ _ => le_rfl
theorem le.trans {f g h : GFn.{u}} (a : le f g) (b : le g h) : le f h := Cmp.trans a b fun _ _ _ => le_trans
theorem lt.le {f g : GFn.{u}} (a : lt f g) : le f g := Club.mono a fun _ _ => le_of_lt
theorem lt_of_le_of_lt {f g h : GFn.{u}} (a : le f g) (b : lt g h) : lt f h :=
  Cmp.trans a b fun _ _ _ => _root_.lt_of_le_of_lt
theorem lt_of_lt_of_le {f g h : GFn.{u}} (a : lt f g) (b : le g h) : lt f h :=
  Cmp.trans a b fun _ _ _ => _root_.lt_of_lt_of_le
theorem not_lt_of_le {f g : GFn.{u}} (a : le f g) : ¬ lt g f := fun b =>
  let ⟨_, _, x, y⟩ := (Club.and a (b.on (sub_r _ _) (sub_l _ _))).exists; absurd y (not_lt.2 x)

/-- `<_GH` is well-founded. -/
theorem wf_lt : WellFounded (lt : GFn.{u} → GFn.{u} → Prop) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨s, hs⟩ => ?_⟩
  let Z : ZFSet.{u} := ZFSet.iUnion fun n : ULift.{u} ℕ => (s n.down).X
  have hZ : ∀ n, (s n).X ⊆ Z := fun n _ m => ZFSet.mem_iUnion.2 ⟨⟨n⟩, m⟩
  obtain ⟨a, _, ha⟩ := (Club.iInter fun n => (hs n).on (hZ (n+1)) (hZ n)).exists
  exact (wellFounded_iff_isEmpty_descending_chain.1 wellFounded_lt).false ⟨fun n => (s n).ap a, ha⟩

/-- `G_<κ`. -/
abbrev GLt (κ : Cardinal.{u}) := {f : GFn.{u} // f.Below κ}

theorem wf_ltK (κ : Cardinal.{u}) : WellFounded fun f g : GLt κ => lt f.1 g.1 :=
  InvImage.wf Subtype.val wf_lt

/-- The Galvin–Hajnal rank `‖f‖_κ`, computed in the next universe so that the supremum
over predecessors always exists. -/
def rank (κ : Cardinal.{u}) : GLt κ → Ordinal.{u+1} :=
  (wf_ltK κ).fix fun f ih => ⨆ g : {g : GLt κ // lt g.1 f.1}, ih g.1 g.2 + 1

theorem rank_le_iff {κ : Cardinal.{u}} {f : GLt κ} {o : Ordinal.{u+1}} :
    rank κ f ≤ o ↔ ∀ g : GLt κ, lt g.1 f.1 → rank κ g < o := by
  conv_lhs => rw [rank, WellFounded.fix_eq]
  rw [Ordinal.iSup_add_one_le_iff]
  exact ⟨fun h g k => h ⟨g, k⟩, fun h g => h g.1 g.2⟩

theorem rank_lt {κ : Cardinal.{u}} {f g : GLt κ} (h : lt f.1 g.1) : rank κ f < rank κ g :=
  rank_le_iff.1 le_rfl f h

theorem rank_mono {κ : Cardinal.{u}} {f g : GLt κ} (h : le f.1 g.1) : rank κ f ≤ rank κ g :=
  rank_le_iff.2 fun _ k => rank_lt (lt_of_lt_of_le k h)

end GFn

open GFn

/-- Definition 2.1: `f` is `κ`-canonical. -/
def KCanonFn (κ : Cardinal.{u}) (f : GFn.{u}) : Prop :=
  ∃ h : f.Below κ, ∀ g : GLt κ, rank κ g = rank κ ⟨f, h⟩ → le f g.1

/-- A set of ordinals, as a bounded class of ordinals. -/
abbrev OSet := Set Ordinal.{u}

/-- `S` is a set of ordinals. -/
def Bdd (S : OSet.{u}) : Prop := ∃ η, ∀ α ∈ S, α < η

/-- The set of ordinals as a `ZFSet`. -/
def OSet.toZF (S : OSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun x => x.rank ∈ S) (sInf {η | ∀ α ∈ S, α < η}).toZFSet

theorem mem_toZF {S : OSet.{u}} (h : Bdd S) {α : Ordinal.{u}} : α.toZFSet ∈ S.toZF ↔ α ∈ S := by
  rw [OSet.toZF, ZFSet.mem_sep, Ordinal.toZFSet_mem_toZFSet_iff, Ordinal.rank_toZFSet]
  exact ⟨And.right, fun m => ⟨(csInf_mem (s := {η | ∀ α ∈ S, α < η}) h) α m, m⟩⟩

/-- The preimage of `S` under `f` contains a club or is disjoint from one. -/
def DecidesUnder (S : OSet.{u}) (f : GFn.{u}) : Prop := Decided f.X fun a => f.val a ∈ S

/-- Definition 2.1: `S` is a `κ`-canonical set of ordinals. -/
def KCanon (κ : Cardinal.{u}) (S : OSet.{u}) : Prop := Bdd S ∧ ∀ f, KCanonFn κ f → DecidesUnder S f

/-- Definition 2.1: a canonical function. -/
def CanonFn (f : GFn.{u}) : Prop := ∃ κ, IsSupercompact κ ∧ KCanonFn κ f

/-- Definition 2.1: a canonical set. -/
def Canon (S : OSet.{u}) : Prop := ∃ κ, IsSupercompact κ ∧ KCanon κ S

/-- `C_η`, the canonical subsets of `η`. -/
def C (η : Ordinal.{u}) : ZFSet.{u} := ZFSet.sep (fun x => Canon {α | α.toZFSet ∈ x}) (ZFSet.powerset η.toZFSet)

/-! ## The tower reading -/

/-- The countable tower `Q_<δ`. -/
abbrev Q (δ : Cardinal.{u}) : Poset.{u} := tower .countable δ.ord

/-- A recoding of `X` into `V_δ`. -/
def code (δ : Cardinal.{u}) (X : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
  if X ∈ (V δ.ord : ZFSet.{u}) then id else
    let e : Shrink.{u} X ≃ CardinalType X.card :=
      Classical.choice (Cardinal.eq.1 (card_cardinalType X.card).symm)
    fun x => if h : x ∈ X then ((e (equivShrink X ⟨x, h⟩) : Ordinal.{u})).toZFSet else ∅

/-- The recoded support. -/
def codeX (δ : Cardinal.{u}) (X : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun x : X => code δ X x.1

/-- The value of `f` at a point of the tower. -/
def GFn.tap (δ : Cardinal.{u}) (f : GFn.{u}) (z : ZFSet.{u}) : Ordinal.{u} :=
  f.val (ZFSet.sep (fun x => code δ f.X x ∈ z) f.X)

/-- `c` covers the support of `f`. -/
def Covers {δ : Cardinal.{u}} (c : (Q δ).C) (f : GFn.{u}) : Prop :=
  f.Below δ ∧ codeX δ f.X ⊆ supp (Cond.get c)

/-- `c` forces `P` of the generic point. -/
def TForces {δ : Cardinal.{u}} (c : (Q δ).C) (P : ZFSet.{u} → Prop) : Prop :=
  Poveda.holds .countable δ.ord P c

/-- `c` forces `g < f`. -/
def TLt {δ : Cardinal.{u}} (c : (Q δ).C) (g f : GFn.{u}) : Prop :=
  Covers c g ∧ Covers c f ∧ TForces c fun z => g.tap δ z < f.tap δ z

/-- One step of the recursion computing collapsed values. -/
def valStep (δ : Cardinal.{u}) (ξ : Ordinal.{u}) (ih : ∀ η < ξ, GFn.{u} → (Q δ).Val)
    (f : GFn.{u}) : (Q δ).Val :=
  conj (reg fun c => Covers c f)
    (conj (all fun η : Set.Iio ξ => ex fun g => conj (reg fun c => TLt c g f) (ih η.1 η.2 g))
      (all fun g => imp (fun c => TLt c g f) (ex fun η : Set.Iio ξ => ih η.1 η.2 g)))

/-- The value of "the representative `f` collapses to the ordinal `ξ`". -/
def HasVal (δ : Cardinal.{u}) (f : GFn.{u}) (ξ : Ordinal.{u}) : (Q δ).Val :=
  (wellFounded_lt (α := Ordinal.{u})).fix (C := fun _ => GFn.{u} → (Q δ).Val)
    (fun ξ ih => valStep δ ξ ih) ξ f

/-- `ξ` is a possible value of `j(f)(j[X_f])`. -/
def Possible (δ : Cardinal.{u}) (f : GFn.{u}) (ξ : Ordinal.{u}) : Prop := ∃ c, HasVal δ f ξ c

/-- Definition 2.12: `f` represents `ξ` at `δ`. -/
def Represents (δ : Cardinal.{u}) (f : GFn.{u}) (ξ : Ordinal.{u}) : Prop :=
  f.Below δ ∧ Valid (HasVal δ f ξ)

/-- Definition 2.12: a `Q_<δ`-canonical function. -/
def QCanonFn (δ : Cardinal.{u}) (f : GFn.{u}) : Prop := ∃ ξ, Represents δ f ξ

/-- Definition 2.12: a hereditarily `Q_<δ`-canonical function. -/
def HeredQCanon (δ : Cardinal.{u}) (f : GFn.{u}) : Prop := ∀ Y ⊆ f.X, QCanonFn δ (f.restr Y)

/-- `j(α) = ξ` in every generic ultrapower by `Q_<δ`. -/
def JOrd (δ : Cardinal.{u}) (α ξ : Ordinal.{u}) : Prop := Represents δ (GFn.const α) ξ

/-- The value of "`ξ ∈ j(S)`". -/
def jMem (δ : Cardinal.{u}) (S : OSet.{u}) (ξ : Ordinal.{u}) : (Q δ).Val :=
  ex fun g => conj (HasVal δ g ξ) (reg fun c => TForces c fun z => g.tap δ z ∈ S)

/-- Definition 2.12: `T` is the canonical image of `S` at `δ`. -/
def CanonImage (δ : Cardinal.{u}) (S T : OSet.{u}) : Prop :=
  Bdd S ∧ ∀ ξ, Valid (iffV (jMem δ S ξ) (ofProp (ξ ∈ T)))

/-- Definition 2.12: a `Q_<δ`-canonical set. -/
def QCanon (δ : Cardinal.{u}) (S : OSet.{u}) : Prop := ∃ T, CanonImage δ S T

end

end ImOdLc.Berkeley
