module

public import ImOdLc.Tower.Generic

/-!
# Representing sets in the induced ultrapower

Lemma 2.17 of Poveda (2026), Claim 2.17.2. Representatives of `Ult(M, G)` are graphs
`f : b → M` lying in the generic structure, with `b ∈ G`. The factor map sends `f` to
`f(𝒳 ∩ ⋃ b)`. The atomic relations of the ultrapower, read as "the set where the relation
holds is in `G`", correspond under this map to equality and membership in `V`.
-/

@[expose] public section

universe u v

open Order Cardinal

namespace ImOdLc.Poveda

noncomputable section

open Tower Forcing Forcing.Poset
open Classical
/-- A representative stored as the pair of its domain condition and a graph. -/
def mkRep (b : ZFSet.{u}) (f : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} := ZFSet.pair b (graph b f)

abbrev rdom (r : ZFSet.{u}) : ZFSet.{u} := fst' r
abbrev rval (r z : ZFSet.{u}) : ZFSet.{u} := app (snd' r) (z ∩ supp (fst' r))

theorem rval_mk {b z : ZFSet.{u}} (f : ZFSet.{u} → ZFSet.{u}) (h : z ∩ supp b ∈ b) :
    rval (mkRep b f) z = f (z ∩ supp b) := by
  simp only [rval, mkRep, fst'_pair, snd'_pair]; exact app_graph f h

theorem rdom_mk (b : ZFSet.{u}) (f : ZFSet.{u} → ZFSet.{u}) : rdom (mkRep b f) = b := fst'_pair _ _

/-- `r` represents an element of `Ult(M, G)` at the condition with model `X`. -/
def IsRep (k : Kind) (δ : Ordinal.{u}) (M X r : ZFSet.{u}) : Prop :=
  r ∈ X ∧ rdom r ∈ X ∧ Cond k δ (rdom r) ∧ Cap X (rdom r) ∧ ∀ z ∈ rdom r, app (snd' r) z ∈ M

/-- The factor map `k_G`. -/
abbrev kG (X r : ZFSet.{u}) : ZFSet.{u} := rval r X

/-- The part of the meet of two domains on which a relation holds pointwise. -/
def relSet (k : Kind) (R : ZFSet.{u} → ZFSet.{u} → Prop) (r t : ZFSet.{u}) : ZFSet.{u} :=
  res (meet k (rdom r) (rdom t)) fun z => R (rval r z) (rval t z)


theorem kG_mem {k : Kind} {δ : Ordinal.{u}} {M X r : ZFSet.{u}} (h : IsRep k δ M X r) : kG X r ∈ M :=
  h.2.2.2.2 _ h.2.2.2.1

/-- Claim 2.17.2, preservation: the atomic relations `∈_G` and `=_G` of the induced
ultrapower hold exactly when they hold between the images under `k_G`. -/
theorem kG_rel (k : Kind) (R : ZFSet.{u} → ZFSet.{u} → Prop) {X r t : ZFSet.{u}}
    (hr : Cap X (rdom r)) (ht : Cap X (rdom t)) (ok : k.ok (X ∩ (supp (rdom r) ∪ supp (rdom t)))) :
    X ∩ (supp (rdom r) ∪ supp (rdom t)) ∈ relSet k R r t ↔ R (kG X r) (kG X t) := by
  let s := supp (rdom r) ∪ supp (rdom t)
  have e1 : (X ∩ s) ∩ supp (rdom r) = X ∩ supp (rdom r) :=
    inter_inter_of_sub fun _ m => ZFSet.mem_union.2 (Or.inl m)
  have e2 : (X ∩ s) ∩ supp (rdom t) = X ∩ supp (rdom t) :=
    inter_inter_of_sub fun _ m => ZFSet.mem_union.2 (Or.inr m)
  rw [relSet, ZFSet.mem_sep, mem_meet, rval, rval, e1, e2]
  exact ⟨fun h => h.2, fun h => ⟨⟨fun _ m => (ZFSet.mem_inter.1 m).2, ok, hr, ht⟩, h⟩⟩

/-! ## Order types -/


def oset (δ : Ordinal.{u}) (z : ZFSet.{u}) : Set Ordinal.{u} :=
  insert δ ({o | o.toZFSet ∈ z} ∪ Set.Ici δ)

theorem oset_unb (δ : Ordinal.{u}) (z : ZFSet.{u}) : ¬ BddAbove (oset δ z) := fun ⟨a, ha⟩ =>
  not_le.2 (lt_add_one (max a δ)) ((ha (a := max a δ + 1) (Or.inr (Or.inr ((le_max_right a δ).trans (le_self_add))))).trans (le_max_left _ _))

/-- The `i`-th ordinal of `z` (continued by ordinals `≥ δ` once `z` is exhausted). -/
def nth (δ : Ordinal.{u}) (z : ZFSet.{u}) (i : Ordinal.{u}) : Ordinal.{u} := Ordinal.enumOrd (oset δ z) i

theorem nth_mono (δ : Ordinal.{u}) (z : ZFSet.{u}) : StrictMono (nth δ z) :=
  Ordinal.enumOrd_strictMono (oset_unb δ z)

theorem nth_mem {δ i : Ordinal.{u}} {z : ZFSet.{u}} (h : nth δ z i < δ) : (nth δ z i).toZFSet ∈ z := by
  rcases (Ordinal.enumOrd_mem (oset_unb δ z) i : nth δ z i ∈ oset δ z) with e | m | m
  · exact absurd e h.ne
  · exact m
  · exact absurd m (not_le.2 h)

theorem nth_congr {δ o : Ordinal.{u}} {z w : ZFSet.{u}} (ho : o ≤ δ)
    (h : ∀ a < o, a.toZFSet ∈ z ↔ a.toZFSet ∈ w) (i : Ordinal.{u}) :
    (nth δ z i < o ∨ nth δ w i < o) → nth δ z i = nth δ w i := by
  have key : ∀ {z w : ZFSet.{u}}, (∀ a < o, a.toZFSet ∈ z → a.toZFSet ∈ w) →
      ∀ i, nth δ z i < o → nth δ w i ≤ nth δ z i := fun {z w} h i => by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro hi
      refine Ordinal.enumOrd_le_of_forall_lt (Or.inr (Or.inl (h _ hi (nth_mem (hi.trans_le ho)))))
        fun j hj => ?_
      have lt := nth_mono δ z hj
      exact (ih j hj (lt.trans hi)).trans_lt lt
  rintro (hi | hi)
  · have := key (fun a ha => (h a ha).1) i hi
    exact ((key (fun a ha => (h a ha).2) i (this.trans_lt hi)).antisymm this)
  · have := key (fun a ha => (h a ha).2) i hi
    exact this.antisymm (key (fun a ha => (h a ha).1) i (this.trans_lt hi))

/-- The order type of `z ∩ o`. -/
def otp (δ o : Ordinal.{u}) (z : ZFSet.{u}) : Ordinal.{u} := sInf {i | o ≤ nth δ z i}

theorem otp_nth (δ : Ordinal.{u}) (z : ZFSet.{u}) (i : Ordinal.{u}) : otp δ (nth δ z i) z = i :=
  le_antisymm (csInf_le' (le_refl (nth δ z i)))
    (le_csInf ⟨i, le_refl (nth δ z i)⟩ fun _ hj => (nth_mono δ z).le_iff_le.1 hj)

theorem nth_le_strict {δ : Ordinal.{u}} {z : ZFSet.{u}} {η : Ordinal.{u}}
    (f : Ordinal.{u} → Ordinal.{u}) (hf : ∀ i j, i < j → j ≤ η → f i < f j)
    (hm : ∀ i ≤ η, (f i).toZFSet ∈ z) : ∀ i ≤ η, nth δ z i ≤ f i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi
    exact Ordinal.enumOrd_le_of_forall_lt (Or.inr (Or.inl (hm i hi))) fun j hj =>
      (ih j hj (hj.le.trans hi)).trans_lt (hf j i hj hi)

theorem otp_congr {δ o : Ordinal.{u}} (ho : o ≤ δ) {z w : ZFSet.{u}}
    (h : ∀ a < o, a.toZFSet ∈ z ↔ a.toZFSet ∈ w) : otp δ o z = otp δ o w := by
  unfold otp; congr 1; ext i
  change o ≤ nth δ z i ↔ o ≤ nth δ w i
  rw [← not_lt, ← not_lt]
  constructor <;> intro n m
  · exact n (nth_congr ho h i (Or.inr m) ▸ m)
  · exact n (nth_congr ho h i (Or.inl m) ▸ m)

/-! ## Building a long increasing sequence of ordinals in one model -/

namespace Cov
variable {δ : Cardinal.{u}} (P : Cov .full δ)

/-- One extension adding an ordinal above `α`. -/
def up (c : P.S.poset.C) (α : Ordinal.{u}) : P.S.poset.C × Ordinal.{u} :=
  @Classical.epsilon _ ⟨(c, 0)⟩ fun q => P.S.poset.le q.1 c ∧ α ≤ q.2 ∧ q.2 < δ.ord ∧
    q.2.toZFSet ∈ Str.val q.1

theorem up_spec (c : P.S.poset.C) {α : Ordinal.{u}} (hα : α < δ.ord) :
    P.S.poset.le (P.up c α).1 c ∧ α ≤ (P.up c α).2 ∧ (P.up c α).2 < δ.ord ∧
      (P.up c α).2.toZFSet ∈ Str.val (P.up c α).1 := by
  obtain ⟨d, l, β, h⟩ := P.unbounded hα c
  exact @Classical.epsilon_spec (P.S.poset.C × Ordinal.{u}) (fun q => P.S.poset.le q.1 c ∧
    α ≤ q.2 ∧ q.2 < δ.ord ∧ q.2.toZFSet ∈ Str.val q.1) ⟨(d, β), l, h⟩

theorem closedF : P.S.poset.DirectedClosed δ := by
  have := P.S.directedClosed; rwa [show P.S.μ = δ from P.hSμ] at this


variable {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]

/-- Recursive step building a long increasing sequence of ordinals. -/
def seqStep (c : P.S.poset.C) (i : ι) (prev : ∀ j, j < i → P.S.poset.C × Ordinal.{u}) :
    P.S.poset.C × Ordinal.{u} :=
  P.up (lowerBound c (Set.range fun j : Set.Iio i => (prev j.1 j.2).1))
    (⨆ j : Set.Iio i, (prev j.1 j.2).2 + 1)

def seq (c : P.S.poset.C) : ι → P.S.poset.C × Ordinal.{u} := wellFounded_lt.fix (P.seqStep c)

theorem exists_seq (hι : #ι < δ) (c : P.S.poset.C) : ∃ d, P.S.poset.le d c ∧ ∃ f : ι → Ordinal.{u},
    StrictMono f ∧ ∀ i, f i < δ.ord ∧ (f i).toZFSet ∈ Str.val d := by
  let G := fun i : ι => P.S.poset.le (P.seq c i).1 c ∧ (P.seq c i).2 < δ.ord ∧
    (P.seq c i).2.toZFSet ∈ Str.val (P.seq c i).1 ∧
    ∀ j < i, (P.seq c j).2 < (P.seq c i).2 ∧ P.S.poset.le (P.seq c i).1 (P.seq c j).1
  have good : ∀ i, G i := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hs : #(Set.Iio i) < δ := (Cardinal.mk_subtype_le _).trans_lt hι
      obtain ⟨b1, b2⟩ := lowerBound_spec P.closedF c hs (fun j : Set.Iio i => (P.seq c j.1).1)
        (fun j => (ih j.1 j.2).1) fun j l => by
          rcases lt_trichotomy j.1 l.1 with h | h | h
          · exact Or.inr ((ih l.1 l.2).2.2.2 _ h).2
          · rw [h]; exact Or.inl (P.S.poset.refl _)
          · exact Or.inl ((ih j.1 j.2).2.2.2 _ h).2
      have hlt : (⨆ j : Set.Iio i, (P.seq c j.1).2 + 1) < δ.ord :=
        Ordinal.iSup_lt_of_lt_cof (by rwa [P.inacc.regular]) fun j =>
          P.inacc.isLimitOrd.2 _ (ih j.1 j.2).2.1
      obtain ⟨u1, u2, u3, u4⟩ := P.up_spec _ hlt
      have e : P.seq c i = P.seqStep c i fun j _ => P.seq c j := WellFounded.fix_eq _ _ _
      simp only [G]
      rw [e]
      exact ⟨P.S.poset.trans u1 b1, u3, u4, fun j hj =>
        ⟨(lt_add_one _).trans_le ((Ordinal.le_iSup (fun j : Set.Iio i => (P.seq c j.1).2 + 1) ⟨j, hj⟩).trans u2),
          P.S.poset.trans u1 (b2 ⟨j, hj⟩)⟩⟩
  obtain ⟨b1, b2⟩ := lowerBound_spec P.closedF c hι (fun i : ι => (P.seq c i).1)
    (fun i => (good i).1) fun j l => by
      rcases lt_trichotomy j l with h | h | h
      · exact Or.inr ((good l).2.2.2 _ h).2
      · exact Or.inl (h ▸ P.S.poset.refl _)
      · exact Or.inl ((good j).2.2.2 _ h).2
  exact ⟨_, b1, fun i => (P.seq c i).2, fun i j h => ((good j).2.2.2 i h).1,
    fun i => ⟨(good i).2.1, P.mem_stays (b2 i) (good i).2.2.1⟩⟩

end Cov



/-- Length of a canonical enumeration of `y`. -/
def len (y : ZFSet.{u}) : Ordinal.{u} := y.card.ord

theorem enum_equiv (y : ZFSet.{u}) : Nonempty ((len y).ToType ≃ El y) := Cardinal.eq.1 (by
  rw [Cardinal.mk_toType, len, Cardinal.card_ord,
    show #(El y) = #(Shrink.{u} ↥y) from Cardinal.mk_congr ⟨El.out, El.mk', fun _ => rfl, fun _ => rfl⟩]
  exact Eq.refl _)

/-- Canonical enumeration of `y`. -/
def enumY (y : ZFSet.{u}) (i : Ordinal.{u}) : ZFSet.{u} :=
  if h : i < len y then ((enum_equiv y).some (Ordinal.ToType.mk ⟨i, h⟩)).get else ∅

theorem enumY_surj {x y : ZFSet.{u}} (h : x ∈ y) : ∃ i < len y, enumY y i = x := by
  obtain ⟨⟨i, hi0⟩, e⟩ := Ordinal.ToType.mk.surjective ((enum_equiv y).some.symm (El.put h))
  have hi : i < len y := hi0
  refine ⟨i, hi, ?_⟩
  rw [enumY, dite_eq_left hi]; erw [e]; simp

/-- The trivial condition `P(o + 1)`. -/
def pdom (o : Ordinal.{u}) : ZFSet.{u} := ZFSet.powerset (o + 1).toZFSet

theorem supp_pdom (o : Ordinal.{u}) : supp (pdom o) = (o + 1).toZFSet :=
  ZFSet.ext fun _ => ⟨fun h => let ⟨_, hz, m⟩ := ZFSet.mem_sUnion.1 h; ZFSet.mem_powerset.1 hz m,
    fun m => ZFSet.mem_sUnion.2 ⟨_, ZFSet.mem_powerset.2 (fun _ n => n), m⟩⟩

theorem pdom_cond {δ o : Ordinal.{u}} (hδ : IsLimitOrd δ) (ho : o < δ) : Cond .full δ (pdom o) := by
  refine ⟨limit_powerset_mem hδ (toZFSet_mem_V_iff.2 (hδ.2 o ho)), ⟨fun e => ?_, ?_⟩, fun _ _ => trivial⟩
  · rw [show (pdom o).sUnion = _ from supp_pdom o] at e
    exact ZFSet.notMem_empty _ (e ▸ (Ordinal.toZFSet_mem_toZFSet_iff.2 (lt_add_one o)))
  · rw [show (pdom o).sUnion = _ from supp_pdom o]
    exact ⟨fun _ m => m, fun g hg => ⟨_, ZFSet.mem_powerset.2 fun _ m => m, hg⟩⟩

theorem pdom_cap (X : ZFSet.{u}) (o : Ordinal.{u}) : Cap X (pdom o) := by
  unfold Cap; rw [supp_pdom]; exact ZFSet.mem_powerset.2 fun _ m => (ZFSet.mem_inter.1 m).2


/-- Decoding function for the full tower (Claim 2.17.2): `z ↦ f(otp(z ∩ o))`, with default
value `x0`. -/
def decode (δ o : Ordinal.{u}) (y M x0 z : ZFSet.{u}) : ZFSet.{u} :=
  if otp δ o z < len y ∧ enumY y (otp δ o z) ∈ M then enumY y (otp δ o z) else x0

def orep (δ : Ordinal.{u}) (y o M x0 : ZFSet.{u}) : ZFSet.{u} :=
  mkRep (pdom o.rank) (decode δ o.rank y M x0)

namespace Cov
variable {δ : Cardinal.{u}} (P : Cov .full δ)

/-- Claim 2.17.2, surjectivity for the full tower: every `x ∈ M ⊆ V_Θ` is densely the image
under `k_G` of a representative in the model. `cl` says that submodels contain the decoding
function and its domain, as these are definable from `y`, `o` and `M`. -/
theorem kG_surj_full {M x x0 : ZFSet.{u}} (hM : M ⊆ V P.Θ) (hx : x ∈ M)
    (cl : ∀ X, P.S.IsMod X → M ∈ X → ∀ y ∈ X, y ∈ small δ (V P.Θ) → ∀ o : Ordinal.{u},
      o.toZFSet ∈ X → o < δ.ord → orep δ.ord y o.toZFSet M x0 ∈ X ∧ pdom o ∈ X)
    (hx0 : x0 ∈ M) {c : P.S.poset.C} (hc : M ∈ Str.val c) :
    ∃ d, P.S.poset.le d c ∧ ∃ r, IsRep .full δ.ord M (Str.val d) r ∧ kG (Str.val d) r = x := by
  obtain ⟨c1, l1, y, y1, y2, y3⟩ := P.cover (hM hx) c
  obtain ⟨i, hi, ei⟩ := enumY_surj y3
  have hyc : y.card < δ := (ZFSet.mem_sep.1 y2).2
  obtain ⟨d, l2, f, fm, fd⟩ := P.exists_seq (ι := (len y).ToType) (by rwa [Cardinal.mk_toType, len, Cardinal.card_ord]) c1
  let g := fun j => if h : j < len y then f (Ordinal.ToType.mk ⟨j, h⟩) else 0
  have gm : ∀ j (h : j < len y), g j = f (Ordinal.ToType.mk ⟨j, h⟩) := fun j h => dite_eq_left h
  let o := nth δ.ord (Str.val d) i
  have hgi : g i < δ.ord := by rw [gm i hi]; exact (fd _).1
  have ho : o < δ.ord := by
    refine (nth_le_strict (η := i) g (fun a b hab hb => ?_) (fun a ha => ?_) i le_rfl).trans_lt hgi
    · rw [gm a (hab.trans_le hb |>.trans hi), gm b (hb.trans_lt hi)]
      exact fm (Ordinal.ToType.mk.strictMono hab)
    · rw [gm a (ha.trans_lt hi)]; exact (fd _).2
  have od := nth_mem ho
  obtain ⟨r1, r2⟩ := cl _ (Str.isMod d) (P.mem_stays l2 (P.mem_stays l1 hc)) y (P.mem_stays l2 y1) y2 o od ho
  have eq : ∃ e : ∀ z, decode δ.ord o y M x0 z ∈ M, orep δ.ord y o.toZFSet M x0 =
      mkRep (pdom o) (decode δ.ord o y M x0) :=
    ⟨fun z => by unfold decode; split_ifs with h; exacts [h.2, hx0], by rw [orep, Ordinal.rank_toZFSet]⟩
  obtain ⟨dm, er⟩ := eq
  rw [er] at r1
  refine ⟨d, P.S.poset.trans l2 l1, _, ⟨r1, ?_⟩, ?_⟩
  · rw [rdom_mk]
    refine ⟨r2, pdom_cond P.inacc.isLimitOrd ho, pdom_cap _ _, fun z hz => ?_⟩
    rw [mkRep, snd'_pair, app_graph _ hz]; exact dm z
  · rw [kG, rval_mk _ (pdom_cap _ _)]
    have : otp δ.ord o (Str.val d ∩ supp (pdom o)) = i := by
      rw [otp_congr (w := Str.val d) ho.le fun a ha => ⟨fun m => (ZFSet.mem_inter.1 m).1, fun m =>
        ZFSet.mem_inter.2 ⟨m, by rw [supp_pdom]; exact Ordinal.toZFSet_mem_toZFSet_iff.2 (ha.trans (lt_add_one o))⟩⟩]
      exact otp_nth _ _ i
    rw [decode, this, ei, ite_eq_left ⟨hi, hx⟩]
end Cov

end

end ImOdLc.Poveda
