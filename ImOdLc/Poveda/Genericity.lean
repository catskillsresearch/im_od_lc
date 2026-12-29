module

public import ImOdLc.Poveda.Capturing

/-!
# The induced generic filter

Corollary 2.13 and Lemmas 2.14 and 2.15 of Poveda (2026), read in the forcing semantics over
`V`. Membership of `x` in the generic structure `𝒳` and membership of `b` in the induced
filter `G` are Boolean values of the poset of models. We work with the uncollapsed
structure: `b ∈ G` means that `b` lies in `𝒳` and `𝒳` captures `b`. By Claim 2.15.1 this is
the same filter as Poveda's `G`, up to the collapse isomorphism.
-/

@[expose] public section

universe u v

open Order Cardinal

namespace ImOdLc.Poveda

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

/-- General form of Lemma 2.12, valid for any bound `μ ≤ δ` on the size of models. -/
theorem covering_gen {δ : Cardinal.{u}} {Z : ZFSet.{u}} (U : Measure δ Z)
    (hδ : IsStronglyInaccessible δ) (E : Exp.{u}) (S : Str.{u}) (hF : S.F = E.ops) (hθS : S.θ = E.θ)
    (hδS : S.δ = δ.ord) (hμ : S.μ ≤ δ) (hq : E.quote 0 = umean U)
    (hθ : δ.ord ≤ E.θ) (hZ : Z ∈ (V E.θ : ZFSet.{u})) {x : ZFSet.{u}} (hx : x ∈ Z) :
    S.poset.Dense (Covers δ Z x) := by
  intro a
  obtain ⟨hc, hs0, hX⟩ := Str.isMod a
  have hs := hs0.trans_le hμ
  obtain ⟨i, h1, h2⟩ := ((U.fine x hx).and
    (ae_trace U hδ E hq hθ (hF ▸ hX) hs (dlt_lt hδ hs))).exists
  have hS : (Str.val a : Set ZFSet.{u}) ∪ {U.pt i} ⊆ (V S.θ : ZFSet.{u}) :=
    Set.union_subset hc (Set.singleton_subset_iff.2 (hθS ▸ V_subset_of_mem (U.sub i) hZ))
  have hm := S.isMod_H hS (SizeLt.union S.reg (sizeLt_coe.2 hs0) (sizeLt_single S.reg _))
  refine ⟨Str.mk' hm, ?_, U.pt i, ?_, ZFSet.mem_sep.2 ⟨ZFSet.mem_powerset.2 (U.sub i), U.small i⟩, h1⟩
  · rw [Str.le_iff, Str.val_mk', hδS]
    exact EndExt.mk' (fun _ m => (S.mem_H hS).2 (sub_hull _ _ (Or.inl m)))
      fun y hy => h2 y (hF ▸ (S.mem_H hS).1 hy)
  · rw [Str.val_mk']
    exact (S.mem_H hS).2 (sub_hull _ _ (Or.inr rfl))

/-- The least ordinal bounding `y ∩ δ`. -/
def obound (δ : Ordinal.{u}) (y : ZFSet.{u}) : ZFSet.{u} := (dlt δ y).toZFSet

theorem dlt_ge_of_mem {δ α : Ordinal.{u}} {y : ZFSet.{u}} (h : α.toZFSet ∈ y) (hα : α < δ) :
    α ≤ dlt δ y := by
  by_contra hn
  have : (dlt δ y).toZFSet ∈ V (dlt δ y) := mem_dlt.2 ⟨α.toZFSet, h,
    Ordinal.toZFSet_mem_toZFSet_iff.2 hα, by rw [Ordinal.rank_toZFSet, Ordinal.rank_toZFSet]; exact not_le.1 hn⟩
  exact lt_irrefl _ (toZFSet_mem_V_iff.1 this)
/-- A setup in which Lemma 2.12 applies to `V_Θ`. -/
structure Cov (k : Kind) (δ : Cardinal.{u}) extends Setup k δ where
  Θ : Ordinal.{u}
  VΘ : Measure δ (V Θ)
  quote : E.quote 0 = umean VΘ
  above : δ.ord < Θ
  below : Θ < E.θ
  /-- Submodels compute a bound for the ordinals of each small set they contain. -/
  bounds : ∀ X, S.IsMod X → ∀ y ∈ X, y ∈ small δ (V Θ) → obound δ.ord y ∈ X

namespace Cov
variable {k : Kind} {δ : Cardinal.{u}} (P : Cov k δ)

theorem cover {x : ZFSet.{u}} (hx : x ∈ V P.Θ) : P.S.poset.Dense (Covers δ (V P.Θ) x) :=
  covering_gen P.VΘ P.inacc P.E P.S P.hF P.hSθ P.hSδ (P.hSμ ▸ bound_le P.inacc k) P.quote
    P.tall.le (V_mem_V_iff.2 P.below) hx

theorem small_lt {y : ZFSet.{u}} (hy : y ∈ small δ (V P.Θ)) : dlt δ.ord y < δ.ord :=
  dlt_lt P.inacc (ZFSet.mem_sep.1 hy).2

/-- Corollary 2.13: `𝒳 ∩ δ` is unbounded in `δ`. -/
theorem unbounded {α : Ordinal.{u}} (hα : α < δ.ord) :
    P.S.poset.Dense fun c => ∃ β, α ≤ β ∧ β < δ.ord ∧ β.toZFSet ∈ Str.val c := by
  intro a
  obtain ⟨c, hc, y, y1, y2, y3⟩ := P.cover (toZFSet_mem_V_iff.2 (hα.trans P.above)) a
  exact ⟨c, hc, _, dlt_ge_of_mem y3 hα, P.small_lt y2, P.bounds _ (Str.isMod c) y y1 y2⟩
end Cov


/-- Value of "`x` belongs to the generic structure". -/
def InX (S : Str.{u}) (x : ZFSet.{u}) : S.poset.Val := fun c => x ∈ Str.val c

/-- Value of "`b` belongs to the induced generic filter `G`" (Lemma 2.15, Remark 2.16). -/
def InG (k : Kind) (S : Str.{u}) (b : ZFSet.{u}) : S.poset.Val :=
  fun c => b ∈ Str.val c ∧ Cond k S.δ b ∧ Cap (Str.val c) b

namespace Setup
variable {k : Kind} {δ : Cardinal.{u}} (P : Setup k δ)

theorem inX_open (x : ZFSet.{u}) : P.S.poset.IsOpen (InX P.S x) := fun _ _ h l => P.mem_stays l h

theorem inG_open (b : ZFSet.{u}) : P.S.poset.IsOpen (InG k P.S b) := fun _ _ ⟨h, c, d⟩ l =>
  ⟨P.mem_stays l h, c, P.cap_stays' l h (P.hSδ ▸ c.1) d⟩

/-- Value of membership in `G` as a regular value. -/
def gval (b : ZFSet.{u}) : P.S.poset.Val := reg (InG k P.S b)

theorem cond_of {b : ZFSet.{u}} {c} (h : InG k P.S b c) : Cond k δ.ord b := P.hSδ ▸ h.2.1


end Setup

/-- A chosen function avoiding `a` on `Z`. -/
def avoid (Z a : ZFSet.{u}) : List ZFSet.{u} → ZFSet.{u} :=
  @Classical.epsilon _ ⟨fun _ => ∅⟩ fun g => OpOn Z g ∧ ¬ ∃ z ∈ a, Closed g z

theorem avoid_spec {Z a : ZFSet.{u}} (hs : a ⊆ ZFSet.powerset Z) (h : ¬ StationaryIn Z a) :
    OpOn Z (avoid Z a) ∧ ¬ ∃ z ∈ a, Closed (avoid Z a) z := by
  have : ∃ g, OpOn Z g ∧ ¬ ∃ z ∈ a, Closed g z := by
    by_contra c
    exact h ⟨hs, fun g hg => by_contra fun d => c ⟨g, hg, d⟩⟩
  exact Classical.epsilon_spec (p := fun g => OpOn Z g ∧ ¬ ∃ z ∈ a, Closed g z) this

theorem union_V {θ : Ordinal.{u}} {x y : ZFSet.{u}} (hx : x ∈ V θ) (hy : y ∈ V θ) :
    x ∪ y ∈ (V θ : ZFSet.{u}) := by
  rw [mem_V_iff, ZFSet.rank_union]; exact max_lt (mem_V_iff.1 hx) (mem_V_iff.1 hy)

/-- If the meet of two conditions is stationary then it is a common extension. -/
theorem meet_cond {k : Kind} {δ : Cardinal.{u}} (hδ : IsStronglyInaccessible δ) {a b : ZFSet.{u}}
    (ha : Cond k δ.ord a) (hb : Cond k δ.ord b) (h : StationaryIn (supp a ∪ supp b) (meet k a b)) :
    Cond k δ.ord (meet k a b) ∧ Le (meet k a b) a ∧ Le (meet k a b) b := by
  obtain ⟨x, hx⟩ := nonempty_of_supp ha.2.1.1
  obtain ⟨st, e⟩ := h.stat ⟨x, ZFSet.mem_union.2 (Or.inl hx)⟩
  exact ⟨⟨V_subset_of_mem ZFSet.sep_subset (limit_powerset_mem hδ.isLimitOrd
    (union_V (union_mem_V ha.1) (union_mem_V hb.1))), st, fun z hz => (mem_meet.1 hz).2.1⟩,
    ⟨fun _ m => by show _ ∈ ZFSet.sUnion _; rw [e]; exact ZFSet.mem_union.2 (Or.inl m),
      fun z hz => (mem_meet.1 hz).2.2.1⟩,
    ⟨fun _ m => by show _ ∈ ZFSet.sUnion _; rw [e]; exact ZFSet.mem_union.2 (Or.inr m),
      fun z hz => (mem_meet.1 hz).2.2.2⟩⟩

theorem sub_inter {x s t : ZFSet.{u}} (h : t ⊆ s) : (x ∩ s) ∩ t = x ∩ t := inter_inter_of_sub h

/-- Operation recognizing nonstationary meets of the form `a :: b :: l`. -/
def avoidOp (k : Kind) : Ops.{u} := fun _ l =>
  match l with
  | a :: b :: l => into (supp a ∪ supp b) (avoid (supp a ∪ supp b) (meet k a b) l)
  | _ => ∅

namespace Setup
variable {k : Kind} {δ : Cardinal.{u}} (P : Setup k δ)

theorem model_ok {X Z : ZFSet.{u}} (hX : P.S.IsMod X) : k.ok (X ∩ Z) := by
  have h := P.hSμ ▸ hX.2.1
  cases k
  · trivial
  · exact (ZFSet.card_mono (y := X) fun _ m => (ZFSet.mem_inter.1 m).1).trans_lt h

theorem inG_mk {c} {b : ZFSet.{u}} (h : b ∈ Str.val c) (hc : Cond k δ.ord b) (d : Cap (Str.val c) b) :
    InG k P.S b c := ⟨h, P.hSδ.symm ▸ hc, d⟩

/-- Claim 2.15.2, directedness: two captured conditions have their meet captured. -/
theorem claim_2_15_2_dir (rc : ∀ X, P.S.IsMod X → ∀ a ∈ X, ∀ b ∈ X, Cond k δ.ord a → Cond k δ.ord b →
      ∀ l, (∀ y ∈ l, y ∈ X ∧ y ∈ supp a ∪ supp b) → OpOn (supp a ∪ supp b) (avoid (supp a ∪ supp b) (meet k a b)) →
        avoid (supp a ∪ supp b) (meet k a b) l ∈ X)
    (mcl : ∀ X, P.S.IsMod X → ∀ a ∈ X, ∀ b ∈ X, Cond k δ.ord (meet k a b) → meet k a b ∈ X)
    {c} {a b : ZFSet.{u}} (ha : InG k P.S a c) (hb : InG k P.S b c) :
    InG k P.S (meet k a b) c ∧ Le (meet k a b) a ∧ Le (meet k a b) b := by
  have ca := P.cond_of ha
  have cb := P.cond_of hb
  let z := Str.val c ∩ (supp a ∪ supp b)
  have hz : z ∈ meet k a b := by
    refine mem_meet.2 ⟨fun _ m => (ZFSet.mem_inter.1 m).2, P.model_ok (Str.isMod c), ?_, ?_⟩
    · rw [sub_inter fun _ m => ZFSet.mem_union.2 (Or.inl m)]; exact ha.2.2
    · rw [sub_inter fun _ m => ZFSet.mem_union.2 (Or.inr m)]; exact hb.2.2
  have hs : StationaryIn (supp a ∪ supp b) (meet k a b) := by
    by_contra n
    obtain ⟨g1, g2⟩ := avoid_spec ZFSet.sep_subset n
    refine g2 ⟨z, hz, fun l hl => ?_⟩
    exact ZFSet.mem_inter.2 ⟨rc _ (Str.isMod c) a ha.1 b hb.1 ca cb l
      (fun y m => ZFSet.mem_inter.1 (hl y m)) g1, g1 l fun y m => (ZFSet.mem_inter.1 (hl y m)).2⟩
  obtain ⟨cm, la, lb⟩ := meet_cond P.inacc ca cb hs
  obtain ⟨x, hx⟩ := nonempty_of_supp ca.2.1.1
  obtain ⟨_, e⟩ := hs.stat ⟨x, ZFSet.mem_union.2 (Or.inl hx)⟩
  refine ⟨P.inG_mk (mcl _ (Str.isMod c) a ha.1 b hb.1 cm) cm ?_, la, lb⟩
  unfold Cap supp; rw [e]; exact hz

/-- Claim 2.15.2, upward closure inside the structure. -/
theorem claim_2_15_2_up {c} {a b : ZFSet.{u}} (ha : InG k P.S a c) (hb : b ∈ Str.val c)
    (cb : Cond k δ.ord b) (l : Le a b) : InG k P.S b c := by
  refine P.inG_mk hb cb ?_
  have := l.2 _ ha.2.2
  rwa [sub_inter l.1] at this

/-- Claim 2.15.3: every predense set in the structure meets `G`. -/
theorem claim_2_15_3 {c} {A : ZFSet.{u}} (hA : Predense k δ.ord A) (hX : A ∈ Str.val c) :
    ex (fun b : {b // b ∈ A} => P.gval b.1) c := fun d hd => by
  obtain ⟨e, he, b, b1, b2, b3⟩ := P.capturing hA (P.mem_stays hd hX)
  exact ⟨e, he, ⟨b, b2⟩, fun f hf => ⟨f, P.S.poset.refl f, P.inG_open b e f (P.inG_mk b1 (hA.1 b b2) b3) hf⟩⟩

end Setup

namespace Cov
variable {δ : Cardinal.{u}}

/-- Lemma 2.14 for the full tower: for every family of fewer than `δ` many ordinals below
`δ`, densely the model has an ordinal above each of them. Together with Corollary 2.13 and
the regularity of `δ`, this is the content of `δ̄ = δ`. -/
theorem lemma_2_14_full (P : Cov .full δ) {ι : Type u} (hι : #ι < δ) (α : ι → Ordinal.{u})
    (hα : ∀ i, α i < δ.ord) :
    P.S.poset.Dense fun c => ∀ i, ∃ β, α i ≤ β ∧ β < δ.ord ∧ β.toZFSet ∈ Str.val c :=
  have hdc : P.S.poset.DirectedClosed δ := by
    have := P.S.directedClosed; rwa [show P.S.μ = δ from P.hSμ] at this
  hdc.inter_dense hι _
    (fun i => P.unbounded (hα i)) fun _ _ _ ⟨β, h1, h2, h3⟩ l => ⟨β, h1, h2, P.mem_stays l h3⟩
/-- Lemma 2.14 for the countable tower: every proper initial segment of `𝒳 ∩ δ` is
countable and already determined by one condition, while `𝒳 ∩ δ` is unbounded in `δ`. -/
theorem lemma_2_14_countable (P : Cov .countable δ) {α : Ordinal.{u}} (hα : α < δ.ord) :
    P.S.poset.Dense fun c => (Str.val c ∩ α.toZFSet).card < ℵ₁ ∧
      ∀ d, P.S.poset.le d c → Str.val d ∩ α.toZFSet = Str.val c ∩ α.toZFSet := fun a => by
  obtain ⟨c, hc, β, h1, h2, h3⟩ := P.unbounded hα a
  refine ⟨c, hc, (ZFSet.card_mono (y := Str.val c) fun _ m => (ZFSet.mem_inter.1 m).1).trans_lt
    (P.size c), fun d hd => ZFSet.ext fun o => by
    simp only [ZFSet.mem_inter]
    refine ⟨fun ⟨m, ho⟩ => ⟨(P.hSδ ▸ Str.le_iff.1 hd : EndExt δ.ord _ _).back m ?_, ho⟩,
      fun ⟨m, ho⟩ => ⟨P.mem_stays hd m, ho⟩⟩
    have := (ZFSet.rank_lt_of_mem ho).trans_eq (Ordinal.rank_toZFSet α)
    exact mem_dlt.2 ⟨_, h3, Ordinal.toZFSet_mem_toZFSet_iff.2 h2, by
      rw [Ordinal.rank_toZFSet]; exact this.trans_le h1⟩⟩

end Cov

end

end ImOdLc.Poveda
