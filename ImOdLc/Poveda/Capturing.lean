module

public import ImOdLc.Poveda.Forcing

/-!
# Capturing antichains

Lemma 2.8 and Corollary 2.9 of Poveda (2026). The argument of Claim 2.8.1, which Poveda states
with a 2^δ-supercompactness embedding `k`, is carried out directly on the ultrapower side,
through the supercompactness measure on `P_δ(V_{δ+1})`. An element `x` of `V_{δ+1}` is reflected
at the point `s` as `x ∩ V_γ(s)`, and `k(x)` is reflected as `x` itself, so the steps
performed "inside `M̂`" take place at almost every point, in the actual `V`.
-/

@[expose] public section

universe u v

open Order Cardinal

namespace ImOdLc.Poveda

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

/-- `X` captures `b`. -/
def Cap (X b : ZFSet.{u}) : Prop := X ∩ supp b ∈ b

/-- `X` captures a member of `A`. -/
def CapA (X A : ZFSet.{u}) : Prop := ∃ b ∈ X, b ∈ A ∧ Cap X b

abbrev W (δ : Cardinal.{u}) : ZFSet.{u} := V (δ.ord + 1)

theorem sub_W {δ : Cardinal.{u}} {x : ZFSet.{u}} (h : x ∈ W δ) : x ⊆ V δ.ord :=
  ZFSet.mem_powerset.1 ((V_add_one δ.ord) ▸ h)

theorem mem_W {δ : Cardinal.{u}} {x : ZFSet.{u}} (h : x ⊆ V δ.ord) : x ∈ W δ := by
  show x ∈ (V (δ.ord + 1) : ZFSet.{u}); rw [V_add_one]; exact ZFSet.mem_powerset.2 h

theorem W_of {δ : Cardinal.{u}} {x : ZFSet.{u}} (h : x ∈ V δ.ord) : x ∈ W δ :=
  mem_W (V_transitive h)

theorem zero_W (δ : Cardinal.{u}) : (∅ : ZFSet.{u}) ∈ W δ := mem_W fun x h => (ZFSet.notMem_empty x h).elim

/-- Operations of the inner structure on `V_{δ+1}`: application of tables and tupling. -/
def inner (δ : Cardinal.{u}) : Ops.{u} :=
  fun n l => into (W δ) (if n = 0 then app (l.getD 0 ∅) (l.getD 1 ∅) else enc l)

theorem inner_mem (δ : Cardinal.{u}) n l : inner δ n l ∈ W δ := into_mem (zero_W δ)

/-- Size bound for witnesses of goodness. For the full tower no bound is imposed; a small
witness is extracted afterwards. -/
def Small (k : Kind) (N : ZFSet.{u}) : Prop := k.ok N

/-- `M` is good for `A` (proof of Lemma 2.8). -/
def Good (k : Kind) (δ : Cardinal.{u}) (A M : ZFSet.{u}) : Prop :=
  ∃ N ⊆ W δ, Small k N ∧ Cl (inner δ) N ∧ EndExt δ.ord N M ∧ CapA N A

theorem bound_reg {δ : Cardinal.{u}} (hδ : IsStronglyInaccessible δ) (k : Kind) : UncReg (Kind.bound k δ) :=
  match k with
  | .full => ⟨hδ.aleph0_lt, hδ.regular⟩
  | .countable => isReg_aleph_one

theorem bound_le {δ : Cardinal.{u}} (hδ : IsStronglyInaccessible δ) (k : Kind) : Kind.bound k δ ≤ δ := by
  cases k
  · exact le_rfl
  · exact Cardinal.aleph_one_le_iff.2 hδ.aleph0_lt

theorem sizeLt_le {κ μ : Cardinal.{u}} {S : Set ZFSet.{u}} (h : SizeLt κ S) (hle : κ ≤ μ) : SizeLt μ S :=
  lt_of_lt_of_le h (Cardinal.lift_le.2 hle)

/-- The set of bad models in `P_μ(V_{δ+1})`. -/
def Bad (k : Kind) (δ : Cardinal.{u}) (A : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun M => M.card < Kind.bound k δ ∧ Cl (inner δ) M ∧ ¬ Good k δ A M) (ZFSet.powerset (W δ))

/-! ## Helpers on measures -/

/-- Elements of a set, as a small type. -/
structure El (x : ZFSet.{u}) where
  mk' :: out : Shrink.{u} ↥x
def El.get {x : ZFSet.{u}} (e : El x) : ZFSet.{u} := ((equivShrink _).symm e.out).1
def El.put {x y : ZFSet.{u}} (h : y ∈ x) : El x := ⟨equivShrink _ ⟨y, h⟩⟩
theorem El.card_lt {x : ZFSet.{u}} {κ : Cardinal.{u}} (h : x.card < κ) : #(El x) < κ := by
  have : #(El x) = #(Shrink.{u} ↥x) := Cardinal.mk_congr ⟨El.out, El.mk', fun _ => rfl, fun _ => rfl⟩
  rwa [this]
@[simp] theorem El.get_put {x y : ZFSet.{u}} (h : y ∈ x) : (El.put h).get = y := by simp [El.get, El.put]
theorem El.mem {x : ZFSet.{u}} (e : El x) : e.get ∈ x := ((equivShrink _).symm e.out).2

/-- Image of a set under a function. -/
def img (f : ZFSet.{u} → ZFSet.{u}) (x : ZFSet.{u}) : ZFSet.{u} := ZFSet.range fun e : El x => f e.get
theorem mem_img {f : ZFSet.{u} → ZFSet.{u}} {x z : ZFSet.{u}} : z ∈ img f x ↔ ∃ y ∈ x, f y = z :=
  ZFSet.mem_range.trans ⟨fun ⟨e, h⟩ => ⟨_, e.mem, h⟩, fun ⟨_, hy, h⟩ => ⟨El.put hy, (El.get_put hy ▸ h :)⟩⟩
theorem card_img {f : ZFSet.{u} → ZFSet.{u}} (x : ZFSet.{u}) : (img f x).card ≤ x.card := (card_range_le _).trans (le_of_eq (Cardinal.mk_congr ⟨El.out, El.mk', fun _ => rfl, fun _ => rfl⟩))

/-- Choose an element. -/
def pick (P : ZFSet.{u} → Prop) : ZFSet.{u} := Classical.epsilon P
theorem pick_spec {P : ZFSet.{u} → Prop} (h : ∃ x, P x) : P (pick P) := Classical.epsilon_spec h

section
variable {δ : Cardinal.{u}} {Z : ZFSet.{u}} (U : Measure δ Z)

theorem ae_all {x : ZFSet.{u}} (hx : x.card < δ) {P : ZFSet.{u} → U.I → Prop}
    (h : ∀ y ∈ x, ∀ᶠ i in U.U, P y i) : ∀ᶠ i in U.U, ∀ y ∈ x, P y i :=
  (U.inter (El.card_lt hx) fun e => h _ e.mem).mono fun i hi y hy => by simpa using hi (El.put hy)

theorem ae_lists {x : ZFSet.{u}} (hδ : UncReg δ) (hx : x.card < δ) (P : List ZFSet.{u} → U.I → Prop)
    (h : ∀ l, (∀ y ∈ l, y ∈ x) → ∀ᶠ i in U.U, P l i) :
    ∀ᶠ i in U.U, ∀ l, (∀ y ∈ l, y ∈ x) → P l i :=
  (ae_terms U hδ hx (fun _ l i => P l i) fun _ => h).mono fun _ hi => hi .nil

theorem ae_const {x : ZFSet.{u}} (hx : x.card < δ) (f : U.I → ZFSet.{u})
    (h : ∀ᶠ i in U.U, f i ∈ x) : ∃ y ∈ x, ∀ᶠ i in U.U, f i = y :=
  let ⟨_, ⟨e, rfl⟩, he⟩ := U.const (El.card_lt hx) (El.get (x := x)) f (h.mono fun _ hi => ⟨El.put hi, El.get_put hi⟩)
  ⟨_, e.mem, he⟩

theorem ae_sub {x : ZFSet.{u}} (hx : x.card < δ) (hZ : x ⊆ Z) : ∀ᶠ i in U.U, x ⊆ U.pt i :=
  ae_all U hx fun _ hy => U.fine _ (hZ hy)

theorem ae_not {ι : Type u} {F : Ultrafilter ι} {P : ι → Prop} (h : ¬ ∀ᶠ i in F, P i) :
    ∀ᶠ i in F, ¬ P i := Ultrafilter.eventually_not.2 h
end

/-! ## Reflection below `δ` -/

/-- The largest stage contained in `s`. -/
def gam (δ : Cardinal.{u}) (s : ZFSet.{u}) : Ordinal.{u} :=
  (ZFSet.sep (fun x => (V (x.rank + 1) : ZFSet.{u}) ⊆ s) (V δ.ord)).rank

theorem mem_gam_sub {δ : Cardinal.{u}} {s x : ZFSet.{u}} (h : x ∈ V (gam δ s)) : x ∈ s := by
  rw [mem_V_iff, gam, ← not_le, ZFSet.rank_le_iff] at h
  push Not at h
  obtain ⟨y, hy, hle⟩ := h
  exact (ZFSet.mem_sep.1 hy).2 (mem_V_iff.2 (hle.trans_lt (lt_add_one _)))

theorem gam_le (δ : Cardinal.{u}) (s : ZFSet.{u}) : gam δ s ≤ δ.ord := rank_le_of_sub ZFSet.sep_subset

theorem lt_gam {δ : Cardinal.{u}} {s : ZFSet.{u}} {β : Ordinal.{u}} (hβ : β < δ.ord)
    (h : (V (β + 1) : ZFSet.{u}) ⊆ s) : β < gam δ s := by
  have : β.toZFSet ∈ ZFSet.sep (fun x => (V (x.rank + 1) : ZFSet.{u}) ⊆ s) (V δ.ord) :=
    ZFSet.mem_sep.2 ⟨toZFSet_mem_V_iff.2 hβ, by rwa [Ordinal.rank_toZFSet]⟩
  have h2 := ZFSet.rank_lt_of_mem this
  rwa [Ordinal.rank_toZFSet] at h2

section
variable {δ : Cardinal.{u}} (U : Measure δ (W δ))

/-- Reflection of an element of `V_{δ+1}` at a point of the measure. -/
def rf (i : U.I) (x : ZFSet.{u}) : ZFSet.{u} := x ∩ V (gam δ (U.pt i))

theorem rf_fix {i : U.I} {x : ZFSet.{u}} (h : x ∈ V (gam δ (U.pt i))) : rf U i x = x :=
  ZFSet.ext fun _ => ⟨fun m => (ZFSet.mem_inter.1 m).1,
    fun m => ZFSet.mem_inter.2 ⟨m, V_transitive h m⟩⟩

theorem gam_lt (hδ : IsStronglyInaccessible δ) (i : U.I) : gam δ (U.pt i) < δ.ord := by
  refine (gam_le δ _).lt_of_ne fun e => ?_
  have : (V δ.ord : ZFSet.{u}) ⊆ U.pt i := fun x hx => mem_gam_sub (e ▸ hx)
  have := (ZFSet.card_mono this).trans_lt (U.small i)
  rw [ZFSet.card_vonNeumann, ((isStronglyInaccessible_iff δ).1 hδ).preBeth_ord] at this
  exact lt_irrefl _ this

theorem ae_gam (hδ : IsStronglyInaccessible δ) {β : Ordinal.{u}} (hβ : β < δ.ord) :
    ∀ᶠ i in U.U, β < gam δ (U.pt i) := by
  have : (V (β + 1) : ZFSet.{u}) ∈ V δ.ord := V_mem_V_iff.2 (hδ.isLimitOrd.2 _ hβ)
  exact (ae_sub U (hδ.card_lt this) fun _ h => W_of (V_transitive this h)).mono fun _ h => lt_gam hβ h

/-- Almost everywhere the reflection is injective on the point. The reflection keeps
low elements fixed; this is the counterpart of `k` having critical point `δ`. -/
theorem ae_inj (hδ : IsStronglyInaccessible δ) :
    ∀ᶠ i in U.U, ∀ x ∈ U.pt i, ∀ y ∈ U.pt i, rf U i x = rf U i y → x = y := by
  by_contra hn
  let P := fun i (p : ZFSet.{u}) => p ∈ U.pt i ∧ ∃ y ∈ U.pt i, rf U i p = rf U i y ∧ p ≠ y
  have hP : ∀ᶠ i in U.U, P i (pick (P i)) := (ae_not hn).mono fun i hi => by
    push Not at hi; obtain ⟨x, hx, y, hy, e, ne⟩ := hi; exact pick_spec ⟨x, hx, y, hy, e, ne⟩
  obtain ⟨x, hx, ex⟩ := U.press _ (hP.mono fun _ h => h.1)
  let Q := fun i y => y ∈ U.pt i ∧ rf U i x = rf U i y ∧ x ≠ y
  have hQ : ∀ᶠ i in U.U, Q i (pick (Q i)) := (hP.and ex).mono fun i ⟨⟨_, h⟩, e⟩ => by
    rw [e] at h; exact pick_spec h
  obtain ⟨y, hy, ey⟩ := U.press _ (hQ.mono fun _ h => h.1)
  have hd : ∀ᶠ i in U.U, rf U i x = rf U i y ∧ x ≠ y := (hQ.and ey).mono fun i ⟨h, e⟩ => e ▸ h.2
  obtain ⟨_, _, ne⟩ := hd.exists
  obtain ⟨z, hz⟩ : ∃ z, ¬ (z ∈ x ↔ z ∈ y) := by
    by_contra h; push Not at h; exact ne (ZFSet.ext h)
  have hzd : z ∈ (V δ.ord : ZFSet.{u}) := by
    by_cases h : z ∈ x
    · exact sub_W hx h
    · exact sub_W hy (by tauto)
  obtain ⟨i, ⟨e, _⟩, g⟩ := (hd.and (ae_gam U hδ (mem_V_iff.1 hzd))).exists
  apply hz
  have hg := mem_V_iff.2 g
  have := (ZFSet.ext_iff.1 e z : z ∈ rf U i x ↔ _)
  simpa [rf, ZFSet.mem_inter, hg] using this

/-- Inverse of the reflection, the counterpart of `k ↾ V_{δ+1}`. -/
def unr (i : U.I) (r : ZFSet.{u}) : ZFSet.{u} :=
  if ∃ x ∈ U.pt i, rf U i x = r then pick (fun x => x ∈ U.pt i ∧ rf U i x = r) else ∅

theorem unr_mem (i : U.I) (r) : unr U i r ∈ W δ := by
  unfold unr; split_ifs with h
  · exact U.sub i (pick_spec h).1
  · exact zero_W δ

theorem unr_spec {i : U.I} {r} (h : r ∈ img (rf U i) (U.pt i)) :
    unr U i r ∈ U.pt i ∧ rf U i (unr U i r) = r := by
  have h' := mem_img.1 h
  rw [unr, ite_eq_left h']; exact pick_spec h'

/-- Models admissible for reflection at the point `i`. -/
def Fits (i : U.I) (M : ZFSet.{u}) : Prop := M ⊆ U.pt i ∧ dlt δ.ord M ≤ gam δ (U.pt i)

/-- The reflection of the set of bad models, representing it inside the ultrapower. -/
def refl (B : ZFSet.{u}) (i : U.I) : ZFSet.{u} :=
  img (img (rf U i)) (ZFSet.sep (Fits U i) B)


theorem mem_refl {B : ZFSet.{u}} {i : U.I} {m} :
    m ∈ refl U B i ↔ ∃ M ∈ B, Fits U i M ∧ img (rf U i) M = m := by
  simp only [refl, mem_img, ZFSet.mem_sep, and_assoc]

theorem ae_fits (hδ : IsStronglyInaccessible δ) {M : ZFSet.{u}} (hs : M.card < δ) (hM : M ⊆ W δ) :
    ∀ᶠ i in U.U, Fits U i M :=
  ((ae_sub U hs hM).and (ae_gam U hδ (dlt_lt hδ hs))).mono fun _ ⟨a, b⟩ => ⟨a, b.le⟩

/-- The set of bad models is a condition of `k(P_{<δ})` inside the ultrapower. -/
theorem ae_cond (hδ : IsStronglyInaccessible δ) {k : Kind} {A : ZFSet.{u}}
    (hB : StationaryIn (W δ) (Bad k δ A)) : ∀ᶠ i in U.U, Cond k δ.ord (refl U (Bad k δ A) i) ∧
      supp (refl U (Bad k δ A) i) = img (rf U i) (U.pt i) ∧ ∅ ∈ img (rf U i) (U.pt i) := by
  have hbad : ∀ M ∈ Bad k δ A, M.card < δ ∧ k.ok M := fun M hM => by
    have h := (ZFSet.mem_sep.1 hM).2.1
    refine ⟨h.trans_le (bound_le hδ k), ?_⟩
    cases k; exacts [trivial, h]
  have hsub : ∀ i, refl U (Bad k δ A) i ⊆ ZFSet.powerset (img (rf U i) (U.pt i)) := fun i m hm => by
    obtain ⟨M, _, ⟨f, _⟩, rfl⟩ := (mem_refl U).1 hm
    exact ZFSet.mem_powerset.2 fun _ h => let ⟨x, hx, e⟩ := mem_img.1 h; mem_img.2 ⟨x, f hx, e⟩
  have h0 : ∀ᶠ i in U.U, ∅ ∈ img (rf U i) (U.pt i) := (U.fine ∅ (zero_W δ)).mono fun i h =>
    mem_img.2 ⟨∅, h, ZFSet.ext fun z => ⟨fun m => (ZFSet.mem_inter.1 m).1,
      fun m => (ZFSet.notMem_empty z m).elim⟩⟩
  have hst : ∀ᶠ i in U.U, StationaryIn (img (rf U i) (U.pt i)) (refl U (Bad k δ A) i) := by
    by_contra hn
    let C := fun i (g : List ZFSet.{u} → ZFSet.{u}) => OpOn (img (rf U i) (U.pt i)) g ∧
      ¬ ∃ z ∈ refl U (Bad k δ A) i, Closed g z
    let g := fun i => @Classical.epsilon _ ⟨fun _ => ∅⟩ (C i)
    have hC : ∀ᶠ i in U.U, C i (g i) := (ae_not hn).mono fun i hi =>
      Classical.epsilon_spec (p := C i) (by
        by_contra c
        exact hi ⟨hsub i, fun g hg => by by_contra d; exact c ⟨g, hg, d⟩⟩)
    let G := fun (l : List ZFSet.{u}) => pick fun y => y ∈ W δ ∧ ∀ᶠ i in U.U, unr U i (g i (l.map (rf U i))) = y
    have val : ∀ l : List ZFSet.{u}, (∀ y ∈ l, y ∈ W δ) → ∀ᶠ i in U.U,
        (∀ y ∈ l.map (rf U i), y ∈ img (rf U i) (U.pt i)) ∧ C i (g i) := fun l hl => by
      have : ∀ᶠ i in U.U, ∀ y ∈ l, y ∈ U.pt i := by
        induction l with
        | nil => exact .of_forall fun _ => by simp
        | cons y l ih =>
          exact ((U.fine y (hl y (by simp))).and (ih fun z h => hl z (by simp [h]))).mono fun _ ⟨a, b⟩ => List.forall_mem_cons.2 ⟨a, b⟩
      exact (this.and hC).mono fun i ⟨a, b⟩ => ⟨fun _ h => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h; exact mem_img.2 ⟨y, a y hy, rfl⟩, b⟩
    have hG : ∀ l, (∀ y ∈ l, y ∈ W δ) → G l ∈ W δ ∧ ∀ᶠ i in U.U, unr U i (g i (l.map (rf U i))) = G l :=
      fun l hl => pick_spec (U.press _ ((val l hl).mono fun i ⟨a, b⟩ => (unr_spec U (b.1 _ a)).1))
    obtain ⟨M, hM, hc⟩ := hB.2 G fun l hl => (hG l hl).1
    have hMW : M ⊆ W δ := ZFSet.mem_powerset.1 (hB.1 hM)
    have hMW' : ∀ l : List ZFSet.{u}, (∀ y ∈ l, y ∈ M) → ∀ y ∈ l, y ∈ W δ := fun l h y hy => hMW (h y hy)
    have all := ae_lists U ⟨hδ.aleph0_lt, hδ.regular⟩ (hbad M hM).1
      (fun l i => ∃ y ∈ M, rf U i y = g i (l.map (rf U i))) fun l hl =>
      ((hG l (hMW' l hl)).2.and (val l (hMW' l hl))).mono fun i ⟨e, a, b⟩ =>
        ⟨G l, hc l hl, e ▸ (unr_spec U (b.1 _ a)).2⟩
    have lst : ∀ (i : U.I) (l : List ZFSet.{u}), (∀ z ∈ l, z ∈ img (rf U i) M) →
        ∃ l' : List ZFSet.{u}, (∀ y ∈ l', y ∈ M) ∧ l'.map (rf U i) = l := fun i l => by
      induction l with
      | nil => exact fun _ => ⟨[], by simp⟩
      | cons z l ih =>
        intro h
        obtain ⟨y, hy, rfl⟩ := mem_img.1 (h z (by simp))
        obtain ⟨l', a, rfl⟩ := ih fun w hw => h w (by simp [hw])
        exact ⟨y :: l', List.forall_mem_cons.2 ⟨hy, a⟩, rfl⟩
    obtain ⟨i, ⟨a, f⟩, c⟩ := ((all.and (ae_fits U hδ (hbad M hM).1 hMW)).and hC).exists
    refine c.2 ⟨_, (mem_refl U).2 ⟨M, hM, f, rfl⟩, fun l hl => ?_⟩
    obtain ⟨l', h', rfl⟩ := lst i l hl
    exact mem_img.2 (a l' h')
  refine ((hst.and h0).mono fun i ⟨s, z⟩ => ?_)
  obtain ⟨st, e⟩ := s.stat ⟨∅, z⟩
  refine ⟨⟨?_, st, fun m hm => ?_⟩, e, z⟩
  · have hR : img (rf U i) (U.pt i) ∈ (V δ.ord : ZFSet.{u}) := by
      refine V_subset_of_mem (y := V (gam δ (U.pt i) + 1)) (fun r hr => ?_)
        (V_mem_V_iff.2 (hδ.isLimitOrd.2 _ (gam_lt U hδ i)))
      obtain ⟨x, _, rfl⟩ := mem_img.1 hr
      exact sub_mem_V (lt_add_one _) fun _ h => (ZFSet.mem_inter.1 h).2
    exact V_subset_of_mem (hsub i) (limit_powerset_mem hδ.isLimitOrd hR)
  · obtain ⟨M, hM, _, rfl⟩ := (mem_refl U).1 hm
    have := (hbad M hM).2
    cases k; exacts [trivial, (card_img M).trans_lt this]

/-- Inside the ultrapower: no reflected bad model exists. The witness is the hull of a
point of a common extension under the inner operations, enlarged by `b` and by the
counterpart of `k ↾ V_{δ+1}`. -/
theorem not_both {k : Kind} {A : ZFSet.{u}} (hA : Predense k δ.ord A) {i : U.I}
    (inj : ∀ x ∈ U.pt i, ∀ y ∈ U.pt i, rf U i x = rf U i y → x = y)
    (hc : Cond k δ.ord (refl U (Bad k δ A) i)) (he : supp (refl U (Bad k δ A) i) = img (rf U i) (U.pt i)) :
    False := by
  obtain ⟨b, hb, c, hcc, ca, cb⟩ := hA.2 _ hc
  let F : Ops.{u} := both (inner δ) fun n l => if n = 0 then b else unr U i (l.getD 0 ∅)
  have hbw : b ∈ W δ := W_of (hA.1 b hb).1
  have hF : ∀ n l, F n l ∈ W δ := both_mem (inner_mem δ) fun n l => by
    split_ifs; exacts [hbw, unr_mem U i _]
  obtain ⟨z, hz, tr⟩ := hcc.2.1.lift F
  have hzw : (z : Set ZFSet.{u}) ⊆ (W δ : ZFSet.{u}) := fun _ h => W_of (V_transitive (union_mem_V hcc.1) (subset_supp hz h))
  have hhw : hull F z ⊆ (W δ : ZFSet.{u}) := hull_le hzw fun n l _ => hF n l
  let N := reify (W δ) (hull F z)
  have hN : (N : Set ZFSet.{u}) = hull F z := coe_reify hhw
  have mN : ∀ x, x ∈ N ↔ x ∈ hull F z := fun x => by rw [← hN]; rfl
  have clN : Cl F N := hN ▸ cl_hull F _
  have trN : ∀ x ∈ N, x ∈ supp c → x ∈ z := fun x a => tr x ((mN x).1 a)
  obtain ⟨M, hM, ⟨f, g⟩, em⟩ := (mem_refl U).1 (ca.2 z hz)
  rw [he] at em
  have low : ∀ x ∈ z, x ∈ img (rf U i) (U.pt i) → ∃ y ∈ M, rf U i y = x := fun x a d =>
    mem_img.1 (em ▸ ZFSet.mem_inter.2 ⟨a, d⟩)
  have zN : ∀ x ∈ z, x ∈ N := fun x a => (mN x).2 (sub_hull _ _ a)
  refine (ZFSet.mem_sep.1 hM).2.2.2 ⟨N, ZFSet.sep_subset, Kind.ok_hull (hcc.2.2 z hz) F, cl_left clN,
    EndExt.mk' ?_ ?_, b, ?_, hb, ?_⟩
  · intro x hx
    have : rf U i x ∈ z := (ZFSet.mem_inter.1 (show rf U i x ∈ z ∩ img (rf U i) (U.pt i) from
      em ▸ mem_img.2 ⟨x, hx, rfl⟩)).1
    have := cl_right clN 1 [rf U i x] (by simpa using zN _ this)
    obtain ⟨u1, u2⟩ := unr_spec U (mem_img.2 ⟨x, f hx, rfl⟩)
    change unr U i (rf U i x) ∈ (N : Set ZFSet.{u}) at this
    rwa [inj _ u1 x (f hx) u2] at this
  · intro y hy hd
    have hg : y ∈ V (gam δ (U.pt i)) := V_mono g hd
    have hy' := mem_gam_sub hg
    have hR : y ∈ img (rf U i) (U.pt i) := mem_img.2 ⟨y, hy', rf_fix U hg⟩
    obtain ⟨x, hx, ex⟩ := low y (trN y hy (ca.1 (he ▸ hR))) hR
    rwa [inj x (f hx) y hy' (ex.trans (rf_fix U hg).symm)] at hx
  · exact cl_right clN 0 [] (by simp)
  · have : N ∩ supp b = z ∩ supp b := ZFSet.ext fun x => by
      simp only [ZFSet.mem_inter]
      exact ⟨fun ⟨a, d⟩ => ⟨trN x a (cb.1 d), d⟩, fun ⟨a, d⟩ => ⟨zN x a, d⟩⟩
    rw [Cap, this]; exact cb.2 z hz

/-- Claim 2.8.1: the bad models are nonstationary in `P(V_{δ+1})`, i.e. a club of models
are good. -/
theorem claim_2_8_1 (U : Measure δ (W δ)) (hδ : IsStronglyInaccessible δ) {k : Kind} {A : ZFSet.{u}} (hA : Predense k δ.ord A) :
    ¬ StationaryIn (W δ) (Bad k δ A) := fun hB => by
  obtain ⟨_, ⟨⟨c, e, _⟩, inj⟩⟩ := ((ae_cond U hδ hB).and (ae_inj U hδ)).exists
  exact not_both U hA inj c e

end
/-- A club function whose closure points are good for `A`. -/
def club (k : Kind) (δ : Cardinal.{u}) (A : ZFSet.{u}) : List ZFSet.{u} → ZFSet.{u} :=
  @Classical.epsilon _ ⟨fun _ => ∅⟩ fun g => OpOn (W δ) g ∧ ¬ ∃ z ∈ Bad k δ A, Closed g z


def IsClub (k : Kind) (δ : Cardinal.{u}) (A : ZFSet.{u}) (g : List ZFSet.{u} → ZFSet.{u}) : Prop :=
  OpOn (W δ) g ∧ ¬ ∃ z ∈ Bad k δ A, Closed g z

/-- The operation making the outer structure close under a club of good models for each
`A` in a submodel, at arguments of the form `A :: l`. -/
def clubOp (k : Kind) (δ : Cardinal.{u}) : Ops.{u} := fun _ l =>
  match l with
  | [] => ∅
  | A :: l => into (W δ) (club k δ A l)

theorem good_of_cl {k : Kind} {δ : Cardinal.{u}} (U : Measure δ (W δ)) (hδ : IsStronglyInaccessible δ)
    {A X : ZFSet.{u}} (hA : Predense k δ.ord A) (hAX : A ∈ X) (hs : X.card < Kind.bound k δ)
    (hc : Cl (clubOp k δ) X) (hin : ∀ n l, (∀ y ∈ l, y ∈ X) → inner δ n l ∈ X) :
    Good k δ A (X ∩ W δ) := by
  have ex : ∃ g, IsClub k δ A g := by
    by_contra c
    exact claim_2_8_1 U hδ hA ⟨ZFSet.sep_subset, fun g hg => by_contra fun d => c ⟨g, hg, d⟩⟩
  obtain ⟨g1, g2⟩ : IsClub k δ A (club k δ A) := Classical.epsilon_spec ex
  by_contra ng
  refine g2 ⟨X ∩ W δ, ZFSet.mem_sep.2 ⟨ZFSet.mem_powerset.2 fun _ h => (ZFSet.mem_inter.1 h).2,
    (ZFSet.card_mono (y := X) fun _ h => (ZFSet.mem_inter.1 h).1).trans_lt hs,
    fun n l hl => ZFSet.mem_inter.2 ⟨hin n l fun y h => (ZFSet.mem_inter.1 (hl y h)).1, inner_mem δ n l⟩,
    ng⟩, fun l hl => ?_⟩
  have hl' : ∀ y ∈ l, y ∈ W δ := fun y h => (ZFSet.mem_inter.1 (hl y h)).2
  have := hc 0 (A :: l) (List.forall_mem_cons.2 ⟨hAX, fun y h => (ZFSet.mem_inter.1 (hl y h)).1⟩)
  change into (W δ) (club k δ A l) ∈ (X : Set ZFSet.{u}) at this
  rw [into_eq (g1 l hl')] at this
  exact ZFSet.mem_inter.2 ⟨this, g1 l hl'⟩

theorem inner_app {δ : Cardinal.{u}} {N : Set ZFSet.{u}} (hN : Cl (inner δ) N) {g u : ZFSet.{u}}
    (hg : g ∈ N) (hu : u ∈ N) (h : app g u ∈ W δ) : app g u ∈ N := by
  have := hN 0 [g, u] (by simp [hg, hu])
  change into (W δ) (app g u) ∈ N at this
  rwa [into_eq h] at this

theorem inner_enc {δ : Cardinal.{u}} {N : Set ZFSet.{u}} (hN : Cl (inner δ) N) {r : List ZFSet.{u}}
    (hr : ∀ y ∈ r, y ∈ N) (h : enc r ∈ W δ) : enc r ∈ N := by
  have := hN 1 r hr
  change into (W δ) (enc r) ∈ N at this
  rwa [into_eq h] at this


/-- Claim 2.8.2, in the form used for both towers: if `N` contains the tables of `X` below
`δ`, then adjoining generators from `N ∩ V_δ` to `X` adds nothing in `V_δ` outside `N`. -/
theorem claim_2_8_2 {δ : Cardinal.{u}} (hδ : IsStronglyInaccessible δ) (E : Exp.{u})
    {j : ℕ} (hj : E.stage j = δ.ord) (hθ : δ.ord < E.θ) {X B N : Set ZFSet.{u}} (hX : Cl E.ops X)
    (hN : Cl (inner δ) N) (hXN : ∀ g ∈ X, g ⊆ V δ.ord → g ∈ N) (hB : ∀ y ∈ B, y ∈ N ∧ y ∈ V δ.ord)
    {x} (hx : x ∈ hull E.ops (X ∪ B)) (hxd : x ∈ V δ.ord) : x ∈ N := by
  refine E.trace hX (W := V δ.ord) (fun r z hr hz => ?_) hx hxd
  obtain ⟨a, b⟩ := pr_mem hδ.isLimitOrd r (fun y h => (hB y (hr y h)).2) hz
  rw [← hj] at a b
  refine ⟨j, hj ▸ hθ, a, b, fun g hg hgX e => ?_⟩
  rw [hj] at a hg
  exact e ▸ inner_app hN (hXN g hgX hg) (inner_enc hN (fun y h => (hB y (hr y h)).1) (W_of a)) (W_of (e ▸ hz))




theorem ord_mem_inter {δ : Ordinal.{u}} {o : ZFSet.{u}} (h : o ∈ δ.toZFSet) : o ∈ V δ :=
  mem_V_iff.2 ((ZFSet.rank_lt_of_mem h).trans_eq (Ordinal.rank_toZFSet δ))

/-- The successor of the rank, as an ordinal. Submodels closed under it satisfy that each
member below `δ` lies below `δ_X`, so that capturing persists under end extensions. -/
def rk (x : ZFSet.{u}) : ZFSet.{u} := (x.rank + 1).toZFSet

theorem below_of_rk {δ : Ordinal.{u}} {X x : ZFSet.{u}} (hx : x ∈ V δ) (h : rk x ∈ X)
    (hδ : IsLimitOrd δ) : x ∈ V (dlt δ X) :=
  mem_dlt.2 ⟨rk x, h, Ordinal.toZFSet_mem_toZFSet_iff.2 (hδ.2 _ (mem_V_iff.1 hx)),
    by rw [rk, Ordinal.rank_toZFSet]; exact lt_add_one _⟩

theorem cap_stays {δ : Ordinal.{u}} {X Y b : ZFSet.{u}} (hb : supp b ⊆ V (dlt δ X))
    (h : EndExt δ Y X) : Y ∩ supp b = X ∩ supp b := ZFSet.ext fun x => by
  simp only [ZFSet.mem_inter]
  exact ⟨fun ⟨a, c⟩ => ⟨h.back a (hb c), c⟩, fun ⟨a, c⟩ => ⟨h.1 a, c⟩⟩

theorem supp_V {δ : Ordinal.{u}} {b : ZFSet.{u}} (h : b ∈ V δ) : supp b ⊆ V δ :=
  V_transitive (union_mem_V h)

/-- Requirements on an algebra for Lemma 2.8. -/
structure Setup (k : Kind) (δ : Cardinal.{u}) where
  inacc : IsStronglyInaccessible δ
  U : Measure δ (W δ)
  E : Exp.{u}
  S : Str.{u}
  hF : S.F = E.ops
  hSθ : S.θ = E.θ
  hSδ : S.δ = δ.ord
  hSμ : S.μ = Kind.bound k δ
  j : ℕ
  stage : E.stage j = δ.ord
  tall : δ.ord < E.θ
  /-- Submodels are closed under the club functions. -/
  clubs : ∀ X, S.IsMod X → Cl (clubOp k δ) X
  inner_cl : ∀ X, S.IsMod X → ∀ n l, (∀ y ∈ l, y ∈ X) → inner δ n l ∈ X
  ranks : ∀ X, S.IsMod X → ∀ x ∈ X, x ∈ V δ.ord → x ∈ V (dlt δ.ord X)

namespace Setup
variable {k : Kind} {δ : Cardinal.{u}} (P : Setup k δ)

theorem size (a : P.S.poset.C) : (Str.val a).card < Kind.bound k δ := P.hSμ ▸ (Str.isMod a).2.1

/-- Capturing is preserved by stronger conditions. -/
theorem inter_stays {a c : P.S.poset.C} (h : P.S.poset.le c a) {b : ZFSet.{u}}
    (hb : b ∈ Str.val a) (hd : b ∈ V δ.ord) : Str.val c ∩ supp b = Str.val a ∩ supp b :=
  cap_stays (supp_V (P.ranks _ (Str.isMod a) b hb hd)) (P.hSδ ▸ Str.le_iff.1 h)

theorem mem_stays {a c : P.S.poset.C} (h : P.S.poset.le c a) {x : ZFSet.{u}} (hx : x ∈ Str.val a) :
    x ∈ Str.val c := (Str.le_iff.1 h).1 hx

theorem cap_stays' {a c : P.S.poset.C} (h : P.S.poset.le c a) {b : ZFSet.{u}}
    (hb : b ∈ Str.val a) (hd : b ∈ V δ.ord) (hc : Cap (Str.val a) b) : Cap (Str.val c) b := by
  rwa [Cap, P.inter_stays h hb hd]

theorem capA_open {A : ZFSet.{u}} (hA : ∀ b ∈ A, b ∈ V δ.ord) :
    P.S.poset.IsOpen fun a => CapA (Str.val a) A := fun _ _ ⟨b, b1, b2, b3⟩ h =>
  ⟨b, P.mem_stays h b1, b2, P.cap_stays' h b1 (hA b b2) b3⟩

/-- Lemma 2.8 (Capturing): if `A ∈ X` is predense in the tower, some end extension of `X`
captures `A`. (Poveda states it for maximal antichains; predensity suffices.) -/
theorem capturing {a : P.S.poset.C} {A : ZFSet.{u}} (hA : Predense k δ.ord A)
    (hAX : A ∈ Str.val a) : ∃ c, P.S.poset.le c a ∧ CapA (Str.val c) A := by
  let X := Str.val a
  have mX := Str.isMod a
  obtain ⟨N, _, nsz, ncl, ext, b, bN, bA, cap⟩ :=
    good_of_cl P.U P.inacc hA hAX (P.size a) (P.clubs X mX) (P.inner_cl X mX)
  have bd : b ∈ V δ.ord := (hA.1 b bA).1
  -- generators: the part of N below V_δ, restricted below an inaccessible bound for the full tower
  let ρ := max b.rank (dlt δ.ord X) + 1
  have hρ : ρ < δ.ord := P.inacc.isLimitOrd.2 _ (max_lt (mem_V_iff.1 bd)
    (dlt_lt P.inacc ((P.size a).trans_le (bound_le P.inacc k))))
  let B : ZFSet.{u} := N ∩ V ρ
  have mB : ∀ y ∈ B, y ∈ N ∧ y ∈ V δ.ord := fun y h =>
    ⟨(ZFSet.mem_inter.1 h).1, V_mono hρ.le (ZFSet.mem_inter.1 h).2⟩
  have hsub : (X : Set ZFSet.{u}) ∪ B ⊆ (V P.S.θ : ZFSet.{u}) :=
    Set.union_subset mX.1 fun y h => V_mono (P.hSθ ▸ P.tall.le) (mB y h).2
  have bsz : SizeLt P.S.μ B := sizeLt_coe.2 (by
    rw [P.hSμ]; revert nsz
    cases k
    · exact fun _ => (ZFSet.card_mono (y := V ρ) fun _ h => (ZFSet.mem_inter.1 h).2).trans_lt
        (P.inacc.card_lt (V_mem_V_iff.2 hρ))
    · exact fun nsz => (ZFSet.card_mono (y := N) fun _ h => (ZFSet.mem_inter.1 h).1).trans_lt nsz)
  let Y := P.S.H ((X : Set ZFSet.{u}) ∪ B)
  have mY := P.S.isMod_H hsub (SizeLt.union P.S.reg (sizeLt_coe.2 mX.2.1) bsz)
  have inY : ∀ {y}, y ∈ Y ↔ y ∈ hull P.E.ops ((X : Set ZFSet.{u}) ∪ B) := by
    rw [← P.hF]; exact P.S.mem_H hsub
  have tr : ∀ y ∈ Y, y ∈ V δ.ord → y ∈ N := fun y h hd =>
    claim_2_8_2 P.inacc P.E P.stage P.tall (P.hF ▸ mX.2.2) ncl
      (fun g g1 g2 => ext.1 (ZFSet.mem_inter.2 ⟨g1, mem_W g2⟩)) mB (inY.1 h) hd
  have BY : ∀ y ∈ N, y ∈ V ρ → y ∈ Y := fun y h1 h2 => inY.2 (sub_hull _ _ (Or.inr (ZFSet.mem_inter.2 ⟨h1, h2⟩)))
  have bρ : b ∈ V ρ := mem_V_iff.2 ((le_max_left _ _).trans_lt (lt_add_one _))
  refine ⟨Str.mk' mY, ?_, b, ?_, bA, ?_⟩
  · rw [Str.le_iff, Str.val_mk', P.hSδ]
    refine EndExt.mk' (fun _ h => inY.2 (sub_hull _ _ (Or.inl h))) fun y h hd => ?_
    have hd' : y ∈ V δ.ord := V_mono (dlt_le _ _) hd
    have := ext.back (tr y h hd') (by rwa [Pair.dlt_inter (le_self_add)])
    exact (ZFSet.mem_inter.1 this).1
  · rw [Str.val_mk']; exact BY b bN bρ
  · rw [Str.val_mk', Cap]
    have e : Y ∩ supp b = N ∩ supp b := ZFSet.ext fun y => by
      simp only [ZFSet.mem_inter]
      exact ⟨fun ⟨h, s⟩ => ⟨tr y h (supp_V bd s), s⟩, fun ⟨h, s⟩ => ⟨BY y h (supp_V bρ s), s⟩⟩
    show Y ∩ supp b ∈ b
    rwa [e]

/-- Corollary 2.9: the generic structure is self-generic for the tower. In the forcing
semantics: whenever `X` contains a predense `A`, then `X` forces that a condition
capturing `A` belongs to the generic filter. -/
theorem selfGeneric {a : P.S.poset.C} {A : ZFSet.{u}} (hA : Predense k δ.ord A) (hAX : A ∈ Str.val a) :
    ex (fun c : {c : P.S.poset.C // CapA (Str.val c) A} => inGen c.1) a := fun c hc => by
  obtain ⟨d, hd, cap⟩ := P.capturing hA (P.mem_stays hc hAX)
  exact ⟨d, hd, ⟨d, cap⟩, inGen_self d⟩

end Setup

end

end ImOdLc.Poveda
