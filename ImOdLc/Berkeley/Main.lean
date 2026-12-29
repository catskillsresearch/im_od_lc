module
public import ImOdLc.Berkeley.MeasureOrder

/-!
# Universality of `N` and the refutation of the HOD Conjecture
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Berkeley

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

theorem RankSmall.card_lt {δ : Cardinal.{u}} (hδ : IsStronglyInaccessible δ) {σ : ZFSet.{u}}
    (h : RankSmall δ.ord σ) : σ.card < δ := by
  obtain ⟨α, hα, f, hf⟩ := h
  have sub : σ ⊆ ZFSet.range fun x : Shrink.{u} (V α : ZFSet.{u}) => f ((equivShrink _).symm x).1 := fun y m =>
    let ⟨x, hx, e⟩ := hf y m; ZFSet.mem_range.2 ⟨equivShrink _ ⟨x, hx⟩, by simpa using e⟩
  refine ((ZFSet.card_mono sub).trans (card_range_le _)).trans_lt (hδ.card_lt (V_mem_V_iff.2 hα))

/-- **Theorem 3.6**, cover half. -/
theorem cover_of_weakExt {W : ZFClass.{u}} {δ : Cardinal.{u}} (hδ : IsStronglyInaccessible δ)
    (h : WeakExt W δ) : Cover W δ.ord := by
  intro σ hσ sm
  obtain ⟨U, cov, _⟩ := h.2 σ.rank
  let f : Shrink.{u} σ → ZFSet.{u} := fun i => ((equivShrink σ).symm i).1
  have fm : ∀ i, f i ∈ σ := fun i => ((equivShrink σ).symm i).2
  obtain ⟨i, c1, c2⟩ := (cov.and (U.covers (sm.card_lt hδ) f fun i =>
    mem_lvl.2 ⟨mem_V_iff.2 (ZFSet.rank_lt_of_mem (fm i)), hσ _ (fm i)⟩)).exists
  exact ⟨_, c1, fun y m => by simpa [f] using c2 (equivShrink σ ⟨y, m⟩)⟩

/-- **Theorem 3.6**. -/
theorem theorem_3_6 (H : ExternalHypotheses.{u}) {W : ZFClass.{u}} {δ : Cardinal.{u}} (hz : ZFInner W)
    (hδ : IsSupercompact δ) (h : WeakExt W δ) : Cover W δ.ord ∧ Approx W δ.ord :=
  ⟨cover_of_weakExt hδ.isMeasurable.isStronglyInaccessible h, H.approx_of_weakExt W δ hz hδ h⟩

/-- **Theorem 3.9**. -/
theorem theorem_3_9 (H : ExternalHypotheses.{u}) (O : OpenObligations.{u}) {W : ZFClass.{u}}
    {δ c : Cardinal.{u}} (hδ : IsStronglyInaccessible δ) (hz : ZFInner W) (cv : Cover W δ.ord)
    (ap : Approx W δ.ord) (lt' : δ < c) (hc : IsExtendible c) : ExtIn W c.ord := by
  refine ⟨hz.1.ordinals _, by simpa using Cardinal.ord_lt_ord.2 hc.aleph0_lt, fun α _ hα => ?_⟩
  obtain ⟨lam, lam', i1, i2, hl, i, cp, _, γ, e, hγ⟩ := H.ext_inacc c hc α hα
  obtain ⟨j, ej, agree⟩ := O.restricts W δ hδ hz cv ap (H.uniqueness δ hδ) lam lam' c i1 i2 lt' i cp
  obtain ⟨m, _⟩ := ej.2.1
  obtain ⟨m', e'⟩ := agree ⟨_, m⟩
  obtain ⟨β, k, ek, hk⟩ := H.ext_restrict W _ _ _ α γ j hz ej hα hl hγ ⟨m, e'.trans e⟩
  exact ⟨β, hz.1.ordinals _, k, ek, _, γ, hk.choose_spec, hγ⟩

theorem SmallIn.mono {W : ZFClass.{u}} {δ θ : Ordinal.{u}} {τ : ZFSet.{u}} (h : SmallIn W δ τ)
    (l : δ ≤ θ) : SmallIn W θ τ := let ⟨m, α, a, g⟩ := h; ⟨m, α, a.trans_le l, g⟩

/-- A set of size `μ.cof` cofinal in `μ`, small below any `δ` with `μ.cof < δ`. -/
theorem exists_cof_small {μ : Ordinal.{u}} {δ : Cardinal.{u}} (h : μ.cof < δ) :
    ∃ σ : ZFSet.{u}, σ ⊆ μ.toZFSet ∧ RankSmall δ.ord σ ∧ ∀ α < μ, ∃ β < μ, α ≤ β ∧ β.toZFSet ∈ σ := by
  obtain ⟨s, hs, card⟩ := Order.exists_cof_eq μ.ToType
  rw [Ordinal.cof_toType] at card
  let e : s ≃ CardinalType μ.cof := Classical.choice (Cardinal.eq.1 (card.trans (card_cardinalType _).symm))
  let g : s → ZFSet.{u} := fun a => ((a.1 : Ordinal.{u})).toZFSet
  refine ⟨ZFSet.range g, fun y m => ?_, ⟨μ.cof.ord, Cardinal.ord_lt_ord.2 h,
    fun x => Classical.epsilon fun y => ∃ a : s, ((e a : Ordinal.{u})).toZFSet = x ∧ g a = y,
    fun y m => ?_⟩, fun α hα => ?_⟩
  · obtain ⟨a, rfl⟩ := ZFSet.mem_range.1 m
    exact Ordinal.toZFSet_mem_toZFSet_iff.2 a.1.toOrd.2
  · obtain ⟨a, rfl⟩ := ZFSet.mem_range.1 m
    refine ⟨((e a : Ordinal.{u})).toZFSet, toZFSet_mem_V_iff.2 (e a).toOrd.2, ?_⟩
    obtain ⟨b, hb, eb⟩ := Classical.epsilon_spec
      (p := fun y => ∃ b : s, ((e b : Ordinal.{u})).toZFSet = ((e a : Ordinal.{u})).toZFSet ∧ g b = y) ⟨g a, a, rfl, rfl⟩
    obtain rfl : b = a := e.injective (Ordinal.ToType.mk.symm.injective (Subtype.ext (Ordinal.toZFSet_injective hb)))
    exact eb.symm
  · obtain ⟨b, hb, l⟩ := hs (Ordinal.ToType.mk ⟨α, hα⟩)
    exact ⟨b, b.toOrd.2, by simpa using (show ((Ordinal.ToType.mk ⟨α, hα⟩ : μ.ToType) : Ordinal.{u}) ≤ b from l),
      ZFSet.mem_range_self (f := g) ⟨b, hb⟩⟩

/-- Covering a small cofinal subset of `μ` yields a short cofinal map in `W`. -/
theorem short_cof (H : ExternalHypotheses.{u}) {W : ZFClass.{u}} (hz : ZFInner W) {lam μ : Ordinal.{u}}
    {δ : Cardinal.{u}} (he : ∀ α < lam, ∃ ε, α < ε ∧ ε < lam ∧ ExtIn W ε) (cv : Cover W δ.ord)
    (hδ : δ.ord ≤ lam) (hμ : lam ≤ μ) (hc : μ.cof < δ) : ∃ θ < lam, CofIn W θ μ := by
  obtain ⟨σ, sub, sm, cf⟩ := exists_cof_small hc
  obtain ⟨τ, t1, t2⟩ := cv σ (fun y m => by
    obtain ⟨α, _, rfl⟩ := Ordinal.mem_toZFSet_iff.1 (sub m); exact hz.1.ordinals α) sm
  exact H.cof_of_small W lam μ τ hz he hμ (t1.mono hδ) fun α hα =>
    let ⟨β, b, l, m⟩ := cf α hα; ⟨β, b, l, t2 m⟩

/-- **Proposition 3.13**. -/
theorem proposition_3_13 (H : ExternalHypotheses.{u}) (hsc : ClassOfSC.{u}) (hz : ZFInner (N : ZFClass.{u}))
    (cv : ∀ δ : Cardinal.{u}, IsExtendible δ → WeakExt N δ ∧ Cover N δ.ord) {lam : Cardinal.{u}} (hl : SingLimExt lam)
    (he : ∀ α < lam.ord, ∃ ε, α < ε ∧ ε < lam.ord ∧ ExtIn (N : ZFClass.{u}) ε) :
    SingIn N lam.ord ∧ SuccIn N lam.ord (Order.succ lam).ord := by
  obtain ⟨δ, d1, d2, d3⟩ := hl.2.2 _ hl.2.1
  obtain ⟨θ, t, c⟩ := short_cof H hz he (cv δ d3).2 (Cardinal.ord_le_ord.2 d2.le) le_rfl d1
  refine ⟨⟨θ, t, c⟩, ?_⟩
  obtain ⟨μ, sm, rg⟩ := Stubs.woodin_227 hsc hz hl ⟨δ, d2, d3, (cv δ d3).1⟩ he
  suffices μ = (Order.succ lam).ord from this ▸ sm
  by_contra ne
  rcases lt_or_gt_of_ne ne with l | l
  · have card : μ.card ≤ lam := Order.lt_succ_iff.1 (Cardinal.lt_ord.1 l)
    have cf : μ.cof < lam := by
      refine lt_of_le_of_ne ((Ordinal.cof_le_card μ).trans card) fun e => ?_
      have := Ordinal.cof_ord_cof μ
      rw [e] at this
      exact hl.2.1.ne this
    obtain ⟨ε, e1, e2, e3⟩ := hl.2.2 μ.cof cf
    obtain ⟨θ, t, c⟩ := short_cof H hz he (cv ε e3).2 (Cardinal.ord_le_ord.2 e2.le) sm.1.le e1
    exact rg.2.2 θ (t.trans sm.1) c
  · obtain ⟨g, _, fn, on⟩ := sm.2.2.2 _ (Cardinal.ord_lt_ord.2 (Order.lt_succ lam)) l
    let pick : CardinalType (Order.succ lam) → CardinalType lam := fun b =>
      Ordinal.ToType.mk ⟨(on b b.toOrd.2).choose, (on b b.toOrd.2).choose_spec.1⟩
    have inj : Function.Injective pick := fun b b' e => by
      have r1 := (on b b.toOrd.2).choose_spec.2
      have r2 := (on b' b'.toOrd.2).choose_spec.2
      have : (on b b.toOrd.2).choose = (on b' b'.toOrd.2).choose := by simpa [pick] using congrArg (fun z : CardinalType lam => (z : Ordinal.{u})) e
      rw [← this] at r2
      have := fn _ (on b b.toOrd.2).choose_spec.1 _ b.toOrd.2 _ b'.toOrd.2 r1 r2
      exact Ordinal.ToType.mk.symm.injective (Subtype.ext this)
    have := Cardinal.mk_le_of_injective inj
    rw [card_cardinalType, card_cardinalType] at this
    exact not_le.2 (Order.lt_succ lam) this

section Assembly
variable (H : ExternalHypotheses.{u}) (O : OpenObligations.{u})

include H in
theorem classOfSC (h : ClassOfExt.{u}) : ClassOfSC.{u} := fun α =>
  let ⟨δ, l, e⟩ := h α; ⟨δ, l, H.ext_sc δ e⟩

include O

theorem link_of (hsc : ClassOfSC.{u}) (κ δ : Cardinal.{u}) (hk : IsSupercompact κ)
    (hd : IsSupercompact δ) (l : κ ≤ δ) : TowerLink κ δ :=
  have L := O.link κ δ hk hd l (O.thm215 hsc δ hd)
  ⟨gh_tri hd, fun a b hf q => gh_congr hd a b (hf.mono l) q, L.claim, L.sets⟩

/-- **Theorem 2.3(2)**. -/
theorem theorem_2_3_2 (hsc : ClassOfSC.{u}) {κ : Cardinal.{u}} (hk : IsSupercompact κ) : Stmt23_2 κ :=
  fun S => ⟨fun ⟨_, hm, c⟩ => ((link_of O hsc κ κ hk hk le_rfl).set_iff S).1
      (cor_2_14_set (link_of O hsc) hm hk c),
    fun q => ⟨κ, hk, ((link_of O hsc κ κ hk hk le_rfl).set_iff S).2 q⟩⟩

theorem inv_of (hsc : ClassOfSC.{u}) : ∀ κ : Cardinal.{u}, IsSupercompact κ → Stmt23_1 κ ∧ Stmt23_2 κ :=
  fun κ hk => ⟨O.thm23_1 hsc κ hk, theorem_2_3_2 O hsc hk⟩

theorem zf_of (hsc : ClassOfSC.{u}) : ZFInner (N : ZFClass.{u}) := O.zf hsc (inv_of O hsc)

theorem sealing_of (hsc : ClassOfSC.{u}) {κ : Cardinal.{u}} (hk : IsSupercompact κ) :
    Stmt229 κ ∧ Stmt23_4 κ := O.sealing hsc κ hk (O.thm215 hsc κ hk)

theorem lem26_of (hsc : ClassOfSC.{u}) (κ : Cardinal.{u}) (hk : IsSupercompact κ) : Stmt26 κ :=
  O.lem26 hsc (zf_of O hsc) κ hk (O.thm23_1 hsc κ hk) (theorem_2_3_2 O hsc hk) (sealing_of O hsc hk).1
    (sealing_of O hsc hk).2

theorem prop24_of (hsc : ClassOfSC.{u}) : Stmt24.{u} := O.prop24 hsc (zf_of O hsc) (inv_of O hsc)

theorem thm27_of (hsc : ClassOfSC.{u}) : Stmt27.{u} :=
  let ⟨_, _, hk⟩ := hsc 0; theorem_2_7 (theorem_2_3_2 O hsc hk) (lem26_of O hsc _ hk)

theorem thm28_of (hsc : ClassOfSC.{u}) : Stmt28.{u} :=
  O.thm28 hsc (zf_of O hsc) (prop24_of O hsc) (decided_on_C hsc (fun _ => clubTower) (lem26_of O hsc))

include H

theorem thm37_of (hsc : ClassOfSC.{u}) {δ : Cardinal.{u}} (hd : IsExtendible δ) :
    WeakExt N δ ∧ Cover N δ.ord ∧ Approx N δ.ord :=
  have hz := zf_of O hsc
  have h4 := prop24_of O hsc
  have h7 := thm27_of O hsc
  have h8 := thm28_of O hsc
  have w := O.thm37 hsc hz δ hd (H.ext_sc δ hd) h4 fun κ _ hk => O.thm33 hsc hz κ hk h7
    (fun η _ => proposition_3_1 h7 (Stubs.martin_woodin hsc hz h4 h7 h8 η))
    (proposition_3_2 hz h7 h8) (O.thm23_1 hsc κ hk) (theorem_2_3_2 O hsc hk) (sealing_of O hsc hk).1
    (sealing_of O hsc hk).2
  ⟨w, theorem_3_6 H hz (H.ext_sc δ hd) w⟩

/-- **Theorem 3.10**, for extendibility. -/
theorem theorem_3_10 (hsc : ClassOfSC.{u}) {δ c : Cardinal.{u}} (hd : IsExtendible δ) (l : δ < c)
    (hc : IsExtendible c) : ExtIn N c.ord :=
  theorem_3_9 H O (H.ext_sc δ hd).isMeasurable.isStronglyInaccessible (zf_of O hsc)
    (thm37_of H O hsc hd).2.1 (thm37_of H O hsc hd).2.2 l hc

end Assembly

/-- The supremum of an increasing `ω`-sequence chosen from an unbounded class. -/
theorem exists_omega_limit {P : Ordinal.{u} → Prop} (hP : ∀ α, ∃ δ, α < δ ∧ P δ) (α₀ : Ordinal.{u}) :
    ∃ lam, α₀ < lam ∧ lam.cof ≤ ℵ₀ ∧ ∀ α < lam, ∃ δ, α < δ ∧ δ < lam ∧ P δ := by
  let f : ℕ → Ordinal.{u} := fun n => Nat.rec (hP α₀).choose (fun _ x => (hP x).choose) n
  have st : ∀ n, f n < f (n+1) ∧ P (f (n+1)) := fun n => (hP (f n)).choose_spec
  have mono : StrictMono f := strictMono_nat_of_lt_succ fun n => (st n).1
  let g : ULift.{u} ℕ → Ordinal.{u} := fun n => f n.down
  have lt' : ∀ n, f n < ⨆ i, g i + 1 := fun n => Ordinal.lt_iSup_add_one g ⟨n⟩
  refine ⟨⨆ i, g i + 1, (hP α₀).choose_spec.1.trans (lt' 0),
    (Ordinal.cof_iSup_add_one_le g).trans (by simp), fun α hα => ?_⟩
  obtain ⟨⟨n⟩, l⟩ := Ordinal.lt_iSup_add_one_iff.1 hα
  exact ⟨_, l.trans_lt (st n).1, lt' (n+1), (st n).2⟩

/-- By Propositions 3.12 and 3.13, for a proper class of `λ` singular in `N`, `(λ⁺)^N` is
measurable in `N`. -/
theorem measSucc_N (H : ExternalHypotheses.{u}) (O : OpenObligations.{u}) (h : ClassOfExt.{u})
    (α₀ : Ordinal.{u}) : ∃ lam μ, α₀ < lam ∧ MeasSuccAt (N : ZFClass.{u}) (ExtIn N) lam μ := by
  have hsc := classOfSC H h
  obtain ⟨δ₀, _, h₀⟩ := h 0
  let P : Ordinal.{u} → Prop := fun o => ∃ δ : Cardinal.{u}, δ.ord = o ∧ IsExtendible δ ∧ ExtIn (N : ZFClass.{u}) o
  obtain ⟨o, ho, cf, lim⟩ := exists_omega_limit (P := P) (fun α =>
    let ⟨δ, l, e⟩ := h (max δ₀ α.card)
    ⟨_, Cardinal.lt_ord.2 ((le_max_right _ _).trans_lt l), δ, rfl, e,
      theorem_3_10 H O hsc h₀ ((le_max_left _ _).trans_lt l) e⟩) α₀
  have card_lt_of : ∀ {δ : Cardinal.{u}}, δ.ord < o → δ < o.card := fun {δ} l => by
    obtain ⟨_, l1, l2, ε, rfl, _⟩ := lim _ l
    exact (Cardinal.ord_lt_ord.1 l1).trans_le (Cardinal.ord_le.1 l2.le)
  have limV : ∀ α < o.card, ∃ δ, α < δ ∧ δ < o.card ∧ IsExtendible δ := fun α hα => by
    obtain ⟨_, l1, l2, δ, rfl, e, _⟩ := lim α.ord ((Cardinal.ord_lt_ord.2 hα).trans_le (Cardinal.ord_card_le o))
    exact ⟨δ, Cardinal.ord_lt_ord.1 l1, card_lt_of l2, e⟩
  have limN : ∀ α < o, ∃ δ, α < δ ∧ δ < o ∧ ExtIn (N : ZFClass.{u}) δ := fun α hα =>
    let ⟨δ, l1, l2, _, _, _, e⟩ := lim α hα; ⟨δ, l1, l2, e⟩
  have eo : o.card.ord = o := le_antisymm (Cardinal.ord_card_le o) (not_lt.1 fun l => by
    obtain ⟨_, l1, l2, δ, rfl, _⟩ := lim _ l
    exact not_le.2 l1 (Cardinal.ord_le_ord.2 (card_lt_of l2).le))
  have unc : ℵ₀ < o.card := by
    obtain ⟨_, _, l2, δ, rfl, e, _⟩ := lim _ ho
    exact e.aleph0_lt.trans (card_lt_of l2)
  have sl : SingLimExt o.card := ⟨unc, by rw [eo]; exact cf.trans_lt unc, limV⟩
  have hz := zf_of O hsc
  obtain ⟨sg, sc⟩ := proposition_3_13 H hsc hz
    (fun _ e => ⟨(thm37_of H O hsc e).1, (thm37_of H O hsc e).2.1⟩) sl (by rw [eo]; exact limN)
  have meas := (O.prop312 hsc hz (prop24_of O hsc) (thm28_of O hsc) _ (unc.trans (Order.lt_succ _))
    (Cardinal.isRegular_succ unc.le).cof_ord).2
  have inf : Ordinal.omega0 ≤ o := by rw [← eo, ← Cardinal.ord_aleph0]; exact Cardinal.ord_le_ord.2 unc.le
  rw [eo] at sg sc
  exact ⟨o, _, ho, hz.1.ordinals o, inf, ⟨(zero_le).trans_lt ho, limN⟩, sg, sc, meas⟩

/-- The HOD Hypothesis fails in the outer model `W`. -/
theorem not_hodHyp (H : ExternalHypotheses.{u}) {M W : ZFClass.{u}} (hW : OuterModel M W) :
    ¬ HODHypIn W := by
  intro hyp
  obtain ⟨lam₀, _, _, o₀, _⟩ := hW.measSucc 0 (by simpa [OIn] using hW.zf.empty)
  obtain ⟨κ, _, kW⟩ := hW.extendibles _ (hW.ext o₀)
  rcases H.dichotomy W hW.zfc _ kW with far | ⟨_, close⟩
  · obtain ⟨μ, l, r, n⟩ := hyp _ kW.1
    exact n (far μ l.le r)
  obtain ⟨lam, μ, l, oM, _, lim, ⟨θ, t, g, hg, cg⟩, sc, meas⟩ := hW.measSucc κ (hW.height κ kW.1)
  obtain ⟨cW, ν, sW⟩ := H.lim_card W lam hW.zfc (hW.ext oM) lim
  obtain ⟨_, sH⟩ := close lam ν l cW ⟨θ, t, g, hW.ext hg, cg⟩ sW
  rcases lt_trichotomy ν μ with lt' | rfl | gt'
  · obtain ⟨g', hg', s'⟩ := sc.2.2.2 ν sW.1 lt'
    exact sW.2.2.1 ⟨g', hW.ext hg', s'⟩
  · obtain ⟨g', hg', i⟩ := H.hod_inj W _ _ hW.zfc cW sH
    exact no_inj hW.zf oM sc.1 meas ⟨g', hW.hod hg', i⟩
  · obtain ⟨g', hg', s'⟩ := sH.2.2.2 μ sc.1 gt'
    exact sc.2.2.1 ⟨g', hW.hod hg', s'⟩

/-- **Theorem 3.11.** If there is a proper class of extendible cardinals, then there is a
transitive set model of ZFC with an extendible cardinal in which the HOD Hypothesis fails. -/
theorem theorem_3_11 (H : ExternalHypotheses.{u}) (O : OpenObligations.{u}) (h : ClassOfExt.{u}) :
    ∃ M : ZFSet.{u}, IsCountermodel M := by
  have hsc := classOfSC H h
  obtain ⟨δ, _, hd⟩ := h 0
  have extN : ClassOfExtIn (N : ZFClass.{u}) := fun α _ =>
    let ⟨c, l, hc⟩ := h (max δ α.card)
    ⟨_, Cardinal.lt_ord.2 ((le_max_right _ _).trans_lt l),
      theorem_3_10 H O hsc hd ((le_max_left _ _).trans_lt l) hc⟩
  obtain ⟨M, W, hW⟩ := Stubs.woodin_226 h (zf_of O hsc) extN (fun _ e => (thm37_of H O hsc e).1)
    (measSucc_N H O h)
  obtain ⟨_, _, _, _, _, _, m⟩ := O.cut M W hW (H.dichotomy W hW.zfc) (not_hodHyp H hW)
  exact ⟨_, m⟩

/-- The semantic form of the refutation: not every transitive model of ZFC with an
extendible cardinal satisfies the HOD Hypothesis. -/
theorem hodConjecture_fails (H : ExternalHypotheses.{u}) (O : OpenObligations.{u}) (h : ClassOfExt.{u}) :
    ¬ HODConjectureSem.{u} := fun c =>
  let ⟨M, t, z, e, n⟩ := theorem_3_11 H O h; n (c M t z e)

end

end ImOdLc.Berkeley
