module

public import ImOdLc.FirstOrder
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.Order.Filter.CardinalInter
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.Cocardinal

/-!
# Large-cardinal hierarchy

Large cardinals are explicit predicates on cardinals. No existence assumptions are added.
-/

@[expose] public section

universe u v

open Order Cardinal Set Filter

namespace ImOdLc

/-! ## Strongly inaccessible cardinals -/

/-- A strongly inaccessible cardinal is an uncountable regular strong limit cardinal. -/
structure IsStronglyInaccessible (κ : Cardinal.{u}) : Prop where
  aleph0_lt : ℵ₀ < κ
  strongLimit : ∀ μ < κ, 2 ^ μ < κ
  regular : κ.ord.cof = κ

theorem isStronglyInaccessible_iff (κ : Cardinal.{u}) :
    IsStronglyInaccessible κ ↔ κ.IsInaccessible := by
  constructor
  · intro h
    exact Cardinal.isInaccessible_def.2
      ⟨h.aleph0_lt, ⟨h.aleph0_lt.le, h.regular.ge⟩,
        ⟨(Cardinal.aleph0_pos.trans h.aleph0_lt).ne', fun _ hμ => h.strongLimit _ hμ⟩⟩
  · intro h
    exact ⟨h.aleph0_lt, fun _ hμ => h.isStrongLimit.isStrongPrelimit hμ,
      h.isRegular.cof_ord⟩

namespace IsStronglyInaccessible

variable {κ : Cardinal.{u}}

theorem isLimitOrd (h : IsStronglyInaccessible κ) : IsLimitOrd κ.ord :=
  isLimitOrd_initial h.aleph0_lt.le

theorem omega_lt (h : IsStronglyInaccessible κ) : Ordinal.omega0 < κ.ord := by
  rw [← Cardinal.ord_aleph0]
  exact Cardinal.ord_lt_ord.2 h.aleph0_lt

theorem card_lt (h : IsStronglyInaccessible κ) {x : ZFSet.{u}} (hx : x ∈ V κ.ord) :
    x.card < κ := by
  have hi := (isStronglyInaccessible_iff κ).1 h
  have hr : x.rank < κ.ord := mem_V_iff.1 hx
  calc
    x.card ≤ (V x.rank : ZFSet.{u}).card := ZFSet.card_mono (ZFSet.subset_vonNeumann_self x)
    _ = preBeth x.rank := ZFSet.card_vonNeumann _
    _ < preBeth κ.ord := preBeth_strictMono hr
    _ = κ := hi.preBeth_ord

/-- The range of a small family of elements of V_κ is an element of V_κ. -/
theorem range_mem (h : IsStronglyInaccessible κ) {ι : Type u} (hι : #ι < κ)
    (f : ι → ZFSet.{u}) (hf : ∀ i, f i ∈ V κ.ord) : ZFSet.range f ∈ V κ.ord := by
  rw [mem_V_iff, ZFSet.rank_range]
  apply Ordinal.iSup_lt_of_lt_cof (a := κ.ord)
  · rwa [h.regular]
  · intro i
    exact rank_lt_limit_succ h.isLimitOrd (hf i)

/-- Collection in V_κ for strongly inaccessible κ. -/
theorem collection (h : IsStronglyInaccessible κ) {x : ZFSet.{u}} (hx : x ∈ V κ.ord)
    (R : ZFSet.{u} → ZFSet.{u} → Prop)
    (hR : ∀ a ∈ x, ∃ b ∈ V κ.ord, R a b) :
    ∃ y ∈ V κ.ord, (∀ b ∈ y, b ∈ V κ.ord ∧ ∃ a ∈ x, R a b) ∧
      (∀ a ∈ x, ∃ b ∈ y, R a b) := by
  classical
  let e : Shrink x ≃ x := equivShrink x |>.symm
  let f : Shrink x → ZFSet.{u} := fun i => Classical.choose (hR (e i).1 (e i).2)
  have hf : ∀ i, f i ∈ V κ.ord ∧ R (e i).1 (f i) :=
    fun i => Classical.choose_spec (hR (e i).1 (e i).2)
  refine ⟨ZFSet.range f, h.range_mem (h.card_lt hx) f (fun i => (hf i).1), ?_, ?_⟩
  · intro b hb
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.1 hb
    exact ⟨(hf i).1, (e i).1, (e i).2, (hf i).2⟩
  · intro a ha
    refine ⟨f (e.symm ⟨a, ha⟩), ZFSet.mem_range_self _, ?_⟩
    simpa using (hf (e.symm ⟨a, ha⟩)).2

/-- If κ is strongly inaccessible, then V_κ models ZFC. -/
theorem modelsZFC (h : IsStronglyInaccessible κ) : ModelsZFC (V κ.ord : ZFSet.{u}) where
  toModelsZermelo := V_limit_modelsZermelo h.isLimitOrd h.omega_lt
  replacement := by
    intro x hx R hR
    obtain ⟨y, hy, hy1, hy2⟩ := h.collection hx R (fun a ha => (hR a ha).exists)
    refine ⟨y, hy, fun b => ⟨hy1 b, ?_⟩⟩
    rintro ⟨hb, a, ha, hab⟩
    obtain ⟨c, hc, hac⟩ := hy2 a ha
    have hbc : b = c := (hR a ha).unique ⟨hb, hab⟩ ⟨(hy1 c hc).1, hac⟩
    exact hbc ▸ hc

end IsStronglyInaccessible

/-! ## Mahlo cardinals -/

/-- The inaccessible cardinals below κ, viewed as ordinals below κ. -/
def inaccessiblesBelow (κ : Cardinal.{u}) : Set (Set.Iio κ.ord) :=
  {α | α.1.IsInitial ∧ IsStronglyInaccessible α.1.card}

/-- A Mahlo cardinal is a strongly inaccessible cardinal below which the strongly inaccessible
cardinals form a stationary set. -/
structure IsMahlo (κ : Cardinal.{u}) : Prop where
  inaccessible : IsStronglyInaccessible κ
  stationary : IsStationary (inaccessiblesBelow κ)

theorem isClub_Ici {α : Type v} [LinearOrder α] (a : α) : IsClub (Set.Ici a) := by
  constructor
  · intro d hd hne _ b hb
    obtain ⟨c, hc⟩ := hne
    exact (hd hc).trans (hb.1 hc)
  · intro x
    exact ⟨max x a, le_max_right _ _, le_max_left _ _⟩

/-- The inaccessible cardinals below a Mahlo cardinal are unbounded in it. -/
theorem IsMahlo.unbounded {κ : Cardinal.{u}} (h : IsMahlo κ) :
    ∀ α < κ.ord, ∃ μ : Cardinal.{u}, α < μ.ord ∧ μ < κ ∧ IsStronglyInaccessible μ := by
  intro α hα
  have hs : α + 1 < κ.ord := h.inaccessible.isLimitOrd.2 α hα
  obtain ⟨β, hβ, hle⟩ := h.stationary (isClub_Ici (⟨α + 1, hs⟩ : Set.Iio κ.ord))
  obtain ⟨hinit, hinacc⟩ := hβ
  have hord : β.1.card.ord = β.1 := hinit
  refine ⟨β.1.card, ?_, ?_, hinacc⟩
  · rw [hord]
    exact (lt_add_one α).trans_le hle
  · rw [← Cardinal.lt_ord]
    exact β.2

theorem IsMahlo.exists_inaccessible_below {κ : Cardinal.{u}} (h : IsMahlo κ) :
    ∃ μ : Cardinal.{u}, μ < κ ∧ IsStronglyInaccessible μ := by
  obtain ⟨μ, _, hμ, hi⟩ := h.unbounded 0 h.inaccessible.isLimitOrd.1.bot_lt
  exact ⟨μ, hμ, hi⟩

/-! ## Measurable and strongly compact cardinals -/

/-- The underlying type of a cardinal, consisting of the ordinals below it. -/
abbrev CardinalType (κ : Cardinal.{u}) : Type u := κ.ord.ToType

theorem card_cardinalType (κ : Cardinal.{u}) : #(CardinalType κ) = κ := by
  rw [Cardinal.mk_toType, Cardinal.card_ord]

/-- A filter is κ-complete when it is closed under intersections of fewer than κ many sets. -/
abbrev IsCompleteFilter {α : Type u} (κ : Cardinal.{u}) (F : Filter α) : Prop :=
  CardinalInterFilter F κ

/-- An ultrafilter is nonprincipal when it contains no singleton. -/
def IsNonprincipal {α : Type u} (U : Ultrafilter α) : Prop :=
  ∀ x : α, ({x} : Set α) ∉ U

/-- A measurable cardinal carries a nonprincipal κ-complete ultrafilter. -/
structure IsMeasurable (κ : Cardinal.{u}) : Prop where
  aleph0_lt : ℵ₀ < κ
  exists_ultrafilter : ∃ U : Ultrafilter (CardinalType κ),
    IsNonprincipal U ∧ IsCompleteFilter κ (U : Filter (CardinalType κ))

/-- The two-valued measure associated with an ultrafilter. -/
noncomputable def ultrafilterMeasure {α : Type u} (U : Ultrafilter α) (s : Set α) : ℕ :=
  open Classical in if s ∈ U then 1 else 0

theorem ultrafilterMeasure_compl {α : Type u} (U : Ultrafilter α) (s : Set α) :
    ultrafilterMeasure U s + ultrafilterMeasure U sᶜ = 1 := by
  classical
  by_cases h : s ∈ U
  · have hc : sᶜ ∉ U := fun hc => (Ultrafilter.compl_mem_iff_notMem.1 hc) h
    simp [ultrafilterMeasure, h, hc]
  · have hc : sᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.2 h
    simp [ultrafilterMeasure, h, hc]

/-- A strongly compact cardinal: every proper κ-complete filter extends to a κ-complete
ultrafilter. -/
structure IsStronglyCompact (κ : Cardinal.{u}) : Prop where
  aleph0_lt : ℵ₀ < κ
  extend : ∀ (α : Type u) (F : Filter α), F.NeBot → IsCompleteFilter κ F →
    ∃ U : Ultrafilter α, (U : Filter α) ≤ F ∧ IsCompleteFilter κ (U : Filter α)

/-- The intersection of fewer than κ many sets of a κ-complete ultrafilter. -/
theorem ultrafilter_iInter_mem {α ι : Type u} {κ : Cardinal.{u}} {U : Ultrafilter α}
    (hU : IsCompleteFilter κ (U : Filter α)) (hι : #ι < κ) (s : ι → Set α)
    (hs : ∀ i, s i ∈ U) : (⋂ i, s i) ∈ U := by
  have := hU
  exact (Filter.cardinal_iInter_mem hι).2 hs

/-- A nonprincipal κ-complete ultrafilter contains no set of cardinality less than κ. -/
theorem not_mem_of_card_lt {α : Type u} {κ : Cardinal.{u}} {U : Ultrafilter α}
    (hn : IsNonprincipal U) (hU : IsCompleteFilter κ (U : Filter α))
    {s : Set α} (hs : #s < κ) : s ∉ U := by
  intro hmem
  have hc : (⋂ x : s, ({x.1} : Set α)ᶜ) ∈ U :=
    ultrafilter_iInter_mem hU hs _ (fun x => Ultrafilter.compl_mem_iff_notMem.2 (hn x.1))
  have hi := Filter.inter_mem hmem hc
  obtain ⟨y, hy, hy'⟩ := Ultrafilter.nonempty_of_mem hi
  exact (Set.mem_iInter.1 hy' ⟨y, hy⟩) rfl

theorem IsMeasurable.regular {κ : Cardinal.{u}} (h : IsMeasurable κ) : κ.ord.cof = κ := by
  obtain ⟨U, hn, hU⟩ := h.exists_ultrafilter
  apply le_antisymm (Ordinal.cof_ord_le κ)
  by_contra hlt
  have hlt' : κ.ord.cof < κ := lt_of_not_ge hlt
  obtain ⟨S, hS, hScard⟩ := Order.exists_cof_eq (CardinalType κ)
  have hSlt : #S < κ := by
    rw [hScard, Ordinal.cof_toType]
    exact hlt'
  -- Each initial segment below κ has cardinality less than κ.
  have hseg : ∀ a : CardinalType κ, #({x : CardinalType κ | x ≤ a}) < κ := by
    intro a
    have ha : (a : Ordinal.{u}) < κ.ord := a.toOrd.2
    have hsucc : (a : Ordinal.{u}) + 1 < κ.ord :=
      (isLimitOrd_initial h.aleph0_lt.le).2 _ ha
    let f : {x : CardinalType κ | x ≤ a} → Set.Iio ((a : Ordinal.{u}) + 1) :=
      fun x => ⟨(x.1 : Ordinal.{u}), by
        have hx : (x.1 : Ordinal.{u}) ≤ (a : Ordinal.{u}) := by
          exact (Ordinal.ToType.mk (o := κ.ord)).symm.monotone x.2
        exact hx.trans_lt (lt_add_one _)⟩
    have hf : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      apply (Ordinal.ToType.mk (o := κ.ord)).symm.injective
      apply Subtype.ext
      exact congrArg (fun z : Set.Iio ((a : Ordinal.{u}) + 1) => z.1) hxy
    let g : {x : CardinalType κ | x ≤ a} → ((a : Ordinal.{u}) + 1).ToType :=
      fun x => Ordinal.ToType.mk (f x)
    have hg : Function.Injective g := (Ordinal.ToType.mk).injective.comp hf
    have hle' := Cardinal.mk_le_of_injective hg
    rw [Cardinal.mk_toType] at hle'
    exact hle'.trans_lt (Cardinal.lt_ord.1 hsucc)
  have hc : (⋂ a : S, ({x : CardinalType κ | x ≤ a.1})ᶜ) ∈ U :=
    ultrafilter_iInter_mem hU hSlt _
      (fun a => Ultrafilter.compl_mem_iff_notMem.2 (not_mem_of_card_lt hn hU (hseg a.1)))
  obtain ⟨y, hy⟩ := Ultrafilter.nonempty_of_mem hc
  obtain ⟨a, ha, hya⟩ := hS y
  exact (Set.mem_iInter.1 hy ⟨a, ha⟩) hya

theorem IsMeasurable.strongLimit {κ : Cardinal.{u}} (h : IsMeasurable κ) :
    ∀ μ < κ, 2 ^ μ < κ := by
  classical
  obtain ⟨U, hn, hU⟩ := h.exists_ultrafilter
  intro μ hμ
  by_contra hle
  have hle' : #(CardinalType κ) ≤ #(Set μ.out) := by
    rw [card_cardinalType, Cardinal.mk_set, Cardinal.mk_out]
    exact le_of_not_gt hle
  obtain ⟨f⟩ := (Cardinal.le_def _ _).1 hle'
  let A : μ.out → Set (CardinalType κ) := fun i =>
    if {x | i ∈ f x} ∈ U then {x | i ∈ f x} else {x | i ∈ f x}ᶜ
  have hA : ∀ i, A i ∈ U := by
    intro i
    dsimp only [A]
    split_ifs with hi
    · exact hi
    · exact Ultrafilter.compl_mem_iff_notMem.2 hi
  have hinter : (⋂ i, A i) ∈ U :=
    ultrafilter_iInter_mem hU (by rwa [Cardinal.mk_out]) A hA
  obtain ⟨y, hy⟩ := Ultrafilter.nonempty_of_mem hinter
  have hsub : (⋂ i, A i) ⊆ {y} := by
    intro z hz
    apply Set.mem_singleton_iff.2
    apply f.injective
    ext i
    have hzi := Set.mem_iInter.1 hz i
    have hyi := Set.mem_iInter.1 hy i
    dsimp only [A] at hzi hyi
    split_ifs at hzi hyi with hi
    · exact iff_of_true hzi hyi
    · exact iff_of_false hzi hyi
  exact hn y (Filter.mem_of_superset hinter hsub)

/-- Every measurable cardinal is strongly inaccessible. -/
theorem IsMeasurable.isStronglyInaccessible {κ : Cardinal.{u}} (h : IsMeasurable κ) :
    IsStronglyInaccessible κ :=
  ⟨h.aleph0_lt, h.strongLimit, h.regular⟩

theorem IsMeasurable.modelsZFC {κ : Cardinal.{u}} (h : IsMeasurable κ) :
    ModelsZFC (V κ.ord : ZFSet.{u}) :=
  h.isStronglyInaccessible.modelsZFC

/-- A strongly compact regular cardinal is measurable. -/
theorem IsStronglyCompact.isMeasurable_of_regular {κ : Cardinal.{u}}
    (h : IsStronglyCompact κ) (hr : κ.ord.cof = κ) : IsMeasurable κ := by
  classical
  have hreg : κ.IsRegular := ⟨h.aleph0_lt.le, hr.ge⟩
  let F : Filter (CardinalType κ) := Filter.cocardinal (CardinalType κ) hreg
  have hF : F.NeBot := by
    have hne := (Filter.cocardinal_inf_principal_neBot_iff
      (α := CardinalType κ) (hreg := hreg) (s := Set.univ)).2
      (by rw [Cardinal.mk_univ, card_cardinalType])
    simpa using hne
  obtain ⟨U, hUF, hU⟩ := h.extend (CardinalType κ) F hF inferInstance
  refine ⟨h.aleph0_lt, U, ?_, hU⟩
  intro x hx
  have hc : ({x} : Set (CardinalType κ))ᶜ ∈ F := by
    apply Filter.compl_mem_cocardinal_of_card_lt
    simpa using (Cardinal.one_lt_aleph0.trans h.aleph0_lt)
  have hcU : ({x} : Set (CardinalType κ))ᶜ ∈ U := hUF hc
  exact (Ultrafilter.compl_mem_iff_notMem.1 hcU) hx

/-! ## Supercompact cardinals -/

/-- The subsets of α of cardinality less than κ. -/
def SmallSubsets (κ : Cardinal.{u}) (α : Type u) : Type u :=
  {s : Set α // #s < κ}

/-- A fine ultrafilter on the small subsets of α: for every element of α, the small subsets
containing it form a large set. -/
def IsFine {κ : Cardinal.{u}} {α : Type u} (U : Ultrafilter (SmallSubsets κ α)) : Prop :=
  ∀ x : α, {s : SmallSubsets κ α | x ∈ s.1} ∈ U

/-- A normal ultrafilter on small subsets: every choice function is constant on a large set. -/
def IsNormalUltrafilter {κ : Cardinal.{u}} {α : Type u}
    (U : Ultrafilter (SmallSubsets κ α)) : Prop :=
  ∀ f : SmallSubsets κ α → α,
    {s : SmallSubsets κ α | f s ∈ s.1} ∈ U →
    ∃ x : α, {s : SmallSubsets κ α | f s = x} ∈ U

/-- κ is λ-supercompact if the small subsets of λ carry a fine, normal, κ-complete ultrafilter. -/
def IsLambdaSupercompact (κ lam : Cardinal.{u}) : Prop :=
  ∃ U : Ultrafilter (SmallSubsets κ (CardinalType lam)),
    IsCompleteFilter κ (U : Filter (SmallSubsets κ (CardinalType lam))) ∧ IsFine U ∧ IsNormalUltrafilter U

/-- A supercompact cardinal is λ-supercompact for every cardinal λ ≥ κ. -/
structure IsSupercompact (κ : Cardinal.{u}) : Prop where
  aleph0_lt : ℵ₀ < κ
  supercompact : ∀ lam : Cardinal.{u}, κ ≤ lam → IsLambdaSupercompact κ lam

/-- The pushforward of a κ-complete ultrafilter is κ-complete. -/
theorem isCompleteFilter_map {α β : Type u} {κ : Cardinal.{u}} {U : Ultrafilter α}
    (hU : IsCompleteFilter κ (U : Filter α)) (f : α → β) :
    IsCompleteFilter κ ((U.map f : Ultrafilter β) : Filter β) := by
  constructor
  intro S hS hmem
  change f ⁻¹' (⋂₀ S) ∈ U
  rw [Set.preimage_sInter]
  have h := ultrafilter_iInter_mem hU hS (fun s : S => f ⁻¹' s.1) (fun s => hmem s.1 s.2)
  convert h using 1
  ext x
  simp

/-- Every supercompact cardinal is measurable. -/
theorem IsSupercompact.isMeasurable {κ : Cardinal.{u}} (h : IsSupercompact κ) :
    IsMeasurable κ := by
  classical
  obtain ⟨U, hU, hfine, _⟩ := h.supercompact κ le_rfl
  have hex : ∀ s : SmallSubsets κ (CardinalType κ), ∃ x : CardinalType κ, x ∉ s.1 := by
    intro s
    by_contra hall
    push Not at hall
    have hs : s.1 = Set.univ := Set.eq_univ_of_forall hall
    have hlt := s.2
    rw [hs, Cardinal.mk_univ, card_cardinalType] at hlt
    exact lt_irrefl _ hlt
  let f : SmallSubsets κ (CardinalType κ) → CardinalType κ := fun s => Classical.choose (hex s)
  refine ⟨h.aleph0_lt, U.map f, ?_, isCompleteFilter_map hU f⟩
  intro x hx
  have h1 : f ⁻¹' {x} ∈ U := hx
  have h2 := hfine x
  obtain ⟨s, hs1, hs2⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem h1 h2)
  have hfx : f s = x := hs1
  have hnot : f s ∉ s.1 := Classical.choose_spec (hex s)
  exact hnot (hfx ▸ hs2)

/-! ## Extendible and exacting cardinals -/

/-- κ is the critical point of an embedding j: κ is the least ordinal moved by j. -/
def HasCriticalPoint {M N : ZFSet.{u}} (j : ElemEmbedding M N) (κ : Cardinal.{u}) : Prop :=
  (∃ hκ : κ.ord.toZFSet ∈ M, (j ⟨κ.ord.toZFSet, hκ⟩).1 ≠ κ.ord.toZFSet) ∧
  ∀ α < κ.ord, ∃ hα : α.toZFSet ∈ M, (j ⟨α.toZFSet, hα⟩).1 = α.toZFSet

/-- An extendible cardinal: for every α > κ there is an elementary embedding
j : V_α → V_β with critical point κ such that j(κ) > α. -/
structure IsExtendible (κ : Cardinal.{u}) : Prop where
  aleph0_lt : ℵ₀ < κ
  extend : ∀ α : Ordinal.{u}, κ.ord < α →
    ∃ (β : Ordinal.{u}) (j : ElemEmbedding (V α) (V β)),
      HasCriticalPoint j κ ∧
      ∃ (hκ : κ.ord.toZFSet ∈ V α) (γ : Ordinal.{u}),
        (j ⟨κ.ord.toZFSet, hκ⟩).1 = γ.toZFSet ∧ α < γ

/-- An exacting cardinal (Aguilera–Bagaria–Lücke, Definition 2.4): for every ζ > λ there is
an elementary substructure X of V_ζ containing V_λ and λ, and an elementary embedding
j : X → V_ζ fixing λ but moving some ordinal below λ. -/
def IsExacting (lam : Cardinal.{u}) : Prop :=
  ∀ ζ : Ordinal.{u}, lam.ord < ζ →
    ∃ (X : ZFSet.{u}) (j : ElemEmbedding X (V ζ)),
      IsElementarySubstructure X (V ζ) ∧
      V lam.ord ⊆ X ∧
      ∃ hl : lam.ord.toZFSet ∈ X,
        (j ⟨lam.ord.toZFSet, hl⟩).1 = lam.ord.toZFSet ∧
        ∃ α < lam.ord, ∃ hα : α.toZFSet ∈ X,
          (j ⟨α.toZFSet, hα⟩).1 ≠ α.toZFSet

/-- The graph of the restriction of j to V_λ. -/
noncomputable def restrictionGraph {X Y : ZFSet.{u}} (j : ElemEmbedding X Y)
    (lam : Cardinal.{u}) : ZFSet.{u} :=
  ZFSet.range (fun x : ZFSet.sep (fun z => z ∈ V lam.ord) X =>
    ZFSet.pair x.1 (j ⟨x.1, (ZFSet.mem_sep.1 x.2).1⟩).1)

/-- An ultraexacting cardinal (Aguilera–Bagaria–Lücke, Definition 3.3): an exacting cardinal
whose witnessing embeddings can be chosen so that the restriction to V_λ belongs to X. -/
def IsUltraexacting (lam : Cardinal.{u}) : Prop :=
  ∀ ζ : Ordinal.{u}, lam.ord < ζ →
    ∃ (X : ZFSet.{u}) (j : ElemEmbedding X (V ζ)),
      IsElementarySubstructure X (V ζ) ∧
      V lam.ord ⊆ X ∧
      restrictionGraph j lam ∈ X ∧
      ∃ hl : lam.ord.toZFSet ∈ X,
        (j ⟨lam.ord.toZFSet, hl⟩).1 = lam.ord.toZFSet ∧
        ∃ α < lam.ord, ∃ hα : α.toZFSet ∈ X,
          (j ⟨α.toZFSet, hα⟩).1 ≠ α.toZFSet

theorem IsUltraexacting.isExacting {lam : Cardinal.{u}} (h : IsUltraexacting lam) :
    IsExacting lam := by
  intro ζ hζ
  obtain ⟨X, j, hX, hV, _, hj⟩ := h ζ hζ
  exact ⟨X, j, hX, hV, hj⟩

end ImOdLc
