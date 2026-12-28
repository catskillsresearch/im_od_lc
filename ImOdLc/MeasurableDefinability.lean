module

public import ImOdLc.Definability

/-!
# First-order definability of measurable cardinals

Measurability is expressed by a first-order formula about nonprincipal complete ultrafilters.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Order Cardinal Filter

namespace ImOdLc

/-- An ordinal is a limit ordinal precisely when it is nonzero and closed under successors. -/
def IsLimitSet (w : ZFSet.{u}) : Prop :=
  w.IsOrdinal ∧ w ≠ ∅ ∧ ∀ x ∈ w, insert x x ∈ w

theorem isLimitSet_toZFSet (α : Ordinal.{u}) :
    IsLimitSet α.toZFSet ↔ IsLimitOrd α := by
  constructor
  · rintro ⟨_, h0, hs⟩
    constructor
    · rintro rfl
      exact h0 Ordinal.toZFSet_zero
    · intro β hβ
      have := hs β.toZFSet ((toZFSet_mem_iff _ _).2 hβ)
      rw [← toZFSet_succ] at this
      exact (toZFSet_mem_iff _ _).1 this
  · rintro ⟨h0, hs⟩
    refine ⟨ZFSet.isOrdinal_toZFSet α, ?_, ?_⟩
    · intro h
      apply h0
      apply Ordinal.toZFSet_injective
      rw [h, Ordinal.toZFSet_zero]
    · intro x hx
      obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
      rw [← toZFSet_succ]
      exact (toZFSet_mem_iff _ _).2 (hs β hβ)

theorem isLimitSet_iff (w : ZFSet.{u}) :
    IsLimitSet w ↔ ∃ α : Ordinal.{u}, w = α.toZFSet ∧ IsLimitOrd α := by
  constructor
  · intro h
    refine ⟨w.rank, h.1.toZFSet_rank_eq.symm, ?_⟩
    rw [← isLimitSet_toZFSet, h.1.toZFSet_rank_eq]
    exact h
  · rintro ⟨α, rfl, h⟩
    exact (isLimitSet_toZFSet α).2 h

theorem omega_le_limit {α : Ordinal.{u}} (hα : IsLimitOrd α) : Ordinal.omega0 ≤ α :=
  Ordinal.omega0_le_of_isSuccLimit ((isLimitOrd_iff_isSuccLimit α).1 hα)

namespace UniformDef

variable {𝒞 : ZFClass.{u} → Prop} [TransitiveCollection 𝒞] {α : Type}

theorem limitSet (w : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => IsLimitSet (a w)) := by
  apply UniformDef.congr
    (P := fun D a => (a w).IsOrdinal ∧ ¬ a w = ∅ ∧
      ∀ x ∈ a w, ∃ y ∈ a w, y = insert x x)
  · definability
  · intro D _ a _
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := h3 x hx
      exact hy
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun x hx => ⟨_, h3 x hx, rfl⟩⟩

theorem omega (w : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => a w = ZFSet.omega) := by
  apply UniformDef.congr
    (P := fun D a => IsLimitSet (a w) ∧ ∀ x ∈ a w, ¬ IsLimitSet x)
  · definability
  · intro D _ a _
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨β, hb, hl⟩ := (isLimitSet_iff _).1 h1
      have hle := omega_le_limit hl
      have he : β = Ordinal.omega0 := by
        apply le_antisymm _ hle
        by_contra hn
        have hlt : Ordinal.omega0 < β := lt_of_not_ge hn
        apply h2 Ordinal.omega0.toZFSet
        · rw [hb]
          exact (toZFSet_mem_iff _ _).2 hlt
        · exact (isLimitSet_toZFSet _).2 isLimitOrd_omega
      rw [hb, he, toZFSet_omega0]
    · intro h
      rw [h, ← toZFSet_omega0]
      refine ⟨(isLimitSet_toZFSet _).2 isLimitOrd_omega, ?_⟩
      intro x hx hl
      obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
      exact (not_le_of_gt hβ) (omega_le_limit ((isLimitSet_toZFSet _).1 hl))

end UniformDef

/-- The graph of an arbitrary function on a set. -/
noncomputable def funcGraph (x : ZFSet.{u}) (f : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (fun y : ↥x => ZFSet.pair y.1 (f y.1))

@[simp] theorem graphMem_funcGraph {x : ZFSet.{u}} {f : ZFSet.{u} → ZFSet.{u}}
    {a b : ZFSet.{u}} :
    GraphMem (funcGraph x f) a b ↔ a ∈ x ∧ f a = b := by
  rw [GraphMem, funcGraph, ZFSet.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 hy
    subst h1
    exact ⟨y.2, h2⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

theorem funcGraph_isFunc {x y : ZFSet.{u}} {f : ZFSet.{u} → ZFSet.{u}}
    (h : ∀ a ∈ x, f a ∈ y) : ZFSet.IsFunc x y (funcGraph x f) := by
  constructor
  · intro p hp
    obtain ⟨a, rfl⟩ := ZFSet.mem_range.1 hp
    exact ZFSet.pair_mem_prod.2 ⟨a.2, h _ a.2⟩
  · intro a ha
    refine ⟨f a, graphMem_funcGraph.2 ⟨ha, rfl⟩, ?_⟩
    intro b hb
    exact (graphMem_funcGraph.1 hb).2.symm

/-- Intersection of the values of a family of subsets of k indexed by γ. -/
noncomputable def indexedInter (k γ f : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∀ i ∈ γ, ∀ X, GraphMem f i X → z ∈ X) k

/-- A nonprincipal ultrafilter on k closed under intersections indexed by elements of k. -/
structure IsSetMeasure (k W : ZFSet.{u}) : Prop extends IsSetUltrafilter k W where
  nonprincipal : ∀ x ∈ k, ({x} : ZFSet.{u}) ∉ W
  complete : ∀ γ ∈ k, ∀ f, ZFSet.IsFunc γ W f → indexedInter k γ f ∈ W

/-- Decode a set-theoretic ultrafilter into an ultrafilter on a cardinal. -/
noncomputable def decodeUltrafilter (κ : Cardinal.{u}) (W : ZFSet.{u})
    (h : IsSetUltrafilter κ.ord.toZFSet W) : Ultrafilter (CardinalType κ) := by
  let F : Filter (CardinalType κ) :=
    { sets := {s | encodeSubset κ s ∈ W}
      univ_sets := by
        have : encodeSubset κ Set.univ = κ.ord.toZFSet := by
          have hb := h.subsets _ h.base
          have he := encode_decode hb
          rw [← he]
          congr 1
          ext ξ
          simp only [decodeSubset, Set.mem_ofPred_eq, Set.mem_univ, true_iff]
          exact (toZFSet_mem_iff _ _).2 ξ.toOrd.2
        change encodeSubset κ Set.univ ∈ W
        rw [this]
        exact h.base
      sets_of_superset := by
        intro s t hs hst
        apply h.upward (encodeSubset κ s) hs (encodeSubset κ t) (encodeSubset_subset κ t)
        intro z hz
        obtain ⟨ξ, hξ, rfl⟩ := mem_encodeSubset.1 hz
        exact mem_encodeSubset.2 ⟨ξ, hst hξ, rfl⟩
      inter_sets := by
        intro s t hs ht
        have he : encodeSubset κ (s ∩ t) = encodeSubset κ s ∩ encodeSubset κ t := by
          ext z
          rw [ZFSet.mem_inter]
          constructor
          · intro hz
            obtain ⟨ξ, hξ, rfl⟩ := mem_encodeSubset.1 hz
            exact ⟨(ordinal_mem_encodeSubset ξ).2 hξ.1,
              (ordinal_mem_encodeSubset ξ).2 hξ.2⟩
          · rintro ⟨h1, h2⟩
            obtain ⟨ξ, hξ, rfl⟩ := mem_encodeSubset.1 h1
            exact (ordinal_mem_encodeSubset ξ).2 ⟨hξ, (ordinal_mem_encodeSubset ξ).1 h2⟩
        change encodeSubset κ (s ∩ t) ∈ W
        rw [he]
        exact h.inter _ hs _ ht }
  apply Ultrafilter.ofComplNotMemIff F
  intro s
  change encodeSubset κ sᶜ ∉ W ↔ encodeSubset κ s ∈ W
  have hc : ZFSet.sep (fun z => z ∉ encodeSubset κ s) κ.ord.toZFSet =
      encodeSubset κ sᶜ := by
    ext z
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨hz, hn⟩
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hz
      let ξ : CardinalType κ := Ordinal.ToType.mk ⟨α, hα⟩
      have hξ : (ξ : Ordinal.{u}) = α := by
        change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨α, hα⟩) : Set.Iio κ.ord).1 = α
        simp
      refine mem_encodeSubset.2 ⟨ξ, ?_, by rw [hξ]⟩
      intro hs
      apply hn
      exact mem_encodeSubset.2 ⟨ξ, hs, by rw [hξ]⟩
    · intro hz
      obtain ⟨ξ, hξ, rfl⟩ := mem_encodeSubset.1 hz
      exact ⟨encodeSubset_subset κ _ hz,
        fun hs => hξ ((ordinal_mem_encodeSubset ξ).1 hs)⟩
  constructor
  · intro hn
    rcases h.ultra _ (encodeSubset_subset κ s) with hs | hs
    · exact hs
    · rw [hc] at hs
      exact (hn hs).elim
  · intro hs hn
    have hi := h.inter _ hs _ hn
    have he : encodeSubset κ s ∩ encodeSubset κ sᶜ = ∅ := by
      ext z
      rw [ZFSet.mem_inter]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨ξ, hξ, rfl⟩ := mem_encodeSubset.1 h1
        exact (((ordinal_mem_encodeSubset ξ).1 h2) hξ).elim
      · intro hz
        exact (ZFSet.notMem_empty z hz).elim
    rw [he] at hi
    exact h.empty hi

theorem mem_decodeUltrafilter {κ : Cardinal.{u}} {W : ZFSet.{u}}
    (h : IsSetUltrafilter κ.ord.toZFSet W) (s : Set (CardinalType κ)) :
    s ∈ decodeUltrafilter κ W h ↔ encodeSubset κ s ∈ W := Iff.rfl

/-- The value of a set-theoretic function, or the empty set if no value exists. -/
noncomputable def funcValue (f x : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃ y, GraphMem f x y then Classical.choose h else ∅

theorem funcValue_graph {x y f a : ZFSet.{u}} (hf : ZFSet.IsFunc x y f) (ha : a ∈ x) :
    GraphMem f a (funcValue f a) := by
  classical
  have h : ∃ b, GraphMem f a b := (hf.2 a ha).exists
  simp only [funcValue, dite_eq_left h]
  exact Classical.choose_spec h

theorem funcValue_mem {x y f a : ZFSet.{u}} (hf : ZFSet.IsFunc x y f) (ha : a ∈ x) :
    funcValue f a ∈ y :=
  (ZFSet.pair_mem_prod.1 (hf.1 (funcValue_graph hf ha))).2

theorem funcValue_eq {x y f a b : ZFSet.{u}} (hf : ZFSet.IsFunc x y f)
    (h : GraphMem f a b) : funcValue f a = b := by
  have ha := (ZFSet.pair_mem_prod.1 (hf.1 h)).1
  obtain ⟨w, _, hw⟩ := hf.2 a ha
  exact (hw _ (funcValue_graph hf ha)).trans (hw _ h).symm

theorem funcGraph_funcValue {x y f : ZFSet.{u}} (hf : ZFSet.IsFunc x y f) :
    funcGraph x (funcValue f) = f := by
  ext p
  constructor
  · intro hp
    obtain ⟨b, rfl⟩ := ZFSet.mem_range.1 hp
    exact funcValue_graph hf b.2
  · intro hp
    obtain ⟨b, hb, c, _, rfl⟩ := ZFSet.mem_prod.1 (hf.1 hp)
    exact graphMem_funcGraph.2 ⟨hb, funcValue_eq hf hp⟩

/-- Encode a measure on a measurable cardinal. -/
theorem encodeUltrafilter_isSetMeasure {κ : Cardinal.{u}}
    {U : Ultrafilter (CardinalType κ)} (hn : IsNonprincipal U)
    (hU : IsCompleteFilter κ (U : Filter (CardinalType κ))) :
    IsSetMeasure κ.ord.toZFSet (encodeUltrafilter κ U) := by
  refine { encodeUltrafilter_isSetUltrafilter κ U with nonprincipal := ?_, complete := ?_ }
  · intro x hx hs
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
    let ξ : CardinalType κ := Ordinal.ToType.mk ⟨α, hα⟩
    have hξ : (ξ : Ordinal.{u}) = α := by
      change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨α, hα⟩) : Set.Iio κ.ord).1 = α
      simp
    apply hn ξ
    have hd := (mem_encodeUltrafilter.1 hs).2
    convert hd using 1
    ext η
    simp only [Set.mem_singleton_iff, decodeSubset, Set.mem_ofPred_eq, ZFSet.mem_singleton]
    constructor
    · rintro rfl
      rw [hξ]
    · intro he
      have : (η : Ordinal.{u}) = (ξ : Ordinal.{u}) := by
        rw [hξ]
        exact Ordinal.toZFSet_injective he
      exact (Ordinal.ToType.mk (o := κ.ord)).symm.injective (Subtype.ext this)
  · intro γ hγ f hf
    obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hγ
    let S : Set (Set (CardinalType κ)) :=
      Set.range (fun i : Shrink.{u} ↥(β.toZFSet : ZFSet.{u}) =>
        decodeSubset κ (funcValue f ((equivShrink _).symm i).1))
    have hcard : #S < κ := by
      have h1 : #S ≤ (β.toZFSet : ZFSet.{u}).card := Cardinal.mk_range_le
      rw [Ordinal.card_toZFSet] at h1
      exact h1.trans_lt (Cardinal.lt_ord.1 hβ)
    have hS : ∀ s ∈ S, s ∈ U := by
      rintro s ⟨i, rfl⟩
      exact (mem_encodeUltrafilter.1 (funcValue_mem hf ((equivShrink _).symm i).2)).2
    have hinter : ⋂₀ S ∈ U := hU.cardinal_sInter_mem S hcard hS
    rw [mem_encodeUltrafilter]
    refine ⟨ZFSet.sep_subset, Filter.mem_of_superset hinter ?_⟩
    intro ξ hξ
    dsimp only [decodeSubset, Set.mem_ofPred_eq]
    rw [indexedInter, ZFSet.mem_sep]
    refine ⟨(toZFSet_mem_iff _ _).2 ξ.toOrd.2, ?_⟩
    intro i hi X hX
    let j : Shrink.{u} ↥(β.toZFSet : ZFSet.{u}) := equivShrink _ ⟨i, hi⟩
    have hm : decodeSubset κ (funcValue f i) ∈ S := ⟨j, by simp [j]⟩
    have := Set.mem_sInter.1 hξ _ hm
    change (ξ : Ordinal.{u}).toZFSet ∈ funcValue f i at this
    rwa [funcValue_eq hf hX] at this

/-- Decode a set-theoretic measure on a cardinal. -/
theorem decodeUltrafilter_measure {κ : Cardinal.{u}} {W : ZFSet.{u}}
    (h : IsSetMeasure κ.ord.toZFSet W) :
    IsNonprincipal (decodeUltrafilter κ W h.toIsSetUltrafilter) ∧
      IsCompleteFilter κ (decodeUltrafilter κ W h.toIsSetUltrafilter : Filter (CardinalType κ)) := by
  classical
  constructor
  · intro ξ hξ
    change encodeSubset κ {ξ} ∈ W at hξ
    have he : encodeSubset κ {ξ} = {(ξ : Ordinal.{u}).toZFSet} := by
      ext z
      simp [eq_comm]
    rw [he] at hξ
    exact h.nonprincipal _ ((toZFSet_mem_iff _ _).2 ξ.toOrd.2) hξ
  · refine ⟨?_⟩
    intro S hS hSU
    change encodeSubset κ (⋂₀ S) ∈ W
    change ∀ s ∈ S, encodeSubset κ s ∈ W at hSU
    -- Enumerate S by the initial ordinal of its cardinality.
    let μ : Cardinal.{u} := #S
    have hμ : μ.ord < κ.ord := Cardinal.ord_lt_ord.2 hS
    have hequiv : Nonempty (μ.ord.ToType ≃ S) := by
      apply Cardinal.eq.1
      rw [Cardinal.mk_toType, Cardinal.card_ord]
    let e := Classical.choice hequiv
    let g : ZFSet.{u} → ZFSet.{u} := fun z =>
      if hz : ∃ η : μ.ord.ToType, (η : Ordinal.{u}).toZFSet = z then
        encodeSubset κ (e (Classical.choose hz)).1
      else ∅
    let f := funcGraph μ.ord.toZFSet g
    have hg : ∀ η : μ.ord.ToType,
        g (η : Ordinal.{u}).toZFSet = encodeSubset κ (e η).1 := by
      intro η
      have hz : ∃ η' : μ.ord.ToType, (η' : Ordinal.{u}).toZFSet =
          (η : Ordinal.{u}).toZFSet := ⟨η, rfl⟩
      simp only [g, dite_eq_left hz]
      have hc := Classical.choose_spec hz
      have : Classical.choose hz = η :=
        (Ordinal.ToType.mk (o := μ.ord)).symm.injective
          (Subtype.ext (Ordinal.toZFSet_injective hc))
      rw [this]
    have hf : ZFSet.IsFunc μ.ord.toZFSet W f := by
      apply funcGraph_isFunc
      intro z hz
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hz
      let η : μ.ord.ToType := Ordinal.ToType.mk ⟨α, hα⟩
      have hη : (η : Ordinal.{u}) = α := by
        change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨α, hα⟩) : Set.Iio μ.ord).1 = α
        simp
      rw [← hη, hg]
      exact hSU _ (e η).2
    have hi := h.complete _ ((toZFSet_mem_iff _ _).2 hμ) f hf
    apply h.upward _ hi _ (encodeSubset_subset κ _)
    intro z hz
    rw [indexedInter, ZFSet.mem_sep] at hz
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hz.1
    let ξ : CardinalType κ := Ordinal.ToType.mk ⟨α, hα⟩
    have hξ : (ξ : Ordinal.{u}) = α := by
      change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨α, hα⟩) : Set.Iio κ.ord).1 = α
      simp
    refine mem_encodeSubset.2 ⟨ξ, ?_, by rw [hξ]⟩
    apply Set.mem_sInter.2
    intro s hs
    let η := e.symm ⟨s, hs⟩
    have hη : (η : Ordinal.{u}).toZFSet ∈ μ.ord.toZFSet :=
      (toZFSet_mem_iff _ _).2 η.toOrd.2
    have hv := hz.2 _ hη (g (η : Ordinal.{u}).toZFSet)
      (graphMem_funcGraph.2 ⟨hη, rfl⟩)
    rw [hg] at hv
    have hes : (e η).1 = s := by simp [η]
    rw [hes] at hv
    exact (ordinal_mem_encodeSubset ξ).1 (by rw [hξ]; exact hv)

/-- An ordinal carrying a nonprincipal ultrafilter complete under its own elements is a
measurable cardinal. -/
def IsMeasurableSet (k : ZFSet.{u}) : Prop :=
  k.IsOrdinal ∧ ZFSet.omega ∈ k ∧ ∃ W, IsSetMeasure k W

theorem measurableSet_of_isMeasurable {κ : Cardinal.{u}} (hκ : IsMeasurable κ) :
    IsMeasurableSet κ.ord.toZFSet := by
  obtain ⟨U, hn, hU⟩ := hκ.exists_ultrafilter
  refine ⟨ZFSet.isOrdinal_toZFSet _, ?_, _, encodeUltrafilter_isSetMeasure hn hU⟩
  rw [← toZFSet_omega0, toZFSet_mem_iff, ← initial_aleph0]
  exact initial_strictMono hκ.aleph0_lt

theorem isMeasurable_of_measurableSet {k : ZFSet.{u}} (h : IsMeasurableSet k) :
    ∃ κ : Cardinal.{u}, k = κ.ord.toZFSet ∧ IsMeasurable κ := by
  classical
  obtain ⟨ho, hω, W, hW⟩ := h
  let α := k.rank
  have hk : k = α.toZFSet := ho.toZFSet_rank_eq.symm
  let κ := α.card
  have hle : κ.ord ≤ α := Cardinal.ord_card_le α
  have heq : κ.ord = α := by
    by_contra hne
    have hlt : κ.ord < α := lt_of_le_of_ne hle hne
    -- A smaller ordinal enumerates k, so k splits into fewer than k singletons.
    have hcard : #(κ.ord.ToType) = #(α.ToType) := by
      rw [Cardinal.mk_toType, Cardinal.mk_toType, Cardinal.card_ord]
    let e : κ.ord.ToType ≃ α.ToType := Classical.choice (Cardinal.eq.1 hcard)
    let g : ZFSet.{u} → ZFSet.{u} := fun z =>
      if hz : ∃ η : κ.ord.ToType, (η : Ordinal.{u}).toZFSet = z then
        k \ {(e (Classical.choose hz) : Ordinal.{u}).toZFSet}
      else ∅
    have hg : ∀ η : κ.ord.ToType,
        g (η : Ordinal.{u}).toZFSet = k \ {(e η : Ordinal.{u}).toZFSet} := by
      intro η
      have hz : ∃ η' : κ.ord.ToType, (η' : Ordinal.{u}).toZFSet =
          (η : Ordinal.{u}).toZFSet := ⟨η, rfl⟩
      simp only [g, dite_eq_left hz]
      have hc := Classical.choose_spec hz
      have : Classical.choose hz = η :=
        (Ordinal.ToType.mk (o := κ.ord)).symm.injective
          (Subtype.ext (Ordinal.toZFSet_injective hc))
      rw [this]
    have hcomp : ∀ x ∈ k, k \ {x} ∈ W := by
      intro x hx
      have hs : ({x} : ZFSet.{u}) ⊆ k := by
        intro y hy
        rw [ZFSet.mem_singleton] at hy
        exact hy ▸ hx
      rcases hW.ultra _ hs with h1 | h1
      · exact (hW.nonprincipal x hx h1).elim
      · have he : ZFSet.sep (fun z => z ∉ ({x} : ZFSet.{u})) k = k \ {x} := by
          ext z
          simp
        rwa [he] at h1
    let f := funcGraph κ.ord.toZFSet g
    have hf : ZFSet.IsFunc κ.ord.toZFSet W f := by
      apply funcGraph_isFunc
      intro z hz
      obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hz
      let η : κ.ord.ToType := Ordinal.ToType.mk ⟨β, hβ⟩
      have hη : (η : Ordinal.{u}) = β := by
        change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨β, hβ⟩) : Set.Iio κ.ord).1 = β
        simp
      rw [← hη, hg]
      apply hcomp
      rw [hk]
      exact (toZFSet_mem_iff _ _).2 (e η).toOrd.2
    have hκk : κ.ord.toZFSet ∈ k := by
      rw [hk]
      exact (toZFSet_mem_iff _ _).2 hlt
    have hi := hW.complete _ hκk f hf
    have hempty : indexedInter k κ.ord.toZFSet f = ∅ := by
      ext z
      simp only [ZFSet.notMem_empty, iff_false]
      intro hz
      rw [indexedInter, ZFSet.mem_sep] at hz
      have hzk : z ∈ α.toZFSet := hk ▸ hz.1
      obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hzk
      let ξ : α.ToType := Ordinal.ToType.mk ⟨β, hβ⟩
      have hξ : (ξ : Ordinal.{u}) = β := by
        change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨β, hβ⟩) : Set.Iio α).1 = β
        simp
      let η := e.symm ξ
      have hη : (η : Ordinal.{u}).toZFSet ∈ κ.ord.toZFSet :=
        (toZFSet_mem_iff _ _).2 η.toOrd.2
      have hv := hz.2 _ hη _ (graphMem_funcGraph.2 ⟨hη, rfl⟩)
      rw [hg, ZFSet.mem_sdiff] at hv
      apply hv.2
      simp [η, hξ]
    rw [hempty] at hi
    exact hW.empty hi
  have hkκ : k = κ.ord.toZFSet := by rw [hk, heq]
  refine ⟨κ, hkκ, ?_, ?_⟩
  · rw [hkκ, ← toZFSet_omega0, toZFSet_mem_iff, ← initial_aleph0] at hω
    exact initial_strictMono.lt_iff_lt.1 hω
  · rw [hkκ] at hW
    exact ⟨decodeUltrafilter κ W hW.toIsSetUltrafilter, decodeUltrafilter_measure hW⟩

theorem measurableSet_iff (k : ZFSet.{u}) :
    IsMeasurableSet k ↔ ∃ κ : Cardinal.{u}, k = κ.ord.toZFSet ∧ IsMeasurable κ :=
  ⟨isMeasurable_of_measurableSet, fun ⟨_, hk, hκ⟩ => hk ▸ measurableSet_of_isMeasurable hκ⟩

namespace UniformDef

variable {𝒞 : ZFClass.{u} → Prop} {α : Type}

theorem indexedInter [TransitiveCollection 𝒞] (i k γ f : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) =>
      a i = ImOdLc.indexedInter (a k) (a γ) (a f)) := by
  apply UniformDef.congr
    (P := fun D a =>
      (∀ z ∈ a i, z ∈ a k ∧ ∀ j ∈ a γ, ∀ X ∈ D, GraphMem (a f) j X → z ∈ X) ∧
      (∀ z ∈ a k, (∀ j ∈ a γ, ∀ X ∈ D, GraphMem (a f) j X → z ∈ X) → z ∈ a i))
  · definability
  · intro D hD a ha
    have hT : ClassTransitive D := TransitiveCollection.transitive hD
    have key : ∀ z,
        (∀ j ∈ a γ, ∀ X ∈ D, GraphMem (a f) j X → z ∈ X) ↔
        (∀ j ∈ a γ, ∀ X, GraphMem (a f) j X → z ∈ X) := by
      intro z
      constructor
      · intro h j hj X hX
        exact h j hj X (pair_components_mem hT (ha f) hX).2 hX
      · intro h j hj X _ hX
        exact h j hj X hX
    simp only [key]
    constructor
    · rintro ⟨h1, h2⟩
      ext z
      rw [ImOdLc.indexedInter, ZFSet.mem_sep]
      exact ⟨h1 z, fun h => h2 z h.1 h.2⟩
    · intro h
      rw [h]
      simp only [ImOdLc.indexedInter, ZFSet.mem_sep]
      exact ⟨fun _ h => h, fun _ h1 h2 => ⟨h1, h2⟩⟩

theorem setUltrafilter [ClosedCollection 𝒞] (k w : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => IsSetUltrafilter (a k) (a w)) := by
  apply UniformDef.congr
    (P := fun D a =>
      (∀ X ∈ a w, X ⊆ a k) ∧ a k ∈ a w ∧
      (∀ e ∈ D, e = ∅ → ¬ e ∈ a w) ∧
      (∀ X ∈ a w, ∀ Y ∈ a w, ∃ Z ∈ a w, Z = X ∩ Y) ∧
      (∀ X ∈ a w, ∀ Y ∈ D, Y ⊆ a k → X ⊆ Y → Y ∈ a w) ∧
      (∀ X ∈ D, X ⊆ a k → X ∈ a w ∨ ∃ Y ∈ a w, Y = a k \ X))
  · definability
  · intro D hD a ha
    have hC : ClosedClass D := ClosedCollection.closed hD
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨h1, h2, h3 ∅ hC.2.1 rfl, ?_, ?_, ?_⟩
      · intro X hX Y hY
        obtain ⟨Z, hZ, rfl⟩ := h4 X hX Y hY
        exact hZ
      · intro X hX Y hY hXY
        exact h5 X hX Y (hC.subset (ha k) hY) hY hXY
      · intro X hX
        rcases h6 X (hC.subset (ha k) hX) hX with h | ⟨Y, hY, rfl⟩
        · exact Or.inl h
        · exact Or.inr hY
    · intro h
      refine ⟨h.subsets, h.base, ?_, ?_, ?_, ?_⟩
      · rintro e _ rfl
        exact h.empty
      · intro X hX Y hY
        exact ⟨_, h.inter X hX Y hY, rfl⟩
      · intro X hX Y _ hY hXY
        exact h.upward X hX Y hY hXY
      · intro X _ hX
        rcases h.ultra X hX with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨_, h1, rfl⟩

theorem setMeasure [ClosedCollection 𝒞] (k w : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => IsSetMeasure (a k) (a w)) := by
  apply UniformDef.congr
    (P := fun D a =>
      IsSetUltrafilter (a k) (a w) ∧
      (∀ x ∈ a k, ∀ s ∈ D, s = {x} → ¬ s ∈ a w) ∧
      (∀ γ ∈ a k, ∀ f ∈ D, ZFSet.IsFunc γ (a w) f →
        ∃ i ∈ a w, i = ImOdLc.indexedInter (a k) γ f))
  · definability
  · intro D hD a ha
    have hC : ClosedClass D := ClosedCollection.closed hD
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine { h1 with nonprincipal := ?_, complete := ?_ }
      · intro x hx
        exact h2 x hx _ (hC.singleton (hC.1 _ (ha k) x hx)) rfl
      · intro γ hγ f hf
        have hfD : f ∈ D :=
          hC.subset (hC.prod (hC.1 _ (ha k) γ hγ) (ha w)) hf.1
        obtain ⟨i, hi, rfl⟩ := h3 γ hγ f hfD hf
        exact hi
    · intro h
      exact ⟨h.toIsSetUltrafilter,
        fun x hx s _ hs => hs ▸ h.nonprincipal x hx,
        fun γ hγ f _ hf => ⟨_, h.complete γ hγ f hf, rfl⟩⟩

theorem measurableSet [ClosedCollection 𝒞] (k : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => IsMeasurableSet (a k)) := by
  apply UniformDef.congr
    (P := fun D a => (a k).IsOrdinal ∧
      (∃ w ∈ a k, w = ZFSet.omega) ∧ ∃ W ∈ D, IsSetMeasure (a k) W)
  · definability
  · intro D hD a ha
    have hC : ClosedClass D := ClosedCollection.closed hD
    constructor
    · rintro ⟨h1, ⟨w, hw, rfl⟩, W, _, hW⟩
      exact ⟨h1, hw, W, hW⟩
    · rintro ⟨h1, h2, W, hW⟩
      refine ⟨h1, ⟨_, h2, rfl⟩, W, ?_, hW⟩
      apply hC.subset (hC.powerset (ha k))
      intro X hX
      exact ZFSet.mem_powerset.2 (hW.subsets X hX)

end UniformDef

/-- The least measurable cardinal, expressed as a set. -/
def IsLeastMeasurableSet (k : ZFSet.{u}) : Prop :=
  IsMeasurableSet k ∧ ∀ x ∈ k, ¬ IsMeasurableSet x

theorem UniformDef.leastMeasurableSet {𝒞 : ZFClass.{u} → Prop} [ClosedCollection 𝒞]
    {α : Type} (k : α) :
    UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => IsLeastMeasurableSet (a k)) := by
  unfold IsLeastMeasurableSet
  definability

theorem leastMeasurableSet_iff {k : ZFSet.{u}} :
    IsLeastMeasurableSet k ↔
      ∃ κ : Cardinal.{u}, k = κ.ord.toZFSet ∧ IsLeastMeasurable κ := by
  constructor
  · rintro ⟨hk, hmin⟩
    obtain ⟨κ, rfl, hκ⟩ := (measurableSet_iff k).1 hk
    refine ⟨κ, rfl, hκ, ?_⟩
    intro μ hμ hm
    exact hmin _ ((toZFSet_mem_iff _ _).2 (initial_strictMono hμ))
      (measurableSet_of_isMeasurable hm)
  · rintro ⟨κ, rfl, hκ, hmin⟩
    refine ⟨measurableSet_of_isMeasurable hκ, ?_⟩
    intro x hx hm
    obtain ⟨μ, rfl, hμ⟩ := (measurableSet_iff x).1 hm
    exact hmin μ (initial_strictMono.lt_iff_lt.1 ((toZFSet_mem_iff _ _).1 hx)) hμ

/-- A single first-order formula defines the least measurable cardinal uniformly in every
closed transitive class. -/
theorem exists_leastMeasurableFormula :
    ∃ φ : SetFormula (Fin 1), ∀ D : ZFClass.{u}, ClosedClass D →
      ∀ a : Fin 1 → ZFSet.{u}, (∀ i, a i ∈ D) →
        (CSat D φ a ↔ IsLeastMeasurableSet (a 0)) :=
  UniformDef.leastMeasurableSet (𝒞 := ClosedClass) (0 : Fin 1)

end ImOdLc
