module

public import ImOdLc.Constructible

/-!
# Scott's theorem on measurable cardinals and constructible sets

Scott (1961) showed that the existence of a measurable cardinal implies V ≠ L.
This file develops the transfer argument through the ultrapower embedding. The final theorem
carries the definability and absoluteness of the least measurable cardinal as an explicit
hypothesis.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Order Cardinal Filter

namespace ImOdLc

/-- V = L holds locally at θ when V_θ and L_θ agree. -/
def LocallyConstructible (θ : Ordinal.{u}) : Prop :=
  (V θ : ZFSet.{u}) = Lstage θ

theorem VEqualsL_iff_locally :
    VEqualsL.{u} ↔ ∀ θ : Ordinal.{u}, ∀ x ∈ (V θ : ZFSet.{u}), x ∈ L := by
  constructor
  · intro h _ x _
    exact h x
  · intro h x
    obtain ⟨θ, hθ⟩ := exists_mem_V x
    exact h θ x hθ

/-- The formula asserting that a variable is an ordinal. -/
noncomputable def ordinalFormula {α : Type v} (i : α) : SetFormula α :=
  let trans : ∀ {β : Type v}, β → SetFormula β := fun k =>
    allFormula ((memFormula (Sum.inr ()) (Sum.inl k)).imp
      (allFormula ((memFormula (Sum.inr ()) (Sum.inl (Sum.inr ()))).imp
        (memFormula (Sum.inr ()) (Sum.inl (Sum.inl k))))))
  trans i ⊓ allFormula ((memFormula (Sum.inr ()) (Sum.inl i)).imp (trans (Sum.inr ())))

theorem realize_ordinalFormula {M : ZFSet.{u}} (hM : M.IsTransitive) {α : Type v}
    (i : α) (a : α → M) :
    (ordinalFormula i).Realize a ↔ (a i).1.IsOrdinal := by
  simp only [ordinalFormula, Formula.realize_inf, realize_allFormula, Formula.realize_imp,
    realize_memFormula, Sum.elim_inl, Sum.elim_inr]
  change ((∀ y : M, y.1 ∈ (a i).1 → ∀ w : M, w.1 ∈ y.1 → w.1 ∈ (a i).1) ∧
    (∀ y : M, y.1 ∈ (a i).1 →
      ∀ w : M, w.1 ∈ y.1 → ∀ t : M, t.1 ∈ w.1 → t.1 ∈ y.1)) ↔ _
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · intro y hy w hw
      have hyM := hM _ (a i).2 hy
      exact h1 ⟨y, hyM⟩ hy ⟨w, hM _ hyM hw⟩ hw
    · intro y hy w hw t ht
      have hyM := hM _ (a i).2 hy
      have hwM := hM _ hyM hw
      exact h2 ⟨y, hyM⟩ hy ⟨w, hwM⟩ hw ⟨t, hM _ hwM ht⟩ ht
  · rintro ⟨h1, h2⟩
    exact ⟨fun y hy w hw => h1 _ hy hw, fun y hy w hw t ht => h2 _ hy _ hw ht⟩

/-- An elementary embedding between transitive sets maps ordinals to ordinals. -/
theorem ElemEmbedding.map_isOrdinal {M N : ZFSet.{u}} (hM : M.IsTransitive)
    (hN : N.IsTransitive) (j : ElemEmbedding M N) (x : M) :
    (j x).1.IsOrdinal ↔ x.1.IsOrdinal := by
  have h := j.map_formula (ordinalFormula (0 : Fin 1)) (fun _ => x)
  rw [realize_ordinalFormula hN, realize_ordinalFormula hM] at h
  exact h

/-- Every ordinal is mapped to an ordinal at least as large by an elementary embedding
between transitive sets. -/
theorem ElemEmbedding.ordinal_le_map {M N : ZFSet.{u}} (hM : M.IsTransitive)
    (hN : N.IsTransitive) (j : ElemEmbedding M N) :
    ∀ α : Ordinal.{u}, ∀ hα : α.toZFSet ∈ M,
      ∃ β : Ordinal.{u}, (j ⟨α.toZFSet, hα⟩).1 = β.toZFSet ∧ α ≤ β := by
  intro α
  induction α using Ordinal.lt_wf.induction with
  | ind α ih =>
    intro hα
    have ho := (ElemEmbedding.map_isOrdinal hM hN j ⟨α.toZFSet, hα⟩).2
      (ZFSet.isOrdinal_toZFSet α)
    let β := (j ⟨α.toZFSet, hα⟩).1.rank
    have hβ : (j ⟨α.toZFSet, hα⟩).1 = β.toZFSet := ho.toZFSet_rank_eq.symm
    refine ⟨β, hβ, ?_⟩
    by_contra hlt
    have hβα : β < α := lt_of_not_ge hlt
    have hβM : β.toZFSet ∈ M := hM _ hα ((toZFSet_mem_iff _ _).2 hβα)
    obtain ⟨γ, hγ, hβγ⟩ := ih β hβα hβM
    have hmem : (j ⟨β.toZFSet, hβM⟩).1 ∈ (j ⟨α.toZFSet, hα⟩).1 :=
      (ElemEmbedding.map_mem j _ _).2 ((toZFSet_mem_iff _ _).2 hβα)
    rw [hγ, hβ, toZFSet_mem_iff] at hmem
    exact (not_lt_of_ge hβγ) hmem

/-- The least measurable cardinal. -/
def IsLeastMeasurable (κ : Cardinal.{u}) : Prop :=
  IsMeasurable κ ∧ ∀ μ : Cardinal.{u}, μ < κ → ¬ IsMeasurable μ

theorem exists_leastMeasurable (h : ∃ κ : Cardinal.{u}, IsMeasurable κ) :
    ∃ κ : Cardinal.{u}, IsLeastMeasurable κ := by
  obtain ⟨κ, hκ⟩ := h
  let S : Set Ordinal.{u} := {α | IsMeasurable α.card ∧ α.card.ord = α}
  have hS : S.Nonempty := ⟨κ.ord, by simpa [S] using hκ⟩
  obtain ⟨α, ⟨hα, hαo⟩, hmin⟩ := ordinal_exists_least hS
  refine ⟨α.card, hα, ?_⟩
  intro μ hμ hmeas
  have hle := hmin μ.ord ⟨by simpa using hmeas, by simp⟩
  rw [← hαo] at hle
  have : α.card ≤ μ := Cardinal.ord_le_ord.1 hle
  exact (not_lt_of_ge this) hμ


/-! ## Encoding ultrafilters as sets -/

/-- Encode a collection of ordinals below κ as a von Neumann set. -/
noncomputable def encodeSubset (κ : Cardinal.{u}) (s : Set (CardinalType κ)) : ZFSet.{u} :=
  ZFSet.range (fun ξ : s => ((ξ.1 : Ordinal.{u})).toZFSet)

@[simp]
theorem mem_encodeSubset {κ : Cardinal.{u}} {s : Set (CardinalType κ)} {z : ZFSet.{u}} :
    z ∈ encodeSubset κ s ↔ ∃ ξ ∈ s, ((ξ : Ordinal.{u})).toZFSet = z := by
  rw [encodeSubset, ZFSet.mem_range]
  exact ⟨fun ⟨ξ, h⟩ => ⟨ξ.1, ξ.2, h⟩, fun ⟨ξ, hξ, h⟩ => ⟨⟨ξ, hξ⟩, h⟩⟩

theorem encodeSubset_subset (κ : Cardinal.{u}) (s : Set (CardinalType κ)) :
    encodeSubset κ s ⊆ κ.ord.toZFSet := by
  intro z hz
  obtain ⟨ξ, _, rfl⟩ := mem_encodeSubset.1 hz
  exact (toZFSet_mem_iff _ _).2 ξ.toOrd.2

theorem ordinal_mem_encodeSubset {κ : Cardinal.{u}} {s : Set (CardinalType κ)}
    (ξ : CardinalType κ) :
    ((ξ : Ordinal.{u})).toZFSet ∈ encodeSubset κ s ↔ ξ ∈ s := by
  rw [mem_encodeSubset]
  constructor
  · rintro ⟨η, hη, he⟩
    have h1 : (η : Ordinal.{u}) = (ξ : Ordinal.{u}) := Ordinal.toZFSet_injective he
    have h2 : η = ξ := by
      apply (Ordinal.ToType.mk (o := κ.ord)).symm.injective
      exact Subtype.ext h1
    exact h2 ▸ hη
  · intro h
    exact ⟨ξ, h, rfl⟩

theorem encodeSubset_injective (κ : Cardinal.{u}) :
    Function.Injective (encodeSubset κ) := by
  intro s t h
  ext ξ
  rw [← ordinal_mem_encodeSubset ξ, ← ordinal_mem_encodeSubset ξ, h]

/-- Decode a set of ordinals into a subset of κ. -/
def decodeSubset (κ : Cardinal.{u}) (X : ZFSet.{u}) : Set (CardinalType κ) :=
  {ξ | ((ξ : Ordinal.{u})).toZFSet ∈ X}

@[simp]
theorem decode_encode (κ : Cardinal.{u}) (s : Set (CardinalType κ)) :
    decodeSubset κ (encodeSubset κ s) = s := by
  ext ξ
  exact ordinal_mem_encodeSubset ξ

theorem encode_decode {κ : Cardinal.{u}} {X : ZFSet.{u}} (hX : X ⊆ κ.ord.toZFSet) :
    encodeSubset κ (decodeSubset κ X) = X := by
  ext z
  constructor
  · intro hz
    obtain ⟨ξ, hξ, rfl⟩ := mem_encodeSubset.1 hz
    exact hξ
  · intro hz
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.1 (hX hz)
    let ξ : CardinalType κ := Ordinal.ToType.mk ⟨α, hα⟩
    have hξ : (ξ : Ordinal.{u}) = α := by
      change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨α, hα⟩) : Set.Iio κ.ord).1 = α
      simp
    exact mem_encodeSubset.2 ⟨ξ, by simpa [decodeSubset, hξ] using hz, by rw [hξ]⟩

/-- An ultrafilter on κ encoded as a set of sets. -/
noncomputable def encodeUltrafilter (κ : Cardinal.{u}) (U : Ultrafilter (CardinalType κ)) :
    ZFSet.{u} :=
  ZFSet.sep (fun X => decodeSubset κ X ∈ U) (ZFSet.powerset κ.ord.toZFSet)

@[simp]
theorem mem_encodeUltrafilter {κ : Cardinal.{u}} {U : Ultrafilter (CardinalType κ)}
    {X : ZFSet.{u}} :
    X ∈ encodeUltrafilter κ U ↔ X ⊆ κ.ord.toZFSet ∧ decodeSubset κ X ∈ U := by
  simp [encodeUltrafilter]

/-- W is an ultrafilter on the set k, expressed entirely in the language of sets. -/
structure IsSetUltrafilter (k W : ZFSet.{u}) : Prop where
  subsets : ∀ X ∈ W, X ⊆ k
  base : k ∈ W
  empty : (∅ : ZFSet.{u}) ∉ W
  inter : ∀ X ∈ W, ∀ Y ∈ W, X ∩ Y ∈ W
  upward : ∀ X ∈ W, ∀ Y ⊆ k, X ⊆ Y → Y ∈ W
  ultra : ∀ X ⊆ k, X ∈ W ∨ ZFSet.sep (fun z => z ∉ X) k ∈ W

theorem encodeUltrafilter_isSetUltrafilter (κ : Cardinal.{u})
    (U : Ultrafilter (CardinalType κ)) :
    IsSetUltrafilter κ.ord.toZFSet (encodeUltrafilter κ U) where
  subsets := fun _ h => (mem_encodeUltrafilter.1 h).1
  base := by
    rw [mem_encodeUltrafilter]
    refine ⟨le_rfl, ?_⟩
    have : decodeSubset κ κ.ord.toZFSet = Set.univ := by
      ext ξ
      simp only [decodeSubset, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (toZFSet_mem_iff _ _).2 ξ.toOrd.2
    rw [this]
    exact Filter.univ_mem
  empty := by
    rw [mem_encodeUltrafilter]
    rintro ⟨_, h⟩
    have : decodeSubset κ (∅ : ZFSet.{u}) = ∅ := by
      ext ξ
      simp [decodeSubset]
    rw [this] at h
    exact Ultrafilter.empty_notMem h
  inter := by
    intro X hX Y hY
    rw [mem_encodeUltrafilter] at *
    refine ⟨fun z hz => hX.1 (ZFSet.mem_inter.1 hz).1, ?_⟩
    have : decodeSubset κ (X ∩ Y) = decodeSubset κ X ∩ decodeSubset κ Y := by
      ext ξ
      simp [decodeSubset]
    rw [this]
    exact Filter.inter_mem hX.2 hY.2
  upward := by
    intro X hX Y hY hXY
    rw [mem_encodeUltrafilter] at *
    refine ⟨hY, Filter.mem_of_superset hX.2 ?_⟩
    intro ξ hξ
    exact hXY (show ((ξ : Ordinal.{u})).toZFSet ∈ X from hξ)
  ultra := by
    intro X hX
    by_cases h : decodeSubset κ X ∈ U
    · exact Or.inl (mem_encodeUltrafilter.2 ⟨hX, h⟩)
    · right
      rw [mem_encodeUltrafilter]
      refine ⟨ZFSet.sep_subset, ?_⟩
      have hc := Ultrafilter.compl_mem_iff_notMem.2 h
      refine Filter.mem_of_superset hc ?_
      intro ξ hξ
      dsimp only [decodeSubset, Set.mem_ofPred_eq]
      exact ZFSet.mem_sep.mpr ⟨(toZFSet_mem_iff _ _).2 ξ.toOrd.2, hξ⟩


namespace Ultrapower

/-- Pointwise inclusion is preserved by the collapse. -/
theorem collapse_subset {M : ZFSet.{u}} {ι : Type u} {U : Ultrafilter ι}
    (hU : IsCompleteFilter ℵ₁ (U : Filter ι)) (hM : M.IsTransitive)
    (f g : ι → M) (h : ∀ ξ, (f ξ).1 ⊆ (g ξ).1) :
    collapse hU (mk f) ⊆ collapse hU (mk g) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (mem_collapsed hU).1 hz
  rw [← mk_rep x] at hx ⊢
  rw [mem_mk] at hx
  rw [collapse_mem_iff hU hM, mem_mk]
  exact Filter.mem_of_superset hx (fun ξ hξ => h ξ hξ)

/-- The collapse preserves pointwise separation by the subset relation. -/
theorem collapse_separation {M : ZFSet.{u}} {ι : Type u} {U : Ultrafilter ι}
    (hU : IsCompleteFilter ℵ₁ (U : Filter ι)) (hM : M.IsTransitive)
    (f k h : ι → M)
    (hh : ∀ ξ z, z ∈ (h ξ).1 ↔ z ∈ (f ξ).1 ∧ z ⊆ (k ξ).1) :
    ∀ z, z ∈ collapse hU (mk h) ↔
      z ∈ collapse hU (mk f) ∧ z ⊆ collapse hU (mk k) := by
  intro z
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := (mem_collapsed hU).1 hz
    rw [← mk_rep x] at hx ⊢
    rw [mem_mk] at hx
    constructor
    · rw [collapse_mem_iff hU hM, mem_mk]
      exact Filter.mem_of_superset hx (fun ξ hξ => ((hh ξ _).1 hξ).1)
    · intro w hw
      obtain ⟨y, hy, rfl⟩ := (mem_collapsed hU).1 hw
      rw [← mk_rep y] at hy ⊢
      rw [mem_mk] at hy
      rw [collapse_mem_iff hU hM, mem_mk]
      exact Filter.mem_of_superset (Filter.inter_mem hx hy)
        (fun ξ hξ => ((hh ξ _).1 hξ.1).2 hξ.2)
  · rintro ⟨hzf, hzk⟩
    obtain ⟨x, hx, rfl⟩ := (mem_collapsed hU).1 hzf
    rw [← mk_rep x] at hx hzk ⊢
    rw [mem_mk] at hx
    rw [collapse_mem_iff hU hM, mem_mk]
    -- Pointwise, the representative may fail to be a subset only on a small set.
    -- Modify the representative to remove elements outside k.
    by_contra hnot
    have hnot' := Ultrafilter.compl_mem_iff_notMem.2 hnot
    -- This direction needs the fact that every non-subset has a witness element.
    let g : ι → M := fun ξ => rep x ξ
    have hex : ∀ ξ, ¬ ((g ξ).1 ⊆ (k ξ).1) →
        ∃ w : M, w.1 ∈ (g ξ).1 ∧ w.1 ∉ (k ξ).1 := by
      intro ξ hξ
      obtain ⟨w, hw, hwk⟩ : ∃ w, w ∈ (g ξ).1 ∧ w ∉ (k ξ).1 := by
        by_contra hn
        push Not at hn
        exact hξ (fun w hw => hn w hw)
      exact ⟨⟨w, hM _ (g ξ).2 hw⟩, hw, hwk⟩
    classical
    let w : ι → M := fun ξ =>
      if hξ : ¬ ((g ξ).1 ⊆ (k ξ).1) then Classical.choose (hex ξ hξ) else g ξ
    have hwg : Mem (mk (U := U) w) (mk g) := by
      rw [mem_mk]
      refine Filter.mem_of_superset (Filter.inter_mem hx hnot') ?_
      rintro ξ ⟨h1, h2⟩
      have hns : ¬ ((g ξ).1 ⊆ (k ξ).1) := by
        intro hs
        exact h2 ((hh ξ _).2 ⟨h1, hs⟩)
      change (w ξ).1 ∈ (g ξ).1
      dsimp only [w]
      rw [dite_eq_left hns]
      exact (Classical.choose_spec (hex ξ hns)).1
    have hwk : Mem (mk (U := U) w) (mk k) := by
      apply (collapse_mem_iff hU hM).1
      apply hzk
      exact (collapse_mem_iff hU hM).2 hwg
    rw [mem_mk] at hwk
    obtain ⟨ξ, ⟨h1, h2⟩, h3⟩ :=
      Ultrafilter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem hx hnot') hwk)
    have hns : ¬ ((g ξ).1 ⊆ (k ξ).1) := by
      intro hs
      exact h2 ((hh ξ _).2 ⟨h1, hs⟩)
    change (w ξ).1 ∈ (k ξ).1 at h3
    dsimp only [w] at h3
    rw [dite_eq_left hns] at h3
    exact (Classical.choose_spec (hex ξ hns)).2 h3


section InternalMeasure

variable {κ : Cardinal.{u}} {U : Ultrafilter (CardinalType κ)}

/-- For a limit θ > κ, the collapsed ultrapower contains the power set of κ as an element. -/
theorem powerset_mem_collapsed (hκ : IsMeasurable κ) (hn : IsNonprincipal U)
    (hU : IsCompleteFilter κ (U : Filter (CardinalType κ)))
    {θ : Ordinal.{u}} (hθ : IsLimitOrd θ) (hκθ : κ.ord < θ) :
    ZFSet.powerset κ.ord.toZFSet ∈
      collapsed (M := V θ) (complete_aleph_one hκ.aleph0_lt hU) := by
  let hc := complete_aleph_one hκ.aleph0_lt hU
  have hM : (V θ : ZFSet.{u}).IsTransitive := ZFSet.isTransitive_vonNeumann θ
  have hk : κ.ord.toZFSet ∈ (V θ : ZFSet.{u}) := toZFSet_mem_V_iff.2 hκθ
  have hP : ZFSet.powerset κ.ord.toZFSet ∈ (V θ : ZFSet.{u}) := limit_powerset_mem hθ hk
  obtain ⟨γ, hγ, hlt⟩ := collapse_moves hκ hn hU hM hk
  have hkN : κ.ord.toZFSet ∈ collapsed (M := V θ) hc := by
    apply collapsed_transitive hc (γ.toZFSet)
    · rw [← hγ]
      exact collapse_mem_collapsed hc _
    · exact (toZFSet_mem_iff _ _).2 hlt
  obtain ⟨y, hy⟩ := (mem_mostowskiImage _).1 hkN
  change collapse hc y = κ.ord.toZFSet at hy
  let f : CardinalType κ → ↥(V θ : ZFSet.{u}) := fun _ => ⟨_, hP⟩
  let g := rep y
  let h : CardinalType κ → ↥(V θ : ZFSet.{u}) := fun ξ =>
    ⟨ZFSet.sep (fun z => z ⊆ (g ξ).1) (f ξ).1,
      V_subset_of_mem ZFSet.sep_subset (f ξ).2⟩
  have hs := collapse_separation hc hM f g h (fun ξ z => by
    change z ∈ ZFSet.sep (fun z => z ⊆ (g ξ).1) (f ξ).1 ↔ _
    exact ZFSet.mem_sep)
  have hg : mk (U := U) g = y := mk_rep y
  rw [hg, hy] at hs
  have heq : collapse hc (mk (U := U) h) = ZFSet.powerset κ.ord.toZFSet := by
    ext z
    rw [hs, ZFSet.mem_powerset]
    constructor
    · exact fun hz => hz.2
    · intro hz
      refine ⟨?_, hz⟩
      -- z is in N, and z ⊆ κ ⊆ j(κ); use a representative of z.
      have hzN : z ∈ collapsed (M := V θ) hc :=
        powerset_subset_collapsed hκ hn hU (hθ.2 _ hκθ) (ZFSet.mem_powerset.2 hz)
      obtain ⟨w, hw⟩ := (mem_mostowskiImage _).1 hzN
      change collapse hc w = z at hw
      -- The representative of z is almost everywhere a subset of j(κ),
      -- but z ⊆ κ only gives z ⊆ j(κ). Apply separation with the constant κ as well.
      let a := rep w
      let k : CardinalType κ → ↥(V θ : ZFSet.{u}) := fun _ => ⟨_, hk⟩
      -- Use the constant power set and modify a to its intersection with κ.
      let c : CardinalType κ → ↥(V θ : ZFSet.{u}) := fun ξ =>
        ⟨(a ξ).1 ∩ κ.ord.toZFSet,
          V_subset_of_mem (fun _ hq => (ZFSet.mem_inter.1 hq).1) (a ξ).2⟩
      have hcEq : collapse hc (mk (U := U) c) =
          collapse hc (mk a) ∩ collapse hc (mk k) :=
        collapse_inter hc hM a k c (fun _ => rfl)
      have hca : collapse hc (mk (U := U) c) = z := by
        rw [hcEq]
        change collapse hc (mk (rep w)) ∩ collapse hc (const (U := U) ⟨_, hk⟩) = z
        rw [mk_rep, hw]
        ext q
        rw [ZFSet.mem_inter]
        constructor
        · exact fun hq => hq.1
        · intro hq
          refine ⟨hq, ?_⟩
          obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.1 (hz hq)
          let e : ↥(V θ : ZFSet.{u}) := ordinalElem hM hk hα.le
          have hfix := collapse_fixed hκ hU hM α hα e rfl
          rw [← hfix, collapse_mem_iff hc hM, mem_const]
          exact (toZFSet_mem_iff _ _).2 hα
      rw [← hca]
      change collapse hc (mk (U := U) c) ∈ collapse hc (mk (U := U) f)
      rw [collapse_mem_iff hc hM, mem_mk]
      exact Filter.univ_mem' (fun ξ => show (c ξ).1 ∈ (f ξ).1 from ZFSet.mem_powerset.2
        (fun _ hq => (ZFSet.mem_inter.1 hq).2))
  rw [← heq]
  exact collapse_mem_collapsed hc _

end InternalMeasure
end Ultrapower

/-! ## Agreement of the cumulative and constructible hierarchies -/

/-- If every set is constructible, the two hierarchies agree at arbitrarily large limit ordinals. -/
theorem exists_locallyConstructible (h : VEqualsL.{u}) (α : Ordinal.{u}) :
    ∃ θ : Ordinal.{u}, α < θ ∧ IsLimitOrd θ ∧ LocallyConstructible θ := by
  let step : Ordinal.{u} → Ordinal.{u} := fun β =>
    max β (⨆ x : ↥(V β : ZFSet.{u}), constructibleRank x.1 + 1) + 1
  let seq : ℕ → Ordinal.{u} := fun n => Nat.rec α (fun _ β => step β) n
  let θ : Ordinal.{u} := ⨆ n : ULift.{u} ℕ, seq n.down
  have hsucc : ∀ n, seq n < seq (n + 1) := by
    intro n
    change seq n < max (seq n) _ + 1
    exact (le_max_left _ _).trans_lt (lt_add_one _)
  have hlt : ∀ n, seq n < θ := by
    intro n
    exact (hsucc n).trans_le (Ordinal.le_iSup (fun k : ULift.{u} ℕ => seq k.down) ⟨n + 1⟩)
  refine ⟨θ, hlt 0, ⟨?_, ?_⟩, ?_⟩
  · intro hz
    have := hlt 0
    rw [hz] at this
    exact not_lt_of_ge (by simp) this
  · intro β hβ
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hβ
    have h1 : β + 1 ≤ seq n.down + 1 :=
      add_le_add (Order.lt_add_one_iff.1 (hn.trans (lt_add_one _))) le_rfl
    have h2 : seq n.down + 1 ≤ seq (n.down + 1) :=
      add_le_add (le_max_left _ _) le_rfl
    exact h1.trans_lt (h2.trans_lt (hlt (n.down + 1)))
  · apply le_antisymm
    · intro x hx
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 (mem_V_iff.1 hx)
      have hxn : x ∈ (V (seq n.down) : ZFSet.{u}) := mem_V_iff.2 hn
      have hbound : constructibleRank x + 1 ≤ seq (n.down + 1) := by
        change constructibleRank x + 1 ≤
          max (seq n.down) (⨆ y : ↥(V (seq n.down) : ZFSet.{u}), constructibleRank y.1 + 1) + 1
        exact (Ordinal.le_iSup
          (fun y : ↥(V (seq n.down) : ZFSet.{u}) => constructibleRank y.1 + 1)
          ⟨x, hxn⟩).trans ((le_max_right _ _).trans (lt_add_one _).le)
      exact Lstage_mono (hbound.trans (hlt (n.down + 1)).le) (mem_Lstage_constructibleRank (h x))
    · exact Lstage_subset_V θ

/-- V = L if and only if the cumulative and constructible hierarchies agree at arbitrarily
large ordinals. -/
theorem VEqualsL_iff_exists_locally :
    VEqualsL.{u} ↔ ∀ α : Ordinal.{u}, ∃ θ : Ordinal.{u}, α < θ ∧ LocallyConstructible θ := by
  constructor
  · intro h α
    obtain ⟨θ, hθ, _, hl⟩ := exists_locallyConstructible h α
    exact ⟨θ, hθ, hl⟩
  · intro h x
    obtain ⟨α, hα⟩ := exists_mem_V x
    obtain ⟨θ, hθ, hl⟩ := h α
    have hx : x ∈ (V θ : ZFSet.{u}) := V_mono hθ.le hα
    rw [hl] at hx
    exact ⟨θ, hx⟩

/-! ## Preservation of basic operations by elementary embeddings -/

theorem ElemEmbedding.map_subset {M N : ZFSet.{u}} (hM : M.IsTransitive)
    (hN : N.IsTransitive) (j : ElemEmbedding M N) (x y : M) :
    (j x).1 ⊆ (j y).1 ↔ x.1 ⊆ y.1 := by
  have h := j.map_formula (subsetFormula (0 : Fin 2) 1) ![x, y]
  rw [realize_subsetFormula hN, realize_subsetFormula hM] at h
  exact h

/-- The formula asserting that z is the intersection of x and y. -/
noncomputable def interFormula {α : Type v} (z x y : α) : SetFormula α :=
  allFormula ((memFormula (Sum.inr ()) (Sum.inl z)).iff
    (memFormula (Sum.inr ()) (Sum.inl x) ⊓ memFormula (Sum.inr ()) (Sum.inl y)))

theorem realize_interFormula {M : ZFSet.{u}} (hM : M.IsTransitive) {α : Type v}
    (z x y : α) (a : α → M) :
    (interFormula z x y).Realize a ↔ (a z).1 = (a x).1 ∩ (a y).1 := by
  simp only [interFormula, realize_allFormula, Formula.realize_iff, Formula.realize_inf,
    realize_memFormula, Sum.elim_inl, Sum.elim_inr]
  change (∀ w : M, w.1 ∈ (a z).1 ↔ w.1 ∈ (a x).1 ∧ w.1 ∈ (a y).1) ↔ _
  constructor
  · intro h
    ext w
    rw [ZFSet.mem_inter]
    constructor
    · intro hw
      exact (h ⟨w, hM _ (a z).2 hw⟩).1 hw
    · rintro ⟨hx, hy⟩
      exact (h ⟨w, hM _ (a x).2 hx⟩).2 ⟨hx, hy⟩
  · intro h w
    rw [h, ZFSet.mem_inter]

theorem ElemEmbedding.map_inter {M N : ZFSet.{u}} (hM : M.IsTransitive)
    (hN : N.IsTransitive) (j : ElemEmbedding M N) (x y z : M)
    (hz : z.1 = x.1 ∩ y.1) : (j z).1 = (j x).1 ∩ (j y).1 := by
  have h := j.map_formula (interFormula (0 : Fin 3) 1 2) ![z, x, y]
  rw [realize_interFormula hN, realize_interFormula hM] at h
  exact h.2 hz

/-! ## Recovery of the ultrafilter from the ultrapower -/

namespace Ultrapower

/-- A subset of κ belongs to U exactly when the diagonal element belongs to its image
under the ultrapower embedding. -/
theorem mem_ultrafilter_iff_diagonal {κ : Cardinal.{u}} {U : Ultrafilter (CardinalType κ)}
    (hκ : IsMeasurable κ) (hU : IsCompleteFilter κ (U : Filter (CardinalType κ)))
    {θ : Ordinal.{u}} (hκθ : κ.ord < θ) (s : Set (CardinalType κ))
    (hs : encodeSubset κ s ∈ (V θ : ZFSet.{u})) :
    s ∈ U ↔
      collapse (complete_aleph_one hκ.aleph0_lt hU)
        (mk (U := U) (diagonal (ZFSet.isTransitive_vonNeumann θ)
          (toZFSet_mem_V_iff.2 hκθ))) ∈
      collapse (complete_aleph_one hκ.aleph0_lt hU)
        (const (U := U) (⟨encodeSubset κ s, hs⟩ : ↥(V θ : ZFSet.{u}))) := by
  rw [collapse_mem_iff _ (ZFSet.isTransitive_vonNeumann θ)]
  symm
  change Mem (mk (U := U) _) (mk (U := U) _) ↔ _
  rw [mem_mk]
  have he : {ξ : CardinalType κ |
      (diagonal (ZFSet.isTransitive_vonNeumann θ) (toZFSet_mem_V_iff.2 hκθ) ξ).1 ∈
        encodeSubset κ s} = s := by
    ext ξ
    exact ordinal_mem_encodeSubset ξ
  change {ξ : CardinalType κ |
      (diagonal (ZFSet.isTransitive_vonNeumann θ) (toZFSet_mem_V_iff.2 hκθ) ξ).1 ∈
        encodeSubset κ s} ∈ U ↔ s ∈ U
  rw [he]

end Ultrapower

/-! ## Transfer of the least measurable cardinal -/

/-- A formula defines the least measurable cardinal in a set M when its unique solution in M
is the least measurable cardinal. -/
def DefinesLeastMeasurable (φ : SetFormula (Fin 1)) (M : ZFSet.{u})
    (κ : Cardinal.{u}) : Prop :=
  IsLeastMeasurable κ ∧
    ∀ x : M, φ.Realize (fun _ => x) ↔ x.1 = κ.ord.toZFSet

/-- No elementary embedding between transitive sets can move an ordinal that is defined
by the same formula as the least measurable cardinal on both sides. -/
theorem no_embedding_of_definesLeastMeasurable {M N : ZFSet.{u}}
    (j : ElemEmbedding M N)
    (φ : SetFormula (Fin 1)) {κ : Cardinal.{u}}
    (hdefM : DefinesLeastMeasurable φ M κ) (hdefN : DefinesLeastMeasurable φ N κ) :
    ¬ HasCriticalPoint j κ := by
  rintro ⟨⟨hκ, hmove⟩, _⟩
  let k : M := ⟨κ.ord.toZFSet, hκ⟩
  have hk : φ.Realize (fun _ : Fin 1 => k) := (hdefM.2 k).2 rfl
  have hj : φ.Realize (fun _ : Fin 1 => j k) :=
    (j.map_formula φ (fun _ : Fin 1 => k)).2 hk
  exact hmove ((hdefN.2 (j k)).1 hj)

/-- The transfer argument of Scott's theorem, with the definability and absoluteness
properties used by the standard proof stated as explicit hypotheses. -/
theorem scott_1961_of_transfer
    (htransfer : VEqualsL.{u} → ∀ (κ : Cardinal.{u}) (hκ : IsLeastMeasurable κ),
      ∃ (U : Ultrafilter (CardinalType κ)) (_ : IsNonprincipal U)
        (hU : IsCompleteFilter κ (U : Filter (CardinalType κ)))
        (θ : Ordinal.{u}) (_ : κ.ord < θ) (φ : SetFormula (Fin 1)),
        DefinesLeastMeasurable φ (V θ) κ ∧
        DefinesLeastMeasurable φ
          (Ultrapower.collapsed (M := V θ) (complete_aleph_one hκ.1.aleph0_lt hU))
          κ) :
    (∃ κ : Cardinal.{u}, IsMeasurable κ) → ¬ VEqualsL.{u} := by
  rintro hex hL
  obtain ⟨κ, hκ⟩ := exists_leastMeasurable hex
  obtain ⟨U, hn, hU, θ, hθ, φ, hdefM, hdefN⟩ := htransfer hL κ hκ
  have hκθ : κ.ord.toZFSet ∈ (V θ : ZFSet.{u}) := toZFSet_mem_V_iff.2 hθ
  have : Nonempty (V θ : ZFSet.{u}) := ⟨⟨_, hκθ⟩⟩
  let hc := complete_aleph_one hκ.1.aleph0_lt hU
  have hM : (V θ : ZFSet.{u}).IsTransitive := ZFSet.isTransitive_vonNeumann θ
  let j := Ultrapower.embedding hc hM (U := U)
  apply no_embedding_of_definesLeastMeasurable
    j φ hdefM hdefN
  refine ⟨⟨hκθ, ?_⟩, ?_⟩
  · obtain ⟨γ, hγ, hlt⟩ := Ultrapower.collapse_moves hκ.1 hn hU hM hκθ
    change Ultrapower.collapse hc (Ultrapower.const (U := U) ⟨_, hκθ⟩) ≠ _
    rw [hγ]
    exact fun e => hlt.ne (Ordinal.toZFSet_injective e).symm
  · intro α hα
    exact ⟨toZFSet_mem_V_iff.2 (hα.trans hθ),
      Ultrapower.collapse_fixed hκ.1 hU hM α hα _ rfl⟩

end ImOdLc
