module

public import ImOdLc.AbsoluteConstructibility

/-!
# Scott's theorem

If there is a measurable cardinal, then V ≠ L. Measurability is expressed by a formula
relativized to the ambient model, which agrees with true measurability whenever the model
contains all relevant witnesses. Under V = L these witnesses lie in an initial segment of L
that the collapsed ultrapower contains.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc


/-- Measurability of k as judged inside a class D. -/
def MeasureIn (D : ZFClass.{u}) (k W : ZFSet.{u}) : Prop :=
  (∀ X ∈ W, X ⊆ k) ∧ k ∈ W ∧
  (∀ e ∈ D, e = ∅ → ¬ e ∈ W) ∧
  (∀ X ∈ W, ∀ Y ∈ W, ∃ Z ∈ W, Z = X ∩ Y) ∧
  (∀ X ∈ W, ∀ Y ∈ D, Y ⊆ k → X ⊆ Y → Y ∈ W) ∧
  (∀ X ∈ D, X ⊆ k → X ∈ W ∨ ∃ Y ∈ W, Y = k \ X) ∧
  (∀ x ∈ k, ∀ s ∈ D, s = {x} → ¬ s ∈ W) ∧
  (∀ γ ∈ k, ∀ f ∈ D, ZFSet.IsFunc γ W f → ∃ i ∈ W, i = indexedInter k γ f)

/-- k is measurable inside D. -/
def MeasurableIn (D : ZFClass.{u}) (k : ZFSet.{u}) : Prop :=
  k.IsOrdinal ∧ (∃ w ∈ k, w = ZFSet.omega) ∧ ∃ W ∈ D, MeasureIn D k W

/-- k is the least measurable ordinal inside D. -/
def LeastMeasurableIn (D : ZFClass.{u}) (k : ZFSet.{u}) : Prop :=
  MeasurableIn D k ∧ ∀ x ∈ k, ¬ MeasurableIn D x

theorem UniformDef.measureIn {𝒞 : ZFClass.{u} → Prop} [TransitiveCollection 𝒞] {α : Type}
    (k w : α) : UniformDef 𝒞 (fun D (a : α → ZFSet.{u}) => MeasureIn D (a k) (a w)) := by
  unfold MeasureIn; definability

theorem UniformDef.measurableIn {𝒞 : ZFClass.{u} → Prop} [TransitiveCollection 𝒞] {α : Type}
    (k : α) : UniformDef 𝒞 (fun D (a : α → ZFSet.{u}) => MeasurableIn D (a k)) := by
  unfold MeasurableIn; definability

theorem UniformDef.leastMeasurableIn {𝒞 : ZFClass.{u} → Prop} [TransitiveCollection 𝒞] {α : Type}
    (k : α) : UniformDef 𝒞 (fun D (a : α → ZFSet.{u}) => LeastMeasurableIn D (a k)) := by
  unfold LeastMeasurableIn; definability

/-- A set containing every witness relevant to measurability of k or of any element of k. -/
noncomputable def measureWitnesses (k : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.powerset (ZFSet.powerset k) ∪ ZFSet.powerset (ZFSet.prod k (ZFSet.powerset k)) ∪
    ZFSet.powerset k

/-- Every element of W belongs to D. -/
def Within (W : ZFSet.{u}) (D : ZFClass.{u}) : Prop := ∀ z ∈ W, z ∈ D

theorem measurableIn_iff {D : ZFClass.{u}} {k K : ZFSet.{u}}
    (hK : K.IsOrdinal) (hk : InSucc K k) (hW : Within (measureWitnesses K) D) :
    MeasurableIn D k ↔ IsMeasurableSet k := by
  obtain ⟨δ, rfl⟩ := hk.elim' hK
  have hsub : δ.toZFSet ⊆ K := hk.elim (fun h => hK.isTransitive _ h) (fun e => e ▸ le_rfl)
  have w2 : ∀ W, W ⊆ ZFSet.powerset δ.toZFSet → W ∈ D := fun W h =>
    hW _ (ZFSet.mem_union.2 (Or.inl (ZFSet.mem_union.2 (Or.inl (ZFSet.mem_powerset.2
      (fun X hX => ZFSet.mem_powerset.2 (le_trans (ZFSet.mem_powerset.1 (h hX)) hsub)))))))
  have w3 : ∀ {γ W f}, γ ∈ δ.toZFSet → W ⊆ ZFSet.powerset δ.toZFSet →
      ZFSet.IsFunc γ W f → f ∈ D := fun {γ W f} hγ hW2 hf =>
    hW _ (ZFSet.mem_union.2 (Or.inl (ZFSet.mem_union.2 (Or.inr (ZFSet.mem_powerset.2 (by
      intro p hp
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.1 (hf.1 hp)
      exact ZFSet.pair_mem_prod.2 ⟨hsub ((ZFSet.isOrdinal_toZFSet δ).isTransitive γ hγ ha),
        ZFSet.mem_powerset.2 (le_trans (ZFSet.mem_powerset.1 (hW2 hb)) hsub)⟩))))))
  have w1 : ∀ X, X ⊆ δ.toZFSet → X ∈ D := fun X h =>
    hW _ (ZFSet.mem_union.2 (Or.inr (ZFSet.mem_powerset.2 (le_trans h hsub))))
  constructor
  · rintro ⟨h1, ⟨_, hw, rfl⟩, W, hWD, a1, a2, a3, a4, a5, a6, a7, a8⟩
    have hW2 : W ⊆ ZFSet.powerset δ.toZFSet := fun X hX => ZFSet.mem_powerset.2 (a1 X hX)
    refine ⟨h1, hw, W, ⟨⟨a1, a2, a3 ∅ (w1 _ (ZFSet.empty_subset _)) rfl, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
    · intro X hX Y hY; obtain ⟨Z, hZ, rfl⟩ := a4 X hX Y hY; exact hZ
    · intro X hX Y hY hXY; exact a5 X hX Y (w1 Y hY) hY hXY
    · intro X hX
      rcases a6 X (w1 X hX) hX with h | ⟨Y, hY, rfl⟩
      exacts [Or.inl h, Or.inr hY]
    · intro x hx
      exact a7 x hx _ (w1 _ (fun z hz => (ZFSet.mem_singleton.1 hz) ▸ hx)) rfl
    · intro γ hγ f hf; obtain ⟨i, hi, rfl⟩ := a8 γ hγ f (w3 hγ hW2 hf) hf; exact hi
  · rintro ⟨h1, h2, W, m⟩
    refine ⟨h1, ⟨_, h2, rfl⟩, W, w2 W (fun X hX => ZFSet.mem_powerset.2 (m.subsets X hX)),
      m.subsets, m.base, ?_, fun X hX Y hY => ⟨_, m.inter X hX Y hY, rfl⟩,
      fun X hX Y _ => m.upward X hX Y, fun X _ hX => ?_, ?_,
      fun γ hγ f _ hf => ⟨_, m.complete γ hγ f hf, rfl⟩⟩
    · rintro e _ rfl; exact m.empty
    · exact (m.ultra X hX).imp id (fun h => ⟨_, h, rfl⟩)
    · rintro x hx s _ rfl; exact m.nonprincipal x hx

theorem leastMeasurableIn_iff {D : ZFClass.{u}} {κ : Cardinal.{u}}
    (hκ : IsLeastMeasurable κ) (hW : Within (measureWitnesses κ.ord.toZFSet) D) (x : ZFSet.{u}) :
    LeastMeasurableIn D x ↔ x = κ.ord.toZFSet := by
  have hK := ZFSet.isOrdinal_toZFSet κ.ord
  have here : LeastMeasurableIn D κ.ord.toZFSet := by
    obtain ⟨m, l⟩ := leastMeasurableSet_iff.2 ⟨κ, rfl, hκ⟩
    exact ⟨(measurableIn_iff hK (Or.inr rfl) hW).2 m,
      fun y hy h => l y hy ((measurableIn_iff hK (Or.inl hy) hW).1 h)⟩
  refine ⟨fun ⟨m, l⟩ => ?_, fun e => e ▸ here⟩
  obtain ⟨δ, rfl⟩ := exists_ord m.1
  rcases ordinal_trichotomy δ κ.ord with h | rfl | h
  · exact (here.2 _ ((toZFSet_mem_iff _ _).2 h) m).elim
  · rfl
  · exact (l _ ((toZFSet_mem_iff _ _).2 h) here.1).elim


/-- Every ordinal of D has a certified stage of L inside D. -/
def ComputesL (D : ZFClass.{u}) : Prop :=
  ∀ b ∈ D, b.IsOrdinal → ∃ W ∈ D, StageCert D b W

theorem UniformDef.computesL {𝒞 : ZFClass.{u} → Prop} [TransitiveCollection 𝒞] {α : Type} :
    UniformDef 𝒞 (fun D (_ : α → ZFSet.{u}) => ComputesL D) := by
  unfold ComputesL; definability

theorem computesL_univ : ComputesL (Set.univ : ZFClass.{u}) := by
  intro b _ hb
  obtain ⟨β, rfl⟩ := exists_ord hb
  exact ⟨_, trivial, (stageComputed_univ β).cert⟩

theorem V_classTransitive (θ : Ordinal.{u}) : TransitiveClasses (asClass (V θ : ZFSet.{u})) :=
  classTransitive_of (ZFSet.isTransitive_vonNeumann θ)

/-- If M computes L and j : M → N is elementary between transitive sets, then N contains
every stage L_α whose index lies in M. -/
theorem Lstage_subset_of_embedding {M N : ZFSet.{u}} (hM : M.IsTransitive)
    (hN : N.IsTransitive) (j : ElemEmbedding M N) (hc : ComputesL (asClass M))
    {α : Ordinal.{u}} (hα : α.toZFSet ∈ M) : (Lstage α : ZFSet.{u}) ⊆ N := by
  have hcN : ComputesL (asClass N) :=
    (UniformDef.computesL (𝒞 := TransitiveClasses) (α := Fin 0)).transfer
      (classTransitive_of hM) (classTransitive_of hN) j Fin.elim0 |>.2 hc
  obtain ⟨β, hβ, hle⟩ := j.ordinal_le_map hM hN α hα
  have hβN : β.toZFSet ∈ N := hβ ▸ (j ⟨_, hα⟩).2
  obtain ⟨W, hWN, hW⟩ := hcN _ hβN (ZFSet.isOrdinal_toZFSet β)
  rw [hW.sound_at] at hWN
  exact le_trans (Lstage_mono hle) (fun z hz => hN _ hWN hz)

theorem exists_embedding_core {κ : Cardinal.{u}} (hκ : IsMeasurable κ)
    {U : Ultrafilter (CardinalType κ)} (hn : IsNonprincipal U)
    (hU : IsCompleteFilter κ (U : Filter (CardinalType κ)))
    {θ : Ordinal.{u}} (hθ : κ.ord < θ) :
    ∃ _ : ElemEmbedding (V θ)
      (Ultrapower.collapsed (M := V θ) (complete_aleph_one hκ.aleph0_lt hU)),
      (Ultrapower.collapsed (M := V θ) (complete_aleph_one hκ.aleph0_lt hU)).IsTransitive ∧
      κ.ord.toZFSet ∈ Ultrapower.collapsed (M := V θ) (complete_aleph_one hκ.aleph0_lt hU) := by
  have hκθ : κ.ord.toZFSet ∈ (V θ : ZFSet.{u}) := toZFSet_mem_V_iff.2 hθ
  have : Nonempty (V θ : ZFSet.{u}) := ⟨⟨_, hκθ⟩⟩
  let hc := complete_aleph_one hκ.aleph0_lt hU
  have hM : (V θ : ZFSet.{u}).IsTransitive := ZFSet.isTransitive_vonNeumann θ
  have hN := Ultrapower.collapsed_transitive (M := V θ) hc
  obtain ⟨γ, hγ, hlt⟩ := Ultrapower.collapse_moves hκ hn hU hM hκθ
  exact ⟨Ultrapower.embedding hc hM, hN, hN γ.toZFSet
    (hγ ▸ Ultrapower.collapse_mem_collapsed hc _) ((toZFSet_mem_iff _ _).2 hlt)⟩

/-- Discharge of the transfer hypothesis of `scott_1961_of_transfer`. -/
theorem scott_transfer (hL : VEqualsL.{u}) {κ : Cardinal.{u}}
    (hκ : IsLeastMeasurable κ) :
    ∃ (U : Ultrafilter (CardinalType κ)) (_ : IsNonprincipal U)
      (hU : IsCompleteFilter κ (U : Filter (CardinalType κ)))
      (θ : Ordinal.{u}) (_ : κ.ord < θ) (φ : SetFormula (Fin 1)),
      DefinesLeastMeasurable φ (V θ) κ ∧
      DefinesLeastMeasurable φ
        (Ultrapower.collapsed (M := V θ) (complete_aleph_one hκ.1.aleph0_lt hU)) κ := by
  obtain ⟨α, hα⟩ := L_isHierarchy.bound (x := measureWitnesses κ.ord.toZFSet) (fun z _ => hL z)
  let β := max α (κ.ord + 1)
  obtain ⟨θ, hθ, _, hr⟩ := (UniformDef.computesL (𝒞 := (TransitiveClasses : ZFClass.{u} → Prop))
    (α := Fin 0)).reflect_stage V_isHierarchy (fun _ _ _ _ => trivial)
    (fun lam _ => V_classTransitive lam) β ⟨_, toZFSet_mem_V_iff.2
      ((lt_add_one κ.ord).trans_le (le_max_right _ _))⟩
  have hκθ : κ.ord < θ := ((lt_add_one κ.ord).trans_le (le_max_right _ _)).trans hθ
  have hαθ : α < θ := (le_max_left _ _).trans_lt hθ
  have hc : ComputesL (asClass (V θ)) := (hr Fin.elim0 (fun i => i.elim0)).1 computesL_univ
  obtain ⟨U, hn, hU⟩ := hκ.1.exists_ultrafilter
  obtain ⟨j, hN, _⟩ := exists_embedding_core hκ.1 hn hU hκθ
  have hsub := Lstage_subset_of_embedding (ZFSet.isTransitive_vonNeumann θ) hN j hc
    (toZFSet_mem_V_iff.2 hαθ)
  obtain ⟨φ, hφ⟩ := UniformDef.leastMeasurableIn
    (𝒞 := (TransitiveClasses : ZFClass.{u} → Prop)) (0 : Fin 1)
  have dfn : ∀ M : ZFSet.{u}, M.IsTransitive → (Lstage α : ZFSet.{u}) ⊆ M →
      DefinesLeastMeasurable φ M κ := fun M hM h => ⟨hκ, fun x =>
    ((csat_asClass φ (fun _ : Fin 1 => x)).symm.trans
      (hφ _ (classTransitive_of hM) _ (fun _ => x.2))).trans
      (leastMeasurableIn_iff hκ (fun _ hz => h (hα hz)) x.1)⟩
  exact ⟨U, hn, hU, θ, hκθ, φ, dfn _ (ZFSet.isTransitive_vonNeumann θ)
    (le_trans (Lstage_subset_V α) (V_mono hαθ.le)), dfn _ hN hsub⟩

/-- **Scott's theorem (1961).** If there is a measurable cardinal, then V ≠ L. -/
theorem scott_1961 (h : ∃ κ : Cardinal.{u}, IsMeasurable κ) : ¬ VEqualsL.{u} :=
  scott_1961_of_transfer (fun hL _ hκ => scott_transfer hL hκ) h

end ImOdLc
