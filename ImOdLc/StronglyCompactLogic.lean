module

public import ImOdLc.InfinitaryLogic
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Strong compactness and L_{κ,κ} compactness

An uncountable cardinal is strongly compact if and only if every κ-satisfiable
theory of `L_{κ,κ}` sentences is satisfiable. The existing ultrafilter definition
does not list regularity; it is derived here, as in Kanamori's Proposition 4.1.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Cardinal Filter Set Order

namespace ImOdLc

/-! ## Regularity -/

/-- If `κ` is singular, a `κ`-complete filter is `κ⁺`-complete. -/
theorem isCompleteFilter_succ_of_singular {α : Type u} {κ : Cardinal.{u}}
    (hκ : κ.IsSingular) {F : Filter α} (hF : IsCompleteFilter κ F) :
    IsCompleteFilter (succ κ) F := by
  have := hF
  refine ⟨fun S hS hmem => ?_⟩
  have hle : #S ≤ κ := lt_succ_iff.1 hS
  by_cases hlt : #S < κ
  · exact CardinalInterFilter.cardinal_sInter_mem S hlt hmem
  · have heq : #S = κ := le_antisymm hle (le_of_not_gt hlt)
    obtain ⟨e⟩ := Cardinal.eq.1 (heq.trans (card_cardinalType κ).symm)
    let A : CardinalType κ → Set α := fun x => (e.symm x).1
    have hA : ∀ x, A x ∈ F := fun x => hmem _ (e.symm x).2
    have hSInter : ⋂₀ S = ⋂ x, A x := by
      ext y
      simp only [mem_sInter, mem_iInter]
      constructor
      · intro hy x
        exact hy _ (e.symm x).2
      · intro hy s hs
        simpa [A] using hy (e ⟨s, hs⟩)
    rw [hSInter]
    obtain ⟨C, hCcof, hCcard⟩ := exists_cof_eq (CardinalType κ)
    have hC : #C < κ := by
      rw [hCcard, Ordinal.cof_toType]
      exact hκ.cof_ord_lt
    have hseg : ∀ a : CardinalType κ, #({x : CardinalType κ | x ≤ a}) < κ := by
      intro a
      have ha : (a : Ordinal.{u}) < κ.ord := a.toOrd.2
      have hsucc : (a : Ordinal.{u}) + 1 < κ.ord :=
        (isLimitOrd_initial hκ.aleph0_le).2 _ ha
      let f : {x : CardinalType κ | x ≤ a} → Set.Iio ((a : Ordinal.{u}) + 1) :=
        fun x => ⟨(x.1 : Ordinal.{u}), by
          have hx : (x.1 : Ordinal.{u}) ≤ (a : Ordinal.{u}) :=
            (Ordinal.ToType.mk (o := κ.ord)).symm.monotone x.2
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
    let B : C → Set α := fun a => ⋂ x : {x : CardinalType κ | x ≤ a.1}, A x.1
    have hB : ∀ a, B a ∈ F := fun a =>
      (cardinal_iInter_mem (hseg a.1)).2 fun x => hA x.1
    have hBi : (⋂ a : C, B a) ∈ F := (cardinal_iInter_mem hC).2 hB
    refine mem_of_superset hBi ?_
    intro y hy
    simp only [mem_iInter] at hy ⊢
    intro x
    obtain ⟨a, haC, hxa⟩ := hCcof x
    exact (mem_iInter.1 (hy ⟨a, haC⟩)) ⟨x, hxa⟩

theorem not_isMeasurable_succ (κ : Cardinal.{u}) : ¬ IsMeasurable (succ κ) := by
  intro h
  have hlt : 2 ^ κ < succ κ := h.strongLimit κ (lt_succ κ)
  exact (not_le_of_gt hlt) (succ_le_of_lt (cantor κ))

/-- Strongly compact cardinals are regular. -/
theorem IsStronglyCompact.regular {κ : Cardinal.{u}} (h : IsStronglyCompact κ) :
    κ.IsRegular := by
  refine IsRegular.of_not_isSingular h.aleph0_lt.le ?_
  intro hs
  have hreg : (succ κ).IsRegular := isRegular_succ hs.aleph0_le
  let F : Filter (CardinalType (succ κ)) := cocardinal (CardinalType (succ κ)) hreg
  have hFbot : F.NeBot := by
    have hne := (cocardinal_inf_principal_neBot_iff
      (α := CardinalType (succ κ)) (hreg := hreg) (s := univ)).2
      (by rw [mk_univ, card_cardinalType])
    simpa using hne
  have hFκ : IsCompleteFilter κ F :=
    CardinalInterFilter.of_cardinalInterFilter_of_lt F (lt_succ κ)
  obtain ⟨U, hUF, hU⟩ := h.extend (CardinalType (succ κ)) F hFbot hFκ
  have hUsucc : IsCompleteFilter (succ κ) (U : Filter (CardinalType (succ κ))) :=
    isCompleteFilter_succ_of_singular hs hU
  refine not_isMeasurable_succ κ ⟨h.aleph0_lt.trans (lt_succ κ), U, ?_, hUsucc⟩
  intro x hx
  have hc : ({x} : Set (CardinalType (succ κ)))ᶜ ∈ F :=
    compl_mem_cocardinal_of_card_lt (by
      simpa using (one_lt_aleph0.trans (h.aleph0_lt.trans (lt_succ κ))))
  exact (Ultrafilter.compl_mem_iff_notMem.1 (hUF hc)) hx

/-! ## Fine filters -/

/-- The cone of small subsets containing `s`. -/
def smallCone {κ : Cardinal.{u}} {α : Type u} (s : SmallSubsets κ α) :
    Set (SmallSubsets κ α) :=
  {t | s.1 ⊆ t.1}

theorem empty_small {κ : Cardinal.{u}} {α : Type u} (hκ : 0 < κ) :
    (#(∅ : Set α) : Cardinal) < κ := by
  simpa using hκ

/-- The fine filter of cones on `P_κ(α)`, for regular `κ`. -/
noncomputable def fineFilter {κ : Cardinal.{u}} (hκ : κ.IsRegular) (α : Type u) :
    Filter (SmallSubsets κ α) where
  sets := {X | ∃ s : SmallSubsets κ α, smallCone s ⊆ X}
  univ_sets := ⟨⟨∅, empty_small hκ.pos⟩, fun _ _ => trivial⟩
  sets_of_superset := by
    intro X Y ⟨s, hs⟩ hXY
    exact ⟨s, hs.trans hXY⟩
  inter_sets := by
    intro X Y ⟨s, hs⟩ ⟨t, ht⟩
    have hst : #(s.1 ∪ t.1 : Set α) < κ :=
      (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.aleph0_le s.2 t.2)
    refine ⟨⟨s.1 ∪ t.1, hst⟩, ?_⟩
    intro u hu
    exact ⟨hs (subset_union_left.trans hu), ht (subset_union_right.trans hu)⟩

theorem fineFilter_neBot {κ : Cardinal.{u}} (hκ : κ.IsRegular) (α : Type u) :
    (fineFilter hκ α).NeBot := by
  refine ⟨fun hbot => ?_⟩
  have hempty : (∅ : Set (SmallSubsets κ α)) ∈ fineFilter hκ α := by
    rw [hbot]
    exact mem_bot
  obtain ⟨s, hs⟩ := hempty
  exact (hs (subset_rfl : s.1 ⊆ s.1)).elim

theorem fineFilter_complete {κ : Cardinal.{u}} (hκ : κ.IsRegular) (α : Type u) :
    IsCompleteFilter κ (fineFilter hκ α) := by
  refine ⟨fun S hS hmem => ?_⟩
  have hchoose : ∀ s : S, ∃ t : SmallSubsets κ α, smallCone t ⊆ s.1 := fun s => hmem s.1 s.2
  choose t ht using hchoose
  have hU : #(⋃ s : S, (t s).1) < κ :=
    (card_iUnion_lt_iff_forall_of_isRegular hκ hS).2 fun s => (t s).2
  refine ⟨⟨⋃ s : S, (t s).1, hU⟩, ?_⟩
  intro u hu
  simp only [mem_sInter]
  intro X hX
  exact ht ⟨X, hX⟩ ((subset_iUnion (fun s : S => (t s).1) ⟨X, hX⟩).trans hu)

theorem smallCone_mem_fineFilter {κ : Cardinal.{u}} (hκ : κ.IsRegular) {α : Type u}
    (s : SmallSubsets κ α) : smallCone s ∈ fineFilter hκ α :=
  ⟨s, subset_rfl⟩

/-! ## Compactness -/

/-- `L_{κ,κ}` compactness: every κ-satisfiable theory of sentences is satisfiable. -/
def LkkCompact (κ : Cardinal.{u}) : Prop :=
  ∀ (L : Language.{u, u}) (T : Set (LkkFormula L κ)),
    (∀ φ ∈ T, IsLkkSentence φ) → KappaSatisfiable T → Satisfiable T

theorem satisfiable_of_card_lt {L : Language.{u, u}} {κ : Cardinal.{u}}
    {T : Set (LkkFormula L κ)} (hT : KappaSatisfiable T) (hcard : #T < κ) :
    Satisfiable T :=
  hT T subset_rfl hcard

set_option linter.style.haveILetI false in
/-- Strong compactness implies `L_{κ,κ}` compactness. -/
theorem IsStronglyCompact.lkkCompact {κ : Cardinal.{u}} (h : IsStronglyCompact κ) :
    LkkCompact κ := by
  intro L T hsent hsat
  by_cases hcard : #T < κ
  · exact satisfiable_of_card_lt hsat hcard
  · have hreg := h.regular
    let I := SmallSubsets κ T
    have hpick : ∀ s : I, Satisfiable ((fun φ : T => (φ : LkkFormula L κ)) '' s.1) := by
      intro s
      refine hsat _ ?_ ?_
      · intro φ hφ
        obtain ⟨ψ, _, rfl⟩ := hφ
        exact ψ.2
      · exact (mk_image_le).trans_lt s.2
    let ℳ : I → LkkModel L := fun s => Classical.choose (hpick s)
    have hℳ : ∀ s, ModelsTheory (ℳ s) ((fun φ : T => (φ : LkkFormula L κ)) '' s.1) :=
      fun s => Classical.choose_spec (hpick s)
    obtain ⟨U, hUf, hU⟩ :=
      h.extend I (fineFilter hreg T) (fineFilter_neBot hreg T) (fineFilter_complete hreg T)
    let Ms : I → Type u := fun s => (ℳ s).Dom
    letI : ∀ s, L.Structure (Ms s) := fun s => (ℳ s).str
    letI : ∀ s, Nonempty (Ms s) := fun s => (ℳ s).nonempty
    refine ⟨⟨LkkUltraproduct U Ms, inferInstance, inferInstance⟩, ?_⟩
    intro φ hφ
    let sφ : I := ⟨({⟨φ, hφ⟩} : Set T), by
      simpa using (one_lt_aleph0.trans h.aleph0_lt)⟩
    have hcone : smallCone sφ ∈ U := hUf (smallCone_mem_fineFilter hreg sφ)
    have hφU : ∀ᶠ s in (U : Filter I), RealizeSentence (M := Ms s) φ := by
      refine Filter.mem_of_superset hcone ?_
      intro s hs
      change RealizeSentence (M := Ms s) φ
      exact hℳ s φ ⟨⟨φ, hφ⟩, hs (mem_singleton _), rfl⟩
    exact (sentence_realize_ultraproduct (L := L) (Ms := Ms) (U := U) hU (hsent φ hφ)).2 hφU

/-! ## From compactness to ultrafilters -/

/-- Function symbols of the ultrafilter language: a single constant. -/
inductive UFFunc (S : Type u) : ℕ → Type u
  | c : UFFunc S 0

/-- Relation symbols of the ultrafilter language: one unary predicate per subset. -/
inductive UFRel (S : Type u) : ℕ → Type u
  | pred (X : Set S) : UFRel S 1

/-- Language with a constant and a unary predicate for every subset of `S`. -/
def ufLanguage (S : Type u) : Language.{u, u} where
  Functions := UFFunc S
  Relations := UFRel S

/-- The constant symbol. -/
def ufConst {S : Type u} {κ : Cardinal.{u}} : (ufLanguage S).Term (LkkVar κ) :=
  Term.func (UFFunc.c (S := S)) Fin.elim0

/-- The atomic sentence saying that the constant lies in `X`. -/
def ufMem {S : Type u} {κ : Cardinal.{u}} (X : Set S) : LkkFormula (ufLanguage S) κ :=
  .rel (UFRel.pred X) fun _ => ufConst

theorem termVars_ufConst {S : Type u} {κ : Cardinal.{u}} :
    termVars (ufConst (S := S) (κ := κ)) = ∅ := by
  simp [ufConst, termVars]

theorem isLkkSentence_ufMem {S : Type u} {κ : Cardinal.{u}} (X : Set S) :
    IsLkkSentence (ufMem (κ := κ) X) := by
  simp [IsLkkSentence, ufMem, freeVars, termVars_ufConst]

/-- Disjunction encoded by implication. -/
def LkkFormula.or {L : Language.{u, u}} {κ : Cardinal.{u}} (φ ψ : LkkFormula L κ) :
    LkkFormula L κ :=
  φ.not.imp ψ

theorem realize_or {L : Language.{u, u}} {κ : Cardinal.{u}} {M : Type u} [L.Structure M]
    (φ ψ : LkkFormula L κ) (v : LkkVar κ → M) :
    realize (φ.or ψ) v ↔ realize φ v ∨ realize ψ v := by
  simp [LkkFormula.or]
  tauto

/-- The canonical structure on `S` with a chosen interpretation of the constant. -/
@[instance_reducible]
def ufStructure (S : Type u) (c : S) : (ufLanguage S).Structure S where
  funMap := fun {_} f _ =>
    match f with
    | .c => c
  RelMap := fun {_} r xs =>
    match r with
    | .pred X => xs 0 ∈ X

theorem realize_ufMem {S : Type u} {κ : Cardinal.{u}} (c : S) (X : Set S)
    (v : LkkVar κ → S) :
    @realize (ufLanguage S) κ S (ufStructure S c) (ufMem X) v ↔ c ∈ X :=
  Iff.rfl

/-- An embedding of a small type into the variable pool. -/
noncomputable def smallIndex {κ : Cardinal.{u}} (_hκ : ℵ₀ < κ) {ι : Type u} (hι : #ι < κ) :
    ι ↪ LkkVar κ :=
  Classical.choice <| (le_def ι (LkkVar κ)).1 <| by
    rw [card_cardinalType]
    exact hι.le

/-- The range of `smallIndex` as a small set of variables. -/
noncomputable def smallRange {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) {ι : Type u} (hι : #ι < κ) :
    SmallSubsets κ (LkkVar κ) :=
  ⟨range (smallIndex hκ hι), by
    rw [mk_range_eq _ (smallIndex hκ hι).injective]
    exact hι⟩

/-- Conjunction of a `< κ`-indexed family. -/
noncomputable def iInfFamily {L : Language.{u, u}} {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    {ι : Type u} (hι : #ι < κ) (φ : ι → LkkFormula L κ) : LkkFormula L κ :=
  .iInf (smallRange hκ hι) fun x =>
    φ (Classical.choose (mem_range.1 x.2))

theorem realize_iInfFamily {L : Language.{u, u}} {κ : Cardinal.{u}} {M : Type u}
    [L.Structure M] (hκ : ℵ₀ < κ) {ι : Type u} (hι : #ι < κ) (φ : ι → LkkFormula L κ)
    (v : LkkVar κ → M) :
    realize (iInfFamily hκ hι φ) v ↔ ∀ i, realize (φ i) v := by
  simp only [iInfFamily, realize]
  constructor
  · intro h i
    let e := smallIndex hκ hι
    have hx : e i ∈ range e := mem_range_self i
    have hi := h ⟨e i, hx⟩
    have hch : Classical.choose (mem_range.1 hx) = i :=
      e.injective (Classical.choose_spec (mem_range.1 hx))
    simpa [hch] using hi
  · intro h x
    exact h _

theorem freeVars_iInfFamily {L : Language.{u, u}} {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    {ι : Type u} (hι : #ι < κ) (φ : ι → LkkFormula L κ) :
    freeVars (iInfFamily hκ hι φ) = ⋃ i, freeVars (φ i) := by
  simp only [iInfFamily, freeVars]
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨_, hy⟩
  · rintro ⟨i, hi⟩
    let e := smallIndex hκ hι
    refine ⟨⟨e i, mem_range_self i⟩, ?_⟩
    have hch : Classical.choose (mem_range.1 (mem_range_self (f := e) i)) = i :=
      e.injective (Classical.choose_spec (mem_range.1 (mem_range_self (f := e) i)))
    simpa [hch] using hi

/-- Completeness sentence for a small family of subsets. -/
noncomputable def completeSentence {S : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    {ι : Type u} (hι : #ι < κ) (X : ι → Set S) : LkkFormula (ufLanguage S) κ :=
  (iInfFamily hκ hι fun i => ufMem (X i)).imp (ufMem (⋂ i, X i))

theorem isLkkSentence_completeSentence {S : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    {ι : Type u} (hι : #ι < κ) (X : ι → Set S) :
    IsLkkSentence (completeSentence (S := S) hκ hι X) := by
  simp [IsLkkSentence, completeSentence, freeVars, freeVars_iInfFamily]
  exact ⟨fun i => isLkkSentence_ufMem (X i), isLkkSentence_ufMem _⟩

theorem isLkkSentence_imp {L : Language.{u, u}} {κ : Cardinal.{u}}
    {φ ψ : LkkFormula L κ} (hφ : IsLkkSentence φ) (hψ : IsLkkSentence ψ) :
    IsLkkSentence (φ.imp ψ) := by
  change freeVars φ ∪ freeVars ψ = ∅
  rw [hφ, hψ, union_empty]

theorem isLkkSentence_not {L : Language.{u, u}} {κ : Cardinal.{u}}
    {φ : LkkFormula L κ} (hφ : IsLkkSentence φ) : IsLkkSentence φ.not :=
  isLkkSentence_imp hφ (by simp [IsLkkSentence, freeVars])

theorem isLkkSentence_or {L : Language.{u, u}} {κ : Cardinal.{u}}
    {φ ψ : LkkFormula L κ} (hφ : IsLkkSentence φ) (hψ : IsLkkSentence ψ) :
    IsLkkSentence (φ.or ψ) :=
  isLkkSentence_imp (isLkkSentence_not hφ) hψ

/-- The theory whose models determine a κ-complete ultrafilter extending `F`. -/
noncomputable def ultrafilterTheory {S : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (F : Filter S) : Set (LkkFormula (ufLanguage S) κ) :=
  {φ | (∃ X ∈ F, φ = ufMem X) ∨
      (∃ X Y : Set S, X ⊆ Y ∧ φ = (ufMem X).imp (ufMem Y)) ∨
      (∃ X : Set S, φ = (ufMem X).or (ufMem Xᶜ)) ∨
      φ = (ufMem (∅ : Set S)).not ∨
      ∃ (ι : Type u) (hι : #ι < κ) (X : ι → Set S), φ = completeSentence hκ hι X}

theorem ultrafilterTheory_sentences {S : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (F : Filter S) : ∀ φ ∈ ultrafilterTheory hκ F, IsLkkSentence φ := by
  intro φ hφ
  rcases hφ with h | h | h | h | h
  · obtain ⟨X, _, rfl⟩ := h
    exact isLkkSentence_ufMem X
  · obtain ⟨X, Y, _, rfl⟩ := h
    exact isLkkSentence_imp (isLkkSentence_ufMem X) (isLkkSentence_ufMem Y)
  · obtain ⟨X, rfl⟩ := h
    exact isLkkSentence_or (isLkkSentence_ufMem X) (isLkkSentence_ufMem Xᶜ)
  · subst h
    exact isLkkSentence_not (isLkkSentence_ufMem _)
  · obtain ⟨ι, hι, X, rfl⟩ := h
    exact isLkkSentence_completeSentence hκ hι X

theorem realizeSentence_ufMem {S : Type u} {κ : Cardinal.{u}} (c : S) (X : Set S) :
    @RealizeSentence (ufLanguage S) κ S (ufStructure S c) ⟨c⟩ (ufMem X) ↔ c ∈ X :=
  realize_ufMem c X _

set_option linter.style.haveILetI false in
/-- A proper κ-complete filter makes the ultrafilter theory κ-satisfiable. -/
theorem ultrafilterTheory_kappaSatisfiable {S : Type u} {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) {F : Filter S} (hFbot : F.NeBot) (hF : IsCompleteFilter κ F) :
    KappaSatisfiable (ultrafilterTheory hκ F) := by
  intro T0 hT0 hcard
  have := hF
  let mentioned : Set (Set S) := {X | X ∈ F ∧ ufMem (κ := κ) X ∈ T0}
  have hment : #mentioned < κ := by
    let f : mentioned → T0 := fun X => ⟨ufMem X.1, X.2.2⟩
    have hf : Function.Injective f := by
      intro X Y h
      apply Subtype.ext
      have hφ : ufMem (κ := κ) X.1 = ufMem Y.1 := congrArg Subtype.val h
      injection hφ with _ hR _
      injection hR
    exact (mk_le_of_injective hf).trans_lt hcard
  have hinter : ⋂₀ mentioned ∈ F :=
    CardinalInterFilter.cardinal_sInter_mem mentioned hment fun X hX => hX.1
  obtain ⟨c, hc⟩ := hFbot.nonempty_of_mem hinter
  have hS : Nonempty S := ⟨c⟩
  letI : (ufLanguage S).Structure S := ufStructure S c
  refine ⟨⟨S, ufStructure S c, hS⟩, ?_⟩
  intro φ hφ
  have hsent : IsLkkSentence φ := ultrafilterTheory_sentences hκ F φ (hT0 hφ)
  refine (realizeSentence_iff hsent (fun _ => c)).2 ?_
  rcases hT0 hφ with h | h | h | h | h
  · obtain ⟨X, hXF, rfl⟩ := h
    have hmem : X ∈ mentioned := ⟨hXF, hφ⟩
    have hcX : c ∈ X := (mem_sInter (x := c) (S := mentioned)).1 hc X hmem
    exact (realize_ufMem c X (fun _ => c)).2 hcX
  · obtain ⟨X, Y, hXY, rfl⟩ := h
    simp only [realize_imp, realize_ufMem]
    exact fun hx => hXY hx
  · obtain ⟨X, rfl⟩ := h
    simp only [realize_or, realize_ufMem]
    exact (em (c ∈ X)).elim Or.inl fun hx => Or.inr hx
  · subst h
    simp only [realize_not, realize_ufMem]
    exact notMem_empty c
  · obtain ⟨ι, hι, X, rfl⟩ := h
    simp only [completeSentence, realize_imp, realize_iInfFamily, realize_ufMem]
    exact fun hAll => mem_iInter.2 hAll

/-- A filter that decides every set is an ultrafilter. -/
noncomputable def ultrafilterOfDecisions {α : Type u} (F : Filter α) (hbot : F.NeBot)
    (hdec : ∀ s : Set α, s ∈ F ∨ sᶜ ∈ F) : Ultrafilter α :=
  haveI := hbot
  let U := Ultrafilter.of F
  have hUF : (U : Filter α) ≤ F := Ultrafilter.of_le F
  have hFU : F ≤ (U : Filter α) := by
    intro s hsU
    rcases hdec s with hsF | hscF
    · exact hsF
    · have hscU : sᶜ ∈ U := hUF hscF
      exact False.elim ((Ultrafilter.compl_mem_iff_notMem (f := U)).1 hscU hsU)
  have hEq : (U : Filter α) = F := le_antisymm hUF hFU
  ⟨F, hbot, fun g hg hle => by
    have := U.le_of_le g hg (by rwa [hEq])
    rwa [hEq] at this⟩

/-- The sets declared large by a model of the ultrafilter theory. -/
def modelLarge {S : Type u} {κ : Cardinal.{u}} (ℳ : LkkModel (ufLanguage S)) : Set (Set S) :=
  {X | RealizeSentence (M := ℳ.Dom) (ufMem (κ := κ) X)}

theorem modelLarge_of_mem {S : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) {F : Filter S}
    (ℳ : LkkModel (ufLanguage S)) (hM : ModelsTheory ℳ (ultrafilterTheory hκ F))
    {X : Set S} (hX : X ∈ F) : X ∈ modelLarge (κ := κ) ℳ :=
  hM _ (Or.inl ⟨X, hX, rfl⟩)

theorem modelLarge_superset {S : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) {F : Filter S}
    (ℳ : LkkModel (ufLanguage S)) (hM : ModelsTheory ℳ (ultrafilterTheory hκ F))
    {X Y : Set S} (hX : X ∈ modelLarge (κ := κ) ℳ) (hXY : X ⊆ Y) :
    Y ∈ modelLarge (κ := κ) ℳ := by
  have himp : (ufMem X).imp (ufMem Y) ∈ ultrafilterTheory hκ F :=
    Or.inr <| Or.inl ⟨X, Y, hXY, rfl⟩
  let v : LkkVar κ → ℳ.Dom := fun _ => Classical.choice ℳ.nonempty
  have hx := (realizeSentence_iff (isLkkSentence_ufMem X) v).1 hX
  have hy := (realizeSentence_iff
    (isLkkSentence_imp (isLkkSentence_ufMem X) (isLkkSentence_ufMem Y)) v).1 (hM _ himp)
  exact (realizeSentence_iff (isLkkSentence_ufMem Y) v).2 (hy hx)

theorem two_lt_of_aleph0_lt {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) :
    #(ULift.{u} Bool) < κ := by
  have : #(ULift.{u} Bool) = 2 := by
    rw [mk_uLift, mk_bool, lift_ofNat]
  rw [this]
  exact (natCast_lt_aleph0 (n := 2)).trans hκ

theorem modelLarge_inter {S : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) {F : Filter S}
    (ℳ : LkkModel (ufLanguage S)) (hM : ModelsTheory ℳ (ultrafilterTheory hκ F))
    {X Y : Set S} (hX : X ∈ modelLarge (κ := κ) ℳ) (hY : Y ∈ modelLarge (κ := κ) ℳ) :
    X ∩ Y ∈ modelLarge (κ := κ) ℳ := by
  let ι := ULift.{u} Bool
  have hι : #ι < κ := two_lt_of_aleph0_lt hκ
  let fam : ι → Set S := fun b => bif b.down then X else Y
  have hcomp : completeSentence hκ hι fam ∈ ultrafilterTheory hκ F :=
    Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨ι, hι, fam, rfl⟩
  let v : LkkVar κ → ℳ.Dom := fun _ => Classical.choice ℳ.nonempty
  have hall : realize (iInfFamily hκ hι fun i => ufMem (fam i)) v := by
    refine (realize_iInfFamily hκ hι _ _).2 ?_
    intro i
    cases i with
    | up b =>
      cases b
      · simpa [fam] using (realizeSentence_iff (isLkkSentence_ufMem Y) v).1 hY
      · simpa [fam] using (realizeSentence_iff (isLkkSentence_ufMem X) v).1 hX
  have hinter := (realizeSentence_iff (isLkkSentence_completeSentence hκ hι fam) v).1
    (hM _ hcomp) hall
  have hEq : (⋂ i, fam i) = X ∩ Y := by
    ext x
    simp only [mem_iInter, mem_inter_iff]
    constructor
    · intro hx
      exact ⟨by simpa [fam] using hx ⟨true⟩, by simpa [fam] using hx ⟨false⟩⟩
    · intro hx i
      cases i with
      | up b =>
        cases b <;> simp [fam, hx]
  exact (realizeSentence_iff (isLkkSentence_ufMem (X ∩ Y)) v).2 (by simpa [hEq] using hinter)

/-- The filter of sets declared large by a model of the ultrafilter theory. -/
noncomputable def modelFilter {S : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) {F : Filter S}
    (ℳ : LkkModel (ufLanguage S)) (hM : ModelsTheory ℳ (ultrafilterTheory hκ F)) :
    Filter S where
  sets := modelLarge (κ := κ) ℳ
  univ_sets := modelLarge_of_mem hκ ℳ hM univ_mem
  sets_of_superset := fun hX hXY => modelLarge_superset hκ ℳ hM hX hXY
  inter_sets := fun hX hY => modelLarge_inter hκ ℳ hM hX hY

theorem modelFilter_neBot {S : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) {F : Filter S}
    (ℳ : LkkModel (ufLanguage S)) (hM : ModelsTheory ℳ (ultrafilterTheory hκ F)) :
    (modelFilter hκ ℳ hM).NeBot := by
  refine ⟨fun hG => ?_⟩
  have hempty : (∅ : Set S) ∈ modelFilter hκ ℳ hM := by
    rw [hG]
    exact mem_bot
  have hnot : (ufMem (∅ : Set S)).not ∈ ultrafilterTheory hκ F :=
    Or.inr <| Or.inr <| Or.inr <| Or.inl rfl
  let v : LkkVar κ → ℳ.Dom := fun _ => Classical.choice ℳ.nonempty
  have hempty' := (realizeSentence_iff (isLkkSentence_ufMem (∅ : Set S)) v).1 hempty
  exact ((realizeSentence_iff (isLkkSentence_not (isLkkSentence_ufMem _)) v).1 (hM _ hnot))
    hempty'

theorem modelFilter_decides {S : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) {F : Filter S}
    (ℳ : LkkModel (ufLanguage S)) (hM : ModelsTheory ℳ (ultrafilterTheory hκ F))
    (s : Set S) : s ∈ modelFilter hκ ℳ hM ∨ sᶜ ∈ modelFilter hκ ℳ hM := by
  have hor : (ufMem s).or (ufMem sᶜ) ∈ ultrafilterTheory hκ F :=
    Or.inr <| Or.inr <| Or.inl ⟨s, rfl⟩
  let v : LkkVar κ → ℳ.Dom := fun _ => Classical.choice ℳ.nonempty
  have := (realizeSentence_iff
    (isLkkSentence_or (isLkkSentence_ufMem s) (isLkkSentence_ufMem sᶜ)) v).1 (hM _ hor)
  rcases (realize_or _ _ _).1 this with h | h
  · exact Or.inl ((realizeSentence_iff (isLkkSentence_ufMem s) v).2 h)
  · exact Or.inr ((realizeSentence_iff (isLkkSentence_ufMem sᶜ) v).2 h)

/-- The ultrafilter read off from a model of the ultrafilter theory. -/
noncomputable def ultrafilterOfModel {S : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    {F : Filter S} (ℳ : LkkModel (ufLanguage S))
    (hM : ModelsTheory ℳ (ultrafilterTheory hκ F)) : Ultrafilter S :=
  ultrafilterOfDecisions (modelFilter hκ ℳ hM) (modelFilter_neBot hκ ℳ hM)
    (modelFilter_decides hκ ℳ hM)

theorem ultrafilterOfModel_extends {S : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    {F : Filter S} (ℳ : LkkModel (ufLanguage S))
    (hM : ModelsTheory ℳ (ultrafilterTheory hκ F)) :
    (ultrafilterOfModel hκ ℳ hM : Filter S) ≤ F := by
  intro X hX
  -- membership in the ultrafilter is membership in the model filter, once we know they agree
  change X ∈ modelFilter hκ ℳ hM
  exact modelLarge_of_mem hκ ℳ hM hX

theorem ultrafilterOfModel_complete {S : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    {F : Filter S} (ℳ : LkkModel (ufLanguage S))
    (hM : ModelsTheory ℳ (ultrafilterTheory hκ F)) :
    IsCompleteFilter κ (ultrafilterOfModel hκ ℳ hM : Filter S) := by
  refine ⟨fun A hA hmem => ?_⟩
  let fam : A → Set S := fun X => X.1
  have hcomp : completeSentence hκ hA fam ∈ ultrafilterTheory hκ F :=
    Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨A, hA, fam, rfl⟩
  let v : LkkVar κ → ℳ.Dom := fun _ => Classical.choice ℳ.nonempty
  have hall : realize (iInfFamily hκ hA fun i => ufMem (fam i)) v := by
    refine (realize_iInfFamily hκ hA _ _).2 ?_
    intro X
    have : X.1 ∈ modelFilter hκ ℳ hM := hmem X.1 X.2
    exact (realizeSentence_iff (isLkkSentence_ufMem X.1) v).1 this
  have hinter := (realizeSentence_iff (isLkkSentence_completeSentence hκ hA fam) v).1
    (hM _ hcomp) hall
  have hEq : (⋂ X : A, fam X) = ⋂₀ A := by
    ext x
    simp [fam]
  change ⋂₀ A ∈ modelFilter hκ ℳ hM
  exact (realizeSentence_iff (isLkkSentence_ufMem (⋂₀ A)) v).2 (by simpa [hEq] using hinter)

/-- `L_{κ,κ}` compactness implies the ultrafilter extension property. -/
theorem IsStronglyCompact.of_lkkCompact {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (h : LkkCompact κ) : IsStronglyCompact κ where
  aleph0_lt := hκ
  extend := by
    intro S F hFbot hF
    obtain ⟨ℳ, hM⟩ :=
      h (ufLanguage S) (ultrafilterTheory hκ F) (ultrafilterTheory_sentences hκ F)
        (ultrafilterTheory_kappaSatisfiable hκ hFbot hF)
    exact ⟨ultrafilterOfModel hκ ℳ hM, ultrafilterOfModel_extends hκ ℳ hM,
      ultrafilterOfModel_complete hκ ℳ hM⟩

/-- An uncountable cardinal is strongly compact if and only if `L_{κ,κ}` is compact. -/
theorem isStronglyCompact_iff_lkkCompact {κ : Cardinal.{u}} :
    IsStronglyCompact κ ↔ ℵ₀ < κ ∧ LkkCompact κ := by
  constructor
  · intro h
    exact ⟨h.aleph0_lt, h.lkkCompact⟩
  · intro h
    exact IsStronglyCompact.of_lkkCompact h.1 h.2

end ImOdLc
