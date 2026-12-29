module

public import ImOdLc.OrdinalDefinable
public import Mathlib.Topology.Baire.BaireMeasurable

/-!
# Statements of recent results on inner models and large cardinals

This file states results from Aguilera–Bagaria–Lücke (2024), Poveda (2026), and the
Berkeley Inner Model Theory Group (2026) as propositions. The exacting-cardinal statements
are proved in `ImOdLc.ExactingTheorem`, and Poveda's Theorem 3.7 and Corollary 3.8 are
derived in `ImOdLc.Poveda.Sealing`; the others are not proved here.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc

/-! ## Classes and inner models -/

/-- A property of cardinals holds for a proper class of cardinals. -/
def IsProperClassOfCardinals (P : Cardinal.{u} → Prop) : Prop :=
  ∀ α : Cardinal.{u}, ∃ κ : Cardinal.{u}, α < κ ∧ P κ

/-- A transitive class containing every ordinal. -/
structure IsInnerModel (M : ZFClass.{u}) : Prop where
  transitive : ∀ x ∈ M, ∀ y ∈ x, y ∈ M
  ordinals : ∀ α : Ordinal.{u}, α.toZFSet ∈ M

theorem L_isInnerModel : IsInnerModel (L : ZFClass.{u}) :=
  ⟨fun _ hx _ hy => L_transitive hx hy, ordinal_mem_L⟩

theorem HOD_isInnerModel : IsInnerModel (HOD : ZFClass.{u}) :=
  ⟨fun _ hx _ hy => HOD_transitive hx hy, ordinal_mem_HOD⟩

/-- The graph of a function on the ordinals below α. -/
noncomputable def ordinalFunctionGraph (α : Ordinal.{u})
    (f : Ordinal.{u} → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (fun β : α.ToType =>
    ZFSet.pair ((β : Ordinal.{u})).toZFSet (f (β : Ordinal.{u})))

/-- The graph of a function on a set. -/
noncomputable def setFunctionGraph (x : ZFSet.{u}) (f : ZFSet.{u} → ZFSet.{u}) :
    ZFSet.{u} :=
  ZFSet.range (fun y : x => ZFSet.pair y.1 (f y.1))

/-- The power set of x as computed in the class M. -/
noncomputable def powerIn (M : ZFClass.{u}) (x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun y => y ∈ M) (ZFSet.powerset x)

/-- λ is regular as computed in M: M contains no cofinal map into λ from a smaller ordinal. -/
def IsRegularIn (M : ZFClass.{u}) (lam : Ordinal.{u}) : Prop :=
  IsLimitOrd lam ∧
    ∀ α < lam, ∀ f : Ordinal.{u} → Ordinal.{u},
      ordinalFunctionGraph α (fun β => (f β).toZFSet) ∈ M →
      (∀ β < α, f β < lam) →
      ∃ γ < lam, ∀ β < α, f β < γ

/-- λ is singular as computed in M. -/
def IsSingularIn (M : ZFClass.{u}) (lam : Cardinal.{u}) : Prop :=
  ∃ α < lam.ord, ∃ f : Ordinal.{u} → Ordinal.{u},
    ordinalFunctionGraph α (fun β => (f β).toZFSet) ∈ M ∧
    (∀ β < α, f β < lam.ord) ∧
    ∀ γ < lam.ord, ∃ β < α, γ ≤ f β

/-- M computes the successor of λ correctly: every ordinal between λ and λ⁺ is covered
by a surjection from λ belonging to M. -/
def ComputesSuccessorCorrectly (M : ZFClass.{u}) (lam : Cardinal.{u}) : Prop :=
  ∀ μ : Ordinal.{u}, lam.ord < μ → μ < (Order.succ lam).ord →
    ∃ f : Ordinal.{u} → Ordinal.{u},
      ordinalFunctionGraph lam.ord (fun β => (f β).toZFSet) ∈ M ∧
      (∀ β < lam.ord, f β < μ) ∧
      ∀ γ < μ, ∃ β < lam.ord, f β = γ

/-! ## Aguilera–Bagaria–Lücke: exacting cardinals -/

/-- Sets definable over some V_α from ordinals and parameters in Γ. -/
def ODWith (Γ : ZFClass.{u}) : ZFClass.{u} :=
  {x | ∃ (α : Ordinal.{u}) (n : ℕ) (φ : SetFormula (Option (Fin n)))
      (a : Fin n → ↥(V α : ZFSet.{u})),
    (∀ i, (a i).1.IsOrdinal ∨ (a i).1 ∈ Γ) ∧
    x ∈ (V α : ZFSet.{u}) ∧
    ∀ y : ↥(V α : ZFSet.{u}), Satisfies (V α) φ (assign y a) ↔ y.1 = x}

/-- Hereditarily ordinal definable sets with parameters in Γ. `ODWith` and `HODWith` are the
classes OD_Γ and HOD_Γ of Section 2.4 of Aguilera–Bagaria–Lücke. -/
def HODWith (Γ : ZFClass.{u}) : ZFClass.{u} :=
  {x | ZFSet.Hereditarily (fun y => y ∈ ODWith Γ) x}

theorem OD_subset_ODWith (Γ : ZFClass.{u}) : (OD : ZFClass.{u}) ⊆ ODWith Γ := by
  intro x hx
  obtain ⟨α, n, φ, β, hβ, hx, h⟩ := mem_OD.1 hx
  exact ⟨α, n, φ, ordinalParams β hβ,
    fun i => Or.inl (ZFSet.isOrdinal_toZFSet (β i)), hx, h⟩

theorem HOD_subset_HODWith (Γ : ZFClass.{u}) : (HOD : ZFClass.{u}) ⊆ HODWith Γ := by
  intro x hx
  rw [mem_HOD_iff_hereditarily] at hx
  change ZFSet.Hereditarily _ x
  induction x using ZFSet.inductionOn with
  | h x ih =>
    rw [ZFSet.hereditarily_iff] at hx ⊢
    exact ⟨OD_subset_ODWith Γ hx.1, fun y hy => ih y hy (hx.2 y hy)⟩

/-- Aguilera–Bagaria–Lücke: an exacting cardinal implies V ≠ HOD. -/
def ExactingImpliesNotHOD : Prop :=
  (∃ lam : Cardinal.{u}, IsExacting lam) → ¬ VEqualsHOD.{u}

/-- Aguilera–Bagaria–Lücke, Theorem 2.10: an exacting cardinal λ is regular in
HOD of V_λ, and that class is not the whole universe. -/
def ExactingRegularInHODWith : Prop :=
  ∀ lam : Cardinal.{u}, IsExacting lam →
    IsRegularIn (HODWith {x | x ∈ (V lam.ord : ZFSet.{u})}) lam.ord ∧
    ∃ x : ZFSet.{u}, x ∉ HODWith {x | x ∈ (V lam.ord : ZFSet.{u})}

/-- The stronger statement implies the basic exacting-cardinal statement. -/
theorem exactingImpliesNotHOD_of_stronger (h : ExactingRegularInHODWith.{u}) :
    ExactingImpliesNotHOD.{u} := by
  rintro ⟨lam, hlam⟩ hHOD
  obtain ⟨x, hx⟩ := (h lam hlam).2
  exact hx (HOD_subset_HODWith _ (hHOD x))

/-- The consequence of the exacting-cardinal statement for constructible sets. -/
theorem exactingImpliesNotL_of_subset (h : ExactingImpliesNotHOD.{u})
    (hL : (L : ZFClass.{u}) ⊆ HOD) :
    (∃ lam : Cardinal.{u}, IsExacting lam) → ¬ VEqualsL.{u} := by
  intro hex hV
  exact h hex (fun x => hL (hV x))

/-! ## Woodin cardinals and universally Baire sets -/

/-- κ is η-A-strong as witnessed by elementary embeddings of arbitrarily large rank stages
into transitive sets: the critical point is κ, j(κ) > η, V_η is contained in the target,
and A and j(A) agree on V_η. This is a rank-embedding variant of the extender formulation
recalled in the proof of Woodin 2017, Theorem 3.28, which quantifies only over η with
|V_η| = η and asks `j(A ∩ V_κ) ∩ V_η = A ∩ V_η`. The two should agree for a proper class of
Woodin cardinals, but that equivalence is not proved here. -/
def IsRankStrongFor (κ : Cardinal.{u}) (η : Ordinal.{u}) (A : ZFSet.{u}) : Prop :=
  ∀ θ₀ : Ordinal.{u}, ∃ θ : Ordinal.{u}, θ₀ < θ ∧ η < θ ∧
    ∃ (N : ZFSet.{u}) (j : ElemEmbedding (V θ) N),
      N.IsTransitive ∧ HasCriticalPoint j κ ∧
      (V η : ZFSet.{u}) ⊆ N ∧
      (∃ (hκ : κ.ord.toZFSet ∈ (V θ : ZFSet.{u})) (γ : Ordinal.{u}),
        (j ⟨κ.ord.toZFSet, hκ⟩).1 = γ.toZFSet ∧ η < γ) ∧
      ∃ hA : A ∈ (V θ : ZFSet.{u}),
        (j ⟨A, hA⟩).1 ∩ V η = A ∩ V η

/-- A rank-embedding formulation of Woodin cardinals: for every A ⊆ V_δ there is
κ < δ that is η-A-strong for every η < δ. -/
def IsWoodin (δ : Cardinal.{u}) : Prop :=
  IsStronglyInaccessible δ ∧
    ∀ A : ZFSet.{u}, A ⊆ V δ.ord →
      ∃ κ : Cardinal.{u}, κ < δ ∧
        ∀ η : Ordinal.{u}, κ.ord < η → η < δ.ord → IsRankStrongFor κ η A

/-- The Baire space of sequences of natural numbers, used to represent the reals. -/
abbrev BaireReal := ℕ → ℕ

/-- Encode a natural number as a finite von Neumann ordinal. -/
noncomputable def encodeNat (n : ℕ) : ZFSet.{u} :=
  ((n : Ordinal.{u})).toZFSet

/-- Encode a real as the graph of a function on ω. -/
noncomputable def encodeReal (x : BaireReal) : ZFSet.{u} :=
  ZFSet.range (fun n : ULift.{u} ℕ =>
    ZFSet.pair (encodeNat n.down) (encodeNat (x n.down)))

/-- Encode a set of reals as a set. -/
noncomputable def encodeRealSet (A : Set BaireReal) : ZFSet.{u} :=
  ZFSet.range (fun x : ULift.{u} A => encodeReal x.down.1)

/-- The set of all reals. -/
noncomputable def allReals : ZFSet.{u} :=
  encodeRealSet Set.univ

/-- A set of reals is universally Baire when its continuous preimage in every compact
Hausdorff space has the Baire property. Poveda (Definition 3.1) and Woodin 2019
(Definition 2.1) say "all topological spaces"; the restriction to compact Hausdorff spaces is
the form of Feng–Magidor–Woodin recalled by Müller–Sargsyan (before Definition 1.7) and
Blue–Larson–Sargsyan (Section 1.4). -/
def IsUniversallyBaire (A : Set BaireReal) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] (f : X → BaireReal),
    Continuous f → BaireMeasurableSet (f ⁻¹' A)

/-- Γ∞, the collection of universally Baire sets of reals. -/
def GammaInfinity : Set (Set BaireReal) :=
  {A | IsUniversallyBaire.{u} A}

/-! ## Relative hierarchies and Woodin's Ultimate-L -/

/-- The cumulative hierarchy computed inside a class M. -/
noncomputable def VIn (M : ZFClass.{u}) (α : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn (motive := fun _ => ZFSet.{u}) α ∅
    (fun _ x => powerIn M x)
    (fun β _ ih => ZFSet.iUnion (fun γ : Set.Iio β => ih γ.1 γ.2))

/-- Ordinal definable sets as computed inside M. -/
def ODIn (M : ZFClass.{u}) : ZFClass.{u} :=
  {x | x ∈ M ∧ ∃ (α : Ordinal.{u}) (n : ℕ) (φ : SetFormula (Option (Fin n)))
      (β : Fin n → Ordinal.{u}) (hβ : ∀ i, (β i).toZFSet ∈ VIn M α),
    x ∈ VIn M α ∧
    ∀ y : ↥(VIn M α),
      Satisfies (VIn M α) φ
        (assign y (fun i => ⟨(β i).toZFSet, hβ i⟩)) ↔ y.1 = x}

/-- Hereditarily ordinal definable sets as computed inside M. -/
def HODIn (M : ZFClass.{u}) : ZFClass.{u} :=
  {x | x ∈ M ∧ x ∈ ODIn M ∧ ∀ y ∈ transClosure x, y ∈ ODIn M}

/-- The hierarchy of sets constructible from a set S. -/
noncomputable def LWithStage (S : ZFSet.{u}) (α : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn (motive := fun _ => ZFSet.{u}) α (transClosure ({S} : ZFSet.{u}))
    (fun _ x => Def x)
    (fun β _ ih => ZFSet.iUnion (fun γ : Set.Iio β => ih γ.1 γ.2))

/-- The class L(S) of sets constructible from S. -/
def LWith (S : ZFSet.{u}) : ZFClass.{u} :=
  {x | ∃ α : Ordinal.{u}, x ∈ LWithStage S α}

/-- Bounded formulas of the Lévy hierarchy. -/
inductive IsDeltaZero : {n : ℕ} → setLanguage.BoundedFormula Empty n → Prop
  | falsum {n : ℕ} : IsDeltaZero (.falsum : setLanguage.BoundedFormula Empty n)
  | equal {n : ℕ} (t₁ t₂ : setLanguage.Term (Empty ⊕ Fin n)) :
      IsDeltaZero (.equal t₁ t₂)
  | rel {n l : ℕ} (R : setLanguage.Relations l)
      (ts : Fin l → setLanguage.Term (Empty ⊕ Fin n)) : IsDeltaZero (.rel R ts)
  | imp {n : ℕ} {φ ψ : setLanguage.BoundedFormula Empty n} :
      IsDeltaZero φ → IsDeltaZero ψ → IsDeltaZero (.imp φ ψ)
  | boundedAll {n : ℕ} (b : Fin n) {φ : setLanguage.BoundedFormula Empty (n + 1)} :
      IsDeltaZero φ →
      IsDeltaZero (.all (.imp
        (Relations.boundedFormula₂ (L := setLanguage) MemSymbol.mem
          (Term.var (Sum.inr (Fin.last n))) (Term.var (Sum.inr b.castSucc))) φ))

/-- A block of universal quantifiers followed by a bounded formula. -/
inductive IsPiOne : {n : ℕ} → setLanguage.BoundedFormula Empty n → Prop
  | base {n : ℕ} {φ : setLanguage.BoundedFormula Empty n} :
      IsDeltaZero φ → IsPiOne φ
  | all {n : ℕ} {φ : setLanguage.BoundedFormula Empty (n + 1)} :
      IsPiOne φ → IsPiOne (.all φ)

/-- A block of existential quantifiers followed by a Π₁ formula. -/
inductive IsSigmaTwoFormula : {n : ℕ} → setLanguage.BoundedFormula Empty n → Prop
  | base {n : ℕ} {φ : setLanguage.BoundedFormula Empty n} :
      IsPiOne φ → IsSigmaTwoFormula φ
  | ex {n : ℕ} {φ : setLanguage.BoundedFormula Empty (n + 1)} :
      IsSigmaTwoFormula φ → IsSigmaTwoFormula (BoundedFormula.ex φ)

/-- Σ₂ sentences of set theory. -/
def IsSigmaTwo (φ : setLanguage.Sentence) : Prop :=
  IsSigmaTwoFormula φ

/-- Satisfaction of a sentence in a class. -/
def ClassSatisfiesSentence (C : ZFClass.{u}) (φ : setLanguage.Sentence) : Prop :=
  ClassSatisfies C φ Empty.elim

/-- Woodin's assertion V = Ultimate-L (Poveda, Definition 3.6): there is a proper class of
Woodin cardinals, and every true Σ₂ sentence holds in HOD computed inside L(A, ℝ),
for some universally Baire set A. -/
def VEqualsUltimateL : Prop :=
  IsProperClassOfCardinals (IsWoodin : Cardinal.{u} → Prop) ∧
    ∀ φ : setLanguage.Sentence, IsSigmaTwo φ →
      ClassSatisfiesSentence (UniverseClass : ZFClass.{u}) φ →
      ∃ A : Set BaireReal, IsUniversallyBaire.{u} A ∧
        ClassSatisfiesSentence
          (HODIn (LWith (insert (encodeRealSet.{u} A) allReals))) φ

/-- The set of all universally Baire sets. -/
noncomputable def gammaInfinitySet : ZFSet.{u} :=
  ZFSet.range (fun A : ULift.{u} ↥(GammaInfinity.{u}) => encodeRealSet A.down.1)

/-- `Γ∞ = L(ℝ, Γ∞) ∩ P(ℝ)`: the conclusion of Poveda's Theorem 3.7, related to Woodin's
Sealing theorems (Woodin 2019, Theorems 4.3 and 4.9(2)). This is not Tower Sealing, which
asserts that the stationary tower forces `j(Γ∞) = Γ∞^J` (Poveda Theorem 3.4; Woodin 2019,
Definition 4.12); see `ImOdLc.Poveda.TowerSealing`. -/
def GammaInfinityExhausts : Prop :=
  ∀ A : Set BaireReal,
    IsUniversallyBaire.{u} A ↔
      encodeRealSet.{u} A ∈ LWith (insert gammaInfinitySet.{u} allReals)

/-- Poveda, Theorem 3.7: a supercompact cardinal and a proper class of Woodin cardinals
imply `Γ∞ = L(ℝ, Γ∞) ∩ P(ℝ)`. -/
def PovedaGammaInfinityExhausts : Prop :=
  (∃ δ : Cardinal.{u}, IsSupercompact δ) →
    IsProperClassOfCardinals (IsWoodin : Cardinal.{u} → Prop) → GammaInfinityExhausts.{u}

/-- Poveda, Corollary 3.8: a supercompact cardinal is incompatible with V = Ultimate-L. -/
def PovedaRefutation : Prop :=
  (∃ δ : Cardinal.{u}, IsSupercompact δ) → ¬ VEqualsUltimateL.{u}

/-- The subsets of a set X that have cardinality less than δ. -/
abbrev LargeSmallSubsetsOf (δ : Cardinal.{u}) (X : ZFSet.{u}) :=
  {σ : ZFSet.{u} // σ ⊆ X ∧ #(Shrink.{u} ↥σ) < δ}

instance small_largeSmallSubsetsOf (δ : Cardinal.{u}) (X : ZFSet.{u}) :
    Small.{u} (LargeSmallSubsetsOf δ X) := by
  let f : LargeSmallSubsetsOf δ X → ↥(ZFSet.powerset X) :=
    fun σ => ⟨σ.1, ZFSet.mem_powerset.2 σ.2.1⟩
  exact small_of_injective (f := f) (fun a b h => Subtype.ext (congrArg (fun z : ↥(ZFSet.powerset X) => z.1) h))

/-- A copy in universe u of the collection of small subsets of X. -/
abbrev SmallSubsetsOf (δ : Cardinal.{u}) (X : ZFSet.{u}) :=
  Shrink.{u} (LargeSmallSubsetsOf δ X)

/-- The underlying set of a small subset. -/
noncomputable def SmallSubsetsOf.val {δ : Cardinal.{u}} {X : ZFSet.{u}}
    (σ : SmallSubsetsOf δ X) : ZFSet.{u} :=
  ((equivShrink (LargeSmallSubsetsOf δ X)).symm σ).1

/-- The Mostowski collapse of the membership relation on a set. -/
noncomputable def collapseSet (σ : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (mostowski (r := fun a b : ↥σ => a.1 ∈ b.1)
    (InvImage.wf Subtype.val ZFSet.mem_wf))

/-- W is a weak extender model for the supercompactness of δ
(Berkeley, Definition 3.5), using cardinality to measure small subsets. -/
def IsWeakExtenderModel (W : ZFClass.{u}) (δ : Cardinal.{u}) : Prop :=
  IsInnerModel W ∧
    ∀ α : Ordinal.{u},
      ∃ U : Ultrafilter (SmallSubsetsOf δ (VIn W α)),
        IsCompleteFilter δ (U : Filter (SmallSubsetsOf δ (VIn W α))) ∧
        (∀ x ∈ VIn W α, {σ : SmallSubsetsOf δ (VIn W α) | x ∈ σ.val} ∈ U) ∧
        (∀ f : SmallSubsetsOf δ (VIn W α) → ZFSet.{u},
          {σ | f σ ∈ σ.val} ∈ U →
            ∃ x : ZFSet.{u}, {σ : SmallSubsetsOf δ (VIn W α) | f σ = x} ∈ U) ∧
        {σ : SmallSubsetsOf δ (VIn W α) | σ.val ∈ W} ∈ U ∧
        (∃ E ∈ W, ∀ Y : ZFSet.{u},
          Y ∈ E ↔ Y ∈ W ∧ ∃ B : Set (SmallSubsetsOf δ (VIn W α)),
            B ∈ U ∧ Y = ZFSet.range (fun σ : B => σ.1.val)) ∧
        {σ : SmallSubsetsOf δ (VIn W α) |
          ∃ α' : Ordinal.{u}, collapseSet σ.val = VIn W α'} ∈ U

/-- Woodin's Ultimate-L conjecture, relative to provability from ZFC with an extendible
cardinal. UltimateLIn N interprets V = Ultimate-L inside N, and Genericity N δ is the
δ-genericity property concerning forcing extensions. -/
def UltimateLConjecture
    (ProvesFromExtendible : Prop → Prop)
    (UltimateLIn : ZFClass.{u} → Prop)
    (Genericity : ZFClass.{u} → Cardinal.{u} → Prop) : Prop :=
  ProvesFromExtendible
    (∃ (δ : Cardinal.{u}) (N : ZFClass.{u}),
      IsWeakExtenderModel N δ ∧ UltimateLIn N ∧ Genericity N δ)

/-- Poveda, Corollary 3.9: the Ultimate-L conjecture fails. -/
def PovedaUltimateLConjectureFails
    (ProvesFromExtendible : Prop → Prop)
    (UltimateLIn : ZFClass.{u} → Prop)
    (Genericity : ZFClass.{u} → Cardinal.{u} → Prop) : Prop :=
  ¬ UltimateLConjecture ProvesFromExtendible UltimateLIn Genericity

/-! ## Woodin's HOD Hypothesis and HOD Conjecture -/

/-- The set of ordinals below κ of cofinality ω. -/
noncomputable def omegaCofinalBelow (κ : Cardinal.{u}) : ZFSet.{u} :=
  ZFSet.range (fun α : {α : CardinalType κ // (α : Ordinal.{u}).cof = ℵ₀} =>
    ((α.1 : Ordinal.{u})).toZFSet)

/-- A set of ordinals below κ is stationary in κ. -/
def IsStationaryBelow (κ : Cardinal.{u}) (S : ZFSet.{u}) : Prop :=
  IsStationary {α : CardinalType κ | ((α : Ordinal.{u})).toZFSet ∈ S}

/-- M contains a partition of the cofinality-ω ordinals below κ into δ many stationary sets. -/
def HasStationaryPartitionIn (M : ZFClass.{u}) (κ δ : Cardinal.{u}) : Prop :=
  ∃ P : Ordinal.{u} → ZFSet.{u},
    ordinalFunctionGraph δ.ord P ∈ M ∧
    (∀ α < δ.ord, IsStationary
      {β : CardinalType κ | ((β : Ordinal.{u})).toZFSet ∈ P α}) ∧
    (∀ α < δ.ord, P α ⊆ omegaCofinalBelow κ) ∧
    (∀ x ∈ omegaCofinalBelow κ, ∃! α, α < δ.ord ∧ x ∈ P α)

/-- An uncountable regular cardinal κ is ω-strongly measurable in M
(Aguilera–Bagaria–Lücke, Definition 3.13). -/
def IsOmegaStronglyMeasurableIn (M : ZFClass.{u}) (κ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ κ.ord.cof = κ ∧
    ∃ δ : Cardinal.{u}, δ < κ ∧
      (∃ μ : Cardinal.{u}, μ < κ ∧
        ∃ f : ZFSet.{u} → ZFSet.{u},
          setFunctionGraph (powerIn M δ.ord.toZFSet) f ∈ M ∧
          (∀ x ∈ powerIn M δ.ord.toZFSet, f x ∈ μ.ord.toZFSet) ∧
          Set.InjOn f {x | x ∈ powerIn M δ.ord.toZFSet}) ∧
      ¬ HasStationaryPartitionIn M κ δ

/-- Woodin's HOD Hypothesis, relative to a class M serving as HOD:
there is a proper class of regular cardinals that are not ω-strongly measurable in M. -/
def HODHypothesisIn (M : ZFClass.{u}) : Prop :=
  IsProperClassOfCardinals (fun κ : Cardinal.{u} =>
    κ.ord.cof = κ ∧ ¬ IsOmegaStronglyMeasurableIn M κ)

/-- Woodin's HOD Hypothesis. -/
def HODHypothesis : Prop :=
  HODHypothesisIn (HOD : ZFClass.{u})

/-- Woodin's HOD Conjecture: ZFC together with an extendible cardinal proves the
HOD Hypothesis. The provability relation is supplied as a parameter. -/
def HODConjecture (ProvesFromExtendible : Prop → Prop) : Prop :=
  ProvesFromExtendible HODHypothesis.{u}

/-- The first alternative of Woodin's HOD Dichotomy: V is close to HOD. -/
def CloseToHOD (κ : Cardinal.{u}) : Prop :=
  ∀ lam : Cardinal.{u}, κ < lam → ℵ₀ ≤ lam → lam.ord.cof < lam →
    IsSingularIn HOD lam ∧ ComputesSuccessorCorrectly HOD lam

/-- The second alternative of Woodin's HOD Dichotomy: V is far from HOD. -/
def FarFromHOD (κ : Cardinal.{u}) : Prop :=
  ∀ lam : Cardinal.{u}, κ < lam → lam.ord.cof = lam →
    IsOmegaStronglyMeasurableIn HOD lam

/-- Woodin's HOD Dichotomy. -/
def HODDichotomy : Prop :=
  ∀ κ : Cardinal.{u}, IsExtendible κ →
    (CloseToHOD κ ∧ ¬ FarFromHOD κ) ∨ (¬ CloseToHOD κ ∧ FarFromHOD κ)

/-! ## Determinacy -/

/-- The first n moves of a play. -/
def playHistory {A : Type} (x : ℕ → A) (n : ℕ) : List A :=
  (List.range n).map x

/-- A game in which two players alternately choose elements of A is determined:
player I wins when the resulting sequence belongs to S. -/
def IsDeterminedGame {A : Type} (S : Set (ℕ → A)) : Prop :=
  (∃ σ : List A → A, ∀ x : ℕ → A,
      (∀ n, Even n → x n = σ (playHistory x n)) → x ∈ S) ∨
  (∃ τ : List A → A, ∀ x : ℕ → A,
      (∀ n, Odd n → x n = τ (playHistory x n)) → x ∉ S)

/-- The Axiom of Determinacy for games on natural numbers. -/
def AxiomOfDeterminacy : Prop :=
  ∀ S : Set BaireReal, IsDeterminedGame S

/-- Encode a finite sequence of natural numbers as a set. -/
noncomputable def encodeFiniteSeq (s : List ℕ) : ZFSet.{u} :=
  ZFSet.range (fun i : ULift.{u} (Fin s.length) =>
    ZFSet.pair (encodeNat i.down.1) (encodeNat (s.get i.down)))

/-- Encode a strategy for games on natural numbers as a set. -/
noncomputable def encodeStrategy (σ : List ℕ → ℕ) : ZFSet.{u} :=
  ZFSet.range (fun s : ULift.{u} (List ℕ) =>
    ZFSet.pair (encodeFiniteSeq s.down) (encodeNat (σ s.down)))

/-- The Axiom of Determinacy holds inside M: every set of reals in M has a winning
strategy in M for one of the two players. -/
def DeterminacyIn (M : ZFClass.{u}) : Prop :=
  ∀ S : Set BaireReal, encodeRealSet.{u} S ∈ M →
    (∃ σ : List ℕ → ℕ, encodeStrategy.{u} σ ∈ M ∧
      ∀ x : BaireReal, encodeReal.{u} x ∈ M →
        (∀ n, Even n → x n = σ (playHistory x n)) → x ∈ S) ∨
    (∃ τ : List ℕ → ℕ, encodeStrategy.{u} τ ∈ M ∧
      ∀ x : BaireReal, encodeReal.{u} x ∈ M →
        (∀ n, Odd n → x n = τ (playHistory x n)) → x ∉ S)

/-! ## Berkeley: the canonical model and the refutation of the HOD Conjecture -/

/-- A class satisfies ZF, expressed by closure under the basic operations and internal
power sets, separation, and replacement. Choice is not included. -/
structure ClassModelsZF (M : ZFClass.{u}) : Prop extends IsInnerModel M where
  empty : (∅ : ZFSet.{u}) ∈ M
  pairing : ∀ x ∈ M, ∀ y ∈ M, ({x, y} : ZFSet.{u}) ∈ M
  union : ∀ x ∈ M, ZFSet.sUnion x ∈ M
  powerset : ∀ x ∈ M, powerIn M x ∈ M
  separation : ∀ x ∈ M, ∀ (n : ℕ) (φ : SetFormula (Option (Fin n)))
    (a : Fin n → ↥M),
    ZFSet.sep (fun z => ∃ hz : z ∈ M, ClassSatisfies M φ (assign ⟨z, hz⟩ a)) x ∈ M
  replacement : ∀ x ∈ M, ∀ (n : ℕ) (φ : SetFormula (Fin (n + 2)))
    (a : Fin n → ↥M),
    (∀ y : ↥M, y.1 ∈ x → ∃! z : ↥M,
      ClassSatisfies M φ (Fin.cons y (Fin.cons z a))) →
    ∃ w ∈ M, ∀ z : ↥M, z.1 ∈ w ↔
      ∃ y : ↥M, y.1 ∈ x ∧ ClassSatisfies M φ (Fin.cons y (Fin.cons z a))

/-- A class satisfies ZFC: it satisfies ZF and every set in it has a choice function in it. -/
structure ClassModelsZFC (M : ZFClass.{u}) : Prop extends ClassModelsZF M where
  choice : ∀ x ∈ M, ∃ f : ZFSet.{u} → ZFSet.{u},
    setFunctionGraph x f ∈ M ∧ ∀ y ∈ x, y ≠ ∅ → f y ∈ y

/-- The countable subsets of X. -/
abbrev CountableSubsetsOf (X : ZFSet.{u}) :=
  SmallSubsetsOf (ℵ₁ : Cardinal.{u}) X

/-- A club of countable subsets of X, ordered by inclusion. -/
def IsClubCountable (X : ZFSet.{u}) (C : Set (CountableSubsetsOf X)) : Prop :=
  (∀ σ : CountableSubsetsOf X, ∃ τ ∈ C, σ.val ⊆ τ.val) ∧
  (∀ s : ℕ → CountableSubsetsOf X,
    (∀ n, s n ∈ C) → (∀ n, (s n).val ⊆ (s (n + 1)).val) →
    ∃ τ ∈ C, ∀ z : ZFSet.{u}, z ∈ τ.val ↔ ∃ n, z ∈ (s n).val)

/-- A function from countable subsets of a support set to ordinals. -/
structure GalvinHajnalFunction where
  support : ZFSet.{u}
  toFun : ZFSet.{u} → Ordinal.{u}

/-- The Galvin–Hajnal preorder, restricted to functions whose supports have size less than κ. -/
def GalvinHajnalLE (f g : GalvinHajnalFunction.{u}) : Prop :=
  ∃ C : Set (CountableSubsetsOf (f.support ∪ g.support)),
    IsClubCountable (f.support ∪ g.support) C ∧
    ∀ a ∈ C, f.toFun (a.val ∩ f.support) ≤ g.toFun (a.val ∩ g.support)

/-- Strict Galvin–Hajnal order. -/
def GalvinHajnalLT (f g : GalvinHajnalFunction.{u}) : Prop :=
  ∃ C : Set (CountableSubsetsOf (f.support ∪ g.support)),
    IsClubCountable (f.support ∪ g.support) C ∧
    ∀ a ∈ C, f.toFun (a.val ∩ f.support) < g.toFun (a.val ∩ g.support)

/-- The function is supported on a set of cardinality less than κ. -/
def GalvinHajnalFunction.Below (κ : Cardinal.{u}) (f : GalvinHajnalFunction.{u}) : Prop :=
  #(Shrink.{u} ↥f.support) < κ

/-- A κ-canonical function: a function below κ that is Galvin–Hajnal least among the
functions that do not lie strictly below it. This expresses the leastness condition of
Berkeley, Definition 2.1, without introducing the Galvin–Hajnal rank separately. -/
def IsKappaCanonicalFunction (κ : Cardinal.{u}) (f : GalvinHajnalFunction.{u}) : Prop :=
  f.Below κ ∧
    ∀ g : GalvinHajnalFunction.{u}, g.Below κ →
      (¬ GalvinHajnalLT g f → GalvinHajnalLE f g)

/-- A set of ordinals is κ-canonical if its preimage under every κ-canonical function
either contains a club or is disjoint from a club (Berkeley, Definition 2.1). -/
def IsKappaCanonical (κ : Cardinal.{u}) (S : ZFSet.{u}) : Prop :=
  (∀ x ∈ S, x.IsOrdinal) ∧
    ∀ f : GalvinHajnalFunction.{u}, IsKappaCanonicalFunction κ f →
      (∃ C : Set (CountableSubsetsOf f.support), IsClubCountable f.support C ∧
        ∀ a ∈ C, (f.toFun a.val).toZFSet ∈ S) ∨
      (∃ C : Set (CountableSubsetsOf f.support), IsClubCountable f.support C ∧
        ∀ a ∈ C, (f.toFun a.val).toZFSet ∉ S)

/-- A canonical set of ordinals is κ-canonical for some supercompact κ. -/
def IsCanonicalOrdinalSet (S : ZFSet.{u}) : Prop :=
  ∃ κ : Cardinal.{u}, IsSupercompact κ ∧ IsKappaCanonical κ S

/-- The club filter on the countable subsets of X, encoded as a set. -/
noncomputable def countableClubFilter (X : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep
    (fun Y => ∃ C : Set (CountableSubsetsOf X), IsClubCountable X C ∧
      ∀ a ∈ C, a.val ∈ Y)
    (ZFSet.powerset (ZFSet.powerset X))

/-- N is the smallest inner model of ZF containing all canonical sets of ordinals and
closed under taking the club filter on the countable subsets of each of its elements
(Berkeley, Definition 2.2). -/
def IsBerkeleyCanonicalModel (N : ZFClass.{u}) : Prop :=
  ClassModelsZF N ∧
    (∀ S : ZFSet.{u}, IsCanonicalOrdinalSet S → S ∈ N) ∧
    (∀ X ∈ N, countableClubFilter X ∈ N) ∧
    ∀ M : ZFClass.{u}, ClassModelsZF M →
      (∀ S : ZFSet.{u}, IsCanonicalOrdinalSet S → S ∈ M) →
      (∀ X ∈ M, countableClubFilter X ∈ M) →
      N ⊆ M

/-- First step: a proper class of extendible cardinals yields a canonical inner model of
determinacy, universal for the extendible cardinals. -/
def BerkeleyCanonicalModelStep : Prop :=
  IsProperClassOfCardinals (IsExtendible : Cardinal.{u} → Prop) →
    ∃ N : ZFClass.{u},
      IsBerkeleyCanonicalModel N ∧
      DeterminacyIn N ∧
      (∀ δ : Cardinal.{u}, IsExtendible δ → IsWeakExtenderModel N δ) ∧
      IsProperClassOfCardinals (fun δ : Cardinal.{u} =>
        IsExtendible δ ∧ δ.ord.toZFSet ∈ N)

/-- A transitive set model of ZFC containing an extendible cardinal and failing the
HOD Hypothesis. The predicates interpret extendibility and the HOD Hypothesis inside
the set model. -/
def IsHODCountermodel
    (ExtendibleIn : ZFSet.{u} → Cardinal.{u} → Prop)
    (HODHypothesisOf : ZFSet.{u} → Prop) (M : ZFSet.{u}) : Prop :=
  M.IsTransitive ∧ ModelsZFC M ∧
    (∃ κ : Cardinal.{u}, ExtendibleIn M κ) ∧ ¬ HODHypothesisOf M

/-- Second step: from the canonical model, obtain a class model W of ZFC with a proper
class of extendible cardinals, whose HOD is contained in the canonical model and in which
the HOD Hypothesis fails; then cut W down to a transitive set countermodel.
ForcingExtension N W records that W is a forcing extension of N. -/
def BerkeleyCountermodelStep
    (ForcingExtension : ZFClass.{u} → ZFClass.{u} → Prop)
    (ExtendibleIn : ZFSet.{u} → Cardinal.{u} → Prop)
    (HODHypothesisOf : ZFSet.{u} → Prop) : Prop :=
  ∀ N : ZFClass.{u},
    IsBerkeleyCanonicalModel N →
    DeterminacyIn N →
    (∀ δ : Cardinal.{u}, IsExtendible δ → IsWeakExtenderModel N δ) →
    IsProperClassOfCardinals (fun δ : Cardinal.{u} =>
      IsExtendible δ ∧ δ.ord.toZFSet ∈ N) →
    ∃ W : ZFClass.{u},
      ForcingExtension N W ∧
      ClassModelsZFC W ∧
      HODIn W ⊆ N ∧
      ¬ HODHypothesisIn (HODIn W) ∧
      ∃ M : ZFSet.{u}, (∀ x ∈ M, x ∈ W) ∧
        IsHODCountermodel ExtendibleIn HODHypothesisOf M

/-- The two-step refutation of the HOD Conjecture under a proper class of extendible
cardinals (Berkeley, Theorem 3.11). -/
def BerkeleyHODRefutation
    (ForcingExtension : ZFClass.{u} → ZFClass.{u} → Prop)
    (ExtendibleIn : ZFSet.{u} → Cardinal.{u} → Prop)
    (HODHypothesisOf : ZFSet.{u} → Prop) : Prop :=
  BerkeleyCanonicalModelStep.{u} ∧
    BerkeleyCountermodelStep ForcingExtension ExtendibleIn HODHypothesisOf

/-- Combining the two steps yields a set countermodel to the HOD Hypothesis. -/
theorem BerkeleyHODRefutation.exists_countermodel
    {ForcingExtension : ZFClass.{u} → ZFClass.{u} → Prop}
    {ExtendibleIn : ZFSet.{u} → Cardinal.{u} → Prop}
    {HODHypothesisOf : ZFSet.{u} → Prop}
    (h : BerkeleyHODRefutation ForcingExtension ExtendibleIn HODHypothesisOf)
    (hext : IsProperClassOfCardinals (IsExtendible : Cardinal.{u} → Prop)) :
    ∃ M : ZFSet.{u}, IsHODCountermodel ExtendibleIn HODHypothesisOf M := by
  obtain ⟨N, hN, hAD, hW, hE⟩ := h.1 hext
  obtain ⟨_, _, _, _, _, M, _, hM⟩ := h.2 N hN hAD hW hE
  exact ⟨M, hM⟩

/-- If the provability relation is sound for the existence of a countermodel, the two steps
refute Woodin's HOD Conjecture. -/
theorem BerkeleyHODRefutation.not_HODConjecture
    {ForcingExtension : ZFClass.{u} → ZFClass.{u} → Prop}
    {ExtendibleIn : ZFSet.{u} → Cardinal.{u} → Prop}
    {HODHypothesisOf : ZFSet.{u} → Prop}
    {ProvesFromExtendible : Prop → Prop}
    (h : BerkeleyHODRefutation ForcingExtension ExtendibleIn HODHypothesisOf)
    (hext : IsProperClassOfCardinals (IsExtendible : Cardinal.{u} → Prop))
    (hsound : ProvesFromExtendible HODHypothesis.{u} →
      ∀ M : ZFSet.{u}, ¬ IsHODCountermodel ExtendibleIn HODHypothesisOf M) :
    ¬ HODConjecture.{u} ProvesFromExtendible := by
  intro hc
  obtain ⟨M, hM⟩ := h.exists_countermodel hext
  exact hsound hc M hM

end ImOdLc
