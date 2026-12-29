module

public import ImOdLc.OrdinalDefinable
public import Mathlib.Topology.Baire.BaireMeasurable

/-!
# Statements of recent results on inner models and large cardinals

This file states results from Aguilera–Bagaria–Lücke (2024) and Poveda (2026) as
propositions over this repository's `ZFSet` development. The exacting-cardinal
statements are proved in `ImOdLc.ExactingTheorem`. The Poveda propositions remain
as statements of the paper in this vocabulary; they are not proved here.
The-Anh Vu-Le's proofs of Corollaries 3.8 and 3.9, over countable models of ZFC,
are exported from `ImOdLc.UltimateLResults`. The notions and results of the
Berkeley paper are in `ImOdLc.Berkeley`.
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

/-- Ordinal definable sets as computed inside M. The stage α must be an ordinal of M;
otherwise, for a set-sized M, stages above its height would expose definitions over all of M. -/
def ODIn (M : ZFClass.{u}) : ZFClass.{u} :=
  {x | x ∈ M ∧ ∃ (α : Ordinal.{u}) (n : ℕ) (φ : SetFormula (Option (Fin n)))
      (β : Fin n → Ordinal.{u}) (hβ : ∀ i, (β i).toZFSet ∈ VIn M α),
    α.toZFSet ∈ M ∧ x ∈ VIn M α ∧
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
Definition 4.12); see Poveda's tower sealing theorem. The proposition is not
proved in this file. -/
def GammaInfinityExhausts : Prop :=
  ∀ A : Set BaireReal,
    IsUniversallyBaire.{u} A ↔
      encodeRealSet.{u} A ∈ LWith (insert gammaInfinitySet.{u} allReals)

/-- Poveda, Theorem 3.7: a supercompact cardinal and a proper class of Woodin cardinals
imply `Γ∞ = L(ℝ, Γ∞) ∩ P(ℝ)`. -/
def PovedaGammaInfinityExhausts : Prop :=
  (∃ δ : Cardinal.{u}, IsSupercompact δ) →
    IsProperClassOfCardinals (IsWoodin : Cardinal.{u} → Prop) → GammaInfinityExhausts.{u}

/-- Poveda, Corollary 3.8, stated over `ZFSet`: a supercompact cardinal is
incompatible with V = Ultimate-L. This proposition is not proved here. The
countable-model form is `ImOdLc.corollary_3_8`. -/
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

/-- W is a weak extender model for the supercompactness of δ, using cardinality to measure
small subsets. This variant serves the draft of the Ultimate-L conjecture below; Berkeley's
Definition 3.5 is `ImOdLc.Berkeley.IsChoicelessWeakExtender`. -/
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

/-- Poveda, Corollary 3.9, stated over `ZFSet` with provability still supplied
as a parameter. This proposition is not proved here. The countable-model form,
with consistency expressed by a countable model, is `ImOdLc.corollary_3_9`. -/
def PovedaUltimateLConjectureFails
    (ProvesFromExtendible : Prop → Prop)
    (UltimateLIn : ZFClass.{u} → Prop)
    (Genericity : ZFClass.{u} → Cardinal.{u} → Prop) : Prop :=
  ¬ UltimateLConjecture ProvesFromExtendible UltimateLIn Genericity

end ImOdLc
