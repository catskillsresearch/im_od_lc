module

public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Order.Cofinal
public import Mathlib.SetTheory.ZFC.VonNeumann
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.ZFC.Ordinal
public import Mathlib.SetTheory.ZFC.Rank
public import Mathlib.Order.Filter.CardinalInter
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.ModelTheory.Semantics

/-!
# Palomar Challenge (statement of record)

Mathlib-only statement file for the 14 principal results of
`catskillsresearch/im_od_lc` (*Inner Models, Ordinal Definability, and Large
Cardinals in Lean 4*). Compared declarations match
`ImOdLcComparator/Solution.lean` via the `ImOdLc` library.

Every compared theorem is proved in `ImOdLc` using only `propext`, `Quot.sound`,
and `Classical.choice`. The proofs of `condensation_of_limit`, `gch_of_VEqualsL`,
and `continuum_eq_aleph_one_of_VEqualsL` bridge to David R. MacIver's vendored
condensation and GCH library (`vendor/topology-by-example`, Apache-2.0); all
other compared theorems are proved entirely in original `ImOdLc` modules.
-/

@[expose] public section

universe u v

open Order Cardinal Set Filter FirstOrder FirstOrder.Language

namespace ImOdLc

/-! ## Ordinals and the cumulative hierarchy -/

/-- A limit ordinal is a nonzero ordinal closed under taking successors. -/
def IsLimitOrd (α : Ordinal.{u}) : Prop :=
  α ≠ 0 ∧ ∀ β < α, β + 1 < α

/-- The cumulative hierarchy of sets `V_α`, defined as Mathlib's von Neumann hierarchy. -/
noncomputable abbrev V (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.vonNeumann α

/-- Membership in `V_α` is equivalent to having von Neumann rank strictly below `α`. -/
theorem mem_V_iff {x : ZFSet.{u}} {α : Ordinal.{u}} : x ∈ V α ↔ x.rank < α :=
  ZFSet.mem_vonNeumann

/-- An ordinal's `ZFSet` representation lies in `V_β` iff the ordinal is strictly below `β`. -/
theorem toZFSet_mem_V_iff {α β : Ordinal.{u}} : α.toZFSet ∈ V β ↔ α < β := by
  rw [mem_V_iff, Ordinal.rank_toZFSet]

/-- A set models Zermelo set theory with choice (ZFC without Replacement).
Separation is stated for arbitrary predicates, which includes every first-order instance. -/
structure ModelsZermelo (M : ZFSet.{u}) : Prop where
  extensionality : ∀ x ∈ M, ∀ y ∈ M, (∀ z ∈ M, z ∈ x ↔ z ∈ y) → x = y
  empty : (∅ : ZFSet.{u}) ∈ M
  pairing : ∀ x ∈ M, ∀ y ∈ M, ({x, y} : ZFSet.{u}) ∈ M
  union : ∀ x ∈ M, ZFSet.sUnion x ∈ M
  powerset : ∀ x ∈ M, ZFSet.powerset x ∈ M
  separation : ∀ x ∈ M, ∀ p : ZFSet.{u} → Prop, ZFSet.sep p x ∈ M
  infinity : ∃ w ∈ M, (∅ : ZFSet.{u}) ∈ w ∧ ∀ y ∈ w, insert y y ∈ w
  foundation : ∀ x ∈ M, x ≠ ∅ → ∃ y ∈ x, ∀ z ∈ y, z ∉ x
  choice : ∀ x ∈ M, ∃ f ∈ M,
    (∀ p ∈ f, ∃ y ∈ x, ∃ z ∈ y, p = ZFSet.pair y z) ∧
    (∀ y ∈ x, y ≠ ∅ → ∃ z ∈ y, ZFSet.pair y z ∈ f) ∧
    (∀ y z₁ z₂, ZFSet.pair y z₁ ∈ f → ZFSet.pair y z₂ ∈ f → z₁ = z₂)

/-- Replacement for functional relations on a set `M`. -/
def SatisfiesReplacement (M : ZFSet.{u}) : Prop :=
  ∀ x ∈ M, ∀ R : ZFSet.{u} → ZFSet.{u} → Prop,
    (∀ a ∈ x, ∃! b, b ∈ M ∧ R a b) →
    ∃ y ∈ M, ∀ b, b ∈ y ↔ b ∈ M ∧ ∃ a ∈ x, R a b

/-- A set models ZFC when it models Zermelo set theory with choice and Replacement. -/
structure ModelsZFC (M : ZFSet.{u}) : Prop extends ModelsZermelo M where
  replacement : SatisfiesReplacement M

/-! ## First-order language of set theory and definability -/

/-- The single binary relation symbol for set membership. -/
inductive MemSymbol : ℕ → Type
  | mem : MemSymbol 2

/-- The first-order language of set theory, with no function symbols and one binary relation `∈`. -/
def setLanguage : Language where
  Functions := fun _ => Empty
  Relations := MemSymbol

/-- Interpret the language of set theory on any type equipped with a map into `ZFSet`. -/
@[instance_reducible]
def membershipStructure {α : Type v} (f : α → ZFSet.{u}) : setLanguage.Structure α where
  funMap := fun {_} g _ => Empty.elim g
  RelMap := fun {n} r xs =>
    match n, r, xs with
    | _, .mem, xs => f (xs 0) ∈ f (xs 1)

/-- The canonical `setLanguage` structure on the elements of a set `M`. -/
instance zfsetStructure (M : ZFSet.{u}) : setLanguage.Structure M :=
  membershipStructure Subtype.val

/-- The canonical `setLanguage` structure on the elements of a class `C`. -/
instance zfclassStructure (C : ZFClass.{u}) : setLanguage.Structure C :=
  membershipStructure Subtype.val

/-- Formulas of set theory with free variables indexed by `α`. -/
abbrev SetFormula (α : Type v) := setLanguage.Formula α

/-- Satisfaction of a first-order set-theoretic formula in a set `M` under an assignment `a`. -/
def Satisfies (M : ZFSet.{u}) {α : Type v} (φ : SetFormula α) (a : α → M) : Prop :=
  φ.Realize a

/-- Elementary embeddings between sets regarded as `setLanguage` structures. -/
@[simp]
abbrev ElemEmbedding (M N : ZFSet.{u}) := setLanguage.ElementaryEmbedding M N

/-- `X` is an elementary substructure of `M` in the first-order language of set theory. -/
def IsElementarySubstructure (X M : ZFSet.{u}) : Prop :=
  ∃ h : X ⊆ M, ∀ (n : ℕ) (φ : SetFormula (Fin n)) (a : Fin n → X),
    Satisfies M φ (fun i => ⟨(a i).1, h (a i).2⟩) ↔ Satisfies X φ a

/-- The subset of `M` defined by a formula `φ` with parameters `a` from `M`. -/
noncomputable def definableSubset (M : ZFSet.{u}) {n : ℕ}
    (φ : SetFormula (Option (Fin n))) (a : Fin n → M) : ZFSet.{u} :=
  ZFSet.sep (fun x => ∃ hx : x ∈ M,
    Satisfies M φ (fun i => match i with
      | none => ⟨x, hx⟩
      | some k => a k)) M

/-- The set `Def(M)` of all subsets of `M` first-order definable over `M` with parameters in `M`. -/
noncomputable def Def (M : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun y => ∃ (n : ℕ) (φ : SetFormula (Option (Fin n))) (a : Fin n → M),
    y = definableSubset M φ a) (ZFSet.powerset M)

/-- The assignment sending the distinguished variable `none` to `x` and `some k` to `a k`. -/
def assign {A : Type*} {n : ℕ} (x : A) (a : Fin n → A) : Option (Fin n) → A :=
  fun i => i.elim x a

/-- Satisfaction of a formula in a class `D` for an assignment whose values all lie in `D`. -/
def CSat (D : ZFClass.{u}) {α : Type} (φ : SetFormula α) (a : α → ZFSet.{u}) : Prop :=
  ∃ h : ∀ i, a i ∈ D, φ.Realize (fun i => (⟨a i, h i⟩ : ↥D))

/-- A class `D` is transitive when every element of an element of `D` lies in `D`. -/
def ClassTransitive (D : ZFClass.{u}) : Prop :=
  ∀ x ∈ D, ∀ y ∈ x, y ∈ D

/-- The extension of a formula with one distinguished variable and parameters in a class `C`. -/
abbrev SepSat (C : ZFClass.{u}) {n : ℕ} (φ : SetFormula (Option (Fin n)))
    (a : Fin n → ZFSet.{u}) (z : ZFSet.{u}) : Prop :=
  CSat C φ (assign z a)

/-- The binary relation defined by a formula with parameters in a class `C`. -/
abbrev RelSat (C : ZFClass.{u}) {n : ℕ} (φ : SetFormula (Option (Fin (n + 1))))
    (a : Fin n → ZFSet.{u}) (x y : ZFSet.{u}) : Prop :=
  CSat C φ (assign x (Fin.cons y a))

/-- A transitive class satisfies the axioms of ZF (with first-order Separation and Replacement). -/
structure ModelsZFClass (C : ZFClass.{u}) : Prop where
  transitive : ClassTransitive C
  extensionality : ∀ x ∈ C, ∀ y ∈ C, (∀ z ∈ C, z ∈ x ↔ z ∈ y) → x = y
  empty : (∅ : ZFSet.{u}) ∈ C
  pairing : ∀ x ∈ C, ∀ y ∈ C, ({x, y} : ZFSet.{u}) ∈ C
  union : ∀ x ∈ C, ZFSet.sUnion x ∈ C
  powerset : ∀ x ∈ C, ∃ p ∈ C, ∀ y, y ∈ p ↔ y ∈ C ∧ y ⊆ x
  infinity : ∃ w ∈ C, (∅ : ZFSet.{u}) ∈ w ∧ ∀ y ∈ w, insert y y ∈ w
  foundation : ∀ x ∈ C, x ≠ ∅ → ∃ y ∈ x, y ∈ C ∧ ∀ z ∈ C, z ∈ y → z ∉ x
  separation : ∀ {n : ℕ} (φ : SetFormula (Option (Fin n))) (a : Fin n → ZFSet.{u}),
    (∀ i, a i ∈ C) → ∀ x ∈ C, ZFSet.sep (SepSat C φ a) x ∈ C
  replacement : ∀ {n : ℕ} (φ : SetFormula (Option (Fin (n + 1)))) (a : Fin n → ZFSet.{u}),
    (∀ i, a i ∈ C) → ∀ x ∈ C,
      (∀ z ∈ x, ∃! w, w ∈ C ∧ RelSat C φ a z w) →
      ∃ y ∈ C, ∀ w, w ∈ y ↔ w ∈ C ∧ ∃ z ∈ x, RelSat C φ a z w

/-- `f` is a choice function on `x`, encoded as a set of Kuratowski pairs `(y, z)` with `z ∈ y ∈ x`. -/
def IsChoiceFunction (x f : ZFSet.{u}) : Prop :=
  (∀ p ∈ f, ∃ y ∈ x, ∃ z ∈ y, p = ZFSet.pair y z) ∧
  (∀ y ∈ x, y ≠ ∅ → ∃ z ∈ y, ZFSet.pair y z ∈ f) ∧
  (∀ y z₁ z₂, ZFSet.pair y z₁ ∈ f → ZFSet.pair y z₂ ∈ f → z₁ = z₂)

/-- A transitive class satisfies ZFC when it satisfies ZF and contains choice functions for its sets. -/
structure ModelsZFCClass (C : ZFClass.{u}) : Prop extends ModelsZFClass C where
  choice : ∀ x ∈ C, ∃ f ∈ C, IsChoiceFunction x f

/-! ## Mostowski collapse -/

/-- A binary relation is extensional when elements with the same predecessors are equal. -/
def IsExtensional {α : Type v} (r : α → α → Prop) : Prop :=
  ∀ x y : α, (∀ z, r z x ↔ r z y) → x = y

/-- The Mostowski collapsing map `π(x) = {π(y) | y r x}` for a well-founded relation `r`. -/
noncomputable def mostowski {α : Type v} [Small.{u} α] {r : α → α → Prop} (hwf : WellFounded r) :
    α → ZFSet.{u} :=
  hwf.fix (fun x ih => ZFSet.range (fun y : {y // r y x} => ih y.1 y.2))

/-- The transitive image of the Mostowski collapsing map. -/
noncomputable def mostowskiImage {α : Type v} [Small.{u} α] {r : α → α → Prop}
    (hwf : WellFounded r) : ZFSet.{u} :=
  ZFSet.range (mostowski hwf)

/-- Well-foundedness of set membership restricted to the elements of a set `X`. -/
theorem setMem_wf (X : ZFSet.{u}) : WellFounded (fun a b : ↥X => a.1 ∈ b.1) :=
  InvImage.wf Subtype.val ZFSet.mem_wf

/-- The Mostowski transitive collapse of a set `X` under membership. -/
noncomputable def collapseOf (X : ZFSet.{u}) : ZFSet.{u} := mostowskiImage (setMem_wf X)

/-! ## Constructible universe `L` and GCH -/

/-- Gödel's constructible hierarchy `L_α`: `L_0 = ∅`, `L_{α+1} = Def(L_α)`, and unions at limits. -/
noncomputable def Lstage (α : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn (motive := fun _ => ZFSet.{u}) α ∅
    (fun _ x => Def x)
    (fun β _ ih => ZFSet.iUnion (fun γ : Set.Iio β => ih γ.1 γ.2))

/-- The class `L` of constructible sets. -/
def L : ZFClass.{u} := {x | ∃ α : Ordinal.{u}, x ∈ Lstage α}

/-- The axiom of constructibility `V = L`: every set is constructible. -/
def VEqualsL : Prop :=
  ∀ x : ZFSet.{u}, x ∈ L

/-- The generalized continuum hypothesis: `2 ^ κ = κ⁺` for every infinite cardinal `κ`. -/
def GCH : Prop :=
  ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → 2 ^ κ = succ κ

/-! ## Ordinal definability (`OD` and `HOD`) -/

/-- A first-order description of a set inside a von Neumann stage `V_α` using ordinal parameters. -/
structure ODDescription where
  stage : Ordinal.{u}
  arity : ℕ
  formula : SetFormula (Option (Fin arity))
  params : Fin arity → Ordinal.{u}

/-- An `ODDescription` is valid when all of its ordinal parameters lie strictly below its stage. -/
def ODDescription.Valid (d : ODDescription.{u}) : Prop :=
  ∀ i, d.params i < d.stage

/-- An `ODDescription` defines `x` when `x` is the unique element of `V_{d.stage}` satisfying `d.formula`. -/
def ODDescription.Defines (d : ODDescription.{u}) (x : ZFSet.{u}) : Prop :=
  ∃ h : d.Valid, x ∈ (V d.stage : ZFSet.{u}) ∧
    ∀ y : ↥(V d.stage : ZFSet.{u}),
      Satisfies (V d.stage) d.formula
        (assign y (fun i => ⟨(d.params i).toZFSet, toZFSet_mem_V_iff.2 (h i)⟩)) ↔
      y.1 = x

/-- `x` is ordinal definable at stage `α`. -/
def IsODAt (α : Ordinal.{u}) (x : ZFSet.{u}) : Prop :=
  ∃ d : ODDescription.{u}, d.stage = α ∧ d.Defines x

/-- The class `OD` of ordinal definable sets. -/
def OD : ZFClass.{u} := {x | ∃ α : Ordinal.{u}, IsODAt α x}

/-- Iterated union `⋃ⁿ x` used to form the transitive closure of a set. -/
def iteratedUnion (x : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => x
  | n + 1 => ZFSet.sUnion (iteratedUnion x n)

/-- The transitive closure of a set `x`. -/
noncomputable def transClosure (x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.iUnion (fun n : ULift.{u} ℕ => iteratedUnion x n.down)

/-- The class `HOD` of hereditarily ordinal definable sets. -/
def HOD : ZFClass.{u} :=
  {x | x ∈ OD ∧ ∀ y ∈ transClosure x, y ∈ OD}

/-- The assertion `V = HOD`: every set is hereditarily ordinal definable. -/
def VEqualsHOD : Prop :=
  ∀ x : ZFSet.{u}, x ∈ HOD

/-! ## Large cardinals and infinitary logic `L_{κ,κ}` -/

/-- A strongly inaccessible cardinal is an uncountable regular strong limit cardinal. -/
structure IsStronglyInaccessible (κ : Cardinal.{u}) : Prop where
  aleph0_lt : ℵ₀ < κ
  strongLimit : ∀ μ < κ, 2 ^ μ < κ
  regular : κ.ord.cof = κ

/-- The underlying type of a cardinal `κ`, consisting of the ordinals below `κ.ord`. -/
abbrev CardinalType (κ : Cardinal.{u}) : Type u := κ.ord.ToType

/-- A filter is `κ`-complete when it is closed under intersections of fewer than `κ` many sets. -/
abbrev IsCompleteFilter {α : Type u} (κ : Cardinal.{u}) (F : Filter α) : Prop :=
  CardinalInterFilter F κ

/-- An ultrafilter is nonprincipal when it contains no singleton. -/
def IsNonprincipal {α : Type u} (U : Ultrafilter α) : Prop :=
  ∀ x : α, ({x} : Set α) ∉ U

/-- A measurable cardinal carries a nonprincipal `κ`-complete ultrafilter on `κ`. -/
structure IsMeasurable (κ : Cardinal.{u}) : Prop where
  aleph0_lt : ℵ₀ < κ
  exists_ultrafilter : ∃ U : Ultrafilter (CardinalType κ),
    IsNonprincipal U ∧ IsCompleteFilter κ (U : Filter (CardinalType κ))

/-- A strongly compact cardinal: every proper `κ`-complete filter extends to a `κ`-complete ultrafilter. -/
structure IsStronglyCompact (κ : Cardinal.{u}) : Prop where
  aleph0_lt : ℵ₀ < κ
  extend : ∀ (α : Type u) (F : Filter α), F.NeBot → IsCompleteFilter κ F →
    ∃ U : Ultrafilter α, (U : Filter α) ≤ F ∧ IsCompleteFilter κ (U : Filter α)

/-- The type of subsets of `α` of cardinality strictly less than `κ`. -/
def SmallSubsets (κ : Cardinal.{u}) (α : Type u) : Type u :=
  {s : Set α // #s < κ}

/-- An exacting cardinal (Aguilera–Bagaria–Lücke 2024, Definition 2.4): for every `ζ > λ` there is
an elementary substructure `X` of `V_ζ` containing `V_λ` and `λ`, and an elementary embedding
`j : X → V_ζ` fixing `λ` while moving some ordinal below `λ`. -/
def IsExacting (lam : Cardinal.{u}) : Prop :=
  ∀ ζ : Ordinal.{u}, lam.ord < ζ →
    ∃ (X : ZFSet.{u}) (j : ElemEmbedding X (V ζ)),
      IsElementarySubstructure X (V ζ) ∧
      V lam.ord ⊆ X ∧
      ∃ hl : lam.ord.toZFSet ∈ X,
        (j ⟨lam.ord.toZFSet, hl⟩).1 = lam.ord.toZFSet ∧
        ∃ α < lam.ord, ∃ hα : α.toZFSet ∈ X,
          (j ⟨α.toZFSet, hα⟩).1 ≠ α.toZFSet

/-- Aguilera–Bagaria–Lücke: the existence of an exacting cardinal implies `V ≠ HOD`. -/
def ExactingImpliesNotHOD : Prop :=
  (∃ lam : Cardinal.{u}, IsExacting lam) → ¬ VEqualsHOD.{u}

/-- Variables of the infinitary logic `L_{κ,κ}`. -/
abbrev LkkVar (κ : Cardinal.{u}) : Type u :=
  CardinalType κ

/-- Formulas of the infinitary logic `L_{κ,κ}`, with conjunctions, disjunctions, and quantifier
blocks indexed by sets of size strictly less than `κ`. -/
inductive LkkFormula (L : Language.{u, u}) (κ : Cardinal.{u}) : Type u where
  | falsum : LkkFormula L κ
  | equal (t₁ t₂ : L.Term (LkkVar κ)) : LkkFormula L κ
  | rel {n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term (LkkVar κ)) : LkkFormula L κ
  | imp (φ ψ : LkkFormula L κ) : LkkFormula L κ
  | iInf (s : SmallSubsets κ (LkkVar κ)) (φ : s.1 → LkkFormula L κ) : LkkFormula L κ
  | iSup (s : SmallSubsets κ (LkkVar κ)) (φ : s.1 → LkkFormula L κ) : LkkFormula L κ
  | all (s : SmallSubsets κ (LkkVar κ)) (φ : LkkFormula L κ) : LkkFormula L κ
  | ex (s : SmallSubsets κ (LkkVar κ)) (φ : LkkFormula L κ) : LkkFormula L κ

/-- Variables occurring in a first-order term. -/
def termVars {L : Language.{u, u}} {α : Type u} : L.Term α → Set α
  | .var x => {x}
  | .func _ ts => ⋃ i, termVars (ts i)

/-- Free variables of an `L_{κ,κ}` formula. -/
def freeVars {L : Language.{u, u}} {κ : Cardinal.{u}} : LkkFormula L κ → Set (LkkVar κ)
  | .falsum => ∅
  | .equal t₁ t₂ => termVars t₁ ∪ termVars t₂
  | .rel _ ts => ⋃ i, termVars (ts i)
  | .imp φ ψ => freeVars φ ∪ freeVars ψ
  | .iInf _ φ => ⋃ i, freeVars (φ i)
  | .iSup _ φ => ⋃ i, freeVars (φ i)
  | .all s φ => freeVars φ \ s.1
  | .ex s φ => freeVars φ \ s.1

/-- An `L_{κ,κ}` sentence is a formula with no free variables. -/
def IsLkkSentence {L : Language.{u, u}} {κ : Cardinal.{u}} (φ : LkkFormula L κ) : Prop :=
  freeVars φ = ∅

/-- Update a variable assignment on a set `s` of variables. -/
noncomputable def updateAssign {κ : Cardinal.{u}} {M : Type u} (s : Set (LkkVar κ))
    (xs : s → M) (v : LkkVar κ → M) : LkkVar κ → M :=
  open Classical in
  fun x => if hx : x ∈ s then xs ⟨x, hx⟩ else v x

/-- Realization of an `L_{κ,κ}` formula in an `L`-structure `M` under an assignment `v`. -/
noncomputable def realize {L : Language.{u, u}} {κ : Cardinal.{u}} {M : Type u} [L.Structure M] :
    LkkFormula L κ → (LkkVar κ → M) → Prop
  | .falsum, _ => False
  | .equal t₁ t₂, v => t₁.realize v = t₂.realize v
  | .rel R ts, v => Structure.RelMap R fun i => (ts i).realize v
  | .imp φ ψ, v => realize φ v → realize ψ v
  | .iInf _ φ, v => ∀ i, realize (φ i) v
  | .iSup _ φ, v => ∃ i, realize (φ i) v
  | .all s φ, v => ∀ xs : s.1 → M, realize φ (updateAssign s.1 xs v)
  | .ex s φ, v => ∃ xs : s.1 → M, realize φ (updateAssign s.1 xs v)

/-- Realization of an `L_{κ,κ}` sentence using a default assignment on a nonempty structure. -/
noncomputable def RealizeSentence {L : Language.{u, u}} {κ : Cardinal.{u}} {M : Type u}
    [L.Structure M] [Nonempty M] (φ : LkkFormula L κ) : Prop :=
  realize φ fun _ => Classical.choice ‹Nonempty M›

/-- A nonempty `L`-structure in `Type u`. -/
structure LkkModel (L : Language.{u, u}) where
  /-- Underlying type of the model. -/
  Dom : Type u
  /-- Interpretation of the language. -/
  str : L.Structure Dom
  /-- Models are required to be nonempty. -/
  nonempty : Nonempty Dom

instance {L : Language.{u, u}} (ℳ : LkkModel L) : L.Structure ℳ.Dom := ℳ.str
instance {L : Language.{u, u}} (ℳ : LkkModel L) : Nonempty ℳ.Dom := ℳ.nonempty

/-- A model of an `L_{κ,κ}` theory realizes every sentence in the theory. -/
def ModelsTheory {L : Language.{u, u}} {κ : Cardinal.{u}} (ℳ : LkkModel L)
    (T : Set (LkkFormula L κ)) : Prop :=
  ∀ φ ∈ T, RealizeSentence (M := ℳ.Dom) φ

/-- An `L_{κ,κ}` theory is satisfiable when it has a nonempty model in `Type u`. -/
def Satisfiable {L : Language.{u, u}} {κ : Cardinal.{u}} (T : Set (LkkFormula L κ)) : Prop :=
  ∃ ℳ : LkkModel L, ModelsTheory ℳ T

/-- An `L_{κ,κ}` theory is `κ`-satisfiable when every subtheory of size strictly less than `κ` is satisfiable. -/
def KappaSatisfiable {L : Language.{u, u}} {κ : Cardinal.{u}} (T : Set (LkkFormula L κ)) : Prop :=
  ∀ T0 ⊆ T, #T0 < κ → Satisfiable T0

/-- `L_{κ,κ}` compactness: every `κ`-satisfiable set of `L_{κ,κ}` sentences is satisfiable. -/
def LkkCompact (κ : Cardinal.{u}) : Prop :=
  ∀ (L : Language.{u, u}) (T : Set (LkkFormula L κ)),
    (∀ φ ∈ T, IsLkkSentence φ) → KappaSatisfiable T → Satisfiable T

/-! ## Compared headline theorems (14 results) -/

/-- `V_{ω + ω}` models Zermelo set theory with choice. -/
theorem V_omega_add_omega_modelsZermelo :
    ModelsZermelo (V (Ordinal.omega0 + Ordinal.omega0) : ZFSet.{u}) :=
  sorry

/-- For every strongly inaccessible cardinal `κ`, `V_κ` models ZFC. -/
theorem IsStronglyInaccessible.modelsZFC {κ : Cardinal.{u}} (h : IsStronglyInaccessible κ) :
    ModelsZFC (V κ.ord : ZFSet.{u}) :=
  sorry

/-- Every measurable cardinal is strongly inaccessible. -/
theorem IsMeasurable.isStronglyInaccessible {κ : Cardinal.{u}} (h : IsMeasurable κ) :
    IsStronglyInaccessible κ :=
  sorry

/-- An uncountable cardinal `κ` is strongly compact iff `L_{κ,κ}` is compact. -/
theorem isStronglyCompact_iff_lkkCompact {κ : Cardinal.{u}} :
    IsStronglyCompact κ ↔ ℵ₀ < κ ∧ LkkCompact κ :=
  sorry

/-- Gödel's constructible universe `L` satisfies every axiom of ZF. -/
theorem L_modelsZF : ModelsZFClass (L : ZFClass.{u}) :=
  sorry

/-- General Condensation Lemma for every limit ordinal `λ`: the Mostowski collapse of any nonempty
elementary substructure of `L_λ` is `L_β` for some `β ≤ λ`. (For `ω < λ`, the Solution proof
bridges to David R. MacIver's vendored condensation library.) -/
theorem condensation_of_limit {lam : Ordinal.{u}} (hlim : IsLimitOrd lam)
    {X : ZFSet.{u}} (hX : IsElementarySubstructure X (Lstage lam)) (hne : ∃ x, x ∈ X) :
    ∃ β ≤ lam, collapseOf X = Lstage β :=
  sorry

/-- Gödel's constructible universe `L` satisfies all axioms of ZFC (including internal Choice). -/
theorem L_modelsZFC : ModelsZFCClass (L : ZFClass.{u}) :=
  sorry

/-- `V = L` implies the generalized continuum hypothesis `2 ^ κ = κ⁺` for every infinite cardinal `κ`.
(The Solution proof bridges to David R. MacIver's vendored GCH library.) -/
theorem gch_of_VEqualsL (h : VEqualsL.{u}) : GCH.{u} :=
  sorry

/-- `V = L` implies the continuum hypothesis `𝔠 = ℵ₁`.
(The Solution proof bridges to David R. MacIver's vendored GCH library.) -/
theorem continuum_eq_aleph_one_of_VEqualsL (h : VEqualsL.{u}) :
    (𝔠 : Cardinal.{u}) = ℵ₁ :=
  sorry

/-- Myhill–Scott's theorem: `HOD` satisfies all axioms of ZFC. -/
theorem HOD_modelsZFC : ModelsZFCClass (HOD : ZFClass.{u}) :=
  sorry

/-- Every constructible set is hereditarily ordinal definable (`L ⊆ HOD`). -/
theorem L_subset_HOD : (L : ZFClass.{u}) ⊆ HOD :=
  sorry

/-- Mostowski collapse lemma: every extensional well-founded relation is uniquely isomorphic to
membership on a transitive set. -/
theorem mostowski_collapse {α : Type v} [Small.{u} α] {r : α → α → Prop}
    (hwf : WellFounded r) (hext : IsExtensional r) :
    ∃! M : ZFSet.{u}, M.IsTransitive ∧
      ∃ f : α → ZFSet.{u}, Function.Injective f ∧
        (∀ z, z ∈ M ↔ ∃ x, f x = z) ∧
        (∀ x y, f y ∈ f x ↔ r y x) :=
  sorry

/-- Scott's theorem (1961): if there is a measurable cardinal, then `V ≠ L`. -/
theorem scott_1961 (h : ∃ κ : Cardinal.{u}, IsMeasurable κ) : ¬ VEqualsL.{u} :=
  sorry

/-- Aguilera–Bagaria–Lücke (2024): if there is an exacting cardinal, then `V ≠ HOD`.
(The Solution proof uses Kunen's inconsistency theorem proved in `ImOdLc.Kunen`.) -/
theorem exactingImpliesNotHOD : ExactingImpliesNotHOD.{u} :=
  sorry

end ImOdLc
