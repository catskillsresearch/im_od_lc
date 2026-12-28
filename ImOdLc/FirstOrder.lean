module

public import ImOdLc.CumulativeHierarchy
public import Mathlib.ModelTheory.ElementaryMaps

/-!
# First-order language of set theory

The language has a single binary relation symbol for membership. Syntax and satisfaction are
those of Mathlib's first-order logic.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language

namespace ImOdLc

/-- The binary membership symbol. -/
inductive MemSymbol : ℕ → Type
  | mem : MemSymbol 2

/-- The first-order language of set theory. -/
def setLanguage : Language where
  Functions := fun _ => Empty
  Relations := MemSymbol

/-- Interpret membership on any type carrying a map into sets. -/
@[instance_reducible]
def membershipStructure {α : Type v} (f : α → ZFSet.{u}) : setLanguage.Structure α where
  funMap := fun {_} g _ => Empty.elim g
  RelMap := fun {n} r xs =>
    match n, r, xs with
    | _, .mem, xs => f (xs 0) ∈ f (xs 1)

instance zfsetStructure (M : ZFSet.{u}) : setLanguage.Structure M :=
  membershipStructure Subtype.val

instance zfclassStructure (C : ZFClass.{u}) : setLanguage.Structure C :=
  membershipStructure Subtype.val

instance universeStructure : setLanguage.Structure ZFSet.{u} :=
  membershipStructure id

/-- Formulas of set theory with free variables indexed by α. -/
abbrev SetFormula (α : Type v) := setLanguage.Formula α

/-- The atomic formula asserting that two variables are related by membership. -/
def memFormula {α : Type v} (i j : α) : SetFormula α :=
  Relations.formula₂ (L := setLanguage) MemSymbol.mem (Term.var i) (Term.var j)

/-- The atomic formula asserting that two variables are equal. -/
def eqFormula {α : Type v} (i j : α) : SetFormula α :=
  Term.equal (L := setLanguage) (Term.var i) (Term.var j)

/-- Satisfaction of a formula in a set, under an assignment of its free variables. -/
def Satisfies (M : ZFSet.{u}) {α : Type v} (φ : SetFormula α) (a : α → M) : Prop :=
  φ.Realize a

/-- Satisfaction of a formula in a class. -/
def ClassSatisfies (C : ZFClass.{u}) {α : Type v} (φ : SetFormula α) (a : α → C) : Prop :=
  φ.Realize a

@[simp]
theorem satisfies_mem (M : ZFSet.{u}) {α : Type v} (i j : α) (a : α → M) :
    Satisfies M (memFormula i j) a ↔ (a i).1 ∈ (a j).1 := by
  simp [Satisfies, memFormula]
  rfl

@[simp]
theorem satisfies_eq (M : ZFSet.{u}) {α : Type v} (i j : α) (a : α → M) :
    Satisfies M (eqFormula i j) a ↔ a i = a j := by
  simp [Satisfies, eqFormula]

@[simp]
theorem satisfies_not (M : ZFSet.{u}) {α : Type v} (φ : SetFormula α) (a : α → M) :
    Satisfies M φ.not a ↔ ¬ Satisfies M φ a :=
  Iff.rfl

@[simp]
theorem satisfies_imp (M : ZFSet.{u}) {α : Type v} (φ ψ : SetFormula α) (a : α → M) :
    Satisfies M (φ.imp ψ) a ↔ (Satisfies M φ a → Satisfies M ψ a) :=
  Iff.rfl

@[simp]
theorem satisfies_and (M : ZFSet.{u}) {α : Type v} (φ ψ : SetFormula α) (a : α → M) :
    Satisfies M (φ ⊓ ψ) a ↔ (Satisfies M φ a ∧ Satisfies M ψ a) :=
  Formula.realize_inf

@[simp]
theorem satisfies_or (M : ZFSet.{u}) {α : Type v} (φ ψ : SetFormula α) (a : α → M) :
    Satisfies M (φ ⊔ ψ) a ↔ (Satisfies M φ a ∨ Satisfies M ψ a) :=
  Formula.realize_sup

/-- An elementary embedding between sets equipped with membership. -/
abbrev ElemEmbedding (M N : ZFSet.{u}) := setLanguage.ElementaryEmbedding M N

namespace ElemEmbedding

/-- The identity elementary embedding. -/
def refl (M : ZFSet.{u}) : ElemEmbedding M M :=
  ElementaryEmbedding.refl setLanguage M

/-- Composition of elementary embeddings. -/
def comp {M N P : ZFSet.{u}} (g : ElemEmbedding N P) (f : ElemEmbedding M N) :
    ElemEmbedding M P :=
  ElementaryEmbedding.comp g f

theorem map_satisfies {M N : ZFSet.{u}} (j : ElemEmbedding M N) {α : Type v}
    (φ : SetFormula α) (a : α → M) :
    Satisfies N φ (j ∘ a) ↔ Satisfies M φ a :=
  j.map_formula φ a

theorem injective {M N : ZFSet.{u}} (j : ElemEmbedding M N) : Function.Injective j :=
  ElementaryEmbedding.injective j

theorem map_mem {M N : ZFSet.{u}} (j : ElemEmbedding M N) (x y : M) :
    (j x).1 ∈ (j y).1 ↔ x.1 ∈ y.1 := by
  have h := map_satisfies j (memFormula (0 : Fin 2) 1) ![x, y]
  simpa using h

end ElemEmbedding

/-- X is an elementary substructure of M. -/
def IsElementarySubstructure (X M : ZFSet.{u}) : Prop :=
  ∃ h : X ⊆ M, ∀ (n : ℕ) (φ : SetFormula (Fin n)) (a : Fin n → X),
    Satisfies M φ (fun i => ⟨(a i).1, h (a i).2⟩) ↔ Satisfies X φ a

theorem isElementarySubstructure_refl (M : ZFSet.{u}) : IsElementarySubstructure M M :=
  ⟨le_rfl, fun _ _ _ => Iff.rfl⟩

/-- The inclusion of an elementary substructure, as an elementary embedding. -/
def IsElementarySubstructure.inclusion {X M : ZFSet.{u}} (h : IsElementarySubstructure X M) :
    ElemEmbedding X M where
  toFun := fun x => ⟨x.1, h.choose x.2⟩
  map_formula' := fun n φ a => h.choose_spec n φ a

/-- The subset of M defined by a formula with parameters from M. -/
noncomputable def definableSubset (M : ZFSet.{u}) {n : ℕ}
    (φ : SetFormula (Option (Fin n))) (a : Fin n → M) : ZFSet.{u} :=
  ZFSet.sep (fun x => ∃ hx : x ∈ M,
    Satisfies M φ (fun i => match i with
      | none => ⟨x, hx⟩
      | some k => a k)) M

theorem mem_definableSubset (M : ZFSet.{u}) {n : ℕ}
    (φ : SetFormula (Option (Fin n))) (a : Fin n → M) (x : M) :
    x.1 ∈ definableSubset M φ a ↔
      Satisfies M φ (fun i => match i with
        | none => x
        | some k => a k) := by
  simp only [definableSubset, ZFSet.mem_sep]
  constructor
  · rintro ⟨_, hx, h⟩
    exact h
  · intro h
    exact ⟨x.2, x.2, h⟩

/-- The set of all subsets of M definable by a first-order formula with parameters from M. -/
noncomputable def Def (M : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun y => ∃ (n : ℕ) (φ : SetFormula (Option (Fin n))) (a : Fin n → M),
    y = definableSubset M φ a) (ZFSet.powerset M)

theorem mem_Def {M y : ZFSet.{u}} :
    y ∈ Def M ↔ ∃ (n : ℕ) (φ : SetFormula (Option (Fin n))) (a : Fin n → M),
      y = definableSubset M φ a := by
  simp only [Def, ZFSet.mem_sep, ZFSet.mem_powerset]
  constructor
  · exact fun h => h.2
  · rintro ⟨n, φ, a, rfl⟩
    exact ⟨ZFSet.sep_subset, n, φ, a, rfl⟩

end ImOdLc
