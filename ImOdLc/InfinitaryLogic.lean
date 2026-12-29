module

public import ImOdLc.LargeCardinals
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Ultraproducts

/-!
# Infinitary logic L_{κ,κ}

The language has `κ` many variables. Conjunctions, disjunctions, and quantifier blocks
are indexed by sets of variables of size less than `κ`. Languages and structures live
in `Type u`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Cardinal Filter Set

namespace ImOdLc

/-! ## Syntax -/

/-- Variables of `L_{κ,κ}`. -/
abbrev LkkVar (κ : Cardinal.{u}) : Type u :=
  CardinalType κ

/-- Formulas of `L_{κ,κ}`. -/
inductive LkkFormula (L : Language.{u, u}) (κ : Cardinal.{u}) : Type u where
  | falsum : LkkFormula L κ
  | equal (t₁ t₂ : L.Term (LkkVar κ)) : LkkFormula L κ
  | rel {n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term (LkkVar κ)) : LkkFormula L κ
  | imp (φ ψ : LkkFormula L κ) : LkkFormula L κ
  | iInf (s : SmallSubsets κ (LkkVar κ)) (φ : s.1 → LkkFormula L κ) : LkkFormula L κ
  | iSup (s : SmallSubsets κ (LkkVar κ)) (φ : s.1 → LkkFormula L κ) : LkkFormula L κ
  | all (s : SmallSubsets κ (LkkVar κ)) (φ : LkkFormula L κ) : LkkFormula L κ
  | ex (s : SmallSubsets κ (LkkVar κ)) (φ : LkkFormula L κ) : LkkFormula L κ

/-- Negation as implication to falsity. -/
def LkkFormula.not {L : Language.{u, u}} {κ : Cardinal.{u}} (φ : LkkFormula L κ) :
    LkkFormula L κ :=
  φ.imp .falsum

/-- Variables occurring in a term. -/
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

/-- Update an assignment on a set of variables. -/
noncomputable def updateAssign {κ : Cardinal.{u}} {M : Type u} (s : Set (LkkVar κ))
    (xs : s → M) (v : LkkVar κ → M) : LkkVar κ → M :=
  open Classical in
  fun x => if hx : x ∈ s then xs ⟨x, hx⟩ else v x

@[simp] theorem updateAssign_mem {κ : Cardinal.{u}} {M : Type u} {s : Set (LkkVar κ)}
    (xs : s → M) (v : LkkVar κ → M) {x : LkkVar κ} (hx : x ∈ s) :
    updateAssign s xs v x = xs ⟨x, hx⟩ := by
  simp [updateAssign, hx]

@[simp] theorem updateAssign_not_mem {κ : Cardinal.{u}} {M : Type u} {s : Set (LkkVar κ)}
    (xs : s → M) (v : LkkVar κ → M) {x : LkkVar κ} (hx : x ∉ s) :
    updateAssign s xs v x = v x := by
  simp [updateAssign, hx]

/-! ## Semantics -/

variable {L : Language.{u, u}} {κ : Cardinal.{u}} {M : Type u} [L.Structure M]

/-- Realization of an `L_{κ,κ}` formula under an assignment of the variables. -/
noncomputable def realize : LkkFormula L κ → (LkkVar κ → M) → Prop
  | .falsum, _ => False
  | .equal t₁ t₂, v => t₁.realize v = t₂.realize v
  | .rel R ts, v => Structure.RelMap R fun i => (ts i).realize v
  | .imp φ ψ, v => realize φ v → realize ψ v
  | .iInf _ φ, v => ∀ i, realize (φ i) v
  | .iSup _ φ, v => ∃ i, realize (φ i) v
  | .all s φ, v => ∀ xs : s.1 → M, realize φ (updateAssign s.1 xs v)
  | .ex s φ, v => ∃ xs : s.1 → M, realize φ (updateAssign s.1 xs v)

@[simp] theorem realize_falsum (v : LkkVar κ → M) :
    realize (L := L) (κ := κ) .falsum v ↔ False :=
  Iff.rfl

@[simp] theorem realize_equal (t₁ t₂ : L.Term (LkkVar κ)) (v : LkkVar κ → M) :
    realize (.equal t₁ t₂) v ↔ t₁.realize v = t₂.realize v :=
  Iff.rfl

@[simp] theorem realize_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term (LkkVar κ))
    (v : LkkVar κ → M) :
    realize (.rel R ts) v ↔ Structure.RelMap R fun i => (ts i).realize v :=
  Iff.rfl

@[simp] theorem realize_imp (φ ψ : LkkFormula L κ) (v : LkkVar κ → M) :
    realize (.imp φ ψ) v ↔ (realize φ v → realize ψ v) :=
  Iff.rfl

@[simp] theorem realize_iInf (s : SmallSubsets κ (LkkVar κ)) (φ : s.1 → LkkFormula L κ)
    (v : LkkVar κ → M) :
    realize (.iInf s φ) v ↔ ∀ i, realize (φ i) v :=
  Iff.rfl

@[simp] theorem realize_iSup (s : SmallSubsets κ (LkkVar κ)) (φ : s.1 → LkkFormula L κ)
    (v : LkkVar κ → M) :
    realize (.iSup s φ) v ↔ ∃ i, realize (φ i) v :=
  Iff.rfl

@[simp] theorem realize_all (s : SmallSubsets κ (LkkVar κ)) (φ : LkkFormula L κ)
    (v : LkkVar κ → M) :
    realize (.all s φ) v ↔ ∀ xs : s.1 → M, realize φ (updateAssign s.1 xs v) :=
  Iff.rfl

@[simp] theorem realize_ex (s : SmallSubsets κ (LkkVar κ)) (φ : LkkFormula L κ)
    (v : LkkVar κ → M) :
    realize (.ex s φ) v ↔ ∃ xs : s.1 → M, realize φ (updateAssign s.1 xs v) :=
  Iff.rfl

@[simp] theorem realize_not (φ : LkkFormula L κ) (v : LkkVar κ → M) :
    realize φ.not v ↔ ¬ realize φ v :=
  Iff.rfl

theorem term_realize_eq_of_agree {α : Type u} {t : L.Term α} {v w : α → M}
    (h : ∀ x ∈ termVars t, v x = w x) : t.realize v = t.realize w := by
  induction t with
  | var x => exact h x (mem_singleton x)
  | func f ts ih =>
    simp only [Term.realize]
    congr 1
    funext i
    exact ih i fun x hx => h x (mem_iUnion.2 ⟨i, hx⟩)

/-- Realization depends only on the free variables. -/
theorem realize_eq_of_agree {φ : LkkFormula L κ} {v w : LkkVar κ → M}
    (h : ∀ x ∈ freeVars φ, v x = w x) : realize φ v ↔ realize φ w := by
  induction φ generalizing v w with
  | falsum => simp [realize]
  | equal t₁ t₂ =>
    simp only [realize]
    rw [term_realize_eq_of_agree (fun x hx => h x (Or.inl hx)),
      term_realize_eq_of_agree (fun x hx => h x (Or.inr hx))]
  | rel R ts =>
    simp only [realize]
    have hts : (fun i => (ts i).realize v) = fun i => (ts i).realize w := by
      funext i
      exact term_realize_eq_of_agree fun x hx => h x (mem_iUnion.2 ⟨i, hx⟩)
    rw [hts]
  | imp φ ψ ihφ ihψ =>
    simp only [realize]
    rw [ihφ fun x hx => h x (Or.inl hx), ihψ fun x hx => h x (Or.inr hx)]
  | iInf s φ ih =>
    simp only [realize]
    exact forall_congr' fun i => ih i fun x hx => h x (mem_iUnion.2 ⟨i, hx⟩)
  | iSup s φ ih =>
    simp only [realize]
    exact exists_congr fun i => ih i fun x hx => h x (mem_iUnion.2 ⟨i, hx⟩)
  | all s φ ih =>
    simp only [realize]
    refine forall_congr' fun xs => ih ?_
    intro x hx
    by_cases hs : x ∈ s.1
    · simp [hs]
    · simpa [hs] using h x ⟨hx, hs⟩
  | ex s φ ih =>
    simp only [realize]
    refine exists_congr fun xs => ih ?_
    intro x hx
    by_cases hs : x ∈ s.1
    · simp [hs]
    · simpa [hs] using h x ⟨hx, hs⟩

theorem realize_sentence_iff {φ : LkkFormula L κ} (hφ : IsLkkSentence φ)
    (v w : LkkVar κ → M) : realize φ v ↔ realize φ w :=
  realize_eq_of_agree fun x hx => by
    rw [hφ] at hx
    exact (notMem_empty x hx).elim

/-- Realization of a sentence, using a default assignment. -/
noncomputable def RealizeSentence [Nonempty M] (φ : LkkFormula L κ) : Prop :=
  realize φ fun _ => Classical.choice ‹Nonempty M›

theorem realizeSentence_iff [Nonempty M] {φ : LkkFormula L κ} (hφ : IsLkkSentence φ)
    (v : LkkVar κ → M) : RealizeSentence (M := M) φ ↔ realize φ v :=
  realize_sentence_iff hφ _ _

/-- A nonempty `L`-structure in `Type u`. -/
structure LkkModel (L : Language.{u, u}) where
  /-- Underlying type of the model. -/
  Dom : Type u
  /-- Interpretation of the language. -/
  str : L.Structure Dom
  /-- Models are required to be nonempty. -/
  nonempty : Nonempty Dom

instance (ℳ : LkkModel L) : L.Structure ℳ.Dom := ℳ.str
instance (ℳ : LkkModel L) : Nonempty ℳ.Dom := ℳ.nonempty

/-- A model of a theory realizes every sentence of the theory. -/
def ModelsTheory (ℳ : LkkModel L) (T : Set (LkkFormula L κ)) : Prop :=
  ∀ φ ∈ T, RealizeSentence (M := ℳ.Dom) φ

/-- A theory is satisfiable when it has a nonempty model in `Type u`. -/
def Satisfiable (T : Set (LkkFormula L κ)) : Prop :=
  ∃ ℳ : LkkModel L, ModelsTheory ℳ T

/-- Every subtheory of size less than `κ` is satisfiable. -/
def KappaSatisfiable (T : Set (LkkFormula L κ)) : Prop :=
  ∀ T0 ⊆ T, #T0 < κ → Satisfiable T0

/-- The one-point structure interpreting every function as the unique element. -/
def punitModel (L : Language.{u, u}) : LkkModel L where
  Dom := PUnit
  str :=
    { funMap := fun _ _ => PUnit.unit
      RelMap := fun _ _ => True }
  nonempty := inferInstance

theorem satisfiable_empty (L : Language.{u, u}) (κ : Cardinal.{u}) :
    Satisfiable (L := L) (κ := κ) ∅ :=
  ⟨punitModel L, fun _ h => (notMem_empty _ h).elim⟩

/-! ## Łoś's theorem -/

variable {ι : Type u} {Ms : ι → Type u} {U : Ultrafilter ι}
variable [∀ i, L.Structure (Ms i)] [∀ i, Nonempty (Ms i)]

/-- The ultraproduct of a family of nonempty structures. -/
abbrev LkkUltraproduct (U : Ultrafilter ι) (Ms : ι → Type u) : Type _ :=
  (U : Filter ι).Product Ms

/-- A `κ`-complete ultrafilter decides infinitary disjunctions of size less than `κ`. -/
theorem ultrafilter_exists_of_eventually_exists (hU : IsCompleteFilter κ (U : Filter ι))
    {σ : Type u} (hσ : #σ < κ) {p : ι → σ → Prop}
    (h : ∀ᶠ i in (U : Filter ι), ∃ a, p i a) : ∃ a, ∀ᶠ i in (U : Filter ι), p i a := by
  have := hU
  by_contra hnone
  push Not at hnone
  have hcomp : ∀ a, ∀ᶠ i in (U : Filter ι), ¬ p i a := hnone
  have hall : ∀ᶠ i in (U : Filter ι), ∀ a, ¬ p i a :=
    (eventually_cardinal_forall hσ).2 hcomp
  have hnone' : ∀ᶠ i in (U : Filter ι), ¬ ∃ a, p i a :=
    hall.mono fun _ hx hex => by
      obtain ⟨a, ha⟩ := hex
      exact hx a ha
  exact (Ultrafilter.eventually_not.1 hnone') h

omit [∀ i, Nonempty (Ms i)] in
theorem updateAssign_apply {M : ι → Type u} (s : Set (LkkVar κ)) (xs : s → ∀ i, M i)
    (v : LkkVar κ → ∀ i, M i) (x : LkkVar κ) (i : ι) :
    @updateAssign κ (∀ i, M i) s xs v x i =
      @updateAssign κ (M i) s (fun ξ => xs ξ i) (fun a => v a i) x := by
  classical
  by_cases hx : x ∈ s <;> simp [updateAssign, hx]

omit [∀ i, Nonempty (Ms i)] in
theorem updateAssign_family (s : Set (LkkVar κ)) (xs : s → ∀ i, Ms i)
    (v : LkkVar κ → ∀ i, Ms i) (x : LkkVar κ) :
    (fun i => @updateAssign κ (Ms i) s (fun ξ => xs ξ i) (v · i) x) =
      @updateAssign κ (∀ i, Ms i) s xs v x := by
  funext i
  exact (updateAssign_apply (M := Ms) s xs v x i).symm

omit [∀ i, Nonempty (Ms i)] in
theorem updateAssign_ultraproduct (s : Set (LkkVar κ))
    (xs : s → ∀ i, Ms i) (v : LkkVar κ → ∀ i, Ms i) (x : LkkVar κ) :
    updateAssign s (fun ξ => ((xs ξ : LkkUltraproduct U Ms)))
        (fun a => ((v a : LkkUltraproduct U Ms))) x =
      ((@updateAssign κ (∀ i, Ms i) s xs v x : LkkUltraproduct U Ms)) := by
  classical
  by_cases hx : x ∈ s
  · simp [updateAssign, hx]
  · simp [updateAssign, hx]

/-- Łoś's theorem for `L_{κ,κ}`: a `κ`-complete ultrafilter preserves realization. -/
theorem realize_ultraproduct (hU : IsCompleteFilter κ (U : Filter ι))
    (φ : LkkFormula L κ) (v : LkkVar κ → ∀ i, Ms i) :
    realize φ (fun a => ((v a : LkkUltraproduct U Ms))) ↔
      ∀ᶠ i in (U : Filter ι), realize φ (fun a => v a i) := by
  induction φ generalizing v with
  | falsum =>
    simp only [realize, eventually_false_iff_eq_bot]
    exact ⟨False.elim, fun h => (Ultrafilter.neBot (f := U)).ne h⟩
  | equal t₁ t₂ =>
    simp only [realize]
    have ht₁ := Ultraproduct.term_realize_cast (u := U) (M := Ms) v t₁
    have ht₂ := Ultraproduct.term_realize_cast (u := U) (M := Ms) v t₂
    rw [ht₁, ht₂]
    exact Quotient.eq''
  | rel R ts =>
    simp only [realize]
    have hterm : ∀ n, ((ts n).realize fun a => ((v a : LkkUltraproduct U Ms))) =
        (((fun j => (ts n).realize (v · j)) : LkkUltraproduct U Ms)) := fun n =>
      Ultraproduct.term_realize_cast (u := U) (M := Ms) v (ts n)
    simp_rw [hterm]
    exact Language.relMap_quotient_mk'
      (s := (U : Filter ι).productSetoid Ms) R fun n => fun j => (ts n).realize (v · j)
  | imp φ ψ ihφ ihψ =>
    simp only [realize, ihφ, ihψ]
    exact Ultrafilter.eventually_imp.symm
  | iInf s φ ih =>
    simp only [realize]
    have := hU
    constructor
    · intro h
      exact (eventually_cardinal_forall s.2).2 fun i => (ih i v).1 (h i)
    · intro h i
      exact (ih i v).2 ((eventually_cardinal_forall s.2).1 h i)
  | iSup s φ ih =>
    simp only [realize]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := h
      exact ((ih i v).1 hi).mono fun _ hi' => ⟨i, hi'⟩
    · intro h
      obtain ⟨i, hi⟩ := ultrafilter_exists_of_eventually_exists hU s.2 h
      exact ⟨i, (ih i v).2 hi⟩
  | all s φ ih =>
    simp only [realize]
    constructor
    · intro h
      contrapose! h
      have hmem : {i | ∃ xs : s.1 → Ms i, ¬ realize φ (updateAssign s.1 xs (v · i))} ∈ U := by
        simpa [Filter.Eventually, Filter.Frequently, not_forall] using h
      let xs : ∀ i, s.1 → Ms i := fun i =>
        Classical.epsilon fun xs : s.1 → Ms i => ¬ realize φ (updateAssign s.1 xs (v · i))
      refine ⟨fun ξ => ((fun i => xs i ξ : LkkUltraproduct U Ms)), ?_⟩
      intro hφ
      let v' : LkkVar κ → ∀ i, Ms i := fun x i =>
        updateAssign s.1 (xs i) (v · i) x
      have hφ' := (ih v').1 ?_
      · have hfail : ∀ᶠ i in (U : Filter ι), ¬ realize φ (v' · i) := by
          refine Filter.mem_of_superset hmem ?_
          intro i hi
          exact Classical.epsilon_spec hi
        exact (hfail.and hφ').exists.elim fun i hi => hi.1 hi.2
      · convert hφ using 1
        funext x
        rw [show v' x = @updateAssign κ (∀ i, Ms i) s.1 (fun ξ i => xs i ξ) v x from
          updateAssign_family s.1 (fun ξ i => xs i ξ) v x]
        exact (updateAssign_ultraproduct (U := U) (Ms := Ms) s.1 (fun ξ i => xs i ξ) v x).symm
    · intro h xs
      let f : s.1 → ∀ i, Ms i := fun ξ => Quotient.out (xs ξ)
      have hxs : (fun ξ => ((f ξ : LkkUltraproduct U Ms))) = xs := by
        funext ξ
        exact Quotient.out_eq (xs ξ)
      let v' : LkkVar κ → ∀ i, Ms i := fun x i =>
        @updateAssign κ (Ms i) s.1 (fun ξ => f ξ i) (v · i) x
      have hupd : (fun x => ((v' x : LkkUltraproduct U Ms))) =
          updateAssign s.1 xs (fun a => ((v a : LkkUltraproduct U Ms))) := by
        funext x
        rw [show v' x = @updateAssign κ (∀ i, Ms i) s.1 f v x from
          updateAssign_family s.1 f v x]
        rw [← updateAssign_ultraproduct (U := U) (Ms := Ms) s.1 f v x, hxs]
      rw [← hupd]
      refine (ih v').2 ?_
      exact h.mono fun i hi => hi (fun ξ => f ξ i)
  | ex s φ ih =>
    simp only [realize]
    constructor
    · intro h
      obtain ⟨xs, hxs⟩ := h
      let f : s.1 → ∀ i, Ms i := fun ξ => Quotient.out (xs ξ)
      have hxs' : (fun ξ => ((f ξ : LkkUltraproduct U Ms))) = xs := by
        funext ξ
        exact Quotient.out_eq (xs ξ)
      let v' : LkkVar κ → ∀ i, Ms i := fun x i =>
        @updateAssign κ (Ms i) s.1 (fun ξ => f ξ i) (v · i) x
      have hupd : (fun x => ((v' x : LkkUltraproduct U Ms))) =
          updateAssign s.1 xs (fun a => ((v a : LkkUltraproduct U Ms))) := by
        funext x
        rw [show v' x = @updateAssign κ (∀ i, Ms i) s.1 f v x from
          updateAssign_family s.1 f v x]
        rw [← updateAssign_ultraproduct (U := U) (Ms := Ms) s.1 f v x, hxs']
      rw [← hupd] at hxs
      exact ((ih v').1 hxs).mono fun i hi => ⟨fun ξ => f ξ i, hi⟩
    · intro h
      let f : s.1 → ∀ i, Ms i := fun ξ i =>
        (Classical.epsilon fun xs : s.1 → Ms i => realize φ (updateAssign s.1 xs (v · i))) ξ
      refine ⟨fun ξ => ((f ξ : LkkUltraproduct U Ms)), ?_⟩
      let v' : LkkVar κ → ∀ i, Ms i := fun x i =>
        @updateAssign κ (Ms i) s.1 (fun ξ => f ξ i) (v · i) x
      have hupd : (fun x => ((v' x : LkkUltraproduct U Ms))) =
          updateAssign s.1 (fun ξ => ((f ξ : LkkUltraproduct U Ms)))
            (fun a => ((v a : LkkUltraproduct U Ms))) := by
        funext x
        rw [show v' x = @updateAssign κ (∀ i, Ms i) s.1 f v x from
          updateAssign_family s.1 f v x]
        exact (updateAssign_ultraproduct (U := U) (Ms := Ms) s.1 f v x).symm
      rw [← hupd]
      refine (ih v').2 ?_
      exact h.mono fun i hi => Classical.epsilon_spec hi

instance : Nonempty (LkkUltraproduct U Ms) :=
  Ultraproduct.Product.instNonempty

/-- Łoś's theorem for sentences. -/
theorem sentence_realize_ultraproduct (hU : IsCompleteFilter κ (U : Filter ι))
    {φ : LkkFormula L κ} (hφ : IsLkkSentence φ) :
    RealizeSentence (M := LkkUltraproduct U Ms) φ ↔
      ∀ᶠ i in (U : Filter ι), RealizeSentence (M := Ms i) φ := by
  let v : LkkVar κ → ∀ i, Ms i := fun _ i => Classical.choice (inferInstance : Nonempty (Ms i))
  have h := realize_ultraproduct (L := L) (Ms := Ms) (U := U) hU φ v
  have hL : RealizeSentence (M := LkkUltraproduct U Ms) φ ↔
      realize φ (fun a => ((v a : LkkUltraproduct U Ms))) :=
    realizeSentence_iff hφ _
  have hR : (∀ᶠ i in (U : Filter ι), RealizeSentence (M := Ms i) φ) ↔
      ∀ᶠ i in (U : Filter ι), realize φ (fun a => v a i) :=
    eventually_congr <| Eventually.of_forall fun i => realizeSentence_iff hφ _
  exact hL.trans (h.trans hR.symm)

end ImOdLc
