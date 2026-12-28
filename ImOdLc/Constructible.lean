module

public import ImOdLc.Ultrapower
public import Mathlib.ModelTheory.Encoding
public import Mathlib.Order.Sigma.Lex

/-!
# Gödel's constructible universe

The constructible hierarchy iterates the definable power set. The class L is transitive,
contains every ordinal, and carries a canonical well-ordering.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc

/-! ## Quantifiers on formulas -/

/-- Existential quantification over one additional free variable. -/
noncomputable def exFormula {α : Type v} (φ : SetFormula (α ⊕ Unit)) : SetFormula α :=
  φ.iExs Unit

/-- Universal quantification over one additional free variable. -/
noncomputable def allFormula {α : Type v} (φ : SetFormula (α ⊕ Unit)) : SetFormula α :=
  φ.iAlls Unit

theorem realize_exFormula {A : Type*} [setLanguage.Structure A] {α : Type v}
    (φ : SetFormula (α ⊕ Unit)) (a : α → A) :
    (exFormula φ).Realize a ↔ ∃ x : A, φ.Realize (Sum.elim a (fun _ => x)) := by
  rw [exFormula, Formula.realize_iExs]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f (), ?_⟩
    have : f = fun _ => f () := by funext i; cases i; rfl
    rwa [← this]
  · rintro ⟨x, hx⟩
    exact ⟨fun _ => x, hx⟩

theorem realize_allFormula {A : Type*} [setLanguage.Structure A] {α : Type v}
    (φ : SetFormula (α ⊕ Unit)) (a : α → A) :
    (allFormula φ).Realize a ↔ ∀ x : A, φ.Realize (Sum.elim a (fun _ => x)) := by
  rw [allFormula, Formula.realize_iAlls]
  constructor
  · intro h x
    exact h (fun _ => x)
  · intro h f
    have : f = fun _ => f () := by funext i; cases i; rfl
    rw [this]
    exact h _

@[simp]
theorem realize_memFormula {A : Type*} [setLanguage.Structure A] {α : Type v}
    (i j : α) (a : α → A) :
    (memFormula i j).Realize a ↔
      Structure.RelMap (L := setLanguage) MemSymbol.mem ![a i, a j] := by
  exact Formula.realize_rel₂

@[simp]
theorem realize_eqFormula {A : Type*} [setLanguage.Structure A] {α : Type v}
    (i j : α) (a : α → A) :
    (eqFormula i j).Realize a ↔ a i = a j := by
  simp [eqFormula]

/-! ## The definable power set -/

/-- The assignment sending the distinguished variable to x and the remaining variables to a. -/
def assign {A : Type*} {n : ℕ} (x : A) (a : Fin n → A) : Option (Fin n) → A :=
  fun i => i.elim x a

@[simp] theorem assign_none {A : Type*} {n : ℕ} (x : A) (a : Fin n → A) :
    assign x a none = x := rfl

@[simp] theorem assign_some {A : Type*} {n : ℕ} (x : A) (a : Fin n → A) (k : Fin n) :
    assign x a (some k) = a k := rfl

theorem definableSubset_eq {M : ZFSet.{u}} {n : ℕ}
    (φ : SetFormula (Option (Fin n))) (a : Fin n → M) :
    definableSubset M φ a =
      ZFSet.sep (fun x => ∃ hx : x ∈ M, Satisfies M φ (assign ⟨x, hx⟩ a)) M := by
  ext x
  simp only [definableSubset, ZFSet.mem_sep]
  apply and_congr_right
  intro _
  apply exists_congr
  intro hx
  have : (fun i => match i with
      | none => (⟨x, hx⟩ : M)
      | some k => a k) = assign (⟨x, hx⟩ : M) a := by
    funext i
    cases i <;> rfl
  apply iff_of_eq
  congr 1

/-- A subset of M is definable if it agrees with the realization of some formula. -/
theorem mem_Def_of_formula {M y : ZFSet.{u}} {n : ℕ}
    (φ : SetFormula (Option (Fin n))) (a : Fin n → M)
    (hy : ∀ x, x ∈ y ↔ ∃ hx : x ∈ M, Satisfies M φ (assign ⟨x, hx⟩ a)) : y ∈ Def M := by
  refine mem_Def.2 ⟨n, φ, a, ?_⟩
  rw [definableSubset_eq]
  ext x
  rw [ZFSet.mem_sep, hy]
  exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩

theorem subset_of_mem_Def {M y : ZFSet.{u}} (h : y ∈ Def M) : y ⊆ M := by
  obtain ⟨n, φ, a, rfl⟩ := mem_Def.1 h
  exact ZFSet.sep_subset

/-- Every set is definable over itself. -/
theorem self_mem_Def (M : ZFSet.{u}) : M ∈ Def M := by
  apply mem_Def_of_formula (n := 0) (⊤ : SetFormula (Option (Fin 0))) Fin.elim0
  intro x
  simp [Satisfies]

theorem empty_mem_Def (M : ZFSet.{u}) : (∅ : ZFSet.{u}) ∈ Def M := by
  apply mem_Def_of_formula (n := 0) (⊥ : SetFormula (Option (Fin 0))) Fin.elim0
  intro x
  simp [Satisfies]

/-- Every element of a transitive set is a definable subset of it. -/
theorem subset_Def {M : ZFSet.{u}} (hM : M.IsTransitive) : M ⊆ Def M := by
  intro a ha
  apply mem_Def_of_formula (n := 1) (memFormula none (some 0)) (fun _ => ⟨a, ha⟩)
  intro x
  constructor
  · intro hx
    exact ⟨hM a ha hx, (satisfies_mem _ _ _ _).2 hx⟩
  · rintro ⟨hx, h⟩
    exact (satisfies_mem _ _ _ _).1 h

theorem Def_transitive {M : ZFSet.{u}} (hM : M.IsTransitive) : (Def M).IsTransitive := by
  intro y hy z hz
  exact subset_Def hM (subset_of_mem_Def hy hz)

theorem pair_mem_Def {M x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) :
    ({x, y} : ZFSet.{u}) ∈ Def M := by
  apply mem_Def_of_formula (n := 2)
    (eqFormula none (some 0) ⊔ eqFormula none (some 1)) ![⟨x, hx⟩, ⟨y, hy⟩]
  intro z
  simp only [satisfies_or, satisfies_eq]
  constructor
  · intro hz
    rcases ZFSet.mem_pair.1 hz with rfl | rfl
    · exact ⟨hx, Or.inl rfl⟩
    · exact ⟨hy, Or.inr rfl⟩
  · rintro ⟨hz, h | h⟩
    · exact ZFSet.mem_pair.2 (Or.inl (congrArg Subtype.val h))
    · exact ZFSet.mem_pair.2 (Or.inr (congrArg Subtype.val h))

theorem sUnion_mem_Def {M x : ZFSet.{u}} (hM : M.IsTransitive) (hx : x ∈ M) :
    ZFSet.sUnion x ∈ Def M := by
  let α := Option (Fin 1)
  let φ : SetFormula α :=
    exFormula (memFormula (Sum.inl none) (Sum.inr ()) ⊓
      memFormula (Sum.inr ()) (Sum.inl (some 0)))
  apply mem_Def_of_formula φ (fun _ => ⟨x, hx⟩)
  intro z
  simp only [Satisfies, φ, realize_exFormula, Formula.realize_inf, realize_memFormula]
  change z ∈ ZFSet.sUnion x ↔ ∃ hz : z ∈ M, ∃ w : M, z ∈ w.1 ∧ w.1 ∈ x
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨w, hw, hz⟩
    have hwM : w ∈ M := hM x hx hw
    exact ⟨hM w hwM hz, ⟨w, hwM⟩, hz, hw⟩
  · rintro ⟨_, w, hz, hw⟩
    exact ⟨w.1, hw, hz⟩

/-- Separation over M by a first-order formula gives a definable subset. -/
theorem sep_mem_Def {M x : ZFSet.{u}} (hx : x ∈ M)
    {n : ℕ} (φ : SetFormula (Option (Fin n))) (a : Fin n → M) :
    x ∩ definableSubset M φ a ∈ Def M := by
  let r : Option (Fin n) → Option (Fin (n + 1)) :=
    fun i => i.elim none (fun k => some k.succ)
  let b : Fin (n + 1) → M := Fin.cons ⟨x, hx⟩ a
  apply mem_Def_of_formula (memFormula none (some 0) ⊓ φ.relabel r) b
  intro z
  have he : ∀ hz : z ∈ M,
      (φ.relabel r).Realize (assign (⟨z, hz⟩ : M) b) ↔
      Satisfies M φ (assign (⟨z, hz⟩ : M) a) := by
    intro hz
    rw [Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext i
    cases i <;> rfl
  rw [ZFSet.mem_inter, definableSubset_eq, ZFSet.mem_sep]
  constructor
  · rintro ⟨hzx, hz, _, h⟩
    refine ⟨hz, ?_⟩
    simp only [satisfies_and, satisfies_mem, assign_none, assign_some]
    exact ⟨hzx, (he hz).2 h⟩
  · rintro ⟨hz, h⟩
    simp only [satisfies_and, satisfies_mem, assign_none, assign_some] at h
    exact ⟨h.1, hz, hz, (he hz).1 h.2⟩

/-! ## The constructible hierarchy -/

/-- Gödel's constructible hierarchy. -/
noncomputable def Lstage (α : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn (motive := fun _ => ZFSet.{u}) α ∅
    (fun _ x => Def x)
    (fun β _ ih => ZFSet.iUnion (fun γ : Set.Iio β => ih γ.1 γ.2))

@[simp]
theorem Lstage_zero : (Lstage 0 : ZFSet.{u}) = ∅ := by
  simp [Lstage]

@[simp]
theorem Lstage_add_one (α : Ordinal.{u}) : (Lstage (α + 1) : ZFSet.{u}) = Def (Lstage α) := by
  simp [Lstage]

theorem Lstage_limit {α : Ordinal.{u}} (hα : IsLimitOrd α) :
    (Lstage α : ZFSet.{u}) = ZFSet.iUnion (fun β : Set.Iio α => Lstage β.1) := by
  unfold Lstage
  rw [Ordinal.limitRecOn_limit _ _ _ _ ((isLimitOrd_iff_isSuccLimit α).1 hα)]

theorem mem_Lstage_limit {α : Ordinal.{u}} (hα : IsLimitOrd α) {x : ZFSet.{u}} :
    x ∈ Lstage α ↔ ∃ β < α, x ∈ Lstage β := by
  rw [Lstage_limit hα, ZFSet.mem_iUnion]
  exact ⟨fun ⟨β, h⟩ => ⟨β.1, β.2, h⟩, fun ⟨β, hβ, h⟩ => ⟨⟨β, hβ⟩, h⟩⟩

/-- Each stage is transitive and contains all earlier stages. -/
theorem Lstage_transitive_mono (α : Ordinal.{u}) :
    (Lstage α).IsTransitive ∧ ∀ β ≤ α, (Lstage β : ZFSet.{u}) ⊆ Lstage α := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    refine ⟨by simp, ?_⟩
    intro β hβ
    have : β = 0 := le_antisymm hβ (by simp)
    rw [this]
  | add_one α ih =>
    rw [Lstage_add_one]
    refine ⟨Def_transitive ih.1, ?_⟩
    intro β hβ
    rcases hβ.eq_or_lt with rfl | hlt
    · rw [Lstage_add_one]
    · have hβα : β ≤ α := Order.lt_add_one_iff.1 hlt
      exact (ih.2 β hβα).trans (subset_Def ih.1)
  | limit α hα ih =>
    have hl := (isLimitOrd_iff_isSuccLimit α).2 hα
    have hmono : ∀ β ≤ α, (Lstage β : ZFSet.{u}) ⊆ Lstage α := by
      intro β hβ x hx
      rcases hβ.eq_or_lt with rfl | hlt
      · exact hx
      · exact (mem_Lstage_limit hl).2 ⟨β, hlt, hx⟩
    refine ⟨?_, hmono⟩
    intro x hx y hy
    obtain ⟨β, hβ, hxβ⟩ := (mem_Lstage_limit hl).1 hx
    exact (mem_Lstage_limit hl).2 ⟨β, hβ, (ih β hβ).1 x hxβ hy⟩

theorem Lstage_transitive (α : Ordinal.{u}) : (Lstage α).IsTransitive :=
  (Lstage_transitive_mono α).1

theorem Lstage_mono {α β : Ordinal.{u}} (h : α ≤ β) :
    (Lstage α : ZFSet.{u}) ⊆ Lstage β :=
  (Lstage_transitive_mono β).2 α h

theorem Lstage_mem_succ (α : Ordinal.{u}) : (Lstage α : ZFSet.{u}) ∈ Lstage (α + 1) := by
  rw [Lstage_add_one]
  exact self_mem_Def _

theorem Lstage_mem_Lstage {α β : Ordinal.{u}} (h : α < β) :
    (Lstage α : ZFSet.{u}) ∈ Lstage β :=
  Lstage_mono (Order.add_one_le_of_lt h) (Lstage_mem_succ α)

/-- The constructible hierarchy is contained in the cumulative hierarchy. -/
theorem Lstage_subset_V (α : Ordinal.{u}) : (Lstage α : ZFSet.{u}) ⊆ V α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one α ih =>
    intro x hx
    rw [Lstage_add_one] at hx
    rw [V_add_one, ZFSet.mem_powerset]
    exact (subset_of_mem_Def hx).trans ih
  | limit α hα ih =>
    intro x hx
    obtain ⟨β, hβ, hxβ⟩ := (mem_Lstage_limit ((isLimitOrd_iff_isSuccLimit α).2 hα)).1 hx
    exact V_mono hβ.le (ih β hβ hxβ)

/-- The set of ordinals in L_α is itself α, and is definable over L_α. -/
theorem ordinal_mem_Lstage_succ (α : Ordinal.{u}) : α.toZFSet ∈ Lstage (α + 1) := by
  induction α using Ordinal.lt_wf.induction with
  | ind α ih =>
    -- The ordinal α consists exactly of the ordinals belonging to L_α.
    let γ := Option (Fin 0)
    -- Transitivity of z: ∀ y ∈ z, ∀ w ∈ y, w ∈ z.
    let trans : SetFormula γ :=
      allFormula ((memFormula (Sum.inr ()) (Sum.inl none)).imp
        (allFormula ((memFormula (Sum.inr ()) (Sum.inl (Sum.inr ()))).imp
          (memFormula (Sum.inr ()) (Sum.inl (Sum.inl none))))))
    -- z is an ordinal if z and all its elements are transitive.
    let φ : SetFormula γ :=
      trans ⊓ allFormula ((memFormula (Sum.inr ()) (Sum.inl none)).imp
        (allFormula ((memFormula (Sum.inr ()) (Sum.inl (Sum.inr ()))).imp
          (allFormula ((memFormula (Sum.inr ()) (Sum.inl (Sum.inr ()))).imp
            (memFormula (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ())))))))))
    rw [Lstage_add_one]
    apply mem_Def_of_formula φ Fin.elim0
    intro z
    have hT := Lstage_transitive α
    have hord : ∀ x : (Lstage α : ZFSet.{u}),
        Satisfies (Lstage α) φ (assign x (Fin.elim0 : Fin 0 → (Lstage α : ZFSet.{u}))) ↔
          x.1.IsOrdinal := by
      intro x
      simp only [Satisfies, φ, trans, Formula.realize_inf, realize_allFormula,
        Formula.realize_imp, realize_memFormula, Sum.elim_inl, Sum.elim_inr]
      change ((∀ y : (Lstage α : ZFSet.{u}), y.1 ∈ x.1 →
          ∀ w : (Lstage α : ZFSet.{u}), w.1 ∈ y.1 → w.1 ∈ x.1) ∧
        (∀ y : (Lstage α : ZFSet.{u}), y.1 ∈ x.1 →
          ∀ w : (Lstage α : ZFSet.{u}), w.1 ∈ y.1 →
            ∀ t : (Lstage α : ZFSet.{u}), t.1 ∈ w.1 → t.1 ∈ y.1)) ↔ x.1.IsOrdinal
      rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · intro y hy w hw
          have hyL := hT _ x.2 hy
          exact h1 ⟨y, hyL⟩ hy ⟨w, hT _ hyL hw⟩ hw
        · intro y hy w hw t ht
          have hyL := hT _ x.2 hy
          have hwL := hT _ hyL hw
          exact h2 ⟨y, hyL⟩ hy ⟨w, hwL⟩ hw ⟨t, hT _ hwL ht⟩ ht
      · rintro ⟨h1, h2⟩
        exact ⟨fun y hy w hw => h1 _ hy hw, fun y hy w hw t ht => h2 _ hy _ hw ht⟩
    constructor
    · intro hz
      obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hz
      have hβL : β.toZFSet ∈ (Lstage α : ZFSet.{u}) :=
        Lstage_mono (Order.add_one_le_of_lt hβ) (ih β hβ)
      exact ⟨hβL, (hord ⟨_, hβL⟩).2 (ZFSet.isOrdinal_toZFSet β)⟩
    · rintro ⟨hzL, hz⟩
      have ho := (hord ⟨z, hzL⟩).1 hz
      have hr : z.rank < α := mem_V_iff.1 (Lstage_subset_V α hzL)
      exact Ordinal.mem_toZFSet_iff.2 ⟨z.rank, hr, ho.toZFSet_rank_eq⟩

/-! ## The constructible class -/

/-- The class of constructible sets. -/
def L : ZFClass.{u} := {x | ∃ α : Ordinal.{u}, x ∈ Lstage α}

@[simp]
theorem mem_L {x : ZFSet.{u}} : x ∈ L ↔ ∃ α : Ordinal.{u}, x ∈ Lstage α :=
  Iff.rfl

theorem L_transitive {x y : ZFSet.{u}} (hx : x ∈ L) (hy : y ∈ x) : y ∈ L := by
  obtain ⟨α, hα⟩ := hx
  exact ⟨α, Lstage_transitive α x hα hy⟩

theorem ordinal_mem_L (α : Ordinal.{u}) : α.toZFSet ∈ L :=
  ⟨α + 1, ordinal_mem_Lstage_succ α⟩

theorem Lstage_mem_L (α : Ordinal.{u}) : (Lstage α : ZFSet.{u}) ∈ L :=
  ⟨α + 1, Lstage_mem_succ α⟩

/-- Two constructible sets occur together at some stage. -/
theorem exists_common_Lstage {x y : ZFSet.{u}} (hx : x ∈ L) (hy : y ∈ L) :
    ∃ α : Ordinal.{u}, x ∈ Lstage α ∧ y ∈ Lstage α := by
  obtain ⟨α, hα⟩ := hx
  obtain ⟨β, hβ⟩ := hy
  exact ⟨max α β, Lstage_mono (le_max_left _ _) hα, Lstage_mono (le_max_right _ _) hβ⟩

theorem L_empty : (∅ : ZFSet.{u}) ∈ L :=
  ⟨0 + 1, by rw [Lstage_add_one]; exact empty_mem_Def _⟩

theorem L_pair {x y : ZFSet.{u}} (hx : x ∈ L) (hy : y ∈ L) :
    ({x, y} : ZFSet.{u}) ∈ L := by
  obtain ⟨α, hα, hβ⟩ := exists_common_Lstage hx hy
  exact ⟨α + 1, by rw [Lstage_add_one]; exact pair_mem_Def hα hβ⟩

theorem L_singleton {x : ZFSet.{u}} (hx : x ∈ L) : ({x} : ZFSet.{u}) ∈ L := by
  simpa using L_pair hx hx

theorem L_orderedPair {x y : ZFSet.{u}} (hx : x ∈ L) (hy : y ∈ L) :
    ZFSet.pair x y ∈ L :=
  L_pair (L_singleton hx) (L_pair hx hy)

theorem L_union {x : ZFSet.{u}} (hx : x ∈ L) : ZFSet.sUnion x ∈ L := by
  obtain ⟨α, hα⟩ := hx
  exact ⟨α + 1, by rw [Lstage_add_one]; exact sUnion_mem_Def (Lstage_transitive α) hα⟩

theorem L_infinity : (ZFSet.omega : ZFSet.{u}) ∈ L ∧
    (∅ : ZFSet.{u}) ∈ ZFSet.omega ∧ ∀ y ∈ (ZFSet.omega : ZFSet.{u}), insert y y ∈ ZFSet.omega := by
  refine ⟨?_, ZFSet.omega_zero, fun _ hy => ZFSet.omega_succ hy⟩
  rw [← toZFSet_omega0]
  exact ordinal_mem_L _

theorem L_foundation {x : ZFSet.{u}} (hx : x ∈ L) (hne : x ≠ ∅) :
    ∃ y ∈ x, y ∈ L ∧ ∀ z ∈ y, z ∉ x := by
  obtain ⟨y, hy, hdisj⟩ := ZFSet.regularity x hne
  refine ⟨y, hy, L_transitive hx hy, fun z hzy hzx => ?_⟩
  have : z ∈ x ∩ y := ZFSet.mem_inter.2 ⟨hzx, hzy⟩
  rw [hdisj] at this
  exact ZFSet.notMem_empty z this


/-! ## Reflection for continuous hierarchies -/

/-- An increasing hierarchy of sets whose union is the class C. -/
structure IsHierarchy (H : Ordinal.{u} → ZFSet.{u}) (C : ZFClass.{u}) : Prop where
  mono : ∀ ⦃α β : Ordinal.{u}⦄, α ≤ β → H α ⊆ H β
  subset : ∀ (α : Ordinal.{u}) (x : ZFSet.{u}), x ∈ H α → x ∈ C
  cover : ∀ x : ZFSet.{u}, x ∈ C → ∃ α : Ordinal.{u}, x ∈ H α
  continuous : ∀ α : Ordinal.{u}, IsLimitOrd α → ∀ x : ZFSet.{u},
    x ∈ H α → ∃ β < α, x ∈ H β

theorem V_isHierarchy : IsHierarchy (V : Ordinal.{u} → ZFSet.{u}) Set.univ :=
  ⟨fun _ _ h => V_mono h, fun _ _ _ => Set.mem_univ _, fun x _ => exists_mem_V x,
    fun α hα x hx => by
      rw [V_limit hα, ZFSet.mem_iUnion] at hx
      obtain ⟨β, hβ⟩ := hx
      exact ⟨β.1, β.2, hβ⟩⟩

theorem L_isHierarchy : IsHierarchy (Lstage : Ordinal.{u} → ZFSet.{u}) L :=
  ⟨fun _ _ h => Lstage_mono h, fun α _ h => ⟨α, h⟩, fun _ h => h,
    fun _ hα _ hx => (mem_Lstage_limit hα).1 hx⟩

/-- The least stage of a hierarchy containing x. -/
noncomputable def firstStage (H : Ordinal.{u} → ZFSet.{u}) (x : ZFSet.{u}) : Ordinal.{u} :=
  sInf {α | x ∈ H α}

theorem IsHierarchy.mem_firstStage {H : Ordinal.{u} → ZFSet.{u}} {C : ZFClass.{u}}
    (hH : IsHierarchy H C) {x : ZFSet.{u}} (hx : x ∈ C) : x ∈ H (firstStage H x) := by
  have hne : {α | x ∈ H α}.Nonempty := hH.cover x hx
  exact csInf_mem hne

/-- A bound on the stage of a counterexample to a universal formula, if one exists. -/
noncomputable def counterStage (H : Ordinal.{u} → ZFSet.{u}) (C : ZFClass.{u})
    {α : Type} {n : ℕ} (φ : setLanguage.BoundedFormula α (n + 1))
    (v : α → C) (xs : Fin n → C) : Ordinal.{u} :=
  open Classical in
  if h : ∃ y : C, ¬ φ.Realize v (Fin.snoc xs y) then
    firstStage H (Classical.choose h).1
  else 0

/-- Inclusion of a stage of a hierarchy into its class. -/
def IsHierarchy.incl {H : Ordinal.{u} → ZFSet.{u}} {C : ZFClass.{u}}
    (hH : IsHierarchy H C) (α : Ordinal.{u}) : ↥(H α) → C :=
  fun x => ⟨x.1, hH.subset α x.1 x.2⟩

/-- A bound containing counterexamples for every subformula and every assignment from H β. -/
noncomputable def formulaBound {H : Ordinal.{u} → ZFSet.{u}} {C : ZFClass.{u}}
    (hH : IsHierarchy H C) (β : Ordinal.{u}) {α : Type} [Small.{u} α] :
    ∀ {n : ℕ}, setLanguage.BoundedFormula α n → Ordinal.{u}
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => max (formulaBound hH β φ) (formulaBound hH β ψ)
  | n, .all φ =>
      max (⨆ p : (α → (H β : ZFSet.{u})) × (Fin n → (H β : ZFSet.{u})),
        counterStage H C φ (hH.incl β ∘ p.1) (hH.incl β ∘ p.2))
        (formulaBound hH β φ)

/-- Every subformula has its counterexamples below λ whenever its parameters lie in H λ. -/
def ClosedUnderWitnesses {H : Ordinal.{u} → ZFSet.{u}} {C : ZFClass.{u}}
    (hH : IsHierarchy H C) (lam : Ordinal.{u}) {α : Type} :
    ∀ {n : ℕ}, setLanguage.BoundedFormula α n → Prop
  | _, .falsum => True
  | _, .equal _ _ => True
  | _, .rel _ _ => True
  | _, .imp φ ψ => ClosedUnderWitnesses hH lam φ ∧ ClosedUnderWitnesses hH lam ψ
  | _, .all φ =>
      (∀ (v : α → (H lam : ZFSet.{u})) (xs : Fin _ → (H lam : ZFSet.{u})),
        (∃ y : C, ¬ φ.Realize (hH.incl lam ∘ v) (Fin.snoc (hH.incl lam ∘ xs) y)) →
        ∃ y : (H lam : ZFSet.{u}),
          ¬ φ.Realize (hH.incl lam ∘ v)
            (Fin.snoc (hH.incl lam ∘ xs) (hH.incl lam y))) ∧
      ClosedUnderWitnesses hH lam φ

theorem realize_of_closedUnderWitnesses {H : Ordinal.{u} → ZFSet.{u}} {C : ZFClass.{u}}
    (hH : IsHierarchy H C) (lam : Ordinal.{u}) {α : Type} {n : ℕ}
    (φ : setLanguage.BoundedFormula α n) (hc : ClosedUnderWitnesses hH lam φ)
    (v : α → (H lam : ZFSet.{u})) (xs : Fin n → (H lam : ZFSet.{u})) :
    φ.Realize (hH.incl lam ∘ v) (hH.incl lam ∘ xs) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    have hinj : Function.Injective (hH.incl lam) := by
      intro a b h
      exact Subtype.ext (congrArg (fun z : C => z.1) h)
    have he : Sum.elim (hH.incl lam ∘ v) (hH.incl lam ∘ xs) =
        hH.incl lam ∘ Sum.elim v xs := by
      funext i; cases i <;> rfl
    simp only [BoundedFormula.Realize, he, Ultrapower.term_realize_comp]
    exact hinj.eq_iff
  | rel R ts =>
    cases R
    have he : Sum.elim (hH.incl lam ∘ v) (hH.incl lam ∘ xs) =
        hH.incl lam ∘ Sum.elim v xs := by
      funext i; cases i <;> rfl
    simp only [BoundedFormula.Realize, he, Ultrapower.term_realize_comp]
    rfl
  | imp φ ψ ihφ ihψ =>
    exact imp_congr (ihφ hc.1 xs) (ihψ hc.2 xs)
  | all φ ih =>
    simp only [BoundedFormula.Realize]
    constructor
    · intro h y
      apply (ih hc.2 (Fin.snoc xs y)).1
      rw [Fin.comp_snoc]
      exact h _
    · intro h y
      by_contra hnot
      obtain ⟨z, hz⟩ := hc.1 v xs ⟨y, hnot⟩
      apply hz
      rw [← Fin.comp_snoc]
      exact (ih hc.2 _).2 (h z)


/-- A formula bundled with a finite type of free variables and its bound-variable context. -/
abbrev ReflFormula :=
  Σ m : ℕ, Σ n : ℕ, setLanguage.BoundedFormula (Option (Fin m)) n

/-- The bound for a finite list of formulas. -/
noncomputable def listBound {H : Ordinal.{u} → ZFSet.{u}} {C : ZFClass.{u}}
    (hH : IsHierarchy H C) (β : Ordinal.{u}) : List ReflFormula → Ordinal.{u}
  | [] => 0
  | f :: fs => max (formulaBound hH β f.2.2) (listBound hH β fs)

/-- Iteration of the reflection bounds. -/
noncomputable def reflectionSeq {H : Ordinal.{u} → ZFSet.{u}} {C : ZFClass.{u}}
    (hH : IsHierarchy H C) (fs : List ReflFormula) (α : Ordinal.{u}) : ℕ → Ordinal.{u}
  | 0 => α
  | k + 1 => max (reflectionSeq hH fs α k) (listBound hH (reflectionSeq hH fs α k) fs) + 1

/-- The limit of the iteration. -/
noncomputable def reflectionOrd {H : Ordinal.{u} → ZFSet.{u}} {C : ZFClass.{u}}
    (hH : IsHierarchy H C) (fs : List ReflFormula) (α : Ordinal.{u}) : Ordinal.{u} :=
  ⨆ k : ULift.{u} ℕ, reflectionSeq hH fs α k.down

theorem reflectionSeq_lt {H : Ordinal.{u} → ZFSet.{u}} {C : ZFClass.{u}}
    (hH : IsHierarchy H C) (fs : List ReflFormula) (α : Ordinal.{u}) (k : ℕ) :
    reflectionSeq hH fs α k < reflectionOrd hH fs α := by
  have h1 : reflectionSeq hH fs α k < reflectionSeq hH fs α (k + 1) :=
    (le_max_left _ _).trans_lt (lt_add_one _)
  exact h1.trans_le (Ordinal.le_iSup (fun k : ULift.{u} ℕ => reflectionSeq hH fs α k.down) ⟨k + 1⟩)

theorem reflectionSeq_mono {H : Ordinal.{u} → ZFSet.{u}} {C : ZFClass.{u}}
    (hH : IsHierarchy H C) (fs : List ReflFormula) (α : Ordinal.{u}) :
    Monotone (reflectionSeq hH fs α) := by
  apply monotone_nat_of_le_succ
  intro k
  exact (le_max_left _ _).trans (lt_add_one _).le

theorem reflectionOrd_limit {H : Ordinal.{u} → ZFSet.{u}} {C : ZFClass.{u}}
    (hH : IsHierarchy H C) (fs : List ReflFormula) (α : Ordinal.{u}) :
    IsLimitOrd (reflectionOrd hH fs α) := by
  constructor
  · intro h
    have := reflectionSeq_lt hH fs α 0
    rw [h] at this
    exact not_lt_of_ge (by simp) this
  · intro β hβ
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hβ
    have hnext : reflectionSeq hH fs α k.down + 1 ≤ reflectionSeq hH fs α (k.down + 1) := by
      change _ ≤ max _ _ + 1
      exact add_le_add (le_max_left _ _) le_rfl
    have : β + 1 ≤ reflectionSeq hH fs α k.down + 1 :=
      add_le_add (Order.lt_add_one_iff.1 (hk.trans (lt_add_one _))) le_rfl
    exact this.trans_lt (hnext.trans_lt (reflectionSeq_lt hH fs α _))


/-- Finitely many elements of a limit stage of an increasing sequence occur at one common stage. -/
theorem exists_common_stage {H : Ordinal.{u} → ZFSet.{u}} {C : ZFClass.{u}}
    (hH : IsHierarchy H C) (fs : List ReflFormula) (α : Ordinal.{u})
    {ι : Type} [Finite ι] (f : ι → ZFSet.{u})
    (hf : ∀ i, f i ∈ H (reflectionOrd hH fs α)) :
    ∃ k : ℕ, ∀ i, f i ∈ H (reflectionSeq hH fs α k) := by
  classical
  have := Fintype.ofFinite ι
  have hex : ∀ i, ∃ k : ℕ, f i ∈ H (reflectionSeq hH fs α k) := by
    intro i
    obtain ⟨β, hβ, hx⟩ := hH.continuous _ (reflectionOrd_limit hH fs α) _ (hf i)
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hβ
    exact ⟨k.down, hH.mono hk.le hx⟩
  choose k hk using hex
  refine ⟨Finset.univ.sup k, fun i => ?_⟩
  exact hH.mono (reflectionSeq_mono hH fs α (Finset.le_sup (Finset.mem_univ i))) (hk i)

theorem closed_of_bounds {H : Ordinal.{u} → ZFSet.{u}} {C : ZFClass.{u}}
    (hH : IsHierarchy H C) (fs : List ReflFormula) (α : Ordinal.{u})
    {m n : ℕ} (φ : setLanguage.BoundedFormula (Option (Fin m)) n)
    (hb : ∀ k : ℕ, formulaBound hH (reflectionSeq hH fs α k) φ < reflectionOrd hH fs α) :
    ClosedUnderWitnesses hH (reflectionOrd hH fs α) φ := by
  classical
  induction φ with
  | falsum => trivial
  | equal t₁ t₂ => trivial
  | rel R ts => trivial
  | imp φ ψ ihφ ihψ =>
    exact ⟨ihφ (fun k => (le_max_left _ _).trans_lt (hb k)),
      ihψ (fun k => (le_max_right _ _).trans_lt (hb k))⟩
  | @all n φ ih =>
    constructor
    · intro v xs hex
      let params : Option (Fin m) ⊕ Fin n → ZFSet.{u} :=
        Sum.elim (fun i => (v i).1) (fun i => (xs i).1)
      have hp : ∀ i, params i ∈ H (reflectionOrd hH fs α) := by
        intro i
        cases i with
        | inl i => exact (v i).2
        | inr i => exact (xs i).2
      obtain ⟨k, hk⟩ := exists_common_stage hH fs α params hp
      let v' : Option (Fin m) → ↥(H (reflectionSeq hH fs α k)) :=
        fun i => ⟨(v i).1, hk (Sum.inl i)⟩
      let xs' : Fin n → ↥(H (reflectionSeq hH fs α k)) :=
        fun i => ⟨(xs i).1, hk (Sum.inr i)⟩
      let y : C := Classical.choose hex
      have hy : ¬ φ.Realize (hH.incl _ ∘ v) (Fin.snoc (hH.incl _ ∘ xs) y) :=
        Classical.choose_spec hex
      have hstage : counterStage H C φ
          (hH.incl (reflectionSeq hH fs α k) ∘ v')
          (hH.incl (reflectionSeq hH fs α k) ∘ xs') =
          firstStage H y.1 := by
        change counterStage H C φ (hH.incl _ ∘ v) (hH.incl _ ∘ xs) = _
        unfold counterStage
        rw [dite_eq_left hex]
      have hle : counterStage H C φ
          (hH.incl (reflectionSeq hH fs α k) ∘ v')
          (hH.incl (reflectionSeq hH fs α k) ∘ xs') ≤
          formulaBound hH (reflectionSeq hH fs α k) φ.all := by
        apply le_trans _ (le_max_left _ _)
        exact Ordinal.le_iSup
          (fun p : (Option (Fin m) → ↥(H (reflectionSeq hH fs α k))) ×
              (Fin n → ↥(H (reflectionSeq hH fs α k))) =>
            counterStage H C φ (hH.incl _ ∘ p.1) (hH.incl _ ∘ p.2)) (v', xs')
      rw [hstage] at hle
      have hymem : y.1 ∈ H (reflectionOrd hH fs α) :=
        hH.mono (hle.trans (hb k).le) (hH.mem_firstStage y.2)
      exact ⟨⟨y.1, hymem⟩, hy⟩
    · exact ih (fun k => (le_max_right _ _).trans_lt (hb k))

theorem formulaBound_le_listBound {H : Ordinal.{u} → ZFSet.{u}} {C : ZFClass.{u}}
    (hH : IsHierarchy H C) (β : Ordinal.{u}) {f : ReflFormula} {fs : List ReflFormula}
    (hf : f ∈ fs) : formulaBound hH β f.2.2 ≤ listBound hH β fs := by
  induction fs with
  | nil => simp at hf
  | cons g gs ih =>
    rcases List.mem_cons.1 hf with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- Reflection theorem: above any ordinal there is a limit stage reflecting a finite list
of formulas. -/
theorem hierarchy_reflection {H : Ordinal.{u} → ZFSet.{u}} {C : ZFClass.{u}}
    (hH : IsHierarchy H C) (fs : List ReflFormula) (α : Ordinal.{u}) :
    ∃ lam : Ordinal.{u}, α < lam ∧ IsLimitOrd lam ∧
      ∀ f ∈ fs, ∀ (v : Option (Fin f.1) → ↥(H lam)) (xs : Fin f.2.1 → ↥(H lam)),
        f.2.2.Realize (hH.incl lam ∘ v) (hH.incl lam ∘ xs) ↔ f.2.2.Realize v xs := by
  refine ⟨reflectionOrd hH fs α, reflectionSeq_lt hH fs α 0,
    reflectionOrd_limit hH fs α, ?_⟩
  intro f hf v xs
  apply realize_of_closedUnderWitnesses hH _ f.2.2
  apply closed_of_bounds hH fs α
  intro k
  have h1 := formulaBound_le_listBound hH (reflectionSeq hH fs α k) hf
  have h2 : listBound hH (reflectionSeq hH fs α k) fs <
      reflectionSeq hH fs α (k + 1) :=
    (le_max_right _ _).trans_lt (lt_add_one _)
  exact (h1.trans_lt h2).trans (reflectionSeq_lt hH fs α _)

/-- Reflection of a single formula. -/
theorem hierarchy_reflection_single {H : Ordinal.{u} → ZFSet.{u}} {C : ZFClass.{u}}
    (hH : IsHierarchy H C) {m : ℕ} (φ : SetFormula (Option (Fin m))) (α : Ordinal.{u}) :
    ∃ lam : Ordinal.{u}, α < lam ∧ IsLimitOrd lam ∧
      ∀ v : Option (Fin m) → ↥(H lam),
        φ.Realize (hH.incl lam ∘ v) ↔ φ.Realize v := by
  obtain ⟨lam, hα, hl, h⟩ := hierarchy_reflection hH [⟨m, 0, φ⟩] α
  refine ⟨lam, hα, hl, fun v => ?_⟩
  have := h ⟨m, 0, φ⟩ (by simp) v default
  have hd : (hH.incl lam ∘ (default : Fin 0 → ↥(H lam))) = (default : Fin 0 → C) :=
    Subsingleton.elim _ _
  rw [hd] at this
  exact this


/-! ## Separation and power sets in L -/

/-- The constructible rank of a set: the least α such that x ∈ L_(α + 1). -/
noncomputable def constructibleRank (x : ZFSet.{u}) : Ordinal.{u} :=
  sInf {α | x ∈ Lstage (α + 1)}

theorem mem_Lstage_constructibleRank {x : ZFSet.{u}} (hx : x ∈ L) :
    x ∈ Lstage (constructibleRank x + 1) := by
  obtain ⟨α, hα⟩ := hx
  have hne : {α : Ordinal.{u} | x ∈ Lstage (α + 1)}.Nonempty :=
    ⟨α, Lstage_mono (lt_add_one α).le hα⟩
  exact csInf_mem hne

theorem constructibleRank_le {x : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : x ∈ Lstage (α + 1)) : constructibleRank x ≤ α :=
  csInf_le' hx

/-- Separation in L: the subset of a constructible set cut out by a formula interpreted in L
is constructible. -/
theorem L_separation {x : ZFSet.{u}} (hx : x ∈ L) {n : ℕ}
    (φ : SetFormula (Option (Fin n))) (a : Fin n → ↥(L : ZFClass.{u})) :
    ZFSet.sep (fun z => ∃ hz : z ∈ L,
      (φ.Realize (assign (⟨z, hz⟩ : ↥(L : ZFClass.{u})) a))) x ∈ L := by
  classical
  -- A common stage containing x and all parameters.
  let β : Ordinal.{u} :=
    max (firstStage Lstage x) (⨆ i : ULift.{u} (Fin n), firstStage Lstage (a i.down).1)
  have hxβ : x ∈ Lstage β :=
    Lstage_mono (le_max_left _ _) (L_isHierarchy.mem_firstStage hx)
  have haβ : ∀ i, (a i).1 ∈ Lstage β := by
    intro i
    apply Lstage_mono (le_max_right _ _)
    apply Lstage_mono (Ordinal.le_iSup
      (fun i : ULift.{u} (Fin n) => firstStage Lstage (a i.down).1) ⟨i⟩)
    exact L_isHierarchy.mem_firstStage (a i).2
  obtain ⟨lam, hβ, _, href⟩ := hierarchy_reflection_single L_isHierarchy φ β
  have hxlam : x ∈ (Lstage lam : ZFSet.{u}) := Lstage_mono hβ.le hxβ
  let b : Fin n → ↥(Lstage lam : ZFSet.{u}) :=
    fun i => ⟨(a i).1, Lstage_mono hβ.le (haβ i)⟩
  refine ⟨lam + 1, ?_⟩
  rw [Lstage_add_one]
  have heq : ZFSet.sep (fun z => ∃ hz : z ∈ L,
      (φ.Realize (assign (⟨z, hz⟩ : ↥(L : ZFClass.{u})) a))) x =
      x ∩ definableSubset (Lstage lam) φ b := by
    ext z
    rw [ZFSet.mem_sep, ZFSet.mem_inter, definableSubset_eq, ZFSet.mem_sep]
    constructor
    · rintro ⟨hzx, hzL, hz⟩
      have hzlam : z ∈ (Lstage lam : ZFSet.{u}) := Lstage_transitive lam x hxlam hzx
      refine ⟨hzx, hzlam, hzlam, ?_⟩
      apply (href (assign ⟨z, hzlam⟩ b)).1
      have he : L_isHierarchy.incl lam ∘ assign (⟨z, hzlam⟩ : ↥(Lstage lam : ZFSet.{u})) b =
          assign (⟨z, hzL⟩ : ↥(L : ZFClass.{u})) a := by
        funext i
        cases i <;> rfl
      rw [he]
      exact hz
    · rintro ⟨hzx, hzlam, _, hz⟩
      refine ⟨hzx, ⟨lam, hzlam⟩, ?_⟩
      have := (href (assign ⟨z, hzlam⟩ b)).2 hz
      have he : L_isHierarchy.incl lam ∘ assign (⟨z, hzlam⟩ : ↥(Lstage lam : ZFSet.{u})) b =
          assign (⟨z, ⟨lam, hzlam⟩⟩ : ↥(L : ZFClass.{u})) a := by
        funext i
        cases i <;> rfl
      rwa [he] at this
  rw [heq]
  exact sep_mem_Def hxlam φ b

/-- The power set of x as computed in L. -/
noncomputable def powerL (x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun y => y ∈ L) (ZFSet.powerset x)

@[simp]
theorem mem_powerL {x y : ZFSet.{u}} : y ∈ powerL x ↔ y ⊆ x ∧ y ∈ L :=
  ZFSet.mem_sep.trans (and_congr_left' ZFSet.mem_powerset)

/-- The formula expressing that the distinguished variable is a subset of a parameter. -/
noncomputable def subsetFormula {α : Type v} (i j : α) : SetFormula α :=
  allFormula ((memFormula (Sum.inr ()) (Sum.inl i)).imp
    (memFormula (Sum.inr ()) (Sum.inl j)))

theorem realize_subsetFormula {M : ZFSet.{u}} (hM : M.IsTransitive) {α : Type v}
    (i j : α) (a : α → M) :
    (subsetFormula i j).Realize a ↔ (a i).1 ⊆ (a j).1 := by
  simp only [subsetFormula, realize_allFormula, Formula.realize_imp, realize_memFormula,
    Sum.elim_inl, Sum.elim_inr]
  change (∀ z : M, z.1 ∈ (a i).1 → z.1 ∈ (a j).1) ↔ _
  constructor
  · intro h z hz
    exact h ⟨z, hM _ (a i).2 hz⟩ hz
  · intro h z hz
    exact h hz

/-- L is closed under its internal power set operation. -/
theorem L_powerset {x : ZFSet.{u}} (hx : x ∈ L) : powerL x ∈ L := by
  let β : Ordinal.{u} :=
    max (firstStage Lstage x)
      (⨆ y : ↥(powerL x), constructibleRank y.1 + 1)
  have hxβ : x ∈ (Lstage β : ZFSet.{u}) :=
    Lstage_mono (le_max_left _ _) (L_isHierarchy.mem_firstStage hx)
  refine ⟨β + 1, ?_⟩
  rw [Lstage_add_one]
  apply mem_Def_of_formula (n := 1) (subsetFormula none (some 0)) (fun _ => ⟨x, hxβ⟩)
  intro y
  simp only [Satisfies, realize_subsetFormula (Lstage_transitive β), assign_none, assign_some]
  rw [mem_powerL]
  constructor
  · rintro ⟨hyx, hyL⟩
    have hyP : y ∈ powerL x := mem_powerL.2 ⟨hyx, hyL⟩
    refine ⟨?_, hyx⟩
    apply Lstage_mono (le_max_right (firstStage Lstage x) _)
    exact Lstage_mono
      (Ordinal.le_iSup (fun y : ↥(powerL x) => constructibleRank y.1 + 1) ⟨y, hyP⟩)
      (mem_Lstage_constructibleRank hyL)
  · rintro ⟨hyβ, hyx⟩
    exact ⟨hyx, β, hyβ⟩


/-! ## Codes for formulas -/

/-- Numerical code of a variable, either free or bound. -/
def varCode {n k : ℕ} : Option (Fin n) ⊕ Fin k → ℕ
  | Sum.inl none => 0
  | Sum.inl (some i) => 2 * i.1 + 1
  | Sum.inr j => 2 * j.1 + 2

theorem varCode_injective {n k : ℕ} : Function.Injective (varCode (n := n) (k := k)) := by
  intro a b h
  rcases a with (_ | a) | a <;> rcases b with (_ | b) | b <;>
    simp only [varCode] at h <;> try omega
  all_goals first
    | rfl
    | (congr 2; exact Fin.ext (by omega))

/-- Numerical code of a term. -/
def termCode {n k : ℕ} : setLanguage.Term (Option (Fin n) ⊕ Fin k) → ℕ
  | .var i => varCode i
  | .func f _ => Empty.elim f

theorem termCode_injective {n k : ℕ} : Function.Injective (termCode (n := n) (k := k)) := by
  intro a b h
  cases a with
  | var i =>
    cases b with
    | var j => exact congrArg Term.var (varCode_injective h)
    | func f _ => exact Empty.elim f
  | func f _ => exact Empty.elim f

/-- Numerical code of a bounded formula. -/
def boundedFormulaCode {n : ℕ} :
    ∀ {k : ℕ}, setLanguage.BoundedFormula (Option (Fin n)) k → ℕ
  | _, .falsum => Nat.pair 0 0
  | _, .equal t₁ t₂ => Nat.pair 1 (Nat.pair (termCode t₁) (termCode t₂))
  | _, .rel .mem ts => Nat.pair 2 (Nat.pair (termCode (ts 0)) (termCode (ts 1)))
  | _, .imp φ ψ => Nat.pair 3 (Nat.pair (boundedFormulaCode φ) (boundedFormulaCode ψ))
  | _, .all φ => Nat.pair 4 (boundedFormulaCode φ)

theorem boundedFormulaCode_injective {n k : ℕ}
    (φ ψ : setLanguage.BoundedFormula (Option (Fin n)) k)
    (h : boundedFormulaCode φ = boundedFormulaCode ψ) : φ = ψ := by
  induction φ with
  | falsum =>
    cases ψ with
    | rel R ts => cases R; simp [boundedFormulaCode, Nat.pair_eq_pair] at h
    | _ => simp_all [boundedFormulaCode, Nat.pair_eq_pair]
  | equal t₁ t₂ =>
    cases ψ with
    | rel R ts => cases R; simp [boundedFormulaCode, Nat.pair_eq_pair] at h
    | _ => simp_all [boundedFormulaCode, Nat.pair_eq_pair, termCode_injective.eq_iff]
  | rel R ts =>
    cases R
    cases ψ with
    | rel S ss =>
      cases S
      simp only [boundedFormulaCode, Nat.pair_eq_pair, true_and] at h
      congr 1
      funext i
      match i with
      | ⟨0, _⟩ => exact termCode_injective h.1
      | ⟨1, _⟩ => exact termCode_injective h.2
    | _ => simp [boundedFormulaCode, Nat.pair_eq_pair] at h
  | imp φ₁ φ₂ ih₁ ih₂ =>
    cases ψ with
    | rel R ts => cases R; simp [boundedFormulaCode, Nat.pair_eq_pair] at h
    | imp ψ₁ ψ₂ =>
      simp only [boundedFormulaCode, Nat.pair_eq_pair, true_and] at h
      rw [ih₁ _ h.1, ih₂ _ h.2]
    | _ => simp [boundedFormulaCode, Nat.pair_eq_pair] at h
  | all φ ih =>
    cases ψ with
    | rel R ts => cases R; simp [boundedFormulaCode, Nat.pair_eq_pair] at h
    | all ψ =>
      simp only [boundedFormulaCode, Nat.pair_eq_pair, true_and] at h
      rw [ih _ h]
    | _ => simp [boundedFormulaCode, Nat.pair_eq_pair] at h

/-- A definition consists of a formula and a finite list of parameters. -/
structure Description where
  arity : ℕ
  formula : SetFormula (Option (Fin arity))
  params : Fin arity → ZFSet.{u}

/-- The code of a formula, including its number of parameters. -/
def formulaCode {n : ℕ} (φ : SetFormula (Option (Fin n))) : ℕ :=
  Nat.pair n (boundedFormulaCode φ)

theorem formulaCode_injective {n m : ℕ}
    {φ : SetFormula (Option (Fin n))} {ψ : SetFormula (Option (Fin m))}
    (h : formulaCode φ = formulaCode ψ) :
    (⟨n, φ⟩ : Σ n, SetFormula (Option (Fin n))) = ⟨m, ψ⟩ := by
  simp only [formulaCode, Nat.pair_eq_pair] at h
  obtain ⟨rfl, h⟩ := h
  rw [boundedFormulaCode_injective φ ψ h]

/-- The subset of M defined by a description, or the empty set if a parameter is missing. -/
noncomputable def Description.eval (d : Description.{u}) (M : ZFSet.{u}) : ZFSet.{u} :=
  open Classical in
  if h : ∀ i, d.params i ∈ M then
    definableSubset M d.formula (fun i => ⟨d.params i, h i⟩)
  else ∅

/-- A description is valid over M. -/
def Description.Valid (d : Description.{u}) (M : ZFSet.{u}) : Prop :=
  ∀ i, d.params i ∈ M

theorem exists_description {M y : ZFSet.{u}} (hy : y ∈ Def M) :
    ∃ d : Description.{u}, d.Valid M ∧ d.eval M = y := by
  classical
  obtain ⟨n, φ, a, rfl⟩ := mem_Def.1 hy
  refine ⟨⟨n, φ, fun i => (a i).1⟩, fun i => (a i).2, ?_⟩
  unfold Description.eval
  rw [dite_eq_left (fun i => (a i).2)]

/-! ## Constructible ranks -/

theorem constructibleRank_lt_of_mem_Lstage {x : ZFSet.{u}} {α : Ordinal.{u}}
    (hx : x ∈ Lstage α) : constructibleRank x < α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp at hx
  | add_one α ih =>
    exact lt_of_le_of_lt (constructibleRank_le hx) (lt_add_one α)
  | limit α hα ih =>
    obtain ⟨β, hβ, hxβ⟩ :=
      (mem_Lstage_limit ((isLimitOrd_iff_isSuccLimit α).2 hα)).1 hx
    exact (ih β hβ hxβ).trans hβ

theorem mem_Lstage_iff_constructibleRank {x : ZFSet.{u}} {α : Ordinal.{u}} :
    x ∈ Lstage α ↔ x ∈ L ∧ constructibleRank x < α := by
  constructor
  · intro hx
    exact ⟨⟨α, hx⟩, constructibleRank_lt_of_mem_Lstage hx⟩
  · rintro ⟨hx, hr⟩
    exact Lstage_mono (Order.add_one_le_of_lt hr) (mem_Lstage_constructibleRank hx)

theorem constructibleRank_mem {x y : ZFSet.{u}} (hy : y ∈ L) (hx : x ∈ y) :
    constructibleRank x < constructibleRank y := by
  have h := mem_Lstage_constructibleRank hy
  rw [Lstage_add_one] at h
  exact constructibleRank_lt_of_mem_Lstage (subset_of_mem_Def h hx)


/-! ## Lexicographic keys -/

/-- Lexicographic order on finite tuples of ordinals. -/
def TupleLT {n : ℕ} (a b : Fin n → Ordinal.{u}) : Prop :=
  ∃ i : Fin n, (∀ j < i, a j = b j) ∧ a i < b i

theorem tupleLT_succ {n : ℕ} (a b : Fin (n + 1) → Ordinal.{u}) :
    TupleLT a b ↔
      a 0 < b 0 ∨ (a 0 = b 0 ∧ TupleLT (fun i : Fin n => a i.succ) (fun i => b i.succ)) := by
  constructor
  · rintro ⟨i, hi, hab⟩
    refine Fin.cases ?_ (fun k => ?_) i hi hab
    · intro _ h
      exact Or.inl h
    · intro hk h
      have h0 : a 0 = b 0 := hk 0 (Fin.succ_pos k)
      refine Or.inr ⟨h0, k, ?_, h⟩
      intro j hj
      exact hk j.succ (Fin.succ_lt_succ_iff.2 hj)
  · rintro (h | ⟨h0, k, hk, h⟩)
    · exact ⟨0, fun j hj => (Fin.not_lt_zero j hj).elim, h⟩
    · refine ⟨k.succ, ?_, h⟩
      intro j hj
      refine Fin.cases ?_ (fun l => ?_) j hj
      · intro _
        exact h0
      · intro hl
        exact hk l (Fin.succ_lt_succ_iff.1 hl)

theorem tupleLT_wf (n : ℕ) : WellFounded (TupleLT (n := n) : (Fin n → Ordinal.{u}) → _ → Prop) := by
  induction n with
  | zero =>
    exact ⟨fun a => ⟨a, fun b ⟨i, _⟩ => Fin.elim0 i⟩⟩
  | succ n ih =>
    let f : (Fin (n + 1) → Ordinal.{u}) → Ordinal.{u} × (Fin n → Ordinal.{u}) :=
      fun a => (a 0, fun i => a i.succ)
    have hw := WellFounded.prod_lex (Ordinal.lt_wf : WellFounded (α := Ordinal.{u}) (· < ·)) ih
    exact Subrelation.wf (fun {a b} h => by
      change Prod.Lex (· < ·) TupleLT (f a) (f b)
      rcases (tupleLT_succ a b).1 h with h | ⟨h0, h⟩
      · exact Prod.Lex.left _ _ h
      · change Prod.Lex _ _ (a 0, _) (b 0, _)
        rw [h0]
        exact Prod.Lex.right _ h) (InvImage.wf f hw)

theorem tupleLT_trichotomy {n : ℕ} (a b : Fin n → Ordinal.{u}) :
    TupleLT a b ∨ a = b ∨ TupleLT b a := by
  classical
  by_cases h : a = b
  · exact Or.inr (Or.inl h)
  · have hex : ∃ i, a i ≠ b i := Function.ne_iff.1 h
    let S : Set (Fin n) := {i | a i ≠ b i}
    obtain ⟨i, hi, hmin⟩ := (wellFounded_lt (α := Fin n)).has_min S hex
    have hprev : ∀ j < i, a j = b j := by
      intro j hj
      by_contra hne
      exact hmin j hne hj
    rcases lt_trichotomy (a i) (b i) with hlt | heq | hgt
    · exact Or.inl ⟨i, hprev, hlt⟩
    · exact (hi heq).elim
    · exact Or.inr (Or.inr ⟨i, fun j hj => (hprev j hj).symm, hgt⟩)


/-- A key recording the formula code, followed by the arity and the indices of the parameters. -/
abbrev DescKey := ℕ × (Σ n : ℕ, Fin n → Ordinal.{u})

/-- Compare formula codes first, then arities, then parameter tuples lexicographically. -/
def DescKeyLT : DescKey.{u} → DescKey.{u} → Prop :=
  Prod.Lex (· < ·) (Sigma.Lex (· < ·) (fun _ => TupleLT))

theorem sigmaTuple_wf :
    WellFounded (Sigma.Lex (α := fun n : ℕ => Fin n → Ordinal.{u})
      (· < ·) (fun _ => TupleLT)) := by
  let f : (Σ n : ℕ, Fin n → Ordinal.{u}) → (Σ' n : ℕ, Fin n → Ordinal.{u}) :=
    fun a => ⟨a.1, a.2⟩
  have hw := WellFounded.psigma_lex (r := (· < · : ℕ → ℕ → Prop))
    wellFounded_lt (fun n => tupleLT_wf (n := n))
  refine Subrelation.wf ?_ (InvImage.wf f hw)
  intro a b h
  cases h with
  | left a b h => exact PSigma.Lex.left _ _ h
  | right a b h => exact PSigma.Lex.right _ h

instance descKeyLT_isWellOrder : IsWellOrder DescKey.{u} DescKeyLT := by
  have : Std.Trichotomous (Sigma.Lex (α := fun n : ℕ => Fin n → Ordinal.{u})
      (· < ·) (fun _ => TupleLT)) := by
    constructor
    rintro ⟨n, a⟩ ⟨m, b⟩ hab hba
    rcases lt_trichotomy n m with h | rfl | h
    · exact (hab (Sigma.Lex.left _ _ h)).elim
    · rcases tupleLT_trichotomy a b with h | h | h
      · exact (hab (Sigma.Lex.right _ _ h)).elim
      · rw [h]
      · exact (hba (Sigma.Lex.right _ _ h)).elim
    · exact (hba (Sigma.Lex.left _ _ h)).elim
  have : IsWellOrder (Σ n : ℕ, Fin n → Ordinal.{u})
      (Sigma.Lex (· < ·) (fun _ => TupleLT)) :=
    { wf := sigmaTuple_wf }
  unfold DescKeyLT
  infer_instance

/-! ## Canonical indices -/

/-- Descriptions whose parameters lie in L_α. -/
abbrev StageDesc (α : Ordinal.{u}) :=
  Σ n : ℕ, SetFormula (Option (Fin n)) × (Fin n → ↥(Lstage α : ZFSet.{u}))

/-- The set defined by a stage description. -/
noncomputable def StageDesc.eval {α : Ordinal.{u}} (d : StageDesc α) : ZFSet.{u} :=
  definableSubset (Lstage α) d.2.1 d.2.2

/-- The key of a stage description relative to an indexing of earlier sets. -/
def StageDesc.key {α : Ordinal.{u}} (idx : ZFSet.{u} → Ordinal.{u}) (d : StageDesc α) :
    DescKey.{u} :=
  (formulaCode d.2.1, ⟨d.1, fun i => idx (d.2.2 i).1⟩)

theorem exists_stageDesc {α : Ordinal.{u}} {x : ZFSet.{u}} (hx : x ∈ Lstage (α + 1)) :
    ∃ d : StageDesc α, d.eval = x := by
  rw [Lstage_add_one] at hx
  obtain ⟨n, φ, a, rfl⟩ := mem_Def.1 hx
  exact ⟨⟨n, φ, a⟩, rfl⟩

/-- The small type of keys realized at stage α. -/
abbrev KeySet (α : Ordinal.{u}) (idx : ZFSet.{u} → Ordinal.{u}) :=
  Set.range (StageDesc.key (α := α) idx)

instance keySet_small (α : Ordinal.{u}) (idx : ZFSet.{u} → Ordinal.{u}) :
    Small.{u} (KeySet α idx) := by
  have : ∀ n : ℕ, Small.{u} (SetFormula (Option (Fin n))) := by
    intro n
    have : Countable (SetFormula (Option (Fin n))) := by
      have : Countable (Σ l, setLanguage.Functions l) := by
        change Countable (Σ _l : ℕ, Empty)
        infer_instance
      have : Countable setLanguage.Symbols := by
        change Countable ((Σ _l : ℕ, Empty) ⊕ (Σ l : ℕ, MemSymbol l))
        have : Subsingleton (Σ l : ℕ, MemSymbol l) := by
          constructor
          rintro ⟨l, r⟩ ⟨m, s⟩
          cases r
          cases s
          rfl
        infer_instance
      infer_instance
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat (SetFormula (Option (Fin n)))
    exact small_of_injective hf
  exact small_of_surjective (f := Set.rangeFactorization (StageDesc.key (α := α) idx))
    Set.rangeFactorization_surjective


/-- A set of keys, shrunk to universe u. -/
def genericKeyLT {α : Ordinal.{u}} (K : StageDesc α → DescKey.{u})
    [Small.{u} (Set.range K)] (a b : Shrink.{u} (Set.range K)) : Prop :=
  DescKeyLT ((equivShrink _).symm a).1 ((equivShrink _).symm b).1

instance {α : Ordinal.{u}} (K : StageDesc α → DescKey.{u}) [Small.{u} (Set.range K)] :
    IsWellOrder (Shrink.{u} (Set.range K)) (genericKeyLT K) where
  wf := InvImage.wf (fun a : Shrink.{u} (Set.range K) => ((equivShrink _).symm a).1)
    (IsWellOrder.wf (r := DescKeyLT))
  trichotomous a b hab hba := by
    apply (equivShrink (Set.range K)).symm.injective
    apply Subtype.ext
    exact Std.Trichotomous.trichotomous (r := DescKeyLT) _ _ hab hba

/-- The position of K d in the range of K. -/
noncomputable def genericKeyIndex {α : Ordinal.{u}} (K : StageDesc α → DescKey.{u})
    [Small.{u} (Set.range K)] (d : StageDesc α) : Ordinal.{u} :=
  Ordinal.typein (genericKeyLT K) (equivShrink _ ⟨K d, ⟨d, rfl⟩⟩)

/-- The order on the shrunk set of realized keys. -/
def shrunkKeyLT (α : Ordinal.{u}) (idx : ZFSet.{u} → Ordinal.{u})
    (a b : Shrink.{u} (KeySet α idx)) : Prop :=
  genericKeyLT (StageDesc.key (α := α) idx) a b

/-- The ordinal position of a realized key among the keys at stage α. -/
noncomputable def keyIndex (α : Ordinal.{u}) (idx : ZFSet.{u} → Ordinal.{u})
    (d : StageDesc α) : Ordinal.{u} :=
  genericKeyIndex (StageDesc.key (α := α) idx) d

theorem keyIndex_lt_iff (α : Ordinal.{u}) (idx : ZFSet.{u} → Ordinal.{u})
    (d e : StageDesc α) :
    keyIndex α idx d < keyIndex α idx e ↔ DescKeyLT (d.key idx) (e.key idx) := by
  rw [keyIndex, keyIndex, genericKeyIndex, genericKeyIndex, Ordinal.typein_lt_typein]
  simp [genericKeyLT]

theorem keyIndex_eq_iff (α : Ordinal.{u}) (idx : ZFSet.{u} → Ordinal.{u})
    (d e : StageDesc α) :
    keyIndex α idx d = keyIndex α idx e ↔ d.key idx = e.key idx := by
  rw [keyIndex, keyIndex, genericKeyIndex, genericKeyIndex, Ordinal.typein_inj]
  constructor
  · intro h
    exact congrArg Subtype.val ((equivShrink _).injective h)
  · intro h
    exact congrArg _ (Subtype.ext h)

/-- The least index of a description defining x over L_α. -/
noncomputable def localIndex (α : Ordinal.{u}) (idx : ZFSet.{u} → Ordinal.{u})
    (x : ZFSet.{u}) : Ordinal.{u} :=
  sInf {o | ∃ d : StageDesc α, d.eval = x ∧ keyIndex α idx d = o}

theorem localIndex_spec {α : Ordinal.{u}} (idx : ZFSet.{u} → Ordinal.{u})
    {x : ZFSet.{u}} (hx : x ∈ Lstage (α + 1)) :
    ∃ d : StageDesc α, d.eval = x ∧ keyIndex α idx d = localIndex α idx x := by
  obtain ⟨d, hd⟩ := exists_stageDesc hx
  exact csInf_mem (s := {o | ∃ d : StageDesc α, d.eval = x ∧ keyIndex α idx d = o})
    ⟨_, d, hd, rfl⟩

theorem localIndex_le {α : Ordinal.{u}} (idx : ZFSet.{u} → Ordinal.{u})
    (d : StageDesc α) : localIndex α idx d.eval ≤ keyIndex α idx d :=
  csInf_le' ⟨d, rfl, rfl⟩

/-- An upper bound for the indices of all sets of constructible rank below α. -/
noncomputable def indexOffset (α : Ordinal.{u}) (idx : ZFSet.{u} → Ordinal.{u}) :
    Ordinal.{u} :=
  ⨆ y : ↥(Lstage α : ZFSet.{u}), idx y.1 + 1

/-- The relation of having smaller constructible rank. -/
theorem constructibleRank_wf :
    WellFounded (fun y x : ZFSet.{u} => constructibleRank y < constructibleRank x) :=
  InvImage.wf constructibleRank Ordinal.lt_wf

/-- The canonical ordinal index of a constructible set. -/
noncomputable def lIndex : ZFSet.{u} → Ordinal.{u} :=
  constructibleRank_wf.fix fun x ih =>
    let idx : ZFSet.{u} → Ordinal.{u} :=
      fun y => if h : constructibleRank y < constructibleRank x then ih y h else 0
    indexOffset (constructibleRank x) idx + localIndex (constructibleRank x) idx x



theorem genericKeyIndex_congr {α : Ordinal.{u}} {K K' : StageDesc α → DescKey.{u}}
    [Small.{u} (Set.range K)] [Small.{u} (Set.range K')] (h : K = K') (d : StageDesc α) :
    genericKeyIndex K d = genericKeyIndex K' d := by
  subst h
  rfl

theorem keyIndex_congr {α : Ordinal.{u}} {idx idx' : ZFSet.{u} → Ordinal.{u}}
    (h : ∀ y ∈ (Lstage α : ZFSet.{u}), idx y = idx' y) (d : StageDesc α) :
    keyIndex α idx d = keyIndex α idx' d := by
  apply genericKeyIndex_congr
  funext e
  simp only [StageDesc.key]
  congr 2
  funext i
  exact h _ (e.2.2 i).2

/-- The canonical index equation, expressed using the global index itself. -/
theorem lIndex_eq (x : ZFSet.{u}) :
    lIndex x = indexOffset (constructibleRank x) lIndex +
      localIndex (constructibleRank x) lIndex x := by
  classical
  let idx : ZFSet.{u} → Ordinal.{u} := fun y =>
    if constructibleRank y < constructibleRank x then lIndex y else 0
  have hfix : lIndex x = indexOffset (constructibleRank x) idx +
      localIndex (constructibleRank x) idx x := by
    conv_lhs => rw [lIndex, WellFounded.fix_eq]
    rfl
  have hagree : ∀ y ∈ (Lstage (constructibleRank x) : ZFSet.{u}), idx y = lIndex y := by
    intro y hy
    simp [idx, constructibleRank_lt_of_mem_Lstage hy]
  rw [hfix]
  congr 1
  · unfold indexOffset
    congr 1
    funext y
    rw [hagree y.1 y.2]
  · unfold localIndex
    congr 1
    ext o
    simp only [Set.mem_ofPred_eq, keyIndex_congr hagree]


/-- Gödel's canonical ordering: compare canonical indices, which record constructible rank,
formula code, and the lexicographically ordered parameter tuple. -/
def LOrder (x y : ZFSet.{u}) : Prop :=
  lIndex x < lIndex y

theorem lIndex_lt_of_rank_lt {x y : ZFSet.{u}} (hx : x ∈ L)
    (h : constructibleRank x < constructibleRank y) : lIndex x < lIndex y := by
  have hxmem : x ∈ (Lstage (constructibleRank y) : ZFSet.{u}) :=
    mem_Lstage_iff_constructibleRank.2 ⟨hx, h⟩
  have hle : lIndex x + 1 ≤ indexOffset (constructibleRank y) lIndex :=
    Ordinal.le_iSup (fun z : ↥(Lstage (constructibleRank y) : ZFSet.{u}) => lIndex z.1 + 1)
      ⟨x, hxmem⟩
  rw [lIndex_eq y]
  exact ((lt_add_one _).trans_le hle).trans_le le_self_add

/-- If two descriptions have the same key and the index is injective on their parameters,
they define the same set. -/
theorem StageDesc.eval_eq_of_key_eq {α : Ordinal.{u}} {idx : ZFSet.{u} → Ordinal.{u}}
    (hinj : ∀ a ∈ (Lstage α : ZFSet.{u}), ∀ b ∈ (Lstage α : ZFSet.{u}),
      idx a = idx b → a = b)
    {d e : StageDesc α} (h : d.key idx = e.key idx) : d.eval = e.eval := by
  rcases d with ⟨n, φ, a⟩
  rcases e with ⟨m, ψ, b⟩
  simp only [StageDesc.key, Prod.mk.injEq] at h
  obtain ⟨hcode, hparams⟩ := h
  have hn : n = m := congrArg Sigma.fst hparams
  subst m
  have hφ : φ = ψ := by
    have := formulaCode_injective hcode
    simpa using this
  subst ψ
  have hp : (fun i => idx (a i).1) = (fun i => idx (b i).1) := by
    simpa using hparams
  have hab : a = b := by
    funext i
    exact Subtype.ext (hinj _ (a i).2 _ (b i).2 (congrFun hp i))
  rw [hab]

/-- The canonical index distinguishes constructible sets. -/
theorem lIndex_injective {x y : ZFSet.{u}} (hx : x ∈ L) (hy : y ∈ L)
    (h : lIndex x = lIndex y) : x = y := by
  suffices ∀ α : Ordinal.{u}, ∀ x y : ZFSet.{u}, x ∈ L → y ∈ L →
      constructibleRank x = α → lIndex x = lIndex y → x = y from
    this _ x y hx hy rfl h
  intro α
  induction α using Ordinal.lt_wf.induction with
  | ind α ih =>
    intro x y hx hy hxr hxy
    have hyr : constructibleRank y = α := by
      rcases lt_trichotomy (constructibleRank y) α with hlt | heq | hgt
      · have := lIndex_lt_of_rank_lt hy (hxr ▸ hlt)
        exact (this.ne hxy.symm).elim
      · exact heq
      · have := lIndex_lt_of_rank_lt hx (hxr.symm ▸ hgt)
        exact (this.ne hxy).elim
    have hloc : localIndex α lIndex x = localIndex α lIndex y := by
      rw [lIndex_eq x, lIndex_eq y, hxr, hyr] at hxy
      exact add_left_cancel hxy
    have hxm : x ∈ (Lstage (α + 1) : ZFSet.{u}) := hxr ▸ mem_Lstage_constructibleRank hx
    have hym : y ∈ (Lstage (α + 1) : ZFSet.{u}) := hyr ▸ mem_Lstage_constructibleRank hy
    obtain ⟨d, hd, hdk⟩ := localIndex_spec lIndex hxm
    obtain ⟨e, he, hek⟩ := localIndex_spec lIndex hym
    have hkey : d.key lIndex = e.key lIndex :=
      (keyIndex_eq_iff α lIndex d e).1 (hdk.trans (hloc.trans hek.symm))
    have hinj : ∀ a ∈ (Lstage α : ZFSet.{u}), ∀ b ∈ (Lstage α : ZFSet.{u}),
        lIndex a = lIndex b → a = b := by
      intro a ha b hb hab
      exact ih (constructibleRank a) (constructibleRank_lt_of_mem_Lstage ha)
        a b ⟨α, ha⟩ ⟨α, hb⟩ rfl hab
    exact hd.symm.trans ((StageDesc.eval_eq_of_key_eq hinj hkey).trans he)

/-- The canonical description of a constructible set: the least description at its
constructible rank. -/
noncomputable def canonicalDescription {x : ZFSet.{u}} (hx : x ∈ L) :
    StageDesc (constructibleRank x) :=
  Classical.choose (localIndex_spec lIndex (mem_Lstage_constructibleRank hx))

theorem canonicalDescription_spec {x : ZFSet.{u}} (hx : x ∈ L) :
    (canonicalDescription hx).eval = x ∧
      keyIndex _ lIndex (canonicalDescription hx) =
        localIndex (constructibleRank x) lIndex x :=
  Classical.choose_spec (localIndex_spec lIndex (mem_Lstage_constructibleRank hx))

theorem canonicalDescription_least {x : ZFSet.{u}} (hx : x ∈ L)
    (d : StageDesc (constructibleRank x)) (hd : d.eval = x) :
    ¬ DescKeyLT (d.key lIndex) ((canonicalDescription hx).key lIndex) := by
  rw [← keyIndex_lt_iff, (canonicalDescription_spec hx).2]
  exact not_lt_of_ge (by simpa only [hd] using localIndex_le lIndex d)


/-- The key of the least description of a constructible set. -/
noncomputable def canonicalKey (x : ZFSet.{u}) : DescKey.{u} :=
  open Classical in
  if hx : x ∈ L then (canonicalDescription hx).key lIndex else (0, ⟨0, Fin.elim0⟩)

theorem canonicalKey_eq {x : ZFSet.{u}} (hx : x ∈ L) :
    canonicalKey x = (canonicalDescription hx).key lIndex := by
  classical
  simp [canonicalKey, hx]

/-- Local indices at a common rank compare exactly as the canonical keys. -/
theorem canonicalKey_index {x : ZFSet.{u}} (hx : x ∈ L) {α : Ordinal.{u}}
    (hxr : constructibleRank x = α) :
    ∃ d : StageDesc α, d.eval = x ∧ d.key lIndex = canonicalKey x ∧
      keyIndex α lIndex d = localIndex α lIndex x := by
  subst hxr
  exact ⟨canonicalDescription hx, (canonicalDescription_spec hx).1,
    (canonicalKey_eq hx).symm, (canonicalDescription_spec hx).2⟩

theorem localIndex_lt_iff_canonicalKey {α : Ordinal.{u}} {x y : ZFSet.{u}}
    (hx : x ∈ L) (hy : y ∈ L)
    (hxr : constructibleRank x = α) (hyr : constructibleRank y = α) :
    localIndex α lIndex x < localIndex α lIndex y ↔
      DescKeyLT (canonicalKey x) (canonicalKey y) := by
  obtain ⟨d, _, hd, hdi⟩ := canonicalKey_index hx hxr
  obtain ⟨e, _, he, hei⟩ := canonicalKey_index hy hyr
  rw [← hdi, ← hei, ← hd, ← he, keyIndex_lt_iff]

/-- The canonical ordering compares constructible ranks first, and then the least descriptions. -/
theorem LOrder_iff {x y : ZFSet.{u}} (hx : x ∈ L) (hy : y ∈ L) :
    LOrder x y ↔
      constructibleRank x < constructibleRank y ∨
      (constructibleRank x = constructibleRank y ∧
        DescKeyLT (canonicalKey x) (canonicalKey y)) := by
  constructor
  · intro h
    rcases lt_trichotomy (constructibleRank x) (constructibleRank y) with hlt | heq | hgt
    · exact Or.inl hlt
    · right
      refine ⟨heq, (localIndex_lt_iff_canonicalKey hx hy rfl heq.symm).1 ?_⟩
      unfold LOrder at h
      rw [lIndex_eq x, lIndex_eq y, ← heq] at h
      exact (add_lt_add_iff_left _).1 h
    · exact (lt_asymm h (lIndex_lt_of_rank_lt hy hgt)).elim
  · rintro (hlt | ⟨heq, hlt⟩)
    · exact lIndex_lt_of_rank_lt hx hlt
    · have hloc := (localIndex_lt_iff_canonicalKey hx hy rfl heq.symm).2 hlt
      unfold LOrder
      rw [lIndex_eq x, lIndex_eq y, ← heq]
      exact (add_lt_add_iff_left _).2 hloc

/-- The canonical ordering well-orders each constructible stage. -/
instance LOrder_stage_isWellOrder (α : Ordinal.{u}) :
    IsWellOrder ↥(Lstage α : ZFSet.{u}) (fun x y => LOrder x.1 y.1) where
  wf := InvImage.wf (fun x : ↥(Lstage α : ZFSet.{u}) => lIndex x.1) Ordinal.lt_wf
  trichotomous x y hxy hyx := by
    apply Subtype.ext
    apply lIndex_injective ⟨α, x.2⟩ ⟨α, y.2⟩
    exact le_antisymm (le_of_not_gt hyx) (le_of_not_gt hxy)

/-- The canonical ordering well-orders the class L. -/
instance LOrder_isWellOrder :
    IsWellOrder ↥(L : ZFClass.{u}) (fun x y => LOrder x.1 y.1) where
  wf := InvImage.wf (fun x : ↥(L : ZFClass.{u}) => lIndex x.1) Ordinal.lt_wf
  trichotomous x y hxy hyx := by
    apply Subtype.ext
    apply lIndex_injective x.2 y.2
    exact le_antisymm (le_of_not_gt hyx) (le_of_not_gt hxy)


/-- Every nonempty class of constructible sets has a canonically least element. -/
theorem LOrder_exists_least {S : ZFClass.{u}} (hS : ∃ x ∈ S, x ∈ L) :
    ∃ x ∈ S, x ∈ L ∧ ∀ y ∈ S, y ∈ L → x = y ∨ LOrder x y := by
  let T : Set Ordinal.{u} := {o | ∃ x ∈ S, x ∈ L ∧ lIndex x = o}
  have hT : T.Nonempty := by
    obtain ⟨x, hx, hxL⟩ := hS
    exact ⟨lIndex x, x, hx, hxL, rfl⟩
  obtain ⟨o, ⟨x, hx, hxL, rfl⟩, hmin⟩ := ordinal_exists_least hT
  refine ⟨x, hx, hxL, fun y hy hyL => ?_⟩
  rcases (hmin (lIndex y) ⟨y, hy, hyL, rfl⟩).eq_or_lt with h | h
  · exact Or.inl (lIndex_injective hxL hyL h)
  · exact Or.inr h

/-- Choice on each constructible stage: a choice function selecting the canonically least
element of every nonempty subset. -/
theorem Lstage_choice (α : Ordinal.{u}) :
    ∃ c : ZFSet.{u} → ZFSet.{u}, ∀ y : ZFSet.{u}, y ⊆ Lstage α → y ≠ ∅ →
      c y ∈ y ∧ ∀ z ∈ y, c y = z ∨ LOrder (c y) z := by
  classical
  have hex : ∀ y : ZFSet.{u}, y ⊆ Lstage α → y ≠ ∅ →
      ∃ x ∈ y, ∀ z ∈ y, x = z ∨ LOrder x z := by
    intro y hy hne
    have : ∃ x, x ∈ y := by
      by_contra hn
      push Not at hn
      exact hne (ZFSet.ext fun z => by simp [hn z])
    obtain ⟨x, hx⟩ := this
    obtain ⟨w, hw, _, hmin⟩ := LOrder_exists_least (S := {z | z ∈ y})
      ⟨x, hx, α, hy hx⟩
    exact ⟨w, hw, fun z hz => hmin z hz ⟨α, hy hz⟩⟩
  refine ⟨fun y => if h : y ⊆ Lstage α ∧ y ≠ ∅ then Classical.choose (hex y h.1 h.2) else ∅,
    ?_⟩
  intro y hy hne
  dsimp only
  rw [dite_eq_left ⟨hy, hne⟩]
  exact Classical.choose_spec (hex y hy hne)

/-- The assertion V = L. -/
def VEqualsL : Prop :=
  ∀ x : ZFSet.{u}, x ∈ L

/-- If V = L, every set has a choice function selecting canonically least elements. -/
theorem VEqualsL_choice (h : VEqualsL.{u}) (x : ZFSet.{u}) :
    ∃ c : ZFSet.{u} → ZFSet.{u}, ∀ y ∈ x, y ≠ ∅ →
      c y ∈ y ∧ ∀ z ∈ y, c y = z ∨ LOrder (c y) z := by
  classical
  have hex : ∀ y : ZFSet.{u}, y ≠ ∅ → ∃ w ∈ y, ∀ z ∈ y, w = z ∨ LOrder w z := by
    intro y hy
    have : ∃ w, w ∈ y := by
      by_contra hn
      push Not at hn
      exact hy (ZFSet.ext fun z => by simp [hn z])
    obtain ⟨w, hw⟩ := this
    obtain ⟨v, hv, _, hmin⟩ := LOrder_exists_least (S := {z | z ∈ y}) ⟨w, hw, h w⟩
    exact ⟨v, hv, fun z hz => hmin z hz (h z)⟩
  refine ⟨fun y => if hy : y ≠ ∅ then Classical.choose (hex y hy) else ∅, ?_⟩
  intro y _ hy
  dsimp only
  rw [dite_eq_left hy]
  exact Classical.choose_spec (hex y hy)

/-- If V = L, the canonical ordering well-orders the whole universe. -/
theorem VEqualsL_wellOrder (h : VEqualsL.{u}) :
    IsWellOrder ZFSet.{u} LOrder where
  wf := InvImage.wf lIndex Ordinal.lt_wf
  trichotomous x y hxy hyx :=
    lIndex_injective (h x) (h y) (le_antisymm (le_of_not_gt hyx) (le_of_not_gt hxy))

end ImOdLc
