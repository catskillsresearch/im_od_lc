module

public import ImOdLc.Condensation
public import ImOdLc.Mostowski
public import Mathlib.SetTheory.ZFC.Cardinal

/-!
# Condensation at `ω`

The only limit ordinal at or below `ω` is `ω` itself, and condensation holds there
trivially. `L_ω` is the set of hereditarily finite sets. Each of them can be pinned down
by its own formula, so the only elementary substructure of `L_ω` is all of `L_ω`, and
collapsing it just gives `L_ω` back. The restriction `λ > ω` in the general argument is a
convenience: above `ω` the stage contains `ω` as an element, and with it the finite codes
of formulas that first appear a few stages later, which makes it easier to describe the
construction of `L` from inside the stage.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc

/-! ## Finite disjunctions -/

/-- Disjunction of a list of formulas. The empty list is falsehood. -/
def orList {α : Type*} : List (SetFormula α) → SetFormula α
  | [] => ⊥
  | φ :: φs => φ ⊔ orList φs

theorem satisfies_orList {M : ZFSet.{u}} {α : Type*} (φs : List (SetFormula α)) (a : α → M) :
    Satisfies M (orList φs) a ↔ ∃ φ ∈ φs, Satisfies M φ a := by
  induction φs with
  | nil => simp [orList, Satisfies]
  | cons φ φs ih =>
    simp [orList, satisfies_or, ih]

/-! ## Finite stages of `V` and `L` -/

theorem card_V_nat_lt_aleph0 : ∀ n : ℕ, (V (n : Ordinal.{u})).card < ℵ₀
  | 0 => by
    rw [Nat.cast_zero, V_zero, ZFSet.card_empty]
    exact natCast_lt_aleph0
  | n + 1 => by
    rw [Nat.cast_succ, V_add_one, ZFSet.card_powerset]
    exact power_lt_aleph0 (natCast_lt_aleph0 (n := 2)) (card_V_nat_lt_aleph0 n)

theorem finite_coe_of_card_lt {x : ZFSet.{u}} (h : x.card < ℵ₀) :
    (x : Set ZFSet.{u}).Finite := by
  have hx : #x < ℵ₀ := by
    rw [ZFSet.cardinalMk_coe_sort, ← lift_aleph0.{u + 1, u}, lift_lt]
    exact h
  exact lt_aleph0_iff_finite.1 hx

theorem finite_V_nat (n : ℕ) : ((V (n : Ordinal.{u})) : Set ZFSet.{u}).Finite :=
  finite_coe_of_card_lt (card_V_nat_lt_aleph0 n)

/-- Every hereditarily finite set is finite. -/
theorem finite_of_mem_V_omega {x : ZFSet.{u}} (hx : x ∈ V Ordinal.omega0.{u}) :
    (x : Set ZFSet.{u}).Finite := by
  have hr : x.rank < Ordinal.omega0 := mem_V_iff.1 hx
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hr
  have hsub : (x : Set ZFSet.{u}) ⊆ (V (n : Ordinal.{u}) : Set ZFSet.{u}) := by
    intro z hz
    change z ∈ V (n : Ordinal.{u})
    rw [mem_V_iff, ← hn]
    exact ZFSet.rank_lt_of_mem hz
  exact (finite_V_nat n).subset hsub

/-- The formula asserting that the distinguished variable equals one of the parameters. -/
def eqAnyFormula (n : ℕ) : SetFormula (Option (Fin n)) :=
  orList ((List.finRange n).map fun i => eqFormula none (some i))

theorem satisfies_eqAnyFormula {M : ZFSet.{u}} {n : ℕ} (a : Fin n → M) (x : M) :
    Satisfies M (eqAnyFormula n) (assign x a) ↔ ∃ i, x = a i := by
  simp only [eqAnyFormula, satisfies_orList, List.mem_map]
  constructor
  · rintro ⟨_, ⟨i, _, rfl⟩, hi⟩
    exact ⟨i, (satisfies_eq M none (some i) (assign x a)).1 hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨eqFormula none (some i), ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
    exact (satisfies_eq M none (some i) (assign x a)).2 hi

/-- A finite subset of a set is definable over that set, using its elements as parameters. -/
theorem finite_subset_mem_Def {M y : ZFSet.{u}} (hsub : y ⊆ M)
    (hfin : (y : Set ZFSet.{u}).Finite) : y ∈ Def M := by
  obtain ⟨s, hs⟩ := hfin.exists_finset_coe
  let l := s.toList
  have hmemL : ∀ z, z ∈ l ↔ z ∈ y := by
    intro z
    rw [Finset.mem_toList]
    change z ∈ (s : Set ZFSet.{u}) ↔ z ∈ (y : Set ZFSet.{u})
    rw [hs]
  have hlen : ∀ i : Fin l.length, l.get i ∈ M := fun i =>
    hsub ((hmemL _).1 (List.get_mem l i))
  let a : Fin l.length → M := fun i => ⟨l.get i, hlen i⟩
  apply mem_Def_of_formula (eqAnyFormula l.length) a
  intro z
  constructor
  · intro hz
    have hzM : z ∈ M := hsub hz
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 ((hmemL z).2 hz)
    refine ⟨hzM, (satisfies_eqAnyFormula a ⟨z, hzM⟩).2 ⟨i, Subtype.ext hi.symm⟩⟩
  · rintro ⟨hzM, hsat⟩
    obtain ⟨i, hi⟩ := (satisfies_eqAnyFormula a ⟨z, hzM⟩).1 hsat
    have : z = l.get i := congrArg Subtype.val hi
    exact (hmemL z).1 (this ▸ List.get_mem l i)

/-- Finite stages of the cumulative and constructible hierarchies agree. -/
theorem V_nat_eq_Lstage : ∀ n : ℕ, (V (n : Ordinal.{u}) : ZFSet.{u}) = Lstage n
  | 0 => by rw [Nat.cast_zero, V_zero, Lstage_zero]
  | n + 1 => by
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      rw [Nat.cast_succ, V_add_one, ZFSet.mem_powerset] at hx
      have ih := V_nat_eq_Lstage n
      have hsub : x ⊆ Lstage n := ih ▸ hx
      have hfin : (x : Set ZFSet.{u}).Finite := (finite_V_nat n).subset (ih ▸ hx)
      rw [Nat.cast_succ, Lstage_add_one]
      exact finite_subset_mem_Def hsub hfin
    · intro hx
      exact Lstage_subset_V _ hx

/-- `L_ω` is the set of hereditarily finite sets. -/
theorem Lstage_omega0_eq_V_omega0 :
    (Lstage Ordinal.omega0.{u} : ZFSet.{u}) = V Ordinal.omega0.{u} := by
  apply ZFSet.ext
  intro x
  constructor
  · exact fun hx => Lstage_subset_V _ hx
  · intro hx
    have hr : x.rank < Ordinal.omega0 := mem_V_iff.1 hx
    have hsucc : x.rank + 1 < Ordinal.omega0 := isLimitOrd_omega.2 _ hr
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hsucc
    have hxV : x ∈ V (n : Ordinal.{u}) := by
      rw [← hn, mem_V_iff]
      exact lt_add_one _
    have hxL : x ∈ Lstage (n : Ordinal.{u}) := (V_nat_eq_Lstage n) ▸ hxV
    exact Lstage_mono (le_of_lt (hn ▸ hsucc)) hxL

theorem finite_of_mem_Lstage_omega {x : ZFSet.{u}}
    (hx : x ∈ Lstage Ordinal.omega0.{u}) : (x : Set ZFSet.{u}).Finite :=
  finite_of_mem_V_omega (Lstage_omega0_eq_V_omega0 ▸ hx)

/-! ## Parameter-free definitions of hereditarily finite sets -/

/-- A formula with one free variable that holds in `M` of exactly `x`. -/
def UniquelyDefines (M : ZFSet.{u}) (φ : SetFormula (Fin 1)) (x : ZFSet.{u}) : Prop :=
  x ∈ M ∧ ∀ y : M, Satisfies M φ (fun _ => y) ↔ y.1 = x

/-- Relabel a one-variable formula so that it speaks about the bound variable. -/
def onBound (φ : SetFormula (Fin 1)) : SetFormula (Fin 1 ⊕ Unit) :=
  φ.relabel fun _ => Sum.inr ()

theorem satisfies_onBound {M : ZFSet.{u}} (φ : SetFormula (Fin 1)) (a : Fin 1 → M) (w : M) :
    Satisfies M (onBound φ) (Sum.elim a fun _ => w) ↔ Satisfies M φ (fun _ => w) := by
  simp only [onBound, Satisfies, Formula.realize_relabel]
  have hcomp :
      ((Sum.elim a fun _ => w) ∘ fun _ : Fin 1 => (Sum.inr () : Fin 1 ⊕ Unit)) =
        fun _ => w := by
    funext i
    rfl
  rw [hcomp]

/-- The formula saying that the free variable has exactly the elements defined by `φs`. -/
noncomputable def setDefiningFormula (φs : List (SetFormula (Fin 1))) : SetFormula (Fin 1) :=
  allFormula <|
    (memFormula (Sum.inr ()) (Sum.inl 0)).iff
      (orList (φs.map onBound))

theorem satisfies_setDefiningFormula {M : ZFSet.{u}} (hM : M.IsTransitive)
    (φs : List (SetFormula (Fin 1))) (xs : List ZFSet.{u})
    (hφ : ∀ φ ∈ φs, ∃ x ∈ xs, UniquelyDefines M φ x)
    (hxs : ∀ x ∈ xs, ∃ φ ∈ φs, UniquelyDefines M φ x)
    (hxsM : ∀ x ∈ xs, x ∈ M) (y : M) :
    Satisfies M (setDefiningFormula φs) (fun _ => y) ↔ ∀ z, z ∈ y.1 ↔ z ∈ xs := by
  simp only [setDefiningFormula, Satisfies, realize_allFormula, Formula.realize_iff,
    realize_memFormula, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h z
    constructor
    · intro hz
      have hzM : z ∈ M := hM _ y.2 hz
      have hor := (h ⟨z, hzM⟩).1 hz
      obtain ⟨ψ, hψ, hsat⟩ := (satisfies_orList _ _).1 hor
      obtain ⟨φ, hφs, rfl⟩ := List.mem_map.1 hψ
      obtain ⟨x, hx, huniq⟩ := hφ φ hφs
      have hzx : z = x :=
        (huniq.2 ⟨z, hzM⟩).1 ((satisfies_onBound φ (fun _ => y) ⟨z, hzM⟩).1 hsat)
      exact hzx ▸ hx
    · intro hz
      obtain ⟨φ, hφs, huniq⟩ := hxs z hz
      have hzM : z ∈ M := hxsM z hz
      have hsat : Satisfies M (onBound φ) (Sum.elim (fun _ : Fin 1 => y) fun _ => ⟨z, hzM⟩) :=
        (satisfies_onBound φ (fun _ => y) ⟨z, hzM⟩).2 ((huniq.2 ⟨z, hzM⟩).2 rfl)
      have hor : Satisfies M (orList (φs.map onBound))
          (Sum.elim (fun _ : Fin 1 => y) fun _ => ⟨z, hzM⟩) :=
        (satisfies_orList _ _).2 ⟨onBound φ, List.mem_map.2 ⟨φ, hφs, rfl⟩, hsat⟩
      exact (h ⟨z, hzM⟩).2 hor
  · intro h w
    constructor
    · intro hw
      obtain ⟨φ, hφs, huniq⟩ := hxs w.1 ((h w.1).1 hw)
      have hsat : Satisfies M (onBound φ) (Sum.elim (fun _ : Fin 1 => y) fun _ => w) :=
        (satisfies_onBound φ (fun _ => y) w).2 ((huniq.2 w).2 rfl)
      exact (satisfies_orList _ _).2 ⟨onBound φ, List.mem_map.2 ⟨φ, hφs, rfl⟩, hsat⟩
    · intro hor
      obtain ⟨ψ, hψ, hsat⟩ := (satisfies_orList _ _).1 hor
      obtain ⟨φ, hφs, rfl⟩ := List.mem_map.1 hψ
      obtain ⟨x, hx, huniq⟩ := hφ φ hφs
      have hwx : w.1 = x :=
        (huniq.2 w).1 ((satisfies_onBound φ (fun _ => y) w).1 hsat)
      exact (h w.1).2 (hwx ▸ hx)

/-- Every hereditarily finite set is defined in `L_ω` by a parameter-free formula. -/
theorem exists_defining_formula_of_mem_Lstage_omega {x : ZFSet.{u}}
    (hx : x ∈ Lstage Ordinal.omega0.{u}) :
    ∃ φ : SetFormula (Fin 1), UniquelyDefines (Lstage Ordinal.omega0.{u}) φ x := by
  have hT := Lstage_transitive Ordinal.omega0.{u}
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    have hfin := finite_of_mem_Lstage_omega hx
    obtain ⟨s, hs⟩ := hfin.exists_finset_coe
    let xs : List ZFSet.{u} := s.toList
    have hmemxs : ∀ z, z ∈ xs ↔ z ∈ x := by
      intro z
      rw [Finset.mem_toList]
      change z ∈ (s : Set ZFSet.{u}) ↔ z ∈ (x : Set ZFSet.{u})
      rw [hs]
    have helts : ∀ z ∈ xs, z ∈ Lstage Ordinal.omega0.{u} := fun z hz =>
      hT _ hx ((hmemxs z).1 hz)
    have hforms : ∀ z ∈ xs, ∃ φ, UniquelyDefines (Lstage Ordinal.omega0.{u}) φ z :=
      fun z hz => ih z ((hmemxs z).1 hz) (helts z hz)
    let φs : List (SetFormula (Fin 1)) :=
      xs.attach.map fun z => Classical.choose (hforms z.1 z.2)
    have hφ : ∀ φ ∈ φs, ∃ z ∈ xs, UniquelyDefines (Lstage Ordinal.omega0.{u}) φ z := by
      intro φ hφ
      obtain ⟨z, _, rfl⟩ := List.mem_map.1 hφ
      exact ⟨z.1, z.2, Classical.choose_spec (hforms z.1 z.2)⟩
    have hxs : ∀ z ∈ xs, ∃ φ ∈ φs, UniquelyDefines (Lstage Ordinal.omega0.{u}) φ z := by
      intro z hz
      refine ⟨Classical.choose (hforms z hz), ?_, Classical.choose_spec (hforms z hz)⟩
      exact List.mem_map.2 ⟨⟨z, hz⟩, List.mem_attach _ _, rfl⟩
    refine ⟨setDefiningFormula φs, hx, fun y => ?_⟩
    refine (satisfies_setDefiningFormula hT φs xs hφ hxs helts y).trans ?_
    constructor
    · intro h
      exact ZFSet.ext fun z => (h z).trans (hmemxs z)
    · intro hy z
      rw [hy]
      exact (hmemxs z).symm

/-! ## Elementary substructures of `L_ω` -/

/-- The sentence asserting that a one-variable formula has a witness. -/
noncomputable def existsDefining (φ : SetFormula (Fin 1)) : SetFormula (Fin 0) :=
  exFormula (φ.relabel fun _ => (Sum.inr () : Fin 0 ⊕ Unit))

theorem satisfies_existsDefining {M : ZFSet.{u}} (φ : SetFormula (Fin 1))
    (a : Fin 0 → M) :
    Satisfies M (existsDefining φ) a ↔ ∃ w : M, Satisfies M φ (fun _ => w) := by
  simp only [existsDefining, Satisfies, realize_exFormula, Formula.realize_relabel]
  have hcomp (w : M) :
      ((Sum.elim a fun _ => w) ∘ fun _ : Fin 1 => (Sum.inr () : Fin 0 ⊕ Unit)) =
        fun _ => w := by
    funext i
    rfl
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, (hcomp w) ▸ hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, (hcomp w).symm ▸ hw⟩

/-- A nonempty elementary substructure contains every uniquely defined element. -/
theorem mem_of_uniquelyDefines {X M : ZFSet.{u}}
    (h : IsElementarySubstructure X M) (hne : ∃ x, x ∈ X)
    {φ : SetFormula (Fin 1)} {x : ZFSet.{u}}
    (hφ : UniquelyDefines M φ x) : x ∈ X := by
  let aX : Fin 0 → X := Fin.elim0
  have _hne := hne
  have hM : Satisfies M (existsDefining φ) (fun i => ⟨(aX i).1, h.1 (aX i).2⟩) :=
    (satisfies_existsDefining φ _).2 ⟨⟨x, hφ.1⟩, (hφ.2 ⟨x, hφ.1⟩).2 rfl⟩
  have hX : Satisfies X (existsDefining φ) aX := (h.2 0 (existsDefining φ) aX).1 hM
  obtain ⟨w, hw⟩ := (satisfies_existsDefining φ aX).1 hX
  have hwM : Satisfies M φ (fun _ => ⟨w.1, h.1 w.2⟩) :=
    (h.2 1 φ (fun _ => w)).2 hw
  have : w.1 = x := (hφ.2 ⟨w.1, h.1 w.2⟩).1 hwM
  exact this ▸ w.2

/--
The only limit ordinal at or below `ω` is `ω` itself, and condensation holds there
trivially. `L_ω` is the set of hereditarily finite sets. Each of them can be pinned down
by its own formula, so the only elementary substructure of `L_ω` is all of `L_ω`, and
collapsing it just gives `L_ω` back.
-/
theorem elementary_substructure_Lstage_omega_eq {X : ZFSet.{u}}
    (hX : IsElementarySubstructure X (Lstage Ordinal.omega0.{u}))
    (hne : ∃ x, x ∈ X) :
    X = Lstage Ordinal.omega0.{u} := by
  apply ZFSet.ext
  intro x
  constructor
  · exact fun hx => hX.1 hx
  · intro hx
    obtain ⟨φ, hφ⟩ := exists_defining_formula_of_mem_Lstage_omega hx
    exact mem_of_uniquelyDefines hX hne hφ

/-- On a transitive set, the Mostowski collapse is the identity. -/
theorem collapseOf_eq_self {M : ZFSet.{u}} (hM : M.IsTransitive) : collapseOf M = M := by
  apply ZFSet.ext
  intro z
  rw [collapseOf, mem_mostowskiImage]
  constructor
  · rintro ⟨x, rfl⟩
    rw [mostowski_transitive hM]
    exact x.2
  · intro hz
    exact ⟨⟨z, hz⟩, mostowski_transitive hM ⟨z, hz⟩⟩

/--
The Mostowski collapse of a nonempty elementary substructure of `L_ω` is `L_ω`.
This is the trivial case of condensation at the limit ordinal `ω`.
-/
theorem collapseOf_elementary_Lstage_omega {X : ZFSet.{u}}
    (hX : IsElementarySubstructure X (Lstage Ordinal.omega0.{u}))
    (hne : ∃ x, x ∈ X) :
    collapseOf X = Lstage Ordinal.omega0.{u} := by
  rw [elementary_substructure_Lstage_omega_eq hX hne]
  exact collapseOf_eq_self (Lstage_transitive _)

end ImOdLc
