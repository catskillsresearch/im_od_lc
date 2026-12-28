module

public import ImOdLc.Cardinals

/-!
# The cumulative hierarchy

The cumulative hierarchy is Mathlib's von Neumann hierarchy. Every limit stage above ω
models Zermelo set theory with choice.
-/

@[expose] public section

universe u

open Order Cardinal

namespace ImOdLc

/-- The cumulative hierarchy of sets. -/
noncomputable abbrev V (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.vonNeumann α

@[simp]
theorem V_zero : (V 0 : ZFSet.{u}) = ∅ :=
  ZFSet.vonNeumann_zero

@[simp]
theorem V_add_one (α : Ordinal.{u}) : (V (α + 1) : ZFSet.{u}) = ZFSet.powerset (V α) :=
  ZFSet.vonNeumann_add_one α

theorem V_limit {α : Ordinal.{u}} (hα : IsLimitOrd α) :
    (V α : ZFSet.{u}) = ZFSet.iUnion (fun β : Set.Iio α => V β.1) :=
  ZFSet.vonNeumann_of_isSuccPrelimit ((isLimitOrd_iff_isSuccLimit α).1 hα).isSuccPrelimit

/-- The cumulative hierarchy agrees with the hierarchy defined by limit recursion. -/
theorem V_eq_limitRecOn (α : Ordinal.{u}) :
    (V α : ZFSet.{u}) =
      Ordinal.limitRecOn (motive := fun _ => ZFSet.{u}) α ∅
        (fun _ x => ZFSet.powerset x)
        (fun β _ ih => ZFSet.iUnion (fun γ : Set.Iio β => ih γ.1 γ.2)) := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one α ih => simp only [V_add_one, Ordinal.limitRecOn_add_one, ih]
  | limit α hα ih =>
    rw [Ordinal.limitRecOn_limit _ _ _ _ hα,
      V_limit ((isLimitOrd_iff_isSuccLimit α).2 hα)]
    exact congrArg ZFSet.iUnion (funext fun γ => ih γ.1 γ.2)

theorem mem_V_iff {x : ZFSet.{u}} {α : Ordinal.{u}} : x ∈ V α ↔ x.rank < α :=
  ZFSet.mem_vonNeumann

theorem V_transitive {x : ZFSet.{u}} {α : Ordinal.{u}} (hx : x ∈ V α) : x ⊆ V α :=
  ZFSet.isTransitive_vonNeumann α x hx

theorem V_mono {α β : Ordinal.{u}} (h : α ≤ β) : (V α : ZFSet.{u}) ⊆ V β :=
  ZFSet.vonNeumann_subset_of_le h

theorem V_mem_V_iff {α β : Ordinal.{u}} : (V α : ZFSet.{u}) ∈ V β ↔ α < β :=
  ZFSet.vonNeumann_mem_vonNeumann_iff

theorem V_subset_of_mem {x y : ZFSet.{u}} {α : Ordinal.{u}} (h : x ⊆ y) (hy : y ∈ V α) :
    x ∈ V α :=
  ZFSet.mem_vonNeumann_of_subset h hy

theorem toZFSet_mem_V_iff {α β : Ordinal.{u}} : α.toZFSet ∈ V β ↔ α < β := by
  rw [mem_V_iff, Ordinal.rank_toZFSet]

theorem exists_mem_V (x : ZFSet.{u}) : ∃ α : Ordinal.{u}, x ∈ V α :=
  ZFSet.exists_mem_vonNeumann x

/-- A set models Zermelo set theory with choice: ZFC without Replacement.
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

/-- Replacement for functional relations on a set. -/
def SatisfiesReplacement (M : ZFSet.{u}) : Prop :=
  ∀ x ∈ M, ∀ R : ZFSet.{u} → ZFSet.{u} → Prop,
    (∀ a ∈ x, ∃! b, b ∈ M ∧ R a b) →
    ∃ y ∈ M, ∀ b, b ∈ y ↔ b ∈ M ∧ ∃ a ∈ x, R a b

/-- A set models ZFC when it models Zermelo set theory with choice and Replacement. -/
structure ModelsZFC (M : ZFSet.{u}) : Prop extends ModelsZermelo M where
  replacement : SatisfiesReplacement M

section Limit

variable {α : Ordinal.{u}}

theorem IsLimitOrd.succ_lt (hα : IsLimitOrd α) {β : Ordinal.{u}} (hβ : β < α) : β + 1 < α :=
  hα.2 β hβ

theorem rank_lt_limit_succ (hα : IsLimitOrd α) {x : ZFSet.{u}} (hx : x ∈ V α) :
    Order.succ x.rank < α := by
  rw [Order.succ_eq_add_one]
  exact hα.2 _ (mem_V_iff.1 hx)

theorem limit_empty_mem (hα : IsLimitOrd α) : (∅ : ZFSet.{u}) ∈ V α := by
  rw [mem_V_iff, ZFSet.rank_empty]
  exact pos_iff_ne_zero.2 hα.1

theorem limit_powerset_mem (hα : IsLimitOrd α) {x : ZFSet.{u}} (hx : x ∈ V α) :
    ZFSet.powerset x ∈ V α := by
  rw [mem_V_iff, ZFSet.rank_powerset]
  exact rank_lt_limit_succ hα hx

theorem limit_pair_mem (hα : IsLimitOrd α) {x y : ZFSet.{u}} (hx : x ∈ V α) (hy : y ∈ V α) :
    ({x, y} : ZFSet.{u}) ∈ V α := by
  rw [mem_V_iff, ZFSet.rank_pair]
  exact max_lt (rank_lt_limit_succ hα hx) (rank_lt_limit_succ hα hy)

theorem limit_singleton_mem (hα : IsLimitOrd α) {x : ZFSet.{u}} (hx : x ∈ V α) :
    ({x} : ZFSet.{u}) ∈ V α := by
  rw [mem_V_iff, ZFSet.rank_singleton]
  exact rank_lt_limit_succ hα hx

theorem limit_insert_mem (hα : IsLimitOrd α) {x y : ZFSet.{u}} (hx : x ∈ V α) (hy : y ∈ V α) :
    insert x y ∈ V α := by
  rw [mem_V_iff, ZFSet.rank_insert]
  exact max_lt (rank_lt_limit_succ hα hx) (mem_V_iff.1 hy)

theorem limit_orderedPair_mem (hα : IsLimitOrd α) {x y : ZFSet.{u}}
    (hx : x ∈ V α) (hy : y ∈ V α) : ZFSet.pair x y ∈ V α :=
  limit_pair_mem hα (limit_singleton_mem hα hx) (limit_pair_mem hα hx hy)

theorem union_mem_V {x : ZFSet.{u}} (hx : x ∈ V α) : ZFSet.sUnion x ∈ V α := by
  rw [mem_V_iff] at *
  exact (ZFSet.rank_sUnion_le x).trans_lt hx

/-- A chosen element of a nonempty set, and the empty set otherwise. -/
noncomputable def chooseElem (y : ZFSet.{u}) : ZFSet.{u} :=
  open Classical in
  if h : ∃ z, z ∈ y then Classical.choose h else ∅

theorem chooseElem_mem {y : ZFSet.{u}} (hy : y ≠ ∅) : chooseElem y ∈ y := by
  classical
  have h : ∃ z, z ∈ y := by
    by_contra h
    exact hy ((ZFSet.eq_empty y).2 (fun z hz => h ⟨z, hz⟩))
  simp only [chooseElem, dite_eq_left h]
  exact Classical.choose_spec h

/-- The graph of a choice function on the nonempty members of a set. -/
noncomputable def choiceGraph (x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (fun y : ZFSet.sep (fun y => y ≠ ∅) x => ZFSet.pair y.1 (chooseElem y.1))

theorem mem_choiceGraph {x p : ZFSet.{u}} :
    p ∈ choiceGraph x ↔ ∃ y ∈ x, y ≠ ∅ ∧ ZFSet.pair y (chooseElem y) = p := by
  simp only [choiceGraph, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨hyx, hy0⟩ := ZFSet.mem_sep.1 hy
    exact ⟨y, hyx, hy0, rfl⟩
  · rintro ⟨y, hyx, hy0, rfl⟩
    exact ⟨⟨y, ZFSet.mem_sep.2 ⟨hyx, hy0⟩⟩, rfl⟩

theorem rank_orderedPair_le {x y z : ZFSet.{u}} (hy : y ∈ x) (hz : z ∈ y) :
    (ZFSet.pair y z).rank ≤ x.rank + 1 := by
  have h1 : Order.succ y.rank ≤ x.rank := Order.succ_le_iff.2 (ZFSet.rank_lt_of_mem hy)
  have h2 : Order.succ z.rank ≤ x.rank :=
    Order.succ_le_iff.2 ((ZFSet.rank_lt_of_mem hz).trans (ZFSet.rank_lt_of_mem hy))
  change ({{y}, {y, z}} : ZFSet.{u}).rank ≤ x.rank + 1
  rw [ZFSet.rank_pair, ZFSet.rank_singleton, ZFSet.rank_pair]
  simp only [Order.succ_eq_add_one] at *
  apply max_le
  · exact add_le_add h1 (le_refl 1)
  · exact add_le_add (max_le h1 h2) (le_refl 1)

theorem limit_choiceGraph_mem (hα : IsLimitOrd α) {x : ZFSet.{u}} (hx : x ∈ V α) :
    choiceGraph x ∈ V α := by
  have hsub : choiceGraph x ⊆ V (x.rank + 1 + 1) := by
    intro p hp
    obtain ⟨y, hy, hy0, rfl⟩ := mem_choiceGraph.1 hp
    rw [mem_V_iff]
    exact (rank_orderedPair_le hy (chooseElem_mem hy0)).trans_lt (lt_add_one _)
  have hmem : choiceGraph x ∈ V (x.rank + 1 + 1 + 1) := by
    rw [V_add_one, ZFSet.mem_powerset]
    exact hsub
  have h1 := hα.2 _ (mem_V_iff.1 hx)
  have h2 := hα.2 _ h1
  have h3 := hα.2 _ h2
  exact V_mono h3.le hmem

/-- Every limit stage of the cumulative hierarchy above ω models Zermelo set theory with choice. -/
theorem V_limit_modelsZermelo (hα : IsLimitOrd α) (hω : Ordinal.omega0 < α) :
    ModelsZermelo (V α : ZFSet.{u}) where
  extensionality := by
    intro x hx y hy h
    ext z
    constructor
    · intro hz
      exact (h z (V_transitive hx hz)).1 hz
    · intro hz
      exact (h z (V_transitive hy hz)).2 hz
  empty := limit_empty_mem hα
  pairing := fun _ hx _ hy => limit_pair_mem hα hx hy
  union := fun _ hx => union_mem_V hx
  powerset := fun _ hx => limit_powerset_mem hα hx
  separation := fun _ hx _ => V_subset_of_mem ZFSet.sep_subset hx
  infinity := by
    refine ⟨ZFSet.omega, ?_, ZFSet.omega_zero, fun _ hy => ZFSet.omega_succ hy⟩
    rw [← toZFSet_omega0]
    exact toZFSet_mem_V_iff.2 hω
  foundation := by
    intro x _ hx
    obtain ⟨y, hy, hdisj⟩ := ZFSet.regularity x hx
    refine ⟨y, hy, fun z hzy hzx => ?_⟩
    have : z ∈ x ∩ y := ZFSet.mem_inter.2 ⟨hzx, hzy⟩
    rw [hdisj] at this
    exact ZFSet.notMem_empty z this
  choice := by
    intro x hx
    refine ⟨choiceGraph x, limit_choiceGraph_mem hα hx, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨y, hy, hy0, rfl⟩ := mem_choiceGraph.1 hp
      exact ⟨y, hy, chooseElem y, chooseElem_mem hy0, rfl⟩
    · intro y hy hy0
      exact ⟨chooseElem y, chooseElem_mem hy0, mem_choiceGraph.2 ⟨y, hy, hy0, rfl⟩⟩
    · intro y z₁ z₂ h₁ h₂
      obtain ⟨a, _, _, ha⟩ := mem_choiceGraph.1 h₁
      obtain ⟨b, _, _, hb⟩ := mem_choiceGraph.1 h₂
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 ha
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 hb
      rfl

/-- V_(ω + ω) models Zermelo set theory with choice. -/
theorem V_omega_add_omega_modelsZermelo :
    ModelsZermelo (V (Ordinal.omega0 + Ordinal.omega0) : ZFSet.{u}) :=
  V_limit_modelsZermelo isLimitOrd_omega_add_omega
    (omega_lt_omega_add_one_lt_omega_add_omega.1.trans
      omega_lt_omega_add_one_lt_omega_add_omega.2)

end Limit
end ImOdLc
