module

public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Ordinals and well-orderings

Basic properties of ordinals, limit ordinals, transfinite induction and recursion,
countable ordinals, and initial ordinals.
-/

@[expose] public section

universe u v

open Order Cardinal

namespace ImOdLc

/-- Any two ordinals are comparable. -/
theorem ordinal_trichotomy (α β : Ordinal.{u}) : α < β ∨ α = β ∨ β < α :=
  lt_trichotomy α β

/-- Every nonempty set of ordinals has a least element. -/
theorem ordinal_exists_least {S : Set Ordinal.{u}} (hS : S.Nonempty) :
    ∃ α ∈ S, ∀ β ∈ S, α ≤ β :=
  ⟨sInf S, csInf_mem hS, fun _ hβ => csInf_le' hβ⟩

/-- Every well-ordering is order-isomorphic to the ordinals below its order type. -/
theorem wellOrder_iso_ordinal (α : Type u) (r : α → α → Prop) [IsWellOrder α r] :
    Nonempty ((· < · : Set.Iio (Ordinal.type r) → Set.Iio (Ordinal.type r) → Prop) ≃r r) :=
  ⟨Ordinal.enum r⟩

/-- The successor of an ordinal is obtained by adding one. -/
theorem ordinal_succ_eq_add_one (α : Ordinal.{u}) : Order.succ α = α + 1 :=
  Order.succ_eq_add_one α

theorem ordinal_lt_succ (α : Ordinal.{u}) : α < α + 1 :=
  lt_add_one α

/-- A limit ordinal is a nonzero ordinal closed under taking successors. -/
def IsLimitOrd (α : Ordinal.{u}) : Prop :=
  α ≠ 0 ∧ ∀ β < α, β + 1 < α

theorem isLimitOrd_iff_isSuccLimit (α : Ordinal.{u}) : IsLimitOrd α ↔ Order.IsSuccLimit α := by
  constructor
  · rintro ⟨h0, h⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with hz | ⟨β, hβ⟩ | hl
    · exact (h0 hz).elim
    · have hs : β + 1 = α := (Order.succ_eq_add_one β).symm.trans hβ
      have : β + 1 < α := h β (by rw [← hs]; exact lt_add_one β)
      exact (lt_irrefl α (hs ▸ this)).elim
    · exact hl
  · intro h
    refine ⟨h.ne_zero, fun β hβ => ?_⟩
    simpa only [Order.succ_eq_add_one] using h.succ_lt hβ

/-- Every ordinal is zero, a successor, or a limit. -/
theorem ordinal_zero_or_succ_or_limit (α : Ordinal.{u}) :
    α = 0 ∨ (∃ β, α = β + 1) ∨ IsLimitOrd α := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit α with hz | ⟨β, hβ⟩ | hl
  · exact Or.inl hz
  · exact Or.inr (Or.inl ⟨β, hβ.symm.trans (Order.succ_eq_add_one β)⟩)
  · exact Or.inr (Or.inr ((isLimitOrd_iff_isSuccLimit α).2 hl))

theorem not_isLimitOrd_zero : ¬ IsLimitOrd (0 : Ordinal.{u}) :=
  fun h => h.1 rfl

theorem not_isLimitOrd_succ (α : Ordinal.{u}) : ¬ IsLimitOrd (α + 1) :=
  fun h => lt_irrefl _ (h.2 α (lt_add_one α))

/-- Transfinite induction along the ordering of the ordinals. -/
theorem ordinal_induction (P : Ordinal.{u} → Prop)
    (h : ∀ α, (∀ β < α, P β) → P α) (α : Ordinal.{u}) : P α :=
  Ordinal.lt_wf.induction α h

/-- Transfinite induction by zero, successor, and limit cases. -/
theorem ordinal_limit_induction (P : Ordinal.{u} → Prop)
    (zero : P 0) (succ : ∀ α, P α → P (α + 1))
    (limit : ∀ α, IsLimitOrd α → (∀ β < α, P β) → P α) (α : Ordinal.{u}) : P α :=
  Ordinal.limitRecOn α zero succ
    (fun β hβ ih => limit β ((isLimitOrd_iff_isSuccLimit β).2 hβ) ih)

/-- Transfinite recursion by zero, successor, and limit cases. -/
noncomputable def ordinalRec {X : Sort v} (zero : X) (succ : Ordinal.{u} → X → X)
    (limit : Ordinal.{u} → (Ordinal.{u} → X) → X) : Ordinal.{u} → X :=
  fun α => Ordinal.limitRecOn (motive := fun _ => X) α zero succ
    (fun β _ ih => limit β (fun γ => if h : γ < β then ih γ h else zero))

section Recursion

variable {X : Sort v} (zero : X) (succ : Ordinal.{u} → X → X)
  (limit : Ordinal.{u} → (Ordinal.{u} → X) → X)

@[simp]
theorem ordinalRec_zero : ordinalRec zero succ limit 0 = zero := by
  simp [ordinalRec]

@[simp]
theorem ordinalRec_add_one (α : Ordinal.{u}) :
    ordinalRec zero succ limit (α + 1) = succ α (ordinalRec zero succ limit α) := by
  simp [ordinalRec]

theorem ordinalRec_limit {α : Ordinal.{u}} (hα : IsLimitOrd α) :
    ordinalRec zero succ limit α =
      limit α (fun γ => if γ < α then ordinalRec zero succ limit γ else zero) := by
  unfold ordinalRec
  rw [Ordinal.limitRecOn_limit _ _ _ _ ((isLimitOrd_iff_isSuccLimit α).1 hα)]
  rfl

end Recursion

theorem isLimitOrd_omega : IsLimitOrd (Ordinal.omega0 : Ordinal.{u}) :=
  (isLimitOrd_iff_isSuccLimit _).2 Ordinal.isSuccLimit_omega0

theorem isLimitOrd_omega_add_omega :
    IsLimitOrd (Ordinal.omega0 + Ordinal.omega0 : Ordinal.{u}) :=
  (isLimitOrd_iff_isSuccLimit _).2 (Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0)

/-- The ordinals ω, ω + 1, and ω + ω are strictly increasing. -/
theorem omega_lt_omega_add_one_lt_omega_add_omega :
    (Ordinal.omega0 : Ordinal.{u}) < Ordinal.omega0 + 1 ∧
      (Ordinal.omega0 + 1 : Ordinal.{u}) < Ordinal.omega0 + Ordinal.omega0 :=
  ⟨lt_add_one _, (add_lt_add_iff_left _).2 Ordinal.one_lt_omega0⟩

theorem omega_add_omega_card :
    (Ordinal.omega0 + Ordinal.omega0 : Ordinal.{u}).card = ℵ₀ := by
  rw [Ordinal.card_add, Ordinal.card_omega0, Cardinal.aleph0_add_aleph0]

/-- The ordinals ω, ω + 1, and ω + ω are distinct and all countable. -/
theorem distinct_countable_ordinals :
    (Ordinal.omega0 : Ordinal.{u}) ≠ Ordinal.omega0 + 1 ∧
    (Ordinal.omega0 + 1 : Ordinal.{u}) ≠ Ordinal.omega0 + Ordinal.omega0 ∧
    (Ordinal.omega0 : Ordinal.{u}) ≠ Ordinal.omega0 + Ordinal.omega0 ∧
    (Ordinal.omega0 : Ordinal.{u}).card = ℵ₀ ∧
    (Ordinal.omega0 + 1 : Ordinal.{u}).card = ℵ₀ ∧
    (Ordinal.omega0 + Ordinal.omega0 : Ordinal.{u}).card = ℵ₀ := by
  obtain ⟨h1, h2⟩ := omega_lt_omega_add_one_lt_omega_add_omega.{u}
  refine ⟨h1.ne, h2.ne, (h1.trans h2).ne, Ordinal.card_omega0, ?_, omega_add_omega_card⟩
  rw [Ordinal.card_add_one, Ordinal.card_omega0]
  exact Cardinal.add_eq_left le_rfl Cardinal.one_le_aleph0

/-- The initial ordinal of a cardinal has that cardinality. -/
theorem card_initial (κ : Cardinal.{u}) : κ.ord.card = κ :=
  Cardinal.card_ord κ

/-- The initial ordinal of a cardinal is the least ordinal of that cardinality. -/
theorem initial_le_iff (κ : Cardinal.{u}) (α : Ordinal.{u}) : κ.ord ≤ α ↔ κ ≤ α.card :=
  Cardinal.ord_le

theorem initial_strictMono : StrictMono (Cardinal.ord : Cardinal.{u} → Ordinal.{u}) :=
  Cardinal.ord_strictMono

theorem initial_aleph0 : (ℵ₀ : Cardinal.{u}).ord = Ordinal.omega0 :=
  Cardinal.ord_aleph0

theorem isLimitOrd_initial {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : IsLimitOrd κ.ord :=
  (isLimitOrd_iff_isSuccLimit _).2 (Cardinal.isSuccLimit_ord hκ)

theorem not_isInitial_omega_add_one : ¬ Ordinal.IsInitial (Ordinal.omega0 + 1 : Ordinal.{u}) := by
  rw [Ordinal.isInitial_add_one]
  exact lt_irrefl _

theorem not_isInitial_omega_add_omega :
    ¬ Ordinal.IsInitial (Ordinal.omega0 + Ordinal.omega0 : Ordinal.{u}) := by
  intro h
  have heq : (Ordinal.omega0 + Ordinal.omega0 : Ordinal.{u}).card.ord =
      Ordinal.omega0 + Ordinal.omega0 := h
  rw [omega_add_omega_card, Cardinal.ord_aleph0] at heq
  obtain ⟨h1, h2⟩ := omega_lt_omega_add_one_lt_omega_add_omega.{u}
  exact (h1.trans h2).ne heq

/-- Von Neumann ordinals represent the ordering of ordinals by membership. -/
theorem toZFSet_mem_iff (α β : Ordinal.{u}) : α.toZFSet ∈ β.toZFSet ↔ α < β :=
  Ordinal.toZFSet_mem_toZFSet_iff

theorem toZFSet_succ (α : Ordinal.{u}) :
    (α + 1).toZFSet = insert α.toZFSet α.toZFSet :=
  Ordinal.toZFSet_add_one α

end ImOdLc
