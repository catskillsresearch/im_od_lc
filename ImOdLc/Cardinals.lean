module

public import ImOdLc.Ordinals
public import Mathlib.SetTheory.ZFC.VonNeumann
public import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# Cardinals, iterated power sets, and Cantor's theorem
-/

@[expose] public section

universe u v

open Cardinal

namespace ImOdLc

/-- Two types are equinumerous when there is a bijection between them. -/
def Equinumerous (α : Type u) (β : Type v) : Prop :=
  ∃ f : α → β, Function.Bijective f

theorem equinumerous_iff_card_eq (α β : Type u) : Equinumerous α β ↔ #α = #β := by
  rw [Cardinal.eq]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨Equiv.ofBijective f hf⟩
  · rintro ⟨e⟩
    exact ⟨e, e.bijective⟩

theorem equinumerous_refl (α : Type u) : Equinumerous α α :=
  ⟨id, Function.bijective_id⟩

theorem equinumerous_symm {α : Type u} {β : Type v} (h : Equinumerous α β) :
    Equinumerous β α := by
  obtain ⟨f, hf⟩ := h
  exact ⟨(Equiv.ofBijective f hf).symm, (Equiv.ofBijective f hf).symm.bijective⟩

theorem equinumerous_trans {α : Type u} {β : Type v} {γ : Type*} 
    (h₁ : Equinumerous α β) (h₂ : Equinumerous β γ) : Equinumerous α γ := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨g ∘ f, hg.comp hf⟩

/-- Cantor–Bernstein: mutual injections give a bijection. -/
theorem equinumerous_of_injections {α β : Type u} {f : α → β} {g : β → α}
    (hf : Function.Injective f) (hg : Function.Injective g) : Equinumerous α β :=
  (equinumerous_iff_card_eq α β).2 <|
    le_antisymm (Cardinal.mk_le_of_injective hf) (Cardinal.mk_le_of_injective hg)

/-- Two sets are equinumerous exactly when their ZFC cardinalities agree. -/
theorem zfset_equinumerous_iff_card_eq (x y : ZFSet.{u}) :
    Equinumerous x y ↔ x.card = y.card := by
  rw [equinumerous_iff_card_eq, ZFSet.cardinalMk_coe_sort, ZFSet.cardinalMk_coe_sort,
    Cardinal.lift_inj]

theorem aleph0_eq_card_nat : (ℵ₀ : Cardinal.{0}) = #ℕ :=
  Cardinal.mk_nat.symm

/-- Adding one element to the natural numbers gives a countably infinite set. -/
theorem card_nat_sum_unit : #(ℕ ⊕ Unit) = ℵ₀ := by
  rw [Cardinal.mk_sum, Cardinal.mk_nat, Cardinal.mk_unit]
  simp only [Cardinal.lift_aleph0, Cardinal.lift_one]
  exact Cardinal.add_one_of_aleph0_le le_rfl

/-- The even integers. -/
def evenIntegers : Set ℤ := {z | Even z}

/-- Multiplication by two is a bijection from the integers onto the even integers. -/
noncomputable def intEquivEvenIntegers : ℤ ≃ evenIntegers :=
  Equiv.ofBijective (fun z => ⟨2 * z, ⟨z, by omega⟩⟩) (by
    constructor
    · intro a b h
      have : 2 * a = 2 * b := congrArg Subtype.val h
      omega
    · rintro ⟨z, k, hk⟩
      exact ⟨k, Subtype.ext (by dsimp; omega)⟩)

theorem card_int : #ℤ = ℵ₀ :=
  Cardinal.mk_int

theorem card_evenIntegers : #evenIntegers = ℵ₀ :=
  (Cardinal.mk_congr intEquivEvenIntegers).symm.trans Cardinal.mk_int

theorem equinumerous_nat_evenIntegers : Equinumerous ℕ evenIntegers := by
  rw [equinumerous_iff_card_eq, Cardinal.mk_nat, card_evenIntegers]

/-- The even natural numbers. -/
theorem card_even_nat : #({n : ℕ | Even n} : Set ℕ) = ℵ₀ := by
  have e : ℕ ≃ {n : ℕ | Even n} :=
    Equiv.ofBijective (fun n => ⟨2 * n, ⟨n, by omega⟩⟩) (by
      constructor
      · intro a b h
        have : 2 * a = 2 * b := congrArg Subtype.val h
        omega
      · rintro ⟨n, k, hk⟩
        exact ⟨k, Subtype.ext (by dsimp; omega)⟩)
  rw [← Cardinal.mk_congr e, Cardinal.mk_nat]

theorem zfset_mk_ofNat (n : ℕ) :
    ZFSet.mk (PSet.ofNat n : PSet.{u}) = (n : Ordinal.{u}).toZFSet := by
  induction n with
  | zero => exact (Eq.refl _).trans Ordinal.toZFSet_zero.symm
  | succ n ih =>
    rw [Nat.cast_succ, Ordinal.toZFSet_add_one, ← ih]
    ext x
    rw [← ZFSet.mk_out x]
    simp only [PSet.ofNat, ZFSet.mk_mem_iff, PSet.mem_insert_iff, ZFSet.mem_insert_iff,
      ZFSet.eq]

/-- Mathlib's set of finite von Neumann ordinals agrees with the ordinal ω. -/
theorem toZFSet_omega0 : (Ordinal.omega0 : Ordinal.{u}).toZFSet = ZFSet.omega := by
  ext x
  rw [← ZFSet.mk_out x]
  constructor
  · intro hx
    obtain ⟨a, ha, he⟩ := Ordinal.mem_toZFSet_iff.1 hx
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
    rw [← he, ← zfset_mk_ofNat]
    exact ZFSet.mk_mem_iff.2 ⟨⟨n⟩, PSet.Equiv.refl _⟩
  · intro hx
    obtain ⟨n, hn⟩ := ZFSet.mk_mem_iff.1 hx
    have he : ZFSet.mk x.out = (n.down : Ordinal.{u}).toZFSet := by
      rw [← zfset_mk_ofNat]
      exact ZFSet.sound hn
    rw [he]
    exact Ordinal.toZFSet_mem_toZFSet_iff.2 (Ordinal.natCast_lt_omega0 _)

theorem card_zfset_omega : (ZFSet.omega : ZFSet.{u}).card = ℵ₀ := by
  rw [← toZFSet_omega0, Ordinal.card_toZFSet, Ordinal.card_omega0]

/-- Iterated power sets starting from the empty set. -/
def iterPowerset : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => ZFSet.powerset (iterPowerset n)

/-- The numerical tower of cardinalities of the iterated power sets of the empty set. -/
def powerTower : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ powerTower n

@[simp]
theorem iterPowerset_zero : (iterPowerset 0 : ZFSet.{u}) = ∅ := rfl

@[simp]
theorem iterPowerset_succ (n : ℕ) :
    (iterPowerset (n + 1) : ZFSet.{u}) = ZFSet.powerset (iterPowerset n) := rfl

theorem powerset_empty : ZFSet.powerset (∅ : ZFSet.{u}) = {∅} := by
  ext x
  simp only [ZFSet.mem_powerset, ZFSet.mem_singleton]
  exact ⟨fun h => le_antisymm h (ZFSet.empty_subset x), fun h => h ▸ le_rfl⟩

theorem iterPowerset_one : (iterPowerset 1 : ZFSet.{u}) = {∅} :=
  powerset_empty

theorem iterPowerset_two : (iterPowerset 2 : ZFSet.{u}) = {∅, {∅}} := by
  change ZFSet.powerset (iterPowerset 1) = _
  rw [iterPowerset_one]
  ext x
  simp only [ZFSet.mem_powerset, ZFSet.mem_pair]
  constructor
  · intro hx
    by_cases h : (∅ : ZFSet.{u}) ∈ x
    · right
      ext y
      simp only [ZFSet.mem_singleton]
      constructor
      · intro hy
        exact ZFSet.mem_singleton.1 (hx hy)
      · rintro rfl
        exact h
    · left
      ext y
      simp only [ZFSet.notMem_empty, iff_false]
      intro hy
      have : y = ∅ := ZFSet.mem_singleton.1 (hx hy)
      exact h (this ▸ hy)
  · rintro (rfl | rfl) y hy
    · exact (ZFSet.notMem_empty y hy).elim
    · rw [ZFSet.mem_singleton.1 hy]
      exact ZFSet.mem_singleton.2 rfl

theorem card_iterPowerset (n : ℕ) : (iterPowerset n : ZFSet.{u}).card = powerTower n := by
  induction n with
  | zero => simp [powerTower]
  | succ n ih => simp [powerTower, ih]

theorem iterPowerset_eq_vonNeumann (n : ℕ) :
    (iterPowerset n : ZFSet.{u}) = ZFSet.vonNeumann n := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterPowerset_succ, ih, Nat.cast_succ, ZFSet.vonNeumann_add_one]

theorem card_iterPowerset_values :
    (iterPowerset 0 : ZFSet.{u}).card = 0 ∧
    (iterPowerset 1 : ZFSet.{u}).card = 1 ∧
    (iterPowerset 2 : ZFSet.{u}).card = 2 ∧
    (iterPowerset 3 : ZFSet.{u}).card = 4 ∧
    (iterPowerset 4 : ZFSet.{u}).card = 16 := by
  simp only [card_iterPowerset]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Cantor's theorem for cardinals. -/
theorem cantor (κ : Cardinal.{u}) : κ < 2 ^ κ :=
  Cardinal.cantor κ

theorem card_zfset_powerset (x : ZFSet.{u}) : (ZFSet.powerset x).card = 2 ^ x.card :=
  ZFSet.card_powerset x

/-- Cantor's theorem for ZFC sets. -/
theorem zfset_cantor (x : ZFSet.{u}) : x.card < (ZFSet.powerset x).card := by
  rw [ZFSet.card_powerset]
  exact Cardinal.cantor _

/-- No function from a type to its power set is surjective. -/
theorem no_surjection_to_powerset (α : Type u) (f : α → Set α) : ¬ Function.Surjective f :=
  Function.cantor_surjective f

theorem card_iterPowerset_strictMono :
    StrictMono (fun n : ℕ => (iterPowerset n : ZFSet.{u}).card) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact zfset_cantor (iterPowerset n)

end ImOdLc
