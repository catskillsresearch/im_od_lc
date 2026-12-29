module

public import ImOdLc.StronglyCompactLogic
public import ImOdLc.CriticalSequence
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Ordinal.Univ

/-!
# Worked examples: large cardinals and `L_{κ,κ}`

Sanity checks for the large-cardinal predicates, the universe cardinal as an
inaccessible, and a concrete `L_{κ,κ}` sentence.
-/

@[expose] public section

universe u

open Order Cardinal Filter FirstOrder FirstOrder.Language

namespace ImOdLc

/-! ## 4. Inaccessible cardinals and `V_κ` -/

/-- `ℵ₀` is not strongly inaccessible, since it is not uncountable. -/
theorem not_isStronglyInaccessible_aleph0 : ¬ IsStronglyInaccessible (ℵ₀ : Cardinal.{u}) :=
  fun h => lt_irrefl _ h.aleph0_lt

/-- `ℵ₁` is not strongly inaccessible, since `2 ^ ℵ₀ ≥ ℵ₁`. -/
theorem not_isStronglyInaccessible_aleph_one :
    ¬ IsStronglyInaccessible (ℵ₁ : Cardinal.{u}) := by
  intro h
  have hpow : (2 : Cardinal.{u}) ^ ℵ₀ < ℵ₁ := h.strongLimit ℵ₀ aleph0_lt_aleph_one
  have hle : (ℵ₁ : Cardinal.{u}) ≤ 2 ^ ℵ₀ := by
    rw [two_power_aleph0]
    exact aleph_one_le_continuum
  exact (not_le_of_gt hpow) hle

/-- The cardinality of a lower universe is strongly inaccessible in the next universe. -/
theorem univ_isStronglyInaccessible :
    IsStronglyInaccessible (univ.{u, u + 1}) :=
  (isStronglyInaccessible_iff _).2 IsInaccessible.univ

/-- `V_κ` models ZFC when `κ` is the inaccessible cardinality of a lower universe. -/
theorem V_univ_modelsZFC :
    ModelsZFC (V (univ.{u, u + 1}).ord : ZFSet.{u + 1}) :=
  univ_isStronglyInaccessible.modelsZFC

/-! ## 5. Mahlo cardinals -/

/-- `ℵ₀` is not Mahlo, since it is not strongly inaccessible. -/
theorem not_isMahlo_aleph0 : ¬ IsMahlo (ℵ₀ : Cardinal.{u}) :=
  fun h => not_isStronglyInaccessible_aleph0 h.inaccessible

/-- `ℵ₁` is not Mahlo, since it is not strongly inaccessible. -/
theorem not_isMahlo_aleph_one : ¬ IsMahlo (ℵ₁ : Cardinal.{u}) :=
  fun h => not_isStronglyInaccessible_aleph_one h.inaccessible

/-! ## 6. Measurable and strongly compact cardinals -/

/-- `ℵ₀` is not measurable, since it is not uncountable. -/
theorem not_isMeasurable_aleph0 : ¬ IsMeasurable (ℵ₀ : Cardinal.{u}) :=
  fun h => lt_irrefl _ h.aleph0_lt

/-- `ℵ₁` is not measurable, since it is a successor cardinal. -/
theorem not_isMeasurable_aleph_one : ¬ IsMeasurable (ℵ₁ : Cardinal.{u}) := by
  rw [← succ_aleph0]
  exact not_isMeasurable_succ ℵ₀

/-- Every strongly compact cardinal is measurable. -/
theorem IsStronglyCompact.isMeasurable {κ : Cardinal.{u}} (h : IsStronglyCompact κ) :
    IsMeasurable κ :=
  h.isMeasurable_of_regular h.regular.cof_ord

/-- `ℵ₀` is not strongly compact, since it is not uncountable. -/
theorem not_isStronglyCompact_aleph0 : ¬ IsStronglyCompact (ℵ₀ : Cardinal.{u}) :=
  fun h => lt_irrefl _ h.aleph0_lt

/-- `ℵ₁` is not strongly compact, since it is not measurable. -/
theorem not_isStronglyCompact_aleph_one : ¬ IsStronglyCompact (ℵ₁ : Cardinal.{u}) :=
  fun h => not_isMeasurable_aleph_one h.isMeasurable

/-! ## 7. `L_{κ,κ}` compactness -/

/-- The `L_{κ,κ}` sentence `¬ ⊥`. -/
def lkkTruth (L : Language.{u, u}) (κ : Cardinal.{u}) : LkkFormula L κ :=
  LkkFormula.not .falsum

/-- `¬ ⊥` is an `L_{κ,κ}` sentence. -/
theorem isLkkSentence_lkkTruth (L : Language.{u, u}) (κ : Cardinal.{u}) :
    IsLkkSentence (lkkTruth L κ) := by
  simp [IsLkkSentence, lkkTruth, LkkFormula.not, freeVars]

/-- `¬ ⊥` holds in the one-point model of any language. -/
theorem realize_lkkTruth (L : Language.{u, u}) (κ : Cardinal.{u}) :
    RealizeSentence (M := (punitModel L).Dom) (lkkTruth L κ) := by
  simp [lkkTruth, RealizeSentence]

/-- The singleton theory `{¬ ⊥}` is satisfiable. -/
theorem satisfiable_lkkTruth (L : Language.{u, u}) (κ : Cardinal.{u}) :
    Satisfiable ({lkkTruth L κ} : Set (LkkFormula L κ)) :=
  ⟨punitModel L, fun φ hφ => by
    rw [Set.mem_singleton_iff.1 hφ]
    exact realize_lkkTruth L κ⟩

/-- `L_{ℵ₁,ℵ₁}` is not compact, since `ℵ₁` is not strongly compact. -/
theorem not_lkkCompact_aleph_one : ¬ LkkCompact (ℵ₁ : Cardinal.{u}) := by
  intro h
  exact not_isStronglyCompact_aleph_one
    ((isStronglyCompact_iff_lkkCompact).2 ⟨aleph0_lt_aleph_one, h⟩)

/-! ## 8. Supercompact, exacting, and extendible cardinals -/

/-- `ℵ₀` is not supercompact, since it is not uncountable. -/
theorem not_isSupercompact_aleph0 : ¬ IsSupercompact (ℵ₀ : Cardinal.{u}) :=
  fun h => lt_irrefl _ h.aleph0_lt

/-- `ℵ₁` is not supercompact, since it is not measurable. -/
theorem not_isSupercompact_aleph_one : ¬ IsSupercompact (ℵ₁ : Cardinal.{u}) :=
  fun h => not_isMeasurable_aleph_one h.isMeasurable

/-- `ℵ₀` is not exacting, since an exacting cardinal lies strictly above `ω`. -/
theorem not_isExacting_aleph0 : ¬ IsExacting (ℵ₀ : Cardinal.{u}) := by
  intro h
  have := h.cofinality.2.1
  rw [ord_aleph0] at this
  exact lt_irrefl _ this

/-- `ℵ₁` is not exacting, since an exacting cardinal has countable cofinality. -/
theorem not_isExacting_aleph_one : ¬ IsExacting (ℵ₁ : Cardinal.{u}) := by
  intro h
  have hcof := h.cofinality.2.2
  have hreg : (ℵ₁ : Cardinal.{u}).ord.cof = ℵ₁ := isRegular_aleph_one.cof_ord
  rw [hreg] at hcof
  exact aleph0_lt_aleph_one.ne hcof.symm

/-- `ℵ₀` is not extendible, since it is not uncountable. -/
theorem not_isExtendible_aleph0 : ¬ IsExtendible (ℵ₀ : Cardinal.{u}) :=
  fun h => lt_irrefl _ h.aleph0_lt

end ImOdLc
