module

public import ImOdLc.MacIverCondensation
public import ImOdLc.HODModel
public import ImOdLc.ConstructibleOrder
public import ImOdLc.Ultrapower
public import ImOdLc.Scott1961
public import Mathlib.Order.Filter.CountableInter

/-!
# Worked examples: constructibility, definability, collapse, and ultrapowers

Concrete stages of `L`, ordinal definability, condensation at `ω`, a computed
Mostowski collapse, and a principal-ultrafilter ultrapower.
-/

@[expose] public section

universe u

open Order Cardinal Filter FirstOrder FirstOrder.Language

namespace ImOdLc

/-! ## 9. First-order definability and `L` -/

/-- The first successor stage of `L` is `{∅}`. -/
theorem Lstage_one_eq : (Lstage 1 : ZFSet.{u}) = {∅} := by
  have hV : (Lstage ((1 : ℕ) : Ordinal.{u}) : ZFSet.{u}) =
      V ((1 : ℕ) : Ordinal.{u}) := (V_nat_eq_Lstage 1).symm
  rw [show (1 : Ordinal.{u}) = ((1 : ℕ) : Ordinal.{u}) by simp, hV,
    show ((1 : ℕ) : Ordinal.{u}) = 0 + 1 by simp, V_add_one, V_zero]
  exact powerset_empty

/-- The second successor stage of `L` is `{∅, {∅}}`. -/
theorem Lstage_two_eq : (Lstage 2 : ZFSet.{u}) = {∅, {∅}} := by
  have hV : (Lstage ((2 : ℕ) : Ordinal.{u}) : ZFSet.{u}) =
      V ((2 : ℕ) : Ordinal.{u}) := (V_nat_eq_Lstage 2).symm
  rw [show (2 : Ordinal.{u}) = ((2 : ℕ) : Ordinal.{u}) by simp, hV]
  change ZFSet.vonNeumann ((2 : ℕ) : Ordinal.{u}) = {∅, {∅}}
  rw [← iterPowerset_eq_vonNeumann]
  exact iterPowerset_two

/-- Over `L_1`, the formula `x = x` defines the whole stage `{∅}`. -/
theorem definableSubset_true_Lstage_one :
    definableSubset (Lstage 1) (⊤ : SetFormula (Option (Fin 0))) Fin.elim0 =
      ({∅} : ZFSet.{u}) := by
  ext x
  constructor
  · intro hx
    have hxM : x ∈ (Lstage 1 : ZFSet.{u}) := (ZFSet.mem_sep.1 hx).1
    rwa [Lstage_one_eq] at hxM
  · intro hx
    have hx' : x ∈ (Lstage 1 : ZFSet.{u}) := by rwa [Lstage_one_eq]
    exact (mem_definableSubset (Lstage 1) ⊤ Fin.elim0 ⟨x, hx'⟩).2 (by simp [Satisfies])

/-- Over `L_1`, the formula `x ≠ x` defines the empty set. -/
theorem definableSubset_false_Lstage_one :
    definableSubset (Lstage 1) (⊥ : SetFormula (Option (Fin 0))) Fin.elim0 =
      (∅ : ZFSet.{u}) := by
  ext x
  constructor
  · intro hx
    have hxM : x ∈ (Lstage 1 : ZFSet.{u}) := (ZFSet.mem_sep.1 hx).1
    have := (mem_definableSubset (Lstage 1) ⊥ Fin.elim0 ⟨x, hxM⟩).1 hx
    simp [Satisfies] at this
  · intro hx
    exact (ZFSet.notMem_empty x hx).elim

/-! ## 10. `L` models ZF -/

/-- The empty set, `ω`, and `{ω}` all belong to `L`. -/
theorem empty_omega_singleton_omega_mem_L :
    (∅ : ZFSet.{u}) ∈ L ∧ (ZFSet.omega : ZFSet.{u}) ∈ L ∧
      ({ZFSet.omega} : ZFSet.{u}) ∈ L :=
  ⟨L_empty, L_infinity.1, L_singleton L_infinity.1⟩

/-- Pairing in `L` produces `{∅, ω}`. -/
theorem pair_empty_omega_mem_L : ({∅, ZFSet.omega} : ZFSet.{u}) ∈ L :=
  L_modelsZF.pairing _ L_empty _ L_infinity.1

/-! ## 11. Absoluteness and condensation -/

/-- Condensation at the limit ordinal `ω`: the collapse of `L_ω` is some `L_β` with `β ≤ ω`. -/
theorem condensation_of_limit_omega :
    ∃ β ≤ Ordinal.omega0.{u},
      collapseOf (Lstage Ordinal.omega0.{u}) = Lstage β :=
  condensation_of_limit isLimitOrd_omega
    (isElementarySubstructure_refl _)
    ⟨∅, empty_mem_Lstage_of_ne_zero Ordinal.omega0_pos.ne'⟩

/-- The collapse of `L_ω` is exactly `L_ω`. -/
theorem condensation_of_limit_omega_eq :
    collapseOf (Lstage Ordinal.omega0.{u}) = Lstage Ordinal.omega0.{u} :=
  collapseOf_eq_self (Lstage_transitive _)

/-! ## 12. Well-ordering of `L` and choice -/

/-- The empty set has constructible rank `0`. -/
theorem constructibleRank_empty : constructibleRank (∅ : ZFSet.{u}) = 0 := by
  have hmem : (∅ : ZFSet.{u}) ∈ Lstage (0 + 1) := by
    rw [Lstage_add_one, Lstage_zero]
    exact empty_mem_Def _
  exact le_antisymm (constructibleRank_le hmem) bot_le

/-- `{∅}` has constructible rank `1`. -/
theorem constructibleRank_singleton_empty :
    constructibleRank ({∅} : ZFSet.{u}) = 1 := by
  have hmem : ({∅} : ZFSet.{u}) ∈ Lstage (1 + 1) := by
    rw [← Lstage_one_eq]
    exact Lstage_mem_succ 1
  have hle : constructibleRank ({∅} : ZFSet.{u}) ≤ 1 := constructibleRank_le hmem
  have hnmem : ({∅} : ZFSet.{u}) ∉ Lstage 1 := by
    rw [Lstage_one_eq]
    intro h
    have heq : ({∅} : ZFSet.{u}) = ∅ := ZFSet.mem_singleton.1 h
    have hin : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) :=
      ZFSet.mem_singleton.2 (rfl : (∅ : ZFSet.{u}) = ∅)
    rw [heq] at hin
    exact ZFSet.notMem_empty _ hin
  have hnot : ¬ constructibleRank ({∅} : ZFSet.{u}) < 1 := by
    intro hlt
    have hL : ({∅} : ZFSet.{u}) ∈ L := ⟨1 + 1, hmem⟩
    exact hnmem ((mem_Lstage_iff_constructibleRank).2 ⟨hL, hlt⟩)
  exact le_antisymm hle (not_lt.1 hnot)

/-- In the canonical well-ordering of `L`, `∅` precedes `{∅}`. -/
theorem LOrder_empty_singleton_empty : LOrder (∅ : ZFSet.{u}) {∅} := by
  have h0 : (∅ : ZFSet.{u}) ∈ L := L_empty
  have h1 : ({∅} : ZFSet.{u}) ∈ L := L_singleton L_empty
  refine (LOrder_iff h0 h1).2 (Or.inl ?_)
  rw [constructibleRank_empty, constructibleRank_singleton_empty]
  exact zero_lt_one

/-- Choice in `L` produces a choice function on `{{∅}}` that lies in `L`. -/
theorem L_choice_singleton_singleton_empty :
    ∃ f ∈ (L : ZFClass.{u}), IsChoiceFunction ({{∅}} : ZFSet.{u}) f :=
  L_choice (L_singleton (L_singleton L_empty))

/-! ## 14. Reflection, OD, and HOD -/

/-- Above `0` there is a limit stage of `V` reflecting the empty list of formulas. -/
theorem V_reflection_empty_above_zero :
    ∃ lam : Ordinal.{u}, 0 < lam ∧ IsLimitOrd lam := by
  obtain ⟨lam, hlam, hlim, _⟩ := V_reflection (∅ : Finset ReflFormula) 0
  exact ⟨lam, hlam, hlim⟩

/-- `ω` is ordinal definable. -/
theorem omega_mem_OD : (ZFSet.omega : ZFSet.{u}) ∈ OD := by
  rw [← toZFSet_omega0]
  exact ordinal_mem_OD _

/-- `{ω}` is hereditarily ordinal definable. -/
theorem singleton_omega_mem_HOD : ({ZFSet.omega} : ZFSet.{u}) ∈ HOD := by
  simpa using HOD_pair HOD_infinity.1 HOD_infinity.1

/-! ## 15. Well-ordering of OD, and HOD models ZFC -/

/-- `∅` and `{∅}` are distinct members of OD, so one precedes the other in `ODOrder`. -/
theorem odOrder_empty_singleton_empty :
    ODOrder (∅ : ZFSet.{u}) {∅} ∨ ODOrder ({∅} : ZFSet.{u}) ∅ := by
  have h0 : (∅ : ZFSet.{u}) ∈ OD := empty_mem_OD
  have h1 : ({∅} : ZFSet.{u}) ∈ OD := by
    have : (Lstage 1 : ZFSet.{u}) ∈ HOD := Lstage_one_mem_HOD
    rw [Lstage_one_eq] at this
    exact HOD_subset_OD this
  have hne : (∅ : ZFSet.{u}) ≠ {∅} := by
    intro h
    have hin : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) :=
      ZFSet.mem_singleton.2 (rfl : (∅ : ZFSet.{u}) = ∅)
    rw [← h] at hin
    exact ZFSet.notMem_empty _ hin
  have := ODOrder_isWellOrder.trichotomous (a := ⟨∅, h0⟩) (b := ⟨{∅}, h1⟩)
  by_contra h
  push Not at h
  exact hne (congrArg Subtype.val (this h.1 h.2))

/-- The empty set, as a member of HOD, has a choice function that itself lies in HOD. -/
theorem HOD_choice_empty :
    ∃ f ∈ (HOD : ZFClass.{u}), IsChoiceFunction (∅ : ZFSet.{u}) f :=
  HOD_modelsZFC.choice _ empty_mem_HOD

/-! ## 16. `L ⊆ HOD` -/

/-- The constructible sets `∅`, `ω`, and `{∅}` all belong to HOD. -/
theorem empty_omega_singleton_empty_mem_HOD_of_L :
    (∅ : ZFSet.{u}) ∈ HOD ∧ (ZFSet.omega : ZFSet.{u}) ∈ HOD ∧
      ({∅} : ZFSet.{u}) ∈ HOD :=
  ⟨L_subset_HOD L_empty, L_subset_HOD L_infinity.1,
    L_subset_HOD (L_singleton L_empty)⟩

/-! ## 17. Mostowski collapse -/

/-- The set `{{∅}}` is not transitive. -/
theorem not_transitive_singleton_singleton_empty :
    ¬ ({{∅}} : ZFSet.{u}).IsTransitive := by
  intro h
  have hmem : ({∅} : ZFSet.{u}) ∈ ({{∅}} : ZFSet.{u}) := ZFSet.mem_singleton.2 rfl
  have : (∅ : ZFSet.{u}) ∈ ({{∅}} : ZFSet.{u}) :=
    h _ hmem (ZFSet.mem_singleton.2 rfl)
  have heq : (∅ : ZFSet.{u}) = {∅} := ZFSet.mem_singleton.1 this
  have hin : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) :=
    ZFSet.mem_singleton.2 (rfl : (∅ : ZFSet.{u}) = ∅)
  rw [← heq] at hin
  exact ZFSet.notMem_empty _ hin

/-- The Mostowski collapse of `{{∅}}` is `{∅}`. -/
theorem collapseOf_singleton_singleton_empty :
    collapseOf ({{∅}} : ZFSet.{u}) = {∅} := by
  let X : ZFSet.{u} := {{∅}}
  have huniq : ∀ x : ↥X, x.1 = {∅} := fun x => ZFSet.mem_singleton.1 x.2
  have hnone : ∀ x y : ↥X, ¬ y.1 ∈ x.1 := by
    intro x y hy
    have hx : x.1 = {∅} := huniq x
    have hy' : y.1 = {∅} := huniq y
    rw [hx, hy'] at hy
    have heq : ({∅} : ZFSet.{u}) = ∅ := ZFSet.mem_singleton.1 hy
    have hin : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) :=
      ZFSet.mem_singleton.2 (rfl : (∅ : ZFSet.{u}) = ∅)
    rw [heq] at hin
    exact ZFSet.notMem_empty _ hin
  have hcol : ∀ x : ↥X, mostowski (setMem_wf X) x = ∅ := by
    intro x
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, _⟩ := (mem_mostowski _).1 hz
      exact (hnone x y hy).elim
    · intro hz
      exact (ZFSet.notMem_empty z hz).elim
  ext z
  rw [collapseOf, mem_mostowskiImage, ZFSet.mem_singleton]
  constructor
  · rintro ⟨x, rfl⟩
    exact hcol x
  · intro hz
    refine ⟨⟨{∅}, ZFSet.mem_singleton.2 rfl⟩, ?_⟩
    rw [hcol, hz]

/-! ## 18. Ultrapowers, Łoś, and the induced embedding -/

/-- In a principal ultrapower, two functions agree almost everywhere iff they agree at the point. -/
theorem principal_mk_eq_mk {M : ZFSet.{u}} {ι : Type u} (a : ι) {f g : ι → M} :
    Ultrapower.mk (U := pure a) f = Ultrapower.mk g ↔ f a = g a := by
  rw [Ultrapower.mk_eq_mk, Ultrafilter.mem_pure]
  rfl

/-- Every class in a principal ultrapower is the class of a constant function. -/
theorem principal_eq_const {M : ZFSet.{u}} {ι : Type u} (a : ι)
    (x : Ultrapower M (pure a)) :
    x = Ultrapower.const (Ultrapower.rep x a) := by
  refine Eq.trans (Ultrapower.mk_rep x).symm ?_
  exact (principal_mk_eq_mk a).2 rfl

/-- Principal ultrafilters are countably complete. -/
theorem principal_complete_aleph_one {ι : Type u} (a : ι) :
    IsCompleteFilter ℵ₁ ((pure a : Ultrafilter ι) : Filter ι) := by
  have : CountableInterFilter ((pure a : Ultrafilter ι) : Filter ι) := by
    rw [Ultrafilter.coe_pure, ← Filter.principal_singleton]
    infer_instance
  exact CountableInterFilter.toCardinalInterFilter _

/-- The collapse of a principal ultrapower of a transitive set recovers the original elements. -/
theorem principal_collapse_const {M : ZFSet.{u}} (hM : M.IsTransitive) {ι : Type u}
    (a : ι) (x : M) :
    Ultrapower.collapse (M := M) (U := pure a) (principal_complete_aleph_one a)
      (Ultrapower.const x) = x.1 := by
  let U : Ultrafilter ι := pure a
  let hc := principal_complete_aleph_one a
  let e : Ultrapower M U → ZFSet.{u} := fun y => (Ultrapower.rep y a).1
  have he : e = Ultrapower.collapse (M := M) hc := by
    apply mostowski_unique (Ultrapower.wellFounded hc)
    intro y z
    constructor
    · intro hz
      let w : M := ⟨z, hM _ (Ultrapower.rep y a).2 hz⟩
      refine ⟨Ultrapower.const w, ?_, ?_⟩
      · rw [← Ultrapower.mk_rep y, Ultrapower.const, Ultrapower.mem_mk, Ultrafilter.mem_pure]
        exact hz
      · change (Ultrapower.rep (Ultrapower.const w) a).1 = z
        have : Ultrapower.rep (Ultrapower.const w) a = w :=
          (principal_mk_eq_mk a).1 (Ultrapower.mk_rep _)
        exact congrArg Subtype.val this
    · rintro ⟨w, hw, rfl⟩
      have hw' : (Ultrapower.rep w a).1 ∈ (Ultrapower.rep y a).1 := by
        rw [← Ultrapower.mk_rep w, ← Ultrapower.mk_rep y, Ultrapower.mem_mk,
          Ultrafilter.mem_pure] at hw
        exact hw
      exact hw'
  have hx : Ultrapower.rep (Ultrapower.const (U := U) x) a = x :=
    (principal_mk_eq_mk a).1 (Ultrapower.mk_rep _)
  change Ultrapower.collapse hc (Ultrapower.const x) = x.1
  rw [← he]
  exact congrArg Subtype.val hx

/-! ## 19. Scott 1961 -/

/-- Finite stages of `V` and `L` agree, so a failure of `V = L` is not visible below `ω`. -/
theorem locallyConstructible_nat (n : ℕ) :
    LocallyConstructible ((n : Ordinal.{u})) :=
  V_nat_eq_Lstage n

end ImOdLc
