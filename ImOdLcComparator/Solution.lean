module

public import ImOdLc.CumulativeHierarchy
public import ImOdLc.LargeCardinals
public import ImOdLc.StronglyCompactLogic
public import ImOdLc.InnerModels
public import ImOdLc.MacIverCondensation
public import ImOdLc.ConstructibleOrder
public import ImOdLc.MacIverGCH
public import ImOdLc.HODModel
public import ImOdLc.Mostowski
public import ImOdLc.ScottTheorem
public import ImOdLc.ExactingTheorem
public import ImOdLc.Berkeley.Theorem311
public import ImOdLc.UltimateLResults

@[expose] public section

universe u v

namespace ImOdLc

theorem im_od_lc_main_results :
    ModelsZermelo (V (Ordinal.omega0 + Ordinal.omega0) : ZFSet.{u}) ∧
    (∀ {κ : Cardinal.{u}}, IsStronglyInaccessible κ → ModelsZFC (V κ.ord : ZFSet.{u})) ∧
    (∀ {κ : Cardinal.{u}}, IsMeasurable κ → IsStronglyInaccessible κ) ∧
    (∀ {κ : Cardinal.{u}}, IsStronglyCompact κ ↔ Cardinal.aleph0 < κ ∧ LkkCompact κ) ∧
    ModelsZFClass (L : ZFClass.{u}) ∧
    (∀ {lam : Ordinal.{u}}, IsLimitOrd lam → ∀ {X : ZFSet.{u}}, IsElementarySubstructure X (Lstage lam) → (∃ x, x ∈ X) → ∃ β ≤ lam, collapseOf X = Lstage β) ∧
    ModelsZFCClass (L : ZFClass.{u}) ∧
    (VEqualsL.{u} → GCH.{u}) ∧
    (VEqualsL.{u} → (Cardinal.continuum : Cardinal.{u}) = Cardinal.aleph 1) ∧
    ModelsZFCClass (HOD : ZFClass.{u}) ∧
    ((L : ZFClass.{u}) ⊆ HOD) ∧
    (∀ {α : Type v} [Small.{u} α] {r : α → α → Prop}, WellFounded r → IsExtensional r → ∃! M : ZFSet.{u}, M.IsTransitive ∧ ∃ f : α → ZFSet.{u}, Function.Injective f ∧ (∀ z, z ∈ M ↔ ∃ x, f x = z) ∧ (∀ x y, f y ∈ f x ↔ r y x)) ∧
    ((∃ κ : Cardinal.{u}, IsMeasurable κ) → ¬ VEqualsL.{u}) ∧
    ExactingImpliesNotHOD.{u} ∧
    (∀ {V : Type u} [SetModel.L.Structure V] [SetModel.IsZFC V] [Countable V] {N : V → Prop}, ImOdLc.Berkeley.TBD N → ImOdLc.Berkeley.ClassOfExt V → ∃ (W : Type u) (_ : SetModel.L.Structure W) (_ : Countable W) (_ : SetModel.IsZFC W), (∃ δ : W, SetModel.IsExtendible δ) ∧ ¬ Woodin2019.HODHypothesis W) ∧
    (∀ {V : Type u} [SetModel.L.Structure V] [SetModel.IsZFC V] [Countable V] {N : V → Prop}, ImOdLc.Berkeley.TBD N → ImOdLc.Berkeley.ClassOfExt V → ¬ Woodin2019.HODConjecture.{u}) ∧
    (∀ {V : Type u} [SetModel.L.Structure V] [Countable V] [SetModel.IsZFC V], Woodin2019.IsUltimateL V → ¬ ∃ δ : V, SetModel.IsSupercompact δ) ∧
    ((∃ (W : Type u) (_ : SetModel.L.Structure W) (_ : Countable W) (_ : SetModel.IsZFC W), ∃ κ : W, SetModel.IsExtendible κ) → ¬ Woodin2019.UltimateLConjecture.{u}) :=
  ⟨V_omega_add_omega_modelsZermelo,
   fun {_} h => h.modelsZFC,
   fun {_} h => h.isStronglyInaccessible,
   fun {_} => isStronglyCompact_iff_lkkCompact,
   L_modelsZF,
   fun {_} hlim {_} hX hne => condensation_of_limit hlim hX hne,
   L_modelsZFC,
   gch_of_VEqualsL,
   continuum_eq_aleph_one_of_VEqualsL,
   HOD_modelsZFC,
   L_subset_HOD,
   fun {_} _ {_} hwf hext => mostowski_collapse hwf hext,
   scott_1961,
   exactingImpliesNotHOD,
   fun {_} _ _ _ {_} T hpc => ImOdLc.Berkeley.theorem_3_11 T hpc,
   fun {_} _ _ _ {_} T hpc => ImOdLc.Berkeley.hodConjecture_fails T hpc,
   fun {_} _ _ _ hU => corollary_3_8 hU,
   fun hcon => corollary_3_9 hcon⟩

end ImOdLc
