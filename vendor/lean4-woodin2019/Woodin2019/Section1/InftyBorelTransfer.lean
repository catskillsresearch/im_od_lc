module

public import Woodin2019.Section1.InftyBorelRealExtensions
public import Woodin2019.Section6.ClassTransfer
public import SetModel.Determinacy.CodingLemma
public import SetModel.SetTheory.ModelsOfZFC

/-!
# Countable elementary submodels and inner models (Section 1.6)

Generic filters exist over countable models. A first-order statement about sets and about an inner
model `N` holds in `V` if it holds in the countable elementary submodels of `V`. The inner model is
given by a formula and a parameter (`inCls θ`).

* `ib_exists_countable`: countable elementary submodels of models of ZF.
* `isInnerModel_inCls`: the formula that defines an inner model in `V` defines an inner model in the
  elementary submodels.
* `UP.isStrongSimClosed`: strong closure is a first-order property of the parameter.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- Finitely many elements of a model of ZF belong to a countable elementary submodel. -/
theorem ib_exists_countable (c : Fin n → V) :
    ∃ (S : Type u) (_ : L.Structure S) (_ : Countable S) (_ : IsZF S) (e : S ↪ₑ[L] V)
      (d : Fin n → S), ∀ i, e (d i) = c i := by
  have hV : Infinite V := infinite_of_isZF
  obtain ⟨S, hS, hcard⟩ := Language.exists_elementarySubstructure_card_eq L (Set.range c)
    (Cardinal.aleph0.{0}) le_rfl (by simp)
    (by simpa using card_L_le) (by simp)
  have hSc : Countable S := Cardinal.mk_le_aleph0_iff.1 (by simpa using hcard.le)
  have hSZ : IsZF S := by
    have : V ⊨ ZF := models_ZF
    have h2 : S ⊨ ZF := inferInstance
    infer_instance
  exact ⟨S, inferInstance, hSc, hSZ, S.subtype, fun i => ⟨c i, hS ⟨i, rfl⟩⟩, fun _ => rfl⟩

omit [IsZF V] in
/-- Truth of a sentence in a class. -/
theorem ib_sentence_iff {N : V → Prop} (φ : L.Sentence) :
    classSub N ⊨ φ ↔ RC N φ (default : Fin 0 → V) := by
  have h := rC_iff (N := N) φ default
  rw [show (fun i => ((default : Fin 0 → classSub N) i : V)) = default from
    funext fun i => i.elim0] at h
  rw [h, Sentence.Realize, Formula.Realize]
  exact iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))

theorem ib_dp_inCls (θ : L.BoundedFormula Empty 2) (p : V) :
    DP fun c : Fin 1 → V => inCls θ ⟨V⟩ p (c 0) :=
  (UP.dp (P := fun A (c : Fin 2 → A) => inCls θ A (c 0) (c 1)) (by prove_up) ⟨V⟩).subst
    (t := ![fun _ => p, fun c => c 0]) fun i => by
      fin_cases i <;> [exact .const _; exact .var _]

/-- The formula that defines an inner model in `V` from the parameter `e(p)` defines an inner model
from `p` in the elementary submodel. -/
theorem isInnerModel_inCls {S : Type u} [L.Structure S] [IsZF S] (e : S ↪ₑ[L] V)
    {θ : L.BoundedFormula Empty 2} {p : S} (h : IsInnerModel (inCls θ ⟨V⟩ (e p))) :
    IsInnerModel (inCls θ ⟨S⟩ p) := by
  refine ⟨ib_dp_inCls θ p, ?_, ?_, ?_⟩
  · exact (UP.map_iff (P := fun A (c : Fin 1 → A) => ∀ x y : A, inCls θ A (c 0) x → y ∈ x →
      inCls θ A (c 0) y) (by prove_up) e ![p]).1 h.trans
  · exact (UP.map_iff (P := fun A (c : Fin 1 → A) => ∀ α : A, IsOrd α → inCls θ A (c 0) α)
      (by prove_up) e ![p]).1 h.ord
  · have := h.zfc
    have h1 : classSub (inCls θ ⟨V⟩ (e p)) ⊨ ZFC := models_ZFC
    have h2 : classSub (inCls θ ⟨S⟩ p) ⊨ ZFC := by
      refine (Theory.model_iff _).2 fun φ hφ => ?_
      have h3 := (ib_sentence_iff φ).1 ((Theory.model_iff _).1 h1 φ hφ)
      have h4 : UP.{u} fun A (c : Fin 1 → A) =>
          RC (inCls θ A (c 0)) φ (default : Fin 0 → A) :=
        (UP.rC (N := fun A x y => inCls θ A x y) (by prove_up) φ (m := 1) (p := fun A c => c 0)
          (w := fun i => i.elim0) (.var 0) fun i => i.elim0).congr fun A c =>
            iff_of_eq (congrArg _ (funext fun i => i.elim0))
      exact (ib_sentence_iff φ).2 ((h4.map_iff e ![p]).1 h3)
    infer_instance

theorem UP.isSimClosed (θ : L.BoundedFormula Empty 2) :
    UP fun A (c : Fin 1 → A) => IsSimClosed (inCls θ A (c 0)) := by
  unfold Woodin2019.IsSimClosed; prove_up

/-- Strong closure is a first-order property of the parameter of an inner model. -/
theorem UP.isStrongSimClosed (θ : L.BoundedFormula Empty 2) :
    UP fun A (c : Fin 1 → A) => IsStrongSimClosed (inCls θ A (c 0)) := by
  unfold Woodin2019.IsStrongSimClosed
  refine (UP.isSimClosed θ).and ?_
  prove_up

end Woodin2019
