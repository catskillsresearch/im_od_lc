module

public import Woodin2019.Section2.UniversallyBaire
public import SetModel.Embeddings.Transfer
public import SetModel.OrdinalDefinability.HODL
public import Woodin2019.Section4.SealingFromTowers

/-!
# Countable elementary submodels

Generic filters exist over countable models. A first-order statement about finitely many elements of a
model `V` of ZFC holds in `V` if it holds in a countable elementary submodel that contains them.

* `ub_exists_countable`: countable elementary submodels.
* `ub_transfer`: the transfer of first-order statements.
* `ub_isUltimateL_of_emb`: the axiom `V = Ultimate-L`, which is a schema, passes to elementary submodels.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-- Finitely many elements of a model of ZFC belong to a countable elementary submodel. -/
theorem ub_exists_countable [IsZFC V] (c : Fin n → V) :
    ∃ (S : Type u) (_ : L.Structure S) (_ : Countable S) (_ : IsZFC S) (e : S ↪ₑ[L] V)
      (d : Fin n → S), ∀ i, e (d i) = c i := by
  have hV : Infinite V := infinite_of_isZF
  obtain ⟨S, hS, hcard⟩ := Language.exists_elementarySubstructure_card_eq L (Set.range c)
    (Cardinal.aleph0.{0}) le_rfl (by simp)
    (by simpa using card_L_le) (by simp)
  have hSc : Countable S := Cardinal.mk_le_aleph0_iff.1 (by simpa using hcard.le)
  have hSZ : IsZFC S := by
    have : V ⊨ ZFC := models_ZFC
    have h2 : S ⊨ ZFC := inferInstance
    infer_instance
  exact ⟨S, inferInstance, hSc, hSZ, S.subtype, fun i => ⟨c i, hS ⟨i, rfl⟩⟩, fun _ => rfl⟩

/-- A first-order statement holds in all models of ZFC if it holds in the countable ones. -/
theorem ub_transfer {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : UP P)
    (h : ∀ (W : Type u) [L.Structure W] [Countable W] [IsZFC W] (c : Fin n → W), P ⟨W⟩ c)
    [IsZFC V] (c : Fin n → V) : P ⟨V⟩ c := by
  obtain ⟨S, _, _, _, e, d, hd⟩ := ub_exists_countable c
  have := (hP.map_iff e d).2 (h S d)
  rwa [show (fun i => e (d i)) = c from funext hd] at this

@[defnu] theorem UP.isUB {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) :
    UP fun A c => IsUB (f A c) :=
  UP.isUB₁.subst (t := fun _ => f) fun _ => hf

@[defnu] theorem UT.uBs : UT fun A (_ : Fin n → A) => uBs A := by
  unfold SetModel.uBs; prove_up

@[defnu] theorem UP.inL {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UP fun A c => InL (f A c) (g A c) := by unfold SetModel.InL; prove_up

@[defnu] theorem UP.isHODL {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UP fun A c => IsHODL (f A c) (g A c) := by unfold SetModel.IsHODL SetModel.IsODL; prove_up

theorem UP.manyWoodin : UP.{u} fun A (_ : Fin n → A) => ManyWoodin A := by
  have h : ∀ {m : ℕ} {f : ∀ A : ZModel.{u}, (Fin m → A) → A}, UT f → UP fun A c => IsWoodin (f A c) :=
    fun hf => UP.isWoodin.subst (t := fun _ => _) fun _ => hf
  unfold SetModel.ManyWoodin; prove_up

/-- Truth of a sentence in a class. -/
theorem ub_realize_iff {N : V → Prop} (φ : L.Sentence) :
    classSub N ⊨ φ ↔ RC N φ (default : Fin 0 → V) := by
  have h := rC_iff (N := N) φ default
  rw [show (fun i => ((default : Fin 0 → classSub N) i : V)) = default from
    funext fun i => i.elim0] at h
  rw [h, Sentence.Realize, Formula.Realize]
  exact iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))

/-- The axiom `V = Ultimate-L` passes to elementary submodels. -/
theorem ub_isUltimateL_of_emb {W : Type u} [L.Structure W] [IsZF V] [IsZF W] (e : W ↪ₑ[L] V)
    (h : IsUltimateL V) : IsUltimateL W := by
  refine ⟨(UP.manyWoodin.map_iff e (default : Fin 0 → W)).1 h.manyWoodin, fun φ hφ hW => ?_⟩
  have h1 := h.reflects φ hφ ((e.map_sentence φ).1 hW)
  have hU : UP.{u} fun A (_ : Fin 0 → A) =>
      ∃ a : A, IsUB a ∧ RC (IsHODL (opair a (Rl A))) φ (default : Fin 0 → A) := by
    refine UP.ex (P := fun A _ a => IsUB a ∧ RC (IsHODL (opair a (Rl A))) φ default) (.and (by prove_up) ?_)
    have := UP.rC (N := fun A x y => IsHODL x y) (by prove_up) φ (m := 1)
      (p := fun A c => opair (c 0) (Rl A)) (w := fun i => i.elim0) (by prove_up) fun i => i.elim0
    exact this.congr fun A c => iff_of_eq (congrArg _ (funext fun i => i.elim0))
  obtain ⟨A, hA, h2⟩ := (hU.map_iff e default).1 (h1.imp fun A hA => ⟨hA.1, (ub_realize_iff φ).1 hA.2⟩)
  exact ⟨A, hA, (ub_realize_iff φ).2 h2⟩

end Woodin2019
