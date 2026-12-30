module

public import Woodin2019.Section1.InftyBorelTransfer
public import Woodin2019.Section2.CountableTransfer
public import Woodin2019.Section6.ClassTransfer
public import Woodin2019.Section6.PrikryClosure

/-!
# Inner models of countable elementary submodels

Let `N` be a class of `V` that a formula `θ` defines from the parameter `e(p)`, for an elementary embedding `e : W → V`.
Then `θ` defines over `W` from `p` the class `N' = {x : e(x) ∈ N}`, and `e` restricts to an elementary embedding of `N'`
in `N`. The first-order properties of `N` in `V` are the properties of `N'` in `W`. By the theorem of Löwenheim and
Skolem there is such an embedding for a countable model `W` whose range contains finitely many given elements of `V`. So
a theorem on inner models that is proved with generic extensions of countable models holds for all models, if its
statement does not mention the extensions.

* `exists_countable_inCls`: the countable elementary submodel for a definable class.
* `inCls_emb_iff`: the class `N'` is the preimage of `N`.
* `inClsEmb`: the elementary embedding of `N'` in `N`.
* `hasCover_inCls`, `hasApprox_inCls`, `hasGenericity_inCls`, `isWeakExtenderModel_inCls`, `isUltimateL_inCls`: these
  properties of `N` pass to `N'`. By `isInnerModel_inCls`, `N'` is an inner model if `N` is one.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

variable {V W : Type u} [L.Structure V] [L.Structure W]

/-- **Countable elementary submodels for a definable class** (Löwenheim and Skolem). Let `N` be a definable class of
`V`. There are a countable model `W` and an elementary embedding `e : W → V` with given elements of `V` in its range,
such that a formula `θ` defines `N` from a parameter `e(p)`. -/
theorem exists_countable_inCls [IsZFC V] {N : V → Prop} (hN : DP fun c : Fin 1 → V => N (c 0)) {n : ℕ}
    (c : Fin n → V) :
    ∃ (W : Type u) (_ : L.Structure W) (_ : Countable W) (_ : IsZFC W) (e : W ↪ₑ[L] V) (d : Fin n → W)
      (θ : L.BoundedFormula Empty 2) (p : W), (∀ i, e (d i) = c i) ∧ N = inCls θ ⟨V⟩ (e p) := by
  obtain ⟨θ, q, h⟩ := exists_inCls hN
  obtain ⟨W, _, _, _, e, d, hd⟩ := ub_exists_countable (Fin.snoc c q : Fin (n + 1) → V)
  refine ⟨W, _, ‹_›, ‹_›, e, fun i => d i.castSucc, θ, d (Fin.last n), fun i => ?_, funext fun x => propext ?_⟩
  · rw [hd, Fin.snoc_castSucc]
  · rw [hd, Fin.snoc_last]; exact h x

variable [IsZFC V] [IsZFC W] (e : W ↪ₑ[L] V) {θ : L.BoundedFormula Empty 2} {p δ : W}

/-- The class that `θ` defines over `W` from `p` is the preimage of the class that it defines over `V` from `e(p)`. -/
theorem inCls_emb_iff {x : W} : inCls θ ⟨V⟩ (e p) (e x) ↔ inCls θ ⟨W⟩ p x :=
  UP.map_iff (P := fun A (c : Fin 2 → A) => inCls θ A (c 0) (c 1)) (by prove_up) e ![p, x]

/-- **The elementary embedding of the classes.** The embedding `e : W → V` restricts to an elementary embedding of the
class that `θ` defines over `W` from `p` in the class that it defines over `V` from `e(p)`. -/
def inClsEmb (θ : L.BoundedFormula Empty 2) (p : W) :
    classSub (inCls θ ⟨W⟩ p) ↪ₑ[L] classSub (inCls θ ⟨V⟩ (e p)) :=
  elemOf (fun x => ⟨e x, (inCls_emb_iff e).2 x.property⟩) fun n φ c => by
    have h1 : UP.{u} fun A (d : Fin (1 + n) → A) =>
        RC (inCls θ A (d (Fin.castAdd n 0))) φ fun i => d (Fin.natAdd 1 i) :=
      UP.rC (N := fun A p x => inCls θ A p x) (UP.inCls θ (.var 0) (.var 1)) φ (.var _) fun i => .var _
    have h2 := h1.map_iff e (Fin.append (fun _ => p) fun i => (c i : W))
    simp only [Fin.append_left, Fin.append_right] at h2
    exact (rC_iff φ fun i => (⟨e (c i), (inCls_emb_iff e).2 (c i).property⟩ : classSub (inCls θ ⟨V⟩ (e p)))).symm.trans
      (h2.trans (rC_iff φ c))

@[simp] theorem inClsEmb_coe (x : classSub (inCls θ ⟨W⟩ p)) : (inClsEmb e θ p x : V) = e x := rfl

variable {e}

theorem hasCover_inCls (h : HasCover (inCls θ ⟨V⟩ (e p)) (e δ)) : HasCover (inCls θ ⟨W⟩ p) δ :=
  (UP.map_iff (P := fun A (c : Fin 2 → A) => HasCover (inCls θ A (c 0)) (c 1)) (by unfold HasCover; prove_up)
    e ![p, δ]).1 h

theorem hasApprox_inCls (h : HasApprox (inCls θ ⟨V⟩ (e p)) (e δ)) : HasApprox (inCls θ ⟨W⟩ p) δ :=
  (UP.map_iff (P := fun A (c : Fin 2 → A) => HasApprox (inCls θ A (c 0)) (c 1)) (by unfold HasApprox; prove_up)
    e ![p, δ]).1 h

theorem hasGenericity_inCls (h : HasGenericity (inCls θ ⟨V⟩ (e p)) (e δ)) : HasGenericity (inCls θ ⟨W⟩ p) δ := by
  refine (UP.map_iff (P := fun A (c : Fin 2 → A) => HasGenericity (inCls θ A (c 0)) (c 1)) ?_ e ![p, δ]).1 h
  have h1 : ∀ {A : ZModel.{u}} {N : A → Prop} {P R g : A}, IsGenericOver N P R g ↔ g ⊆ P ∧
      (∀ p q, p ∈ g → Le P R p q → q ∈ g) ∧ (∀ p q, p ∈ g → q ∈ g → ∃ r, r ∈ g ∧ Le P R r p ∧ Le P R r q) ∧
      ∀ D, N D → D ⊆ P → (∀ p, p ∈ P → ∃ q, q ∈ D ∧ Le P R q p) → ∃ p, p ∈ g ∧ p ∈ D :=
    ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  unfold HasGenericity IsPoset
  simp only [h1]
  prove_up

theorem isWeakExtenderModel_inCls (h : IsWeakExtenderModel (inCls θ ⟨V⟩ (e p)) (e δ)) :
    IsWeakExtenderModel (inCls θ ⟨W⟩ p) δ where
  toIsInnerModel := isInnerModel_inCls e h.toIsInnerModel
  supercompact := (UP.isSupercompact.map_iff e ![δ]).1 h.supercompact
  exists_measure := (UP.map_iff (P := fun A (c : Fin 2 → A) => ∀ l, IsOrd l → c 1 ∈ l →
    ∃ U, IsNormalMeasure U (c 1) l ∧ sep (Pk (c 1) l) (inCls θ A (c 0)) ∈ U ∧
      inCls θ A (c 0) (sep U (inCls θ A (c 0)))) (by unfold Pk; prove_up) e ![p, δ]).1 h.exists_measure

theorem isUltimateL_inCls [IsZF (classSub (inCls θ ⟨V⟩ (e p)))] [IsZF (classSub (inCls θ ⟨W⟩ p))]
    (h : IsUltimateL (classSub (inCls θ ⟨V⟩ (e p)))) : IsUltimateL (classSub (inCls θ ⟨W⟩ p)) :=
  ub_isUltimateL_of_emb (inClsEmb e θ p) h

end Woodin2019
