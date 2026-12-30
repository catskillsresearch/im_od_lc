module

public import Woodin2019.Section1.ExtendersHull

/-!
# Strong cardinals (Section 1.4)

* `IsStrong κ` (Definition 1.36): `κ` is a strong cardinal, in terms of extenders.
* `text1_4_strong`: `κ` is a strong cardinal if and only if for every `λ > κ` there is an elementary
  embedding `j : V → M` in a transitive class `M` with `CRT(j) = κ`, `j(κ) > λ` and `V_λ ⊆ M`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

/-- **Definition 1.36** (`def:1.36`). The cardinal `κ` is a **strong cardinal**: for every `λ > κ` there
is an extender `E` such that the ultrapower embedding `j_E : V → M_E ≅ Ult₀(V, E)` satisfies the
following.

1. `CRT(j_E) = κ` and `j_E(κ) > λ`.
2. `V_λ ⊆ M_E`. -/
def IsStrong {V : Type u} [L.Structure V] [IsZF V] (κ : V) : Prop :=
  IsCard κ ∧ ∀ lam, IsOrd lam → κ ∈ lam → ∃ (E η : V) (jE : V → V) (ME : V → Prop),
    IsUltExt (fun _ => True) E η jE ME ∧ (IsCritP jE κ ∧ lam ∈ jE κ) ∧ ∀ x, x ∈ Vs lam → ME x

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ} {M : V → Prop} {j : V → V} {κ : V}

/-- Let `j : V → M` be an elementary embedding with critical point `κ`, and let `E` be the extender of
length `j(κ)` defined by `j`. Then `V_{j(κ)} ∩ M` is a subset of `X_E`, and so of `M_E`, and `j_E` has the
critical point `κ` and the value `j_E(κ) = j(κ)`. The cardinal `κ` is inaccessible, so there is a function
`e` from `κ` onto `V_κ`, and every element of `V_{j(κ)} ∩ M = j(V_κ)` is `j(e)(ξ)` for some `ξ < j(κ)`. -/
theorem lc_extUltCls_crit (h : IsEmbedding j M) (hκ : IsCritP j κ) :
    (∀ x, x ∈ Vs (j κ) → M x → extUltCls (fun _ => True) j (j κ) x) ∧
      IsCritP (extUltEmb (fun _ => True) j (j κ)) κ ∧ extUltEmb (fun _ => True) j (j κ) κ = j κ := by
  have hj := h.lc_isClassEmb
  have hM := h.lc_isInnerModel
  have hT := isInnerModel_true (V := V)
  have hη : IsOrd (j κ) := h.lc_isOrd_map hκ.1
  have hκη : κ ⊆ j κ := hj.subset_map hT hM hκ.1
  have hX := lc_dp_seedHull hj hT (η := j κ)
  have hsub := fun {ξ : V} (hξ : ξ ∈ j κ) => lc_subset_seedHull hj hT hM hη hξ
  have hfix : ∀ ξ, ξ ∈ j κ → clsCol (seedHull (fun _ => True) j (j κ)) ξ = ξ := fun ξ hξ =>
    lc_clsCol_eq_self hX hη.1 (fun z hz => hsub hz) hξ
  have hjκ : extUltEmb (fun _ => True) j (j κ) κ = j κ := SetModel.ext fun z => by
    rw [extUltEmb, lc_mem_clsCol hX (lc_seedHull_map hj hT hM hη trivial)]
    constructor
    · rintro ⟨y, hy, -, rfl⟩
      rwa [hfix y hy]
    · exact fun hz => ⟨z, hz, hsub hz, (hfix z hz).symm⟩
  refine ⟨fun x hx hxM => ?_, ⟨hκ.1, fun α hα => ?_, ?_⟩, hjκ⟩
  · have hi : IsInacc κ := (isMeasurable_iff_isMeas.1 (text1_4_crit_measurable h hκ)).1
    obtain ⟨e, he, hes⟩ := exists_surj hi.Vs_leC 
      ⟨omega, ord_mem_Vs hi.isLim hi.2.1⟩
    have hVs : j (Vs κ) = sep (Vs (j κ)) M := by
      have h1 := ld_emb_Vs hT hM hj hκ.1
      rwa [show sep (Vs κ) (fun _ => True) = Vs κ from SetModel.ext fun z => by
        exact (mem_sep hT.definable).trans (and_iff_left trivial)] at h1
    have h2 : ∀ y, y ∈ sep (Vs (j κ)) M → seedHull (fun _ => True) j (j κ) y := fun y hy => by
      have h3 : ∀ y, y ∈ j (Vs κ) → ∃ ξ, ξ ∈ j κ ∧ app (j e) ξ = y :=
        (hj.d1_iff hT hM (P := fun A (c : Fin 3 → A) => ∀ y, y ∈ c 0 → ∃ ξ, ξ ∈ c 1 ∧ app (c 2) ξ = y)
          (by prove_s1) ![Vs κ, κ, e] fun _ => trivial).2 hes
      obtain ⟨ξ, hξ, rfl⟩ := h3 y (hVs ▸ hy)
      have h4 : j (lam (fins κ) fun z => app e (sUnion z)) = lam (fins (j κ)) fun z =>
          app (j e) (sUnion z) := hj.map_s1T hT hM
        (f := fun A (c : Fin 2 → A) => lam (fins (c 0)) fun z => app (c 1) (sUnion z))
          (by prove_s1) ![κ, e] fun _ => trivial
      refine (lc_seedHull_iff hj hT hM hη).2
        ⟨lam (fins κ) fun z => app e (sUnion z), upair ξ ξ, trivial, singleton_mem_fins hξ, ?_⟩
      rw [h4, app_lam (singleton_mem_fins hξ), lc_sUnion_singleton]
    have h3 : IsTrans (sep (Vs (j κ)) M) := fun y hy z hz => by
      obtain ⟨h4, h5⟩ := (mem_sep hM.definable).1 hy
      exact (mem_sep hM.definable).2 ⟨isTrans_Vs hη y h4 z hz, hM.trans y z h5 hz⟩
    have h4 := (mem_sep hM.definable).2 ⟨hx, hxM⟩
    exact ⟨x, h2 x h4, (lc_clsCol_eq_self hX h3 h2 h4).symm⟩
  · rw [extUltEmb, hκ.2.1 α hα]
    exact hfix α (hκη α hα)
  · rw [hjκ]; exact hκ.2.2

/-- Running text of Section 1.4 (`txt:1.4-strong`): the formulation of a large cardinal axiom by
extenders, for strong cardinals. The cardinal `κ` is strong if and only if for every `λ > κ` there is an
elementary embedding `j : V → M` in a transitive class `M` with `CRT(j) = κ`, `j(κ) > λ` and `V_λ ⊆ M`. If
`j` is such an embedding, then the extender of length `j(κ)` defined by `j` is as required. -/
theorem text1_4_strong : IsStrong κ ↔ IsCard κ ∧ ∀ lam, IsOrd lam → κ ∈ lam →
    ∃ (j : V → V) (M : V → Prop), IsEmbedding j M ∧ IsCritP j κ ∧ lam ∈ j κ ∧ ∀ x, x ∈ Vs lam → M x := by
  refine and_congr_right fun _ => forall₃_congr fun lam hl hκl => ⟨?_, ?_⟩
  · rintro ⟨E, η, jE, ME, hU, ⟨h1, h2⟩, h3⟩
    exact ⟨jE, ME, hU.emb.isEmbedding (hU.isInnerModel isInnerModel_true), h1, h2, h3⟩
  · rintro ⟨j, M, h, h1, h2, h3⟩
    have hη : IsOrd (j κ) := h.lc_isOrd_map h1.1
    obtain ⟨h4, h5, h6⟩ := lc_extUltCls_crit h h1
    refine ⟨_, _, _, _, (text1_4_ultrapower h.lc_isClassEmb isInnerModel_true h.lc_isInnerModel hη).2.2.2,
      ⟨h5, h6.symm ▸ h2⟩, fun x hx => h4 x ?_ (h3 x hx)⟩
    exact Vs_mono hl hη (hη.1 _ h2) x hx

end Woodin2019
