module

public import Woodin2019.Section6.ExtenderModelsReflect
public import Woodin2019.Section6.ExtenderAbsoluteness
public import Woodin2019.Section6.VopenkaCardinals
public import Woodin2019.Section4.WoodinGeneric
public import SetModel.SetTheory.Mostowski
public import SetModel.UniversallyBaire.HomogeneousTrees

/-!
# Woodin cardinals in an inner model with the cover and the approximation property

Let `N` be an inner model with the `δ`-cover and the `δ`-approximation property. A Woodin cardinal above `δ` is a Woodin
cardinal in `N` (`cr_isWoodin_classSub`). The strong embeddings of `N` are the ultrapower embeddings of the
`N`-extenders of Theorem 6.19.

* `IsUltExt.cr_mem`: the ultrapower embedding of an `N`-extender that belongs to `N`, restricted to a set of `N`,
  belongs to `N`.
* `IsClassEmb.cr_eq_self`: an elementary embedding of inner models that fixes the ordinals below a strong limit cardinal
  `γ` fixes the elements of `H(γ)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {N M : V → Prop} {j : V → V} {E η δ κ γ : V}

/-- The pairs `q = (f, s)` and `p = (g, t)` of functions on `B` and finite sets represent elements of the ultrapower by
the extender `E`, and the element that `q` represents belongs to the element that `p` represents. -/
def CrUlt {V : Type u} [L.Structure V] [IsZF V] (B E q p : V) : Prop :=
  sep B (fun b => app (pfst q) (posMap (psnd q ∪ psnd p) (psnd q) b) ∈
    app (pfst p) (posMap (psnd q ∪ psnd p) (psnd p) b)) ∈ app E (psnd q ∪ psnd p)

omit [IsZFC V] in
theorem crUlt_opair [IsZF V] {B E f s g t : V} : CrUlt B E (opair f s) (opair g t) ↔
    sep B (fun b => app f (posMap (s ∪ t) s b) ∈ app g (posMap (s ∪ t) t b)) ∈ app E (s ∪ t) := by
  simp only [CrUlt, pfst_opair, psnd_opair]

omit [IsZFC V] in
@[defn] protected theorem DP.crUlt [IsZF V] {n : ℕ} {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DP fun c => CrUlt (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold CrUlt posMap; prove_def

theorem D1.crUlt : D1.{u} fun A (c : Fin 6 → A) => sep (c 0) (fun b => app (c 1) (posMap (c 2 ∪ c 4) (c 2) b) ∈
    app (c 3) (posMap (c 2 ∪ c 4) (c 4) b)) ∈ app (c 5) (c 2 ∪ c 4) := by prove_s1

omit [IsZFC V] in
theorem _root_.SetModel.EndEmb.crUlt_iff [IsZF V] {W : Type u} [L.Structure W] [IsZF W] (e : EndEmb W V) (B E q p : W) :
    CrUlt (e B) (e E) (e q) (e p) ↔ CrUlt B E q p := by
  have h2 := D1.crUlt.map_endEmb e ![B, pfst q, psnd q, pfst p, psnd p, E]
  unfold CrUlt
  simp only [← EndEmb.map_pfst, ← EndEmb.map_psnd]
  exact h2

/-- Let `D`, `B` and `E` belong to the inner model `N`, and let `e` be a definable function with `e(q) ∈ e(p)` if and
only if `CrUlt B E q p`, for `q, p ∈ D`, such that all elements of the sets `e(p)` are values of `e` on `D`. Then `e` is
the collapse of the relation, and `e ↾ D` is given by a function of `N`. -/
theorem cr_exists_inner_collapse (hN : IsInnerModel N) {D B E : V} (hD : N D) (hB : N B) (hE : N E) {e : V → V}
    (he : DT fun c : Fin 1 → V => e (c 0)) (hΦ : ∀ q p, q ∈ D → p ∈ D → (CrUlt B E q p ↔ e q ∈ e p))
    (hs : ∀ p, p ∈ D → ∀ w, w ∈ e p → ∃ q, q ∈ D ∧ w = e q) : ∃ c, N c ∧ ∀ p, p ∈ D → app c p = e p := by
  have := hN.zfc
  let D₀ : classSub N := ⟨D, hD⟩
  let B₀ : classSub N := ⟨B, hB⟩
  let E₀ : classSub N := ⟨E, hE⟩
  have hΨ : ∀ q p : classSub N, CrUlt B₀ E₀ q p ↔ CrUlt B E (q : V) p := fun q p => (hN.emb.crUlt_iff B₀ E₀ q p).symm
  obtain ⟨c, hc⟩ := exists_collapse (S := D₀) (R := CrUlt B₀ E₀) (by prove_def) fun X hX ⟨x₀, hx₀⟩ => by
    obtain ⟨z, hz, hmin⟩ := IsZ.foundation (repl (X : V) e) ⟨_, (mem_repl he).2 ⟨_, coe_mem_coe.2 hx₀, rfl⟩⟩
    obtain ⟨x, hx, rfl⟩ := (mem_repl he).1 hz
    refine ⟨⟨x, hN.trans _ _ X.property hx⟩, coe_mem_coe.1 hx, fun y hy h2 => hmin (e y) ?_
      ((mem_repl he).2 ⟨_, coe_mem_coe.2 hy, rfl⟩)⟩
    exact (hΦ _ _ (coe_mem_coe.2 (hX _ hy)) (coe_mem_coe.2 (hX _ (coe_mem_coe.1 hx)))).1 ((hΨ _ _).1 h2)
  have happ : ∀ p (hp : N p), app (c : V) p = ((app c ⟨p, hp⟩ : classSub N) : V) := fun p hp =>
    (hN.emb.map_app c ⟨p, hp⟩).symm
  have hc' : ∀ p, p ∈ D → ∀ z, z ∈ app (c : V) p ↔ ∃ q, q ∈ D ∧ CrUlt B E q p ∧ z = app (c : V) q := by
    intro p hp z
    have hpN := hN.trans _ _ hD hp
    have h1 := hc ⟨p, hpN⟩ (coe_mem_coe.1 hp)
    rw [happ p hpN]
    generalize app c ⟨p, hpN⟩ = v at h1 ⊢
    constructor
    · intro hz
      have hzN := hN.trans _ _ v.property hz
      obtain ⟨q, hq, h3, h4⟩ := (h1 ⟨z, hzN⟩).1 (coe_mem_coe.1 hz)
      exact ⟨q, coe_mem_coe.2 hq, (hΨ q ⟨p, hpN⟩).1 h3, (congrArg Subtype.val h4).trans (hN.emb.map_app c q)⟩
    · rintro ⟨q, hq, h3, rfl⟩
      have hqN := hN.trans _ _ hD hq
      rw [happ q hqN]
      have h4 : app c ⟨q, hqN⟩ ∈ v :=
        (h1 _).2 ⟨⟨q, hqN⟩, coe_mem_coe.1 hq, (hΨ ⟨q, hqN⟩ ⟨p, hpN⟩).2 h3, rfl⟩
      exact coe_mem_coe.2 h4
  have key : ∀ z, ∀ p, p ∈ D → z = e p → app (c : V) p = e p := by
    have he₁ : DT fun c : Fin 2 → V => e (c (Fin.last 1)) := he.subst (t := fun _ c => c (Fin.last 1)) fun _ => .var _
    refine mem_induction (P := fun z => ∀ p, p ∈ D → z = e p → app (c : V) p = e p) ?_ fun z ih p hp hz => ?_
    · exact DP.all ((by prove_def : DP fun c : Fin 2 → V => c (Fin.last 1) ∈ D).imp ((DP.eq (.var _) he₁).imp
        (DP.eq (by prove_def) he₁)))
    refine SetModel.ext fun w => (hc' p hp w).trans ⟨?_, fun hw => ?_⟩
    · rintro ⟨q, hq, h2, rfl⟩
      have h3 := (hΦ q p hq hp).1 h2
      rwa [ih (e q) (hz ▸ h3) q hq rfl]
    · obtain ⟨q, hq, rfl⟩ := hs p hp w hw
      exact ⟨q, hq, (hΦ q p hq hp).2 hw, (ih (e q) (hz ▸ hw) q hq rfl).symm⟩
  exact ⟨c, c.property, fun p hp => key _ p hp rfl⟩

/-- The set of the functions `f ∈ N` from `B` to `a`. -/
theorem cr_exists_funcs (hN : IsInnerModel N) {B a : V} (hB : N B) (ha : N a) :
    ∃ F, N F ∧ ∀ f, f ∈ F ↔ N f ∧ IsFunc f B a := by
  refine ⟨sep (sep (power (prod B a)) N) fun f => IsFunc f B a, hN.s1T_mem₄ (F := fun _ P B a _ => sep P fun f =>
    IsFunc f B a) (by prove_s1) (hN.power_mem (hN.prod hB ha)) hB ha ha, fun f => ?_⟩
  rw [mem_sep, mem_sep hN.definable]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨mem_power.2 h.2.1, h.1⟩, h.2⟩⟩

/-- The values `j(f)(s)` of the ultrapower embedding by an extender `E ∈ N`, for the functions `f ∈ N` with values in a
transitive set `a ∈ N`, are given by a function of `N`. -/
theorem IsUltExt.cr_exists_values (hU : IsUltExt N E η j M) (hN : IsInnerModel N) (hE : N E) {a : V} (ha : N a)
    (hat : IsTrans a) : ∃ c, N c ∧ ∀ f s, N f → IsFunc f (fins (lenBase j η)) a → s ∈ fins η →
      app c (opair f s) = app (j f) s := by
  have hM := hU.isInnerModel hN
  have hjd : DT fun c : Fin 1 → V => j (c 0) := hU.emb.def_j
  obtain ⟨hB, -, -⟩ := lc_fins_base hU.emb hN hM hU.isOrd
  set B := fins (lenBase j η)
  have hS : N (fins η) := hN.s1T_mem₄ (F := fun _ η _ _ _ => fins η) (by prove_s1) (hN.ord _ hU.isOrd) hB hB hB
  obtain ⟨Λ, hΛr, hΛm⟩ := exists_isReg_mem _ (isOrd_rk (upair a B))
  have hΛ : IsLim Λ := hΛr.1
  have h1 := isTrans_Vs hΛ.1 _ ((mem_Vs hΛ.1).2 hΛm)
  have haΛ : a ∈ Vs Λ := h1 _ (by simp)
  have hBΛ : B ∈ Vs Λ := h1 _ (by simp)
  have hNm : ∀ x, x ∈ sep (Vs Λ) N ↔ x ∈ Vs Λ ∧ N x := fun x => mem_sep hN.definable
  set T := sep (Vs Λ) N
  have hT : IsUltSet (lam T j) T B (fins η) E := hU.isUltSet hN (fun x hx => ((hNm _).1 hx).2) fun b hb f hf hfb =>
    (hNm _).2 ⟨isFunc_mem_Vs_of_isLim hΛ hfb hBΛ ((hNm _).1 hb).1, hf⟩
  have hJ : ∀ {x}, x ∈ T → app (lam T j) x = j x := fun hx => app_lam hx hjd
  have haT : a ∈ T := (hNm _).2 ⟨haΛ, ha⟩
  obtain ⟨F, hFN, hF⟩ := cr_exists_funcs hN hB ha
  have hFT : ∀ {f}, f ∈ F → f ∈ T := fun hf =>
    (hNm _).2 ⟨isFunc_mem_Vs_of_isLim hΛ ((hF _).1 hf).2 hBΛ haΛ, ((hF _).1 hf).1⟩
  have hjat : IsTrans (j a) := hJ haT ▸ hT.trans a haT hat
  have he : DT fun c : Fin 1 → V => app (j (pfst (c 0))) (psnd (c 0)) :=
    DT.app (hjd.subst (t := fun _ c => pfst (c 0)) fun _ => .pfst (.var 0)) (by prove_def)
  obtain ⟨c, hc, h2⟩ := cr_exists_inner_collapse hN (hN.prod hFN hS) hB hE (e := fun p => app (j (pfst p)) (psnd p)) he
    (fun q p hq hp => by
      obtain ⟨g, t, hg, ht, rfl⟩ := mem_prod.1 hp
      obtain ⟨f, s, hf, hs, rfl⟩ := mem_prod.1 hq
      rw [crUlt_opair, pfst_opair, pfst_opair, psnd_opair, psnd_opair, ← hT.los f (hFT hf) g (hFT hg) s hs t ht,
        hJ (hFT hf), hJ (hFT hg)])
    fun p hp w hw => by
      obtain ⟨g, t, hg, ht, rfl⟩ := mem_prod.1 hp
      rw [pfst_opair, psnd_opair] at hw
      have h2 := hT.mem a haT g (hFT hg) ((hF _).1 hg).2 t ht
      rw [hJ (hFT hg), hJ haT] at h2
      obtain ⟨f, s, h3, h4, h5, rfl⟩ := hU.exists_rep_mem hN ha (hjat _ h2 w hw)
      exact ⟨opair f s, opair_mem_prod.2 ⟨(hF _).2 ⟨h3, h4⟩, h5⟩, by rw [pfst_opair, psnd_opair]⟩
  exact ⟨c, hc, fun f s h3 h4 h5 => by
    rw [h2 _ (opair_mem_prod.2 ⟨(hF _).2 ⟨h3, h4⟩, h5⟩), pfst_opair, psnd_opair]⟩

/-- **The ultrapower of an inner model by one of its extenders is internal.** Let `E ∈ N` be an `N`-extender with the
ultrapower embedding `j : N → M`, and let `a ∈ N` be a transitive set. Then `j(a)` and `j ↾ a` belong to `N`: the values
`j(f)(s)`, for the functions `f ∈ N` with values in `a`, are given by the collapse of a relation that is defined from
`E`. -/
theorem IsUltExt.cr_mem (hU : IsUltExt N E η j M) (hN : IsInnerModel N) (hE : N E) {a : V} (ha : N a)
    (hat : IsTrans a) : N (j a) ∧ N (lam a j) := by
  have hM := hU.isInnerModel hN
  have hjd : DT fun c : Fin 1 → V => j (c 0) := hU.emb.def_j
  obtain ⟨hB, hBj, hsub⟩ := lc_fins_base hU.emb hN hM hU.isOrd
  obtain ⟨c, hcN, hc⟩ := hU.cr_exists_values hN hE ha hat
  set B := fins (lenBase j η)
  have hS : N (fins η) := hN.s1T_mem₄ (F := fun _ η _ _ _ => fins η) (by prove_s1) (hN.ord _ hU.isOrd) hB hB hB
  obtain ⟨F, hFN, hF⟩ := cr_exists_funcs hN hB ha
  have hsB : ∀ s, s ∈ fins η → s ∈ j B := fun s hs => hBj ▸ hsub s hs
  constructor
  · have h2 : j a = repl (prod F (fins η)) (app c) := SetModel.ext fun z => by
      rw [mem_repl]
      constructor
      · intro hz
        obtain ⟨f, s, h3, h4, h5, rfl⟩ := hU.exists_rep_mem hN ha hz
        exact ⟨_, opair_mem_prod.2 ⟨(hF _).2 ⟨h3, h4⟩, h5⟩, (hc f s h3 h4 h5).symm⟩
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨f, s, hf, hs, rfl⟩ := mem_prod.1 hq
        obtain ⟨h3, h4⟩ := (hF _).1 hf
        rw [hc f s h3 h4 hs]
        have h5 := (hU.emb.d1_iff hN hM (P := fun A (c : Fin 3 → A) => IsFunc (c 0) (c 1) (c 2)) (by prove_s1)
          ![f, B, a] fun i => by fin_cases i <;> [exact h3; exact hB; exact ha]).2 h4
        exact IsFunc.app_mem h5 (hsB s hs)
    rw [h2]
    exact hN.s1T_mem₄ (F := fun _ D c _ _ => repl D (app c)) (by prove_s1) (hN.prod hFN hS) hcN hcN hcN
  · have h2 : lam a j = lam a fun x => app c (opair (lam B fun _ => x) ∅) :=
      IsFn.ext (isFn_lam _ hjd) (isFn_lam _ (by prove_def)) fun x hx => by
        obtain ⟨h3, h4⟩ := lc_app_const hU.emb hN hM hB (hsB _ (empty_mem_fins _)) (hN.trans _ _ ha hx)
        rw [app_lam hx hjd, app_lam hx (by prove_def), hc _ _ h3 ((isFn_lam _).isFunc fun b hb => by
          rwa [app_lam hb]) (empty_mem_fins _)]
        exact h4.symm
    rw [h2]
    exact hN.s1T_mem₄ (F := fun _ a c B _ => lam a fun x => app c (opair (lam B fun _ => x) ∅)) (by prove_s1) ha hcN
      hB hB

/-- Let `k : A → B` be an elementary embedding of inner models that fixes the ordinals below the strong limit cardinal
`γ`. Then `k` fixes the elements of `A ∩ H(γ)`: they are enumerated in `A` by ordinals less than `γ`. -/
theorem IsClassEmb.cr_eq_self {A B : V → Prop} {k : V → V} (hk : IsClassEmb k A B) (hA : IsInnerModel A)
    (hB : IsInnerModel B) (hγ : IsStrongLimit γ) (hfix : ∀ ξ, ξ ∈ γ → k ξ = ξ) : ∀ x, x ∈ Hc γ → A x → k x = x := by
  refine mem_induction (P := fun x => x ∈ Hc γ → A x → k x = x) ?_ fun x ih hx hxA => ?_
  · exact (by prove_def : DP fun c : Fin 1 → V => c 0 ∈ Hc γ).imp ((hA.dp (.var 0)).imp (DP.eq hk.def_j (.var 0)))
  have h1 : ∀ y, y ∈ x → k y = y := fun y hy => ih y hy (isTrans_Hc hγ.1 x hx y hy) (hA.trans _ _ hxA hy)
  obtain ⟨ζ, g, hζ, hg, hgb, hζ'⟩ := hA.exists_enum hxA
  have hζγ : ζ ∈ γ := hζ' γ hγ.1 (sizeLt_of_mem_Hc hγ.1 hx)
  have hr : ran g = x := SetModel.ext fun r => by
    rw [hgb.1.1.isFn.mem_ran_iff]
    exact ⟨fun ⟨ξ, hξ, h⟩ => h ▸ hgb.1.1.app_mem hξ, hgb.2 r⟩
  have hr' : ran (k g) = k x := by
    rw [← hk.map_s1T₄ hA hB (F := fun _ a _ _ _ => ran a) (by prove_s1) hg hg hg hg, hr]
  have h3 : IsFn (k g) ζ := by
    have h4 := (hk.d1_iff hA hB (P := fun A (c : Fin 2 → A) => IsFn (c 0) (c 1)) (by prove_s1) ![g, ζ]
      fun i => by fin_cases i <;> [exact hg; exact hA.ord _ hζ]).2 hgb.1.1.isFn
    change IsFn (k g) (k ζ) at h4
    rwa [hfix ζ hζγ] at h4
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨ξ, hξ, rfl⟩ := h3.mem_ran_iff.1 (hr' ▸ hz)
    have h5 := hgb.1.1.app_mem hξ
    have h6 : k (app g ξ) = app (k g) (k ξ) := hk.map_app hA hB hg (hA.ord _ (hζ.mem hξ))
    rw [hfix ξ (hγ.1.1.trans hξ hζγ), h1 _ h5] at h6
    exact h6 ▸ h5
  · rw [← h1 z hz]
    exact (hk.mem_iff hA hB (hA.trans _ _ hxA hz) hxA).2 hz

/-- **The strong embeddings of the inner model.** Let `N` be an inner model with the `δ`-cover and the `δ`-approximation
property. Let `γ > κ > δ`, where `γ` is a strong limit cardinal with `cof(γ) ≥ δ` and `|V_β| < γ` for `β < γ`, and
suppose that there is a strong embedding for `κ`, `γ` and `A ∈ N`. Then there is an `N`-extender in `N` whose ultrapower
embedding `j_E : N → N_E` has critical point `κ` and `γ ⊆ j_E(κ)`, `N ∩ V_γ ⊆ j_E(N ∩ V_κ)` and
`j_E(A ∩ V_κ) ∩ (N ∩ V_γ) = A ∩ V_γ`.

By Theorem 6.19 the `N`-extender of length `γ` given by the embedding `j : V → M` belongs to `N`, and the factor map
from its ultrapower to `j(N)` fixes the elements of `H(γ) = V_γ`. -/
theorem cr_exists_isUltExt (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ)
    (ha : HasApprox N δ) (hδκ : δ ∈ κ) (hκγ : κ ∈ γ) (hγ : IsStrongLimit γ) (hcof : δ ⊆ cof γ)
    (hsm : ∀ β, β ∈ γ → SizeLt (Vs β) γ) {A μ P i : V} (hA : N A) (hi : StrongEmb A κ γ μ P i) :
    ∃ (jE : V → V) (NE : V → Prop) (E : V), N E ∧ IsUltExt N E γ jE NE ∧ (∀ ξ, ξ ∈ κ → jE ξ = ξ) ∧ γ ⊆ jE κ ∧
      (∀ x, x ∈ Vs γ → N x → x ∈ jE (sep (Vs κ) N)) ∧
        ∀ x, x ∈ Vs γ → N x → (x ∈ jE (A ∩ Vs κ) ↔ x ∈ A) := by
  have hγO := hγ.1.1
  have hκO : IsOrd κ := hγO.mem hκγ
  have hδγ := hγO.trans hδκ hκγ
  have hγL : IsLim γ := hγ.1.isLim hγ.2.1
  obtain ⟨j, M, hj, hcr, hγj, hVγ, hag⟩ := hi.exists_isEmbedding
  have hH : ∀ x, x ∈ Hc γ → M x := fun x hx => hj.trans _ _ (hj.mem _) (hVγ x (Hc_subset_Vs γ x hx))
  have hjc := isClassEmb_imCls hj hN
  have hQ := isInnerModel_imCls hj hN
  obtain ⟨jE, NE, k, hU, hNE, hk, hk1, hk2⟩ := hjc.exists_isUltExt hN hQ hγO
  obtain ⟨h1, hE⟩ := theorem6_19 hN hδ hω hc ha hγ hδγ hcof hj hcr hδκ hH hU
  have hkx := hk.cr_eq_self hNE hQ hγ hk2
  have hVH : ∀ x, x ∈ Vs γ → x ∈ Hc γ := fun x hx => by
    obtain ⟨β, hβ, hx⟩ := mem_Vs'.1 hx
    have hβ' := hγL.2.2 β hβ
    exact (mem_Hc hγ.1).2 ⟨_, isTrans_Vs (hγO.mem hβ'), hsm _ hβ', by rw [Vs_succ (hγO.mem hβ)]; exact mem_power.2 hx⟩
  -- membership in the values of the ultrapower embedding
  have hmem : ∀ x b, x ∈ Vs γ → N x → N b → (x ∈ jE b ↔ x ∈ j b) := fun x b hx hxN hb => by
    have hxH := hVH x hx
    have hxE := (h1 x hxH).2 hxN
    rw [hk1 b hb, ← hk.mem_iff hNE hQ hxE (hU.emb.mem _ hb), hkx x hxH hxE]
  have hκN := hN.ord _ hκO
  have hVκN : N (sep (Vs κ) N) := by
    have := hN.zfc
    rw [← coe_Vs hN hκO]
    exact Subtype.property _
  refine ⟨jE, NE, _, hE, hU, fun ξ hξ => ?_, ?_, fun x hx hxN => ?_, fun x hx hxN => ?_⟩
  · have hξN := hN.ord _ (hκO.mem hξ)
    have h2 : k (jE ξ) = k ξ := by rw [← hk1 _ hξN, hcr.2.1 _ hξ, hk2 _ (hγO.trans hξ hκγ)]
    exact (hk.inj hNE hQ (hU.emb.mem _ hξN) (hNE.ord _ (hκO.mem hξ))).1 h2
  · have hO : IsOrd (jE κ) := (hU.emb.isOrd_iff hN hNE hκN).2 hκO
    rcases hO.mem_or_subset hγO with h2 | h2
    · have h3 : j κ = jE κ := (hk1 κ hκN).trans (hk2 _ h2)
      exact (mem_irrefl _ (hγO.trans (h3 ▸ hγj) h2)).elim
    · exact h2
  · rw [hmem x _ hx hxN hVκN, hj.map_sep hN, mem_sep hQ.definable]
    exact ⟨hVγ _ hx, (imCls_iff_of_mem_Hc hj hN hδ hω hc ha hcr hδκ hγ hδγ hH (hVH x hx)).2 hxN⟩
  · have h2 : A ∩ Vs κ = A ∩ sep (Vs κ) N := SetModel.ext fun z => by
      rw [mem_inter, mem_inter, mem_sep hN.definable]
      exact ⟨fun h => ⟨h.1, h.2, hN.trans _ _ hA h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
    rw [hmem x _ hx hxN (h2 ▸ hN.inter hA hVκN)]
    have h4 : x ∈ j (A ∩ Vs κ) ∩ Vs γ ↔ x ∈ A ∩ Vs γ := by rw [hag]
    rwa [mem_inter, mem_inter, and_iff_left hx, and_iff_left hx] at h4

/-- An ultrapower embedding of `N` by an extender that belongs to `N` gives strong embeddings in the sense of `N`. -/
theorem IsUltExt.cr_exists_strongEmb (hN : IsInnerModel N) (hE : N E) {jE : V → V} {NE : V → Prop}
    (hU : IsUltExt N E γ jE NE) {A k l : classSub N} (hkL : IsLim (k : V)) (hωk : omega ⊆ (k : V))
    (hfix : ∀ ξ, ξ ∈ (k : V) → jE ξ = ξ) (hkγ : (k : V) ∈ γ) (hlγ : (l : V) ∈ γ) (hγE : γ ⊆ jE k)
    (h1 : ∀ x, x ∈ Vs γ → N x → x ∈ jE (sep (Vs k) N))
    (h2 : ∀ x, x ∈ Vs γ → N x → (x ∈ jE ((A : V) ∩ Vs k) ↔ x ∈ (A : V))) : haveI := hN.zfc
    ∃ m P J, StrongEmb A k l m P J := by
  have := hN.zfc
  have hNE := hU.isInnerModel hN
  have hkO : IsOrd (k : V) := hkL.1
  have hlO : IsOrd (l : V) := hU.isOrd.mem hlγ
  obtain ⟨m, hm, ⟨β, hβm, hkβ⟩, -⟩ := exists_smallCard_above k k
  have hmO := hm.isOrd
  have hkm : k ∈ m := (hN.emb.isOrd_iff.1 hkO).mem_or_subset hmO |>.resolve_right fun h =>
    hm.1.isCard.2 β hβm ((leC_of_subset h).trans hkβ)
  have haT : IsTrans ((Vs m : classSub N) : V) := hN.emb.isTrans_iff.2 (isTrans_Vs hmO)
  obtain ⟨hPN, hJN⟩ := hU.cr_mem hN hE (Vs m).property haT
  let P : classSub N := ⟨_, hPN⟩
  let J : classSub N := ⟨_, hJN⟩
  have hJ : ∀ x : classSub N, x ∈ Vs m → ((app J x : classSub N) : V) = jE x := fun x hx =>
    (hN.emb.map_app J x).trans (app_lam (coe_mem_coe.2 hx) hU.emb.def_j)
  have hkV : k ∈ Vs m := (ord_mem_Vs_iff hmO (hmO.mem hkm)).2 hkm
  have hVk : Vs k ∈ Vs m := Vs_mem_Vs_of_mem hkm
  have hAk : A ∩ Vs k ∈ Vs m := isTrans_mem_Vs hm.1.1 (fun z hz => (mem_inter.1 hz).2) hVk
  have hVl : ((Vs l : classSub N) : V) = sep (Vs (l : V)) N := coe_Vs hN hlO
  have hVκ : ((Vs k : classSub N) : V) = sep (Vs (k : V)) N := coe_Vs hN hkO
  have hxl : ∀ x : classSub N, x ∈ Vs l → (x : V) ∈ Vs γ := fun x hx =>
    Vs_mono hlO hU.isOrd (hU.isOrd.1 _ hlγ) _ ((mem_sep hN.definable).1 (hVl ▸ coe_mem_coe.2 hx)).1
  have hAk' : ((A ∩ Vs k : classSub N) : V) = (A : V) ∩ Vs (k : V) := by
    refine (hN.emb.map_inter A (Vs k)).trans (SetModel.ext fun z => ?_)
    rw [mem_inter, mem_inter, show hN.emb (Vs k) = sep (Vs (k : V)) N from hVκ, mem_sep hN.definable]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hN.trans _ _ A.property h.1⟩⟩
  have hPT : IsTrans P := hN.emb.isTrans_iff.1 (((hU.emb.d1_iff hN hNE (P := fun A (c : Fin 1 → A) => IsTrans (c 0))
    (by prove_s1) ![((Vs m : classSub N) : V)] fun i => by fin_cases i; exact (Vs m).property).2 haT))
  have hJE : IsElemEmb J (Vs m) P :=
    (hN.emb.isElemEmb_iff (j := J)).1 (ld_isElemEmb_lam hN hNE hU.emb (Vs m).property)
  refine ⟨m, P, J, hm, hkm, hN.emb.isLim_iff.1 hkL, fun z hz => ?_, hPT, hJE.setEmb, ⟨fun ξ hξ => Subtype.ext ?_, ?_⟩,
    ?_, fun x hx => ?_, SetModel.ext fun x => ?_⟩
  · refine coe_mem_coe.1 (hωk _ ?_)
    rw [← hN.emb.map_omega]
    exact coe_mem_coe.2 hz
  · rw [hJ ξ (isTrans_Vs hmO _ hkV ξ hξ)]
    exact hfix _ (coe_mem_coe.2 hξ)
  · refine coe_mem_coe.1 ?_
    rw [hJ _ hkV]
    exact hγE _ hkγ
  · refine coe_mem_coe.1 ?_
    rw [hJ _ hkV]
    exact hγE _ hlγ
  · refine coe_mem_coe.1 ?_
    rw [hJ _ hVk, hVκ]
    exact h1 x (hxl x hx) x.property
  · rw [mem_inter, mem_inter]
    refine and_congr_left fun hx => ?_
    refine Iff.trans ?_ ((h2 x (hxl x hx) x.property).trans coe_mem_coe)
    rw [← hAk', ← hJ _ hAk]
    exact coe_mem_coe.symm

/-- **Woodin cardinals are downward absolute.** Let `N` be an inner model with the `δ`-cover and the `δ`-approximation
property, for an uncountable regular cardinal `δ`, and let `d > δ` be a Woodin cardinal. Then `d` is a Woodin cardinal
in `N`: for `A ∈ N`, a cardinal `κ > δ` below `d` that is strong up to `d` for `A` has the same property in `N`, by
`cr_exists_isUltExt`. -/
theorem cr_hasStrongEmb_classSub (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ)
    (ha : HasApprox N δ) {d : classSub N} (hd : HasStrongEmb (d : V)) (hδd : δ ∈ (d : V)) : haveI := hN.zfc
    HasStrongEmb d := by
  have := hN.zfc
  refine ⟨isInacc_classSub hN d hd.1, fun A α hα => ?_⟩
  have hdO : IsOrd (d : V) := hd.1.1.1.1
  have hα' : (α : V) ∈ (d : V) := coe_mem_coe.2 hα
  obtain ⟨κ, hκd, hακ, h⟩ := hd.2 A _ (hdO.union_mem hα' hδd)
  have hκO : IsOrd κ := hdO.mem hκd
  have hδκ : δ ∈ κ := hδ.1.1.mem_of_subset_of_mem hκO (fun z hz => mem_union.2 (.inr hz)) hακ
  have hακ' : (α : V) ∈ κ := (hdO.mem hα').mem_of_subset_of_mem hκO (fun z hz => mem_union.2 (.inl hz)) hακ
  refine ⟨⟨κ, hN.ord _ hκO⟩, coe_mem_coe.1 hκd, coe_mem_coe.1 hακ', fun l hl => ?_⟩
  have hl' : (l : V) ∈ (d : V) := coe_mem_coe.2 hl
  have hlO : IsOrd (l : V) := hdO.mem hl'
  obtain ⟨γ, hγd, hγ, hκlγ, hcof, hsm⟩ := exists_isStrongLimit_mem hd.1 hδ hδd (hdO.union_mem hκd hl')
  have hκγ : κ ∈ γ := hκO.mem_of_subset_of_mem hγ.1.1 (fun z hz => mem_union.2 (.inl hz)) hκlγ
  have hlγ : (l : V) ∈ γ := hlO.mem_of_subset_of_mem hγ.1.1 (fun z hz => mem_union.2 (.inr hz)) hκlγ
  obtain ⟨μ, P, i, hi⟩ := h γ hγd
  obtain ⟨jE, NE, E, hE, hU, h1, h2, h3, h4⟩ := cr_exists_isUltExt hN hδ hω hc ha hδκ hκγ hγ hcof hsm A.property hi
  exact hU.cr_exists_strongEmb hN hE (k := ⟨κ, hN.ord _ hκO⟩) hi.lim hi.omega_sub h1 hκγ hlγ h2 h3 h4

/-- A Woodin cardinal above `δ` is a Woodin cardinal in every inner model with the `δ`-cover and the
`δ`-approximation property. -/
theorem cr_isWoodin_classSub (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ)
    (ha : HasApprox N δ) {d : classSub N} (hd : IsWoodin (d : V)) (hδd : δ ∈ (d : V)) : haveI := hN.zfc
    IsWoodin d :=
  haveI := hN.zfc
  isWoodin_iff_hasStrongEmb.2 (cr_hasStrongEmb_classSub hN hδ hω hc ha hd.hasStrongEmb hδd)

/-- If there is a proper class of Woodin cardinals, then there is one in every inner model with the `δ`-cover and the
`δ`-approximation property. -/
theorem cr_manyWoodin_classSub (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ)
    (ha : HasApprox N δ) (hW : ManyWoodin V) : haveI := hN.zfc
    ManyWoodin (classSub N) := by
  have := hN.zfc
  intro α hα
  have hα' : IsOrd (α : V) := hN.emb.isOrd_iff.2 hα
  obtain ⟨d, h1, h2⟩ := hW _ (hα'.union hδ.1.1)
  have hdO : IsOrd d := h2.hasStrongEmb.1.1.1.1
  refine ⟨⟨d, hN.ord _ hdO⟩, coe_mem_coe.1 (hα'.mem_of_subset_of_mem hdO (fun z hz => mem_union.2 (.inl hz)) h1),
    cr_isWoodin_classSub hN hδ hω hc ha h2 (hδ.1.1.mem_of_subset_of_mem hdO (fun z hz => mem_union.2 (.inr hz)) h1)⟩

end Woodin2019
