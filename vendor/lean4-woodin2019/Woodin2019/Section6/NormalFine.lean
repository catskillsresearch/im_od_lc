module

public import Woodin2019.Section6.DownwardAbsoluteness
public import Woodin2019.Section6.HamkinsTheorem
public import Woodin2019.Section1.ExtendersBasic
public import Woodin2019.Section1.InnerModelsHereditary
public import Woodin2019.Section1.LargeCardinalsMeasurable
public import Woodin2019.Section1.LargeCardinalsSupercompact

/-!
# Normal fine ultrafilters on `P(λ)` and inner models with cover and approximation

* `IsFineP U lam`, `IsNormalP U lam` (Definition 6.42): the ultrafilter `U` on `P(λ)` is fine, it is
  normal. `IsNormalFine U κ lam`: `U` is a `κ`-complete normal fine ultrafilter on `P(λ)`.
* `isClosedSeq_ult`: the ultrapower by a `δ⁺`-complete ultrafilter is closed under `δ`-sequences.
* `IsNormalFine.cl_id`, `IsNormalFine.mem_iff`: `[id] = j_U[λ]`, and `A ∈ U` exactly if
  `j_U[λ] ∈ j_U(A)`.
* `imCls_of_subset`: a subset in `N` of a set of `j(N)` of size less than `δ` belongs to `j(N)`.
* `theorem6_43`: if `N` has the `δ`-cover and the `δ`-approximation property and `U` is a
  `δ⁺`-complete normal fine ultrafilter on `P(λ)`, then `N ∩ P(λ) ∈ U` and `U ∩ N ∈ N`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- **Definition 6.42 (1)** (`def:6.42`). The ultrafilter `U` on `P(λ)` is **fine** if
`{σ ⊆ λ | α ∈ σ} ∈ U` for all `α < λ`. -/
def IsFineP (U lam : V) : Prop := ∀ α, α ∈ lam → sep (power lam) (fun σ => α ∈ σ) ∈ U

@[defn] protected theorem DP.isFineP {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsFineP (f c) (g c) := by unfold IsFineP; prove_def

/-- **Definition 6.42 (2)** (`def:6.42`). The ultrafilter `U` on `P(λ)` is **normal** if for every
function `f : P(λ) → λ` with `{σ ⊆ λ | f(σ) ∈ σ} ∈ U` there is `α < λ` with
`{σ ⊆ λ | f(σ) = α} ∈ U`. -/
def IsNormalP (U lam : V) : Prop :=
  ∀ f, IsFunc f (power lam) lam → sep (power lam) (fun σ => app f σ ∈ σ) ∈ U →
    ∃ α, α ∈ lam ∧ sep (power lam) (fun σ => app f σ = α) ∈ U

@[defn] protected theorem DP.isNormalP {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsNormalP (f c) (g c) := by unfold IsNormalP; prove_def

/-- `U` is a `κ`-complete normal fine ultrafilter on `P(λ)`. -/
structure IsNormalFine (U κ lam : V) : Prop where
  isUF : IsUF U (power lam)
  compl : IsCompl U (power lam) κ
  normal : IsNormalP U lam
  fine : IsFineP U lam

theorem isNormalFine_iff {U κ lam : V} : IsNormalFine U κ lam ↔
    IsUF U (power lam) ∧ IsCompl U (power lam) κ ∧ IsNormalP U lam ∧ IsFineP U lam :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

@[defn] protected theorem DP.isNormalFine {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => IsNormalFine (f c) (g c) (h c) := by
  simp only [isNormalFine_iff]; prove_def

theorem IsNormalFine.mono {U κ κ' lam : V} (h : IsNormalFine U κ lam) (hκ' : κ' ⊆ κ) :
    IsNormalFine U κ' lam :=
  ⟨h.1, fun Z hZ ⟨α, hα, h1⟩ => h.2 Z hZ ⟨α, hκ' α hα, h1⟩, h.3, h.4⟩

end Defs

variable {V : Type u} [L.Structure V] [IsZFC V] {N M : V → Prop} {j : V → V} {U S δ κ l : V}

/-! ### Ultrapowers -/

/-- The ultrapower by an ultrafilter that is complete for families of size `δ` is closed under
sequences of length `δ`. -/
theorem isClosedSeq_ult {δ' : V} (hU : IsUF U S) (hc : IsCompl U S δ') (hω : omega ∈ δ')
    (hδ' : IsOrd δ') (hδ : δ ∈ δ') : IsClosedSeq (Ult U S) δ := fun f hf h => by
  have hUc := hU.isCompleteUltrafilter hc hω
  have hj := isEmbedding_jUlt hUc
  have := hj.isZFC
  have hfix : ∀ α, α ∈ δ' → jUlt U S α = α := fun α hα => lc_jUlt_fix hU hc hω hδ' hα
  obtain ⟨G, -, hG⟩ := exists_fn δ (R := fun α g => IsFn g S ∧ app f α = cl U S g)
    (fun α hα => h α hα) (DP.and (by prove_def) (DP.eq (by prove_def) (dt_cl hUc (.var 1))))
  let F : V → V := fun s => lam δ fun α => app (app G α) s
  have hFd : DT fun c : Fin 1 → V => F (c 0) := by prove_def
  have hH : IsFn (lam S F) S := isFn_lam S hFd
  let e := classEmb hj.trans
  have h1 : IsFn (cl U S (lam S F)) δ := by
    have h2 := (los_up hUc (P := fun _ c => IsFn (c 0) (c 1)) (by prove_up) ![lam S F, constFn S δ]
      fun i => by fin_cases i <;> [exact hH; exact isFn_constFn S δ]).2
        (hUc.ae_of_forall fun s hs => by
          change IsFn (app (lam S F) s) (app (constFn S δ) s)
          rw [app_lam hs hFd, app_constFn hs]; exact isFn_lam _)
    have h3 := e.isFn_iff.2 h2
    change IsFn (cl U S (lam S F)) (jUlt U S δ) at h3
    rwa [hfix δ hδ] at h3
  have h2 : f = cl U S (lam S F) := hf.ext h1 fun α hα => by
    have h3 : app (cl U S (lam S F)) α = app (cl U S (lam S F)) (jUlt U S α) := by
      rw [hfix α (hδ'.trans hα hδ)]
    rw [(hG α hα).2, h3]
    refine (lc_app_cl hUc hH (isFn_constFn S α) (hG α hα).1 (hUc.ae_of_forall fun s hs => ?_)).symm
    rw [app_lam hs hFd, app_constFn hs, app_lam hα]
  exact h2 ▸ ⟨_, hH, rfl⟩

namespace IsNormalFine

variable (hU : IsNormalFine U κ l) (hω : omega ∈ κ)

include hU hω

theorem isCompleteUltrafilter : IsCompleteUltrafilter U (power l) :=
  hU.1.isCompleteUltrafilter hU.2 hω

theorem isEmbedding : IsEmbedding (jUlt U (power l)) (Ult U (power l)) :=
  isEmbedding_jUlt (hU.isCompleteUltrafilter hω)

/-- The identity function represents `j_U[λ]` in the ultrapower. -/
theorem cl_id : cl U (power l) (lam (power l) fun s => s) = repl l (jUlt U (power l)) := by
  have hc := hU.isCompleteUltrafilter hω
  have hid : IsFn (lam (power l) fun s => s) (power l) := isFn_lam _
  refine SetModel.ext fun z => ?_
  rw [mem_repl (isEmbedding_jUlt hc).def_j]
  constructor
  · intro hz
    obtain ⟨f, hf, h1, rfl⟩ := (mem_cl hc hid).1 hz
    have h2 : AE U (power l) fun s => app f s ∈ s :=
      hc.ae_mono h1 fun s hs h => by rwa [app_lam hs] at h
    obtain ⟨g, hg, h3⟩ := lc_exists_isFunc hc hf (hc.ae_mono h2 fun s hs h => mem_power.1 hs _ h)
    have h4 := (cl_eq_iff hc hf hg.isFn).1 h3
    obtain ⟨α, hα, h5⟩ := hU.normal g hg (hc.ae_mono (hc.ae_and h2 h4) fun s _ h => h.2 ▸ h.1)
    exact ⟨α, hα, h3.trans ((cl_eq_jUlt_iff hc hg.isFn).2 h5)⟩
  · rintro ⟨x, hx, rfl⟩
    refine (jUlt_mem_cl_iff hc hid).2 (hc.ae_mono (hU.fine x hx) fun s hs h => ?_)
    rwa [app_lam hs]

theorem image_mem : Ult U (power l) (repl l (jUlt U (power l))) :=
  hU.cl_id hω ▸ ⟨_, isFn_lam _, rfl⟩

/-- A set `A ⊆ P(λ)` belongs to `U` exactly if `j_U[λ] ∈ j_U(A)`. -/
theorem mem_iff {A : V} (hA : A ⊆ power l) :
    A ∈ U ↔ repl l (jUlt U (power l)) ∈ jUlt U (power l) A := by
  rw [← hU.cl_id hω]
  exact lc_mem_iff_id_mem (hU.isCompleteUltrafilter hω) hA

theorem fix (hκ : IsOrd κ) {α : V} (hα : α ∈ κ) : jUlt U (power l) α = α :=
  lc_jUlt_fix hU.1 hU.2 hω hκ hα

end IsNormalFine

/-! ### Subsets of small elements of `j(N)` -/

/-- Let `j : V → M` fix the ordinals below the cardinal `δ` and the bounded subsets of `δ`, as it does if
its critical point is at least `δ`, and let `j(N) ⊆ N`. If `σ ∈ j(N)` has size less than `δ`, then every
subset of `σ` that belongs to `N` belongs to `j(N)`. -/
theorem imCls_of_subset (hN : IsInnerModel N) (hj : IsEmbedding j M) (hδ : IsCard δ)
    (hfix : ∀ α, α ∈ δ → j α = α) (hs : ∀ x, imCls j N x → N x) {σ A : V} (hσ : imCls j N σ)
    (hσδ : SizeLt σ δ) (hA : N A) (hAσ : A ⊆ σ) : imCls j N A := by
  have hP := isInnerModel_imCls hj hN
  have hc := isClassEmb_imCls hj hN
  obtain ⟨ζ, g, hζ, hg, hb, h1⟩ := hP.exists_enum hσ
  have hζδ := h1 δ hδ hσδ
  have ha : N (sep ζ fun ξ => app g ξ ∈ A) := hN.s1T_mem₄ (F := fun _ a b c _ => sep a fun ξ =>
    app b ξ ∈ c) (by prove_s1) (hN.ord _ hζ) (hs _ hg) hA hN.empty
  have h2 : j (sep ζ fun ξ => app g ξ ∈ A) = sep ζ fun ξ => app g ξ ∈ A := by
    refine SetModel.ext fun z => ?_
    rw [hj.lc_mem_map hδ.1 hfix ⟨ζ, hζδ, leC_of_subset fun x hx => ((mem_sep (by prove_def)).1 hx).1⟩]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [hfix x (hδ.1.trans ((mem_sep (by prove_def)).1 hx).1 hζδ)]
    · intro hz
      exact ⟨z, hz, (hfix z (hδ.1.trans ((mem_sep (by prove_def)).1 hz).1 hζδ)).symm⟩
  have h3 : A = repl (sep ζ fun ξ => app g ξ ∈ A) (app g) := SetModel.ext fun z => by
    rw [mem_repl]
    constructor
    · intro hz
      obtain ⟨ξ, hξ, rfl⟩ := hb.2 z (hAσ z hz)
      exact ⟨ξ, (mem_sep (by prove_def)).2 ⟨hξ, hz⟩, rfl⟩
    · rintro ⟨ξ, hξ, rfl⟩
      exact ((mem_sep (by prove_def)).1 hξ).2
  rw [h3]
  exact hP.s1T_mem₄ (F := fun _ a b _ _ => repl a (app b)) (by prove_s1) (h2 ▸ hc.mem _ ha) hg hg hg

/-- Let `N` have the `δ`-approximation property, let `j : V → M` have critical point greater than `δ`,
and let `j(N) ⊆ N`. Then every set `X ∈ M ∩ N` of elements of `j(N)` belongs to `j(N)`. -/
theorem imCls_of_mem_inter (hN : IsInnerModel N) (hδ : IsReg δ) (ha : HasApprox N δ)
    (hj : IsEmbedding j M) (hκ : IsCritP j κ) (hδκ : δ ∈ κ) (hs : ∀ x, imCls j N x → N x) {X : V}
    (hXM : M X) (hXN : N X) (hX : ∀ x, x ∈ X → imCls j N x) : imCls j N X := by
  have h1 := hasApproxIn_imCls hj hN ha
  rw [hκ.2.1 δ hδκ] at h1
  refine h1 X hXM hX fun τ hτ hτδ => ?_
  exact imCls_of_subset hN hj hδ.isCard (fun α hα => hκ.2.1 α (hκ.1.trans hα hδκ)) hs hτ hτδ.sizeLt
    (hN.inter hXN (hs τ hτ)) fun x hx => (mem_inter.1 hx).2

/-! ### Theorem 6.43 -/

/-- An embedding `j : V → M` that fixes the ordinals of a set `X` with `δ ∈ X` is the identity, or its
critical point is greater than `δ`. -/
theorem exists_isCritP (hj : IsEmbedding j M) (hδ : IsOrd δ) (hfix : ∀ α, α ∈ succ δ → j α = α) :
    (∃ κ, IsCritP j κ ∧ δ ∈ κ) ∨ ∀ x, j x = x := by
  by_cases h : ∃ x, j x ≠ x
  · obtain ⟨x, hx⟩ := h
    obtain ⟨κ, hκ⟩ := text1_4_moved hj.lc_isClassEmb isInnerModel_true hj.lc_isInnerModel
      ⟨x, trivial, hx⟩
    refine .inl ⟨κ, hκ, ?_⟩
    rcases hκ.1.mem_or_subset hδ.succ with h1 | h1
    · exact (hκ.2.2 (hfix κ h1)).elim
    · exact h1 δ (mem_succ.2 (.inr rfl))
  · push Not at h
    exact .inr h

/-- **Theorem 6.43** (`thm:6.43`). Let `δ` be an uncountable regular cardinal, and let `N` be an inner
model with the `δ`-cover and the `δ`-approximation property. Let `λ > δ`, and let `U` be a normal fine
`δ⁺`-complete ultrafilter on `P(λ)`. Then

1. `N ∩ P(λ) ∈ U`;
2. `U ∩ N ∈ N`.

The ordinal `λ` need not be a cardinal, and the proof does not use `λ > δ`. The proof is that of the notes: `j_U[λ]`
belongs to `j_U(N)` by the `δ`-approximation property of `j_U(N)` in `M_U`. The ultrafilter `U` may be principal,
generated by `{λ}`; then `j_U` is the identity and has no critical point, and the conclusions hold since `λ ∈ N`. -/
theorem theorem6_43 (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ)
    (ha : HasApprox N δ) (hl : IsOrd l) (hU : IsNormalFine U (cardSucc δ) l) :
    sep (power l) N ∈ U ∧ N (sep U N) := by
  have hωδ : omega ⊆ δ := hδ.1.1.1 _ hω
  obtain ⟨hr, hω'⟩ := isReg_cardSucc hωδ
  have hδ' := mem_cardSucc_self hδ.1.1 hωδ
  have hj := hU.isEmbedding hω'
  have hfix : ∀ α, α ∈ cardSucc δ → jUlt U (power l) α = α := fun α hα => hU.fix hω' hr.1.1 hα
  have hcl : IsClosedSeq (Ult U (power l)) δ := isClosedSeq_ult hU.1 hU.2 hω' hr.1.1 hδ'
  have him := hU.image_mem hω'
  have hm : ∀ {A : V}, A ⊆ power l → (A ∈ U ↔ repl l (jUlt U (power l)) ∈ jUlt U (power l) A) :=
    hU.mem_iff hω'
  have hPN : ∀ x, x ∈ sep (power l) N ↔ x ∈ power l ∧ N x := fun x => mem_sep hN.definable
  generalize jUlt U (power l) = j at *
  generalize Ult U (power l) = M at *
  have key : (∀ x, imCls j N x → N x) ∧ (∀ α, IsOrd α → N (lam (sep (Vs α) N) j)) ∧
      imCls j N (repl l j) := by
    rcases exists_isCritP hj hδ.1.1 fun α hα => hfix α (hr.1.1.1 _ (hr.1.2.2 δ hδ') α hα) with
      ⟨κ, hκ, hδκ⟩ | hid
    · obtain ⟨h1, h2⟩ := theorem6_22 hN hδ hω hc ha hj hκ hδκ hcl
      refine ⟨h1, h2, imCls_of_mem_inter hN hδ ha hj hκ hδκ h1 him ?_ fun x hx => ?_⟩
      · have h4 : ∀ ξ, ξ ∈ l → app (lam (sep (Vs l) N) j) ξ = j ξ := fun ξ hξ =>
          app_lam ((mem_sep hN.definable).2 ⟨(ord_mem_Vs_iff hl (hl.mem hξ)).2 hξ,
            hN.ord _ (hl.mem hξ)⟩) hj.def_j
        have h3 : repl l j = repl l (app (lam (sep (Vs l) N) j)) := SetModel.ext fun z => by
          rw [mem_repl hj.def_j, mem_repl]
          exact exists_congr fun ξ => and_congr_right fun hξ => by rw [h4 ξ hξ]
        rw [h3]
        exact hN.s1T_mem₄ (F := fun _ a b _ _ => repl a (app b)) (by prove_s1) (hN.ord l hl)
          (h2 l hl) hN.empty hN.empty
      · obtain ⟨ξ, hξ, rfl⟩ := (mem_repl hj.def_j).1 hx
        exact (isClassEmb_imCls hj hN).mem _ (hN.ord _ (hl.mem hξ))
    · refine ⟨fun x ⟨α, _, hx⟩ => ?_, fun α hα => ?_, succ l, hl.succ, ?_⟩
      · rw [hid] at hx
        exact ((mem_sep hN.definable).1 hx).2
      · have h3 : lam (sep (Vs α) N) j = lam (sep (Vs α) N) fun x => x :=
          (isFn_lam _ hj.def_j).ext (isFn_lam _) fun x hx => by
            rw [app_lam hx hj.def_j, app_lam hx, hid]
        rw [h3]
        exact hN.s1T_mem₄ (F := fun _ a _ _ _ => lam a fun x => x) (by prove_s1) (hN.Vs_mem hα)
          hN.empty hN.empty hN.empty
      · have h3 : repl l j = l := SetModel.ext fun x => by
          rw [mem_repl hj.def_j]
          exact ⟨fun ⟨y, hy, h⟩ => by rwa [h, hid], fun hx => ⟨x, hx, (hid x).symm⟩⟩
        rw [h3, hid, mem_sep hN.definable]
        exact ⟨(ord_mem_Vs_iff hl.succ hl).2 (mem_succ.2 (.inr rfl)), hN.ord l hl⟩
  obtain ⟨h1, h2, h3⟩ := key
  refine ⟨(hm fun x hx => ((hPN x).1 hx).1).2 ?_, ?_⟩
  · rw [hj.map_sep hN, mem_sep (isInnerModel_imCls hj hN).definable]
    exact ⟨(hm (Subset.refl _)).1 (hU.1.isCompleteUltrafilter hU.2 hω').self_mem, h3⟩
  · have hQ := hN.power_mem (hN.power_mem (hN.ord l hl))
    generalize hQd : sep (power (sep (power l) N)) N = Q at hQ
    have hQm : ∀ X, X ∈ Q ↔ X ⊆ sep (power l) N ∧ N X := fun X => by
      rw [← hQd, mem_sep hN.definable, mem_power]
    have h4 : sep U N = sep Q fun X => repl l j ∈ app (lam (sep (Vs (rk Q)) N) j) X :=
      SetModel.ext fun X => by
        rw [mem_sep hN.definable, mem_sep (by prove_def), hQm]
        have h5 : X ∈ Q → app (lam (sep (Vs (rk Q)) N) j) X = j X := fun hX => app_lam
          ((mem_sep hN.definable).2 ⟨(mem_Vs (isOrd_rk Q)).2 (rk_mem hX), ((hQm X).1 hX).2⟩) hj.def_j
        constructor
        · rintro ⟨hX, hXN⟩
          have h6 := hU.1.subset X hX
          have h7 : X ⊆ sep (power l) N := fun s hs => (hPN s).2 ⟨h6 s hs, hN.trans _ _ hXN hs⟩
          exact ⟨⟨h7, hXN⟩, by rw [h5 ((hQm X).2 ⟨h7, hXN⟩)]; exact (hm h6).1 hX⟩
        · rintro ⟨hX, h6⟩
          rw [h5 ((hQm X).2 hX)] at h6
          exact ⟨(hm fun s hs => ((hPN s).1 (hX.1 s hs)).1).2 h6, hX.2⟩
    rw [h4]
    exact hN.s1T_mem₄ (F := fun _ a b c _ => sep a fun X => b ∈ app c X) (by prove_s1) hQ
      (h1 _ h3) (h2 _ (isOrd_rk Q)) hN.empty

end Woodin2019
