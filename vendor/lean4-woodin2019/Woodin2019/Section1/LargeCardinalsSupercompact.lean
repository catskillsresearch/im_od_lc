module

public import Woodin2019.Section1.LargeCardinalsMeasurable
public import Woodin2019.Basic.Cardinals
public import SetModel.UniversallyBaire.Trees

/-!
# Strongly compact and supercompact cardinals (Section 1.3)

* `definition1_19_1`, `definition1_19_2`: the predicates `IsStronglyCompact` and `IsSupercompact` of
  the libraries are equivalent to the definitions of the notes.
* `lemma1_21`, `lemma1_23`: supercompactness and `λ`-supercompactness by elementary embeddings.
* `isMeasurable_iff_isMeas`: the measurable cardinals of Definition 1.15 are those of the library.
* `corollary1_24`: a `λ`-supercompact cardinal `κ > cof(λ)` is `|λ^{cof(λ)}|`-supercompact.
* `remark1_20_menas`, `remark1_20_least`: measurable limits of strongly compact and of supercompact
  cardinals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-! ### Supercompactness by embeddings -/

/-- If `M` contains `j[λ]`, then `M` contains `j[α]` for all `α ≤ λ`: this is the set of the elements
of `j[λ]` below the ordinal `j(α)`. -/
theorem _root_.SetModel.IsEmbedding.lc_repl_mem_of_subset {j : V → V} {M : V → Prop}
    (hj : IsEmbedding j M) {α lam : V} (hαl : α ⊆ lam)
    (h : M (repl lam j)) : M (repl α j) := by
  have := hj.isZFC
  have hm : ∀ {x z : V}, z ∈ repl x j ↔ ∃ ξ, ξ ∈ x ∧ z = j ξ := fun {x z} => mem_repl hj.def_j
  have h2 : repl α j = repl lam j ∩ j α := SetModel.ext fun z => by
    rw [mem_inter, hm, hm]
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      exact ⟨⟨ξ, hαl ξ hξ, rfl⟩, hj.mem_iff.2 hξ⟩
    · rintro ⟨⟨ξ, -, rfl⟩, h3⟩
      exact ⟨ξ, hj.mem_iff.1 h3, rfl⟩
  have h3 := (classEmb hj.trans).map_inter ⟨_, h⟩ (hj.toFun α)
  rw [h2]
  exact h3 ▸ (_ : classSub M).2

/-- The direction from embeddings to ultrafilters in Lemma 1.23: if `j : V → M` has critical point
`κ`, `λ < j(κ)` and `j[λ] ∈ M`, then `{A ⊆ P_κ(λ) | j[λ] ∈ j(A)}` is a normal fine ultrafilter. -/
theorem lc_exists_isNormalMeasure {κ lam : V} (hω : omega ∈ κ) (hl : IsOrd lam) {j : V → V}
    {M : V → Prop} (hj : IsEmbedding j M) (hκ : IsCritP j κ) (hlκ : lam ∈ j κ) (h : M (repl lam j)) :
    ∃ U, IsNormalMeasure U κ lam :=
  ⟨_, hj.isNormalMeasure_derUF hω hκ h (hj.lc_sizeLtIn_image hl hlκ h)⟩

/-- `IsLamSupercompact κ λ` in terms of `SetModel.IsNormalMeasure`. -/
theorem isLamSupercompact_iff {κ lam : V} : IsLamSupercompact κ lam ↔
    IsReg κ ∧ omega ∈ κ ∧ IsOrd lam ∧ κ ⊆ lam ∧ ∃ U, IsNormalMeasure U κ lam := by
  constructor
  · rintro ⟨h1, h2, h3, h4, U, hU⟩
    exact ⟨h1, h2, h3, h4, U, (isNormalMeasure_iff_isUF h2).2 hU⟩
  · rintro ⟨h1, h2, h3, h4, U, hU⟩
    exact ⟨h1, h2, h3, h4, U, (isNormalMeasure_iff_isUF h2).1 hU⟩

/-- **Lemma 1.23** (`lem:1.23`). Let `κ` be an uncountable regular cardinal and `λ ≥ κ`. The
following are equivalent:

1. `κ` is `λ`-supercompact;
2. there are a transitive class `M` and an elementary embedding `j : V → M` with critical point `κ`,
   `j(κ) > λ` and `{j(α) | α < λ} ∈ M`;
3. there are a transitive class `M` and an elementary embedding `j : V → M` with critical point `κ`,
   `j(κ) > λ` and `M^λ ⊆ M`.

The implication from 1 to 3 is given by the ultrapower embedding, and the one from 2 to 1 by the
ultrafilter `{A ⊆ P_κ(λ) | j[λ] ∈ j(A)}`. -/
theorem lemma1_23 {κ lam : V} (hκ : IsReg κ) (hω : omega ∈ κ) (hl : IsOrd lam) (hκl : κ ⊆ lam) : [
    IsLamSupercompact κ lam,
    ∃ (j : V → V) (M : V → Prop),
      IsEmbedding j M ∧ IsCritP j κ ∧ lam ∈ j κ ∧ M (repl lam j),
    ∃ (j : V → V) (M : V → Prop),
      IsEmbedding j M ∧ IsCritP j κ ∧ lam ∈ j κ ∧ IsClosedSeq M lam].TFAE := by
  tfae_have 1 → 3 := fun h => by
    obtain ⟨-, -, -, -, U, hU⟩ := isLamSupercompact_iff.1 h
    exact ⟨_, _, hU.lc_isEmbedding hω, hU.lc_isCritP hω hκ hκl, hU.lc_mem_map hω hκ.isCard hl,
      hU.lc_isClosedSeq hω hl⟩
  tfae_have 3 → 2 := fun ⟨j, M, hj, h1, h2, h3⟩ =>
    ⟨j, M, hj, h1, h2, (lc_isClosedSeq_iff hj hl).1 h3 _ (fun y hy => by
      obtain ⟨x, -, rfl⟩ := (mem_repl hj.def_j).1 hy
      exact hj.mem x) (repl_leC _ hj.def_j)⟩
  tfae_have 2 → 1 := fun ⟨j, M, hj, h1, h2, h3⟩ =>
    isLamSupercompact_iff.2 ⟨hκ, hω, hl, hκl, lc_exists_isNormalMeasure hω hl hj h1 h2 h3⟩
  tfae_finish

/-- **Lemma 1.21** (`lem:1.21`). Let `κ` be an uncountable regular cardinal. The following are
equivalent:

1. `κ` is a supercompact cardinal;
2. for all `λ > κ` there are a transitive class `M` and an elementary embedding `j : V → M` with
   critical point `κ`, `j(κ) > λ` and `{j(α) | α < λ} ∈ M`;
3. for all `λ > κ` there are a transitive class `M` and an elementary embedding `j : V → M` with
   critical point `κ`, `j(κ) > λ` and `M^λ ⊆ M`.

(The notes print `λ > λ` for `λ > κ`.) This is Lemma 1.23 for all `λ > κ`. -/
theorem lemma1_21 {κ : V} (hκ : IsReg κ) (hω : omega ∈ κ) : [
    IsSupercompact κ,
    ∀ lam, IsOrd lam → κ ∈ lam → ∃ (j : V → V) (M : V → Prop),
      IsEmbedding j M ∧ IsCritP j κ ∧ lam ∈ j κ ∧ M (repl lam j),
    ∀ lam, IsOrd lam → κ ∈ lam → ∃ (j : V → V) (M : V → Prop),
      IsEmbedding j M ∧ IsCritP j κ ∧ lam ∈ j κ ∧ IsClosedSeq M lam].TFAE := by
  have h1 : ∀ lam, IsOrd lam → κ ∈ lam → κ ⊆ lam := fun lam hl h => hl.1 κ h
  tfae_have 1 → 3 := fun h lam hl hκl => ((lemma1_23 hκ hω hl (h1 lam hl hκl)).out 1 3).1
    (isLamSupercompact_iff.2 ⟨hκ, hω, hl, h1 lam hl hκl, h.2.2 lam hl (h1 lam hl hκl)⟩)
  tfae_have 3 → 2 := fun h lam hl hκl => ((lemma1_23 hκ hω hl (h1 lam hl hκl)).out 3 2).1
    (h lam hl hκl)
  tfae_have 2 → 1 := fun h => ⟨hκ.1.1, hω, fun lam hl hκl => by
    -- for `λ = κ` restrict the embedding for `κ + 1`
    obtain ⟨j, M, hj, h2, h3, h4⟩ := h (succ lam) hl.succ
      (hκ.1.1.mem_of_subset hl.succ (fun z hz => mem_succ.2 (.inl (hκl z hz))) fun h => by
        have := hκl lam (h ▸ mem_succ.2 (.inr rfl))
        exact mem_irrefl _ this)
    exact lc_exists_isNormalMeasure hω hl hj h2
      ((hj.lc_isOrd_map hκ.1.1).trans (mem_succ.2 (.inr rfl)) h3)
      (hj.lc_repl_mem_of_subset (fun z hz => mem_succ.2 (.inl hz)) h4)⟩
  tfae_finish

/-- **Definition 1.19(2)** (`def:1.19(2)`). The cardinal `κ` is **supercompact** if and only if it is
an uncountable regular cardinal and for all `λ > κ` there is a `κ`-complete, normal, fine ultrafilter
on `P_κ(λ)`. -/
theorem definition1_19_2 {κ : V} : IsSupercompact κ ↔ IsReg κ ∧ omega ∈ κ ∧
    ∀ lam, IsOrd lam → κ ∈ lam →
      ∃ U, IsUF U (Pk κ lam) ∧ IsCompl U (Pk κ lam) κ ∧ IsNormal U κ lam ∧ IsFine U κ lam := by
  constructor
  · intro h
    exact ⟨h.isInacc.1, h.2.1, fun lam hl hκl => (h.2.2 lam hl (hl.1 κ hκl)).imp fun U hU =>
      (isNormalMeasure_iff_isUF h.2.1).1 hU⟩
  · rintro ⟨hκ, hω, h⟩
    refine ((lemma1_21 hκ hω).out 1 3).2 fun lam hl hκl => ?_
    have h1 : IsLamSupercompact κ lam := ⟨hκ, hω, hl, hl.1 κ hκl, h lam hl hκl⟩
    exact ((lemma1_23 hκ hω hl (hl.1 κ hκl)).out 1 3).1 h1

/-- The critical point `κ` of an elementary embedding `j : V → M` is inaccessible, if it is regular
and uncountable. If `i : κ → P(α)` is one-to-one, where `α < κ`, then the set `A = j(i)(κ) ⊆ α`
satisfies `j(A) = A`, and so `A = i(ξ) = j(i)(ξ)` for some `ξ < κ`. -/
theorem _root_.SetModel.IsEmbedding.lc_isInacc {j : V → V} {M : V → Prop}
    (hj : IsEmbedding j M) {κ : V} (hκ : IsReg κ) (hω : omega ∈ κ) (hc : IsCritP j κ) :
    IsInacc κ := by
  refine ⟨hκ, hω, fun α hα => ?_⟩
  rw [hκ.isCard.sizeLt_iff]
  rintro ⟨i, hi⟩
  have hO := hκ.1.1
  have hi' := hj.lc_isInj_iff.2 hi
  have hκκ := hj.lc_crit_mem hc
  have hfix := hc.2.1
  -- the subset `A = j(i)(κ)` of `α`
  have h1 := hi'.1.app_mem hκκ
  have hA : app (j i) κ ⊆ α := by
    have h2 := (hj.lc_d0_iff (P := fun _ c => ∀ x, x ∈ c 0 → ∀ z, z ∈ x → z ∈ c 1) (by prove_d0)
      ![power α, α]).2 (fun x hx => mem_power.1 hx) _ h1
    change ∀ z, z ∈ app (j i) κ → z ∈ j α at h2
    rwa [hfix α hα] at h2
  have hjA : j (app (j i) κ) = app (j i) κ := SetModel.ext fun z => by
    rw [hj.lc_mem_map hO hfix ⟨α, hα, leC_of_subset hA⟩]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [hfix x (hO.trans (hA x hx) hα)]
    · intro hz
      exact ⟨z, hz, (hfix z (hO.trans (hA z hz) hα)).symm⟩
  obtain ⟨ξ, hξ, h2⟩ := (hj.lc_d0_iff (P := fun _ c => ∃ ξ, ξ ∈ c 0 ∧ c 1 = app (c 2) ξ)
    (by prove_d0) ![κ, app (j i) κ, i]).1 ⟨κ, hκκ, hjA⟩
  change ξ ∈ κ at hξ
  have h3 : app (j i) κ = app (j i) ξ := by
    rw [← hjA, show app (j i) κ = app i ξ from h2, hj.map_app, hfix ξ hξ]
  have h4 := hi'.2 _ _ hκκ ((hj.lc_isOrd_map hO).trans hξ hκκ) h3
  exact mem_irrefl κ (by rwa [← h4] at hξ)

/-- The measurable cardinals of Definition 1.15 are those of the library: `SetModel.IsMeas κ` says that
`κ` is inaccessible and that there is a normal fine ultrafilter on `P_κ(κ)`, that is, that the
inaccessible cardinal `κ` is `κ`-supercompact.

A `κ`-complete non-principal ultrafilter on `κ` has an ultrapower embedding `j` with critical point
`κ`, and `j[κ] = κ`, so Lemma 1.23 applies. Conversely, if `j : V → M` has critical point `κ`, then
`{A ⊆ κ | κ ∈ j(A)}` is a `κ`-complete non-principal ultrafilter on `κ`. -/
theorem isMeasurable_iff_isMeas {κ : V} : IsMeasurable κ ↔ IsMeas κ := by
  constructor
  · rintro ⟨hκ, hω, U, hU, hn, hc⟩
    have hj := isEmbedding_jUlt (hU.isCompleteUltrafilter hc hω)
    obtain ⟨hfix, hκκ, hcr⟩ := text1_3_crit hκ hω hU hn hc
    have h1 : repl κ (jUlt U κ) = κ := SetModel.ext fun z => by
      rw [mem_repl hj.def_j]
      exact ⟨fun ⟨x, hx, h⟩ => by rwa [h, hfix x hx], fun hz => ⟨z, hz, (hfix z hz).symm⟩⟩
    exact ⟨hj.lc_isInacc hκ hω hcr, lc_exists_isNormalMeasure hω hκ.1.1 hj hcr hκκ
      (h1.symm ▸ hj.ord_mem hκ.1.1)⟩
  · rintro ⟨hi, U, hU⟩
    have hκ := hi.1
    have hω := hi.2.1
    have hj := hU.lc_isEmbedding hω
    have hcr := hU.lc_isCritP hω hκ (Subset.refl _)
    have hκκ := hj.lc_crit_mem hcr
    refine ⟨hκ, hω, _, hj.isUF_derUF hκκ, fun a ha h => ?_, hj.isCompl_derUF hκκ hcr.1 hcr.2.1⟩
    have h1 := (hj.lc_d0_iff (P := fun _ c => ∀ x, x ∈ c 0 → x = c 1) (by prove_d0)
      ![upair a a, a]).2 (fun x hx => (mem_upair.1 hx).elim id id) κ (hj.mem_derUF.1 h).2
    have h2 : κ = a := h1.trans (hcr.2.1 a ha)
    exact mem_irrefl κ (by rwa [← h2] at ha)

/-- **Corollary 1.24** (`cor:1.24`). Let `κ` be `λ`-supercompact with `cof(λ) < κ`, and let
`γ = |λ^{cof(λ)}|`. Then `κ` is `γ`-supercompact.

Let `j : V → M` be the ultrapower embedding for `λ`, and let `θ = cof(λ)`. The sets `j(s)` for
`s : θ → λ` are the functions from `θ` to `j[λ]` in `M`, and these form a set in `M`. A function from
`λ^θ` onto `γ` gives `j[γ] ∈ M`, and `γ < j(κ)` since `j(κ)` is inaccessible in `M`. So Lemma 1.23
applies. -/
theorem corollary1_24 {κ lam γ : V} (h : IsLamSupercompact κ lam) (hc : cof lam ∈ κ)
    (hγ : IsCard γ) (h1 : funcs (cof lam) lam ≼ᶜ γ) (h2 : γ ≼ᶜ funcs (cof lam) lam) :
    IsLamSupercompact κ γ := by
  obtain ⟨hκ, hω, hl, hκl, U, hU⟩ := isLamSupercompact_iff.1 h
  have hj := hU.lc_isEmbedding hω
  have hcr := hU.lc_isCritP hω hκ hκl
  have hM := hU.lc_image_mem hω
  have hsl := hU.lc_sizeLtIn hω
  generalize jUlt U (Pk κ lam) = j at hj hcr hM hsl
  generalize Ult U (Pk κ lam) = M at hj hM hsl
  have := hj.isZFC
  let e := classEmb hj.trans
  have hO := hκ.1.1
  have hfix := hcr.2.1
  have hκκ := hj.lc_crit_mem hcr
  have hjκ := hj.lc_isOrd_map hO
  have hinacc := hj.lc_isInacc hκ hω hcr
  -- `κ ≤ γ`
  obtain ⟨θ₀, hθ₀⟩ : ∃ ξ, ξ ∈ cof lam := by
    obtain ⟨f, -, h3⟩ := exists_isCofFn hl
    obtain ⟨ξ, hξ, -⟩ := h3 _ (hκl _ hω)
    exact ⟨ξ, hξ⟩
  have hlγ : lam ≼ᶜ γ := (leC_of (y := funcs (cof lam) lam) (F := constFn (cof lam))
    (fun x hx => mem_funcs.2 ((isFn_constFn _ _).isFunc fun ξ hξ => by rwa [app_constFn hξ]))
      (fun x y _ _ h => by
        have h3 := congrArg (fun f => app f θ₀) h
        simp only [app_constFn hθ₀] at h3
        exact h3) (by unfold constFn; prove_def)).trans h1
  have hκγ : κ ⊆ γ := (hγ.1.mem_or_subset hO).resolve_left fun h3 =>
    hκ.isCard.2 γ h3 ((leC_of_subset hκl).trans hlγ)
  refine ((lemma1_23 hκ hω hγ.1 hκγ).out 1 2).2 ?_
  refine ⟨j, M, hj, hcr, ?_⟩
  -- a function from `λ^θ` onto `γ`, for `θ = cof(λ)`
  generalize hθ : cof lam = θ at hc h1 h2
  obtain ⟨g, hg, hginj⟩ := h2
  obtain ⟨p, hp, hp'⟩ := exists_fn (R := fun s x => x ∈ γ ∧ ∀ y, y ∈ γ → app g y = s → x = y)
    (funcs θ lam) fun s _ => by
      by_cases h3 : ∃ y, y ∈ γ ∧ app g y = s
      · obtain ⟨y, hy, h3⟩ := h3
        exact ⟨y, hy, fun y' hy' h4 => hginj _ _ hy hy' (h3.trans h4.symm)⟩
      · exact ⟨_, hκγ _ hω, fun y hy h4 => (h3 ⟨y, hy, h4⟩).elim⟩
  have hθO := hO.mem hc
  let a : classSub M := ⟨repl lam j, hM⟩
  let t : classSub M := ⟨θ, hj.ord_mem hθO⟩
  have ham : ∀ z, z ∈ (a : V) ↔ ∃ ξ, ξ ∈ lam ∧ z = j ξ := fun z => mem_repl hj.def_j
  -- the functions from `θ` to `j[λ]` are the sets `j(s)` for `s : θ → λ`
  have hT : ∀ z, z ∈ ((funcs t a : classSub M) : V) ↔ ∃ s, s ∈ funcs θ lam ∧ z = j s := fun z => by
    have hjs : ∀ s, IsFunc s θ lam → IsFn (j s) θ ∧ ∀ ξ, ξ ∈ θ → app (j s) ξ = j (app s ξ) :=
      fun s hs => by
        have h3 := hj.isFn_iff.2 hs.isFn
        rw [hfix θ hc] at h3
        refine ⟨h3, fun ξ hξ => ?_⟩
        rw [hj.map_app, hfix ξ (hO.trans hξ hc)]
    constructor
    · intro hz
      have hzM := hj.trans _ _ (funcs t a : classSub M).2 hz
      have h3 : IsFunc (⟨z, hzM⟩ : classSub M) t a := mem_funcs.1 (coe_mem_coe.1 hz)
      have h4 : IsFunc z θ (a : V) := e.isFunc_iff.2 h3
      obtain ⟨s, hs, hs'⟩ := exists_fn (R := fun ξ x => x ∈ lam ∧ app z ξ = j x) θ
        (fun ξ hξ => (ham _).1 (h4.app_mem hξ)) (by
          have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := hj.dt
          prove_def)
      have h5 : IsFunc s θ lam := hs.isFunc fun ξ hξ => (hs' ξ hξ).1
      refine ⟨s, mem_funcs.2 h5, h4.isFn.ext (hjs s h5).1 fun ξ hξ => ?_⟩
      rw [(hjs s h5).2 ξ hξ, (hs' ξ hξ).2]
    · rintro ⟨s, hs, rfl⟩
      have h3 := hjs s (mem_funcs.1 hs)
      have h4 : IsFunc (j s) θ (a : V) := h3.1.isFunc fun ξ hξ => by
        rw [h3.2 ξ hξ]
        exact (ham _).2 ⟨_, (mem_funcs.1 hs).app_mem hξ, rfl⟩
      exact coe_mem_coe.2 (mem_funcs.2 (e.isFunc_iff.1 h4) : hj.toFun s ∈ funcs t a)
  -- `j[γ]` is the image of this set under `j(p)`
  let b : classSub M := repl (funcs t a) (app (hj.toFun p))
  have hb : (b : V) = repl γ j := by
    have h3 : (b : V) = repl ((funcs t a : classSub M) : V) (app (j p)) :=
      e.map_repl (F' := app (j p)) (fun w _ => e.map_app _ _)
    rw [h3]
    refine SetModel.ext fun z => ?_
    rw [mem_repl, mem_repl hj.def_j]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨s, hs, rfl⟩ := (hT y).1 hy
      exact ⟨_, (hp' s hs).1, (hj.map_app _ _).symm⟩
    · rintro ⟨x, hx, rfl⟩
      have h4 := hg.app_mem hx
      refine ⟨_, (hT _).2 ⟨_, h4, rfl⟩, ?_⟩
      rw [← hj.map_app, (hp' _ h4).2 x hx rfl]
  refine ⟨?_, hb ▸ b.2⟩
  -- the size of `j[γ]` in `M`
  have hN : IsInacc (hj.toFun κ) := (hj.up_iff (P := fun _ c => IsInacc (c 0))
    (by unfold IsInacc; prove_up) ![κ]).2 hinacc
  have hs := hN.smallCard
  have h3 : SizeLt a (hj.toFun κ) := (sizeLtIn_iff hj.trans a (hj.toFun κ)).1 hsl
  have h4 : SizeLt t (hj.toFun κ) := ⟨t, coe_mem_coe.1 (hjκ.trans hc hκκ), .refl _⟩
  have h5 : SizeLt b (hj.toFun κ) := SmallCard.repl (by prove_def)
    (SmallCard.subset (fun f hf => mem_power.2 (mem_funcs.1 hf).1) (hN.power (hs.prod h4 h3)))
  have hbO : ∀ x : classSub M, x ∈ b → IsOrd x := fun x hx => by
    have h6 := coe_mem_coe.2 hx
    rw [hb] at h6
    obtain ⟨ξ, hξ, h7⟩ := (mem_repl hj.def_j).1 h6
    refine e.isOrd_iff.1 ?_
    rw [show e x = j ξ from h7]
    exact hj.lc_isOrd_map (hγ.1.mem hξ)
  have h6 := coe_mem_coe.2 (otp_mem hN.1.isCard hbO h5)
  have h7 : ((col b b : classSub M) : V) = γ :=
    (e.map_col b b).trans (by
      rw [show e b = repl γ j from hb]
      exact hj.lc_otp_image hγ.1)
  rwa [h7] at h6

/-! ### Strongly compact cardinals and measurable limits -/

/-- The projection `σ ↦ σ ∩ λ` sends a `κ`-complete fine ultrafilter on `P_κ(λ')` to one on
`P_κ(λ)`, for `λ ⊆ λ'`. -/
theorem lc_exists_fine_of_subset {κ lam lam' U : V} (hl : lam ⊆ lam') (hU : IsUF U (Pk κ lam'))
    (hc : IsCompl U (Pk κ lam') κ) (hf : IsFine U κ lam') :
    ∃ W, IsUF W (Pk κ lam) ∧ IsCompl W (Pk κ lam) κ ∧ IsFine W κ lam := by
  have hF : ∀ σ, σ ∈ Pk κ lam' → σ ∩ lam ∈ Pk κ lam := fun σ hσ =>
    mem_Pk.2 ⟨fun x hx => (mem_inter.1 hx).2,
      SmallCard.subset (fun x hx => (mem_inter.1 hx).1) (mem_Pk.1 hσ).2⟩
  have hs : ∀ A σ, σ ∈ sep (Pk κ lam') (fun σ => σ ∩ lam ∈ A) ↔ σ ∈ Pk κ lam' ∧ σ ∩ lam ∈ A :=
    fun A σ => mem_sep
  have hW : ∀ A, A ∈ sep (power (Pk κ lam)) (fun A => sep (Pk κ lam') (fun σ => σ ∩ lam ∈ A) ∈ U) ↔
      A ⊆ Pk κ lam ∧ sep (Pk κ lam') (fun σ => σ ∩ lam ∈ A) ∈ U := fun A => by
    rw [mem_sep, mem_power]
  have hsub : ∀ A, sep (Pk κ lam') (fun σ => σ ∩ lam ∈ A) ⊆ Pk κ lam' := fun A σ hσ =>
    ((hs A σ).1 hσ).1
  refine ⟨_, ⟨fun A hA => ((hW A).1 hA).1, fun h => ?_, fun A B hA hB => ?_, fun A B hA hAB hB => ?_,
    fun A hA => ?_⟩, fun Z hZ hZs => ?_, fun α hα => ?_⟩
  · have h1 := ((hW _).1 h).2
    rw [eq_empty_iff.2 fun σ hσ => notMem_empty _ ((hs ∅ σ).1 hσ).2] at h1
    exact hU.empty_notMem h1
  · obtain ⟨h1, h2⟩ := (hW A).1 hA
    obtain ⟨h3, h4⟩ := (hW B).1 hB
    refine (hW _).2 ⟨fun σ hσ => h1 σ (mem_inter.1 hσ).1, hU.mono _ _ (hU.inter _ _ h2 h4)
      (fun σ hσ => ?_) (hsub _)⟩
    obtain ⟨h5, h6⟩ := mem_inter.1 hσ
    exact (hs _ σ).2 ⟨((hs A σ).1 h5).1, mem_inter.2 ⟨((hs A σ).1 h5).2, ((hs B σ).1 h6).2⟩⟩
  · obtain ⟨h1, h2⟩ := (hW A).1 hA
    exact (hW B).2 ⟨hB, hU.mono _ _ h2 (fun σ hσ => (hs B σ).2 ⟨((hs A σ).1 hσ).1,
      hAB _ ((hs A σ).1 hσ).2⟩) (hsub B)⟩
  · refine (hU.ultra _ (hsub A)).imp (fun h => (hW A).2 ⟨hA, h⟩) fun h =>
      (hW _).2 ⟨fun σ hσ => (mem_sdiff.1 hσ).1, hU.mono _ _ h (fun σ hσ => ?_) (hsub _)⟩
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hσ
    exact (hs _ σ).2 ⟨h1, mem_sdiff.2 ⟨hF σ h1, fun h3 => h2 ((hs A σ).2 ⟨h1, h3⟩)⟩⟩
  · refine (hW _).2 ⟨fun σ hσ => (mem_interIn.1 hσ).1, ?_⟩
    refine hU.mono _ _ (hc (repl Z fun A => sep (Pk κ lam') fun σ => σ ∩ lam ∈ A) (fun B hB => ?_)
      (SmallCard.repl (by prove_def) hZs)) (fun σ hσ => ?_) (hsub _)
    · obtain ⟨A, hA, rfl⟩ := (mem_repl).1 hB
      exact ((hW A).1 (hZ A hA)).2
    · obtain ⟨h1, h2⟩ := mem_interIn.1 hσ
      exact (hs _ σ).2 ⟨h1, mem_interIn.2 ⟨hF σ h1, fun A hA =>
        ((hs A σ).1 (h2 _ ((mem_repl).2 ⟨A, hA, rfl⟩))).2⟩⟩
  · have hm : ∀ σ, σ ∈ sep (Pk κ lam) (fun σ => α ∈ σ) ↔ σ ∈ Pk κ lam ∧ α ∈ σ := fun σ => mem_sep
    refine (hW _).2 ⟨fun σ hσ => ((hm σ).1 hσ).1, hU.mono _ _ (hf α (hl α hα)) (fun σ hσ => ?_)
      (hsub _)⟩
    obtain ⟨h1, h2⟩ := (mem_sep (P := fun σ => α ∈ σ)).1 hσ
    exact (hs _ σ).2 ⟨h1, (hm _).2 ⟨hF σ h1, mem_inter.2 ⟨h2, hα⟩⟩⟩

/-- The ultrafilters in the definition of `SetModel.IsStronglyCompact` are the `κ`-complete fine
ultrafilters on `P_κ(λ)`. -/
theorem isFineUltrafilter_iff_isUF {κ lam U : V} (hω : omega ∈ κ) :
    (IsFineUltrafilter U κ lam ∧ ∀ α f, α ∈ κ → IsFunc f α U →
      sep (Pk κ lam) (fun s => ∀ ξ, ξ ∈ α → s ∈ app f ξ) ∈ U) ↔
    IsUF U (Pk κ lam) ∧ IsCompl U (Pk κ lam) κ ∧ IsFine U κ lam := by
  constructor
  · rintro ⟨hU, hc⟩
    have hS : Pk κ lam ∈ U := by
      rcases hU.ultra _ (Subset.refl _) with h | h
      · exact h
      · rw [eq_empty_iff.2 fun σ hσ => (mem_sdiff.1 hσ).2 (mem_sdiff.1 hσ).1] at h
        exact (hU.empty_notMem h).elim
    have hcomp : IsCompl U (Pk κ lam) κ := fun Z hZ ⟨α, hα, i, hi, hinj⟩ => by
      obtain ⟨f, hf, hf'⟩ := exists_fn (R := fun ξ A => A ∈ U ∧ ∀ B, B ∈ Z → app i B = ξ → A = B) α
        fun ξ _ => by
          by_cases h : ∃ B, B ∈ Z ∧ app i B = ξ
          · obtain ⟨B, hB, h⟩ := h
            exact ⟨B, hZ B hB, fun B' hB' h' => hinj _ _ hB hB' (h.trans h'.symm)⟩
          · exact ⟨_, hS, fun B hB h' => (h ⟨B, hB, h'⟩).elim⟩
      refine hU.mono _ _ (hc α f hα (hf.isFunc fun ξ hξ => (hf' ξ hξ).1)) (fun σ hσ => ?_)
        fun σ hσ => (mem_interIn.1 hσ).1
      obtain ⟨h1, h2⟩ := (mem_sep (P := fun s => ∀ ξ, ξ ∈ α → s ∈ app f ξ)).1 hσ
      refine mem_interIn.2 ⟨h1, fun B hB => ?_⟩
      have h3 := hi.app_mem hB
      exact (hf' _ h3).2 B hB rfl ▸ h2 _ h3
    refine ⟨⟨hU.subset, hU.empty_notMem, fun A B hA hB => ?_, hU.mono, hU.ultra⟩, hcomp, hU.fine⟩
    refine hU.mono _ _ (hcomp (upair A B) (fun C hC => ?_) ?_) (fun σ hσ => ?_)
      fun σ hσ => hU.subset A hA σ (mem_inter.1 hσ).1
    · rcases mem_upair.1 hC with rfl | rfl <;> assumption
    · have h1 : upair A B = upair A A ∪ upair B B := SetModel.ext fun x => by
        simp [mem_union, mem_upair]
      rw [h1]
      exact ⟨omega, hω, fins_leC_omega (insert_mem_fins (singleton_mem_fins hA) hB)⟩
    · obtain ⟨-, h2⟩ := mem_interIn.1 hσ
      exact mem_inter.2 ⟨h2 A (mem_upair.2 (.inl rfl)), h2 B (mem_upair.2 (.inr rfl))⟩
  · rintro ⟨hU, hc, hf⟩
    have h1 : ∀ α f, α ∈ κ → IsFunc f α U →
        sep (Pk κ lam) (fun s => ∀ ξ, ξ ∈ α → s ∈ app f ξ) ∈ U := fun α f hα hfα => by
      refine hU.mono _ _ (hc (repl α (app f)) (fun z hz => ?_) ⟨α, hα, repl_leC _⟩)
        (fun s hs => ?_) fun s hs => ((mem_sep).1 hs).1
      · obtain ⟨k, hk, rfl⟩ := (mem_repl).1 hz
        exact hfα.app_mem hk
      · obtain ⟨h1, h2⟩ := mem_interIn.1 hs
        exact (mem_sep).2 ⟨h1, fun k hk => h2 _ ((mem_repl).2 ⟨k, hk, rfl⟩)⟩
    exact ⟨⟨hU.subset, hU.empty_notMem, hU.mono, hU.ultra, fun f => h1 omega f hω, hf⟩, h1⟩

/-- **Definition 1.19(1)** (`def:1.19(1)`). The cardinal `κ` is **strongly compact** if and only if
it is an uncountable regular cardinal and for all `λ > κ` there is a `κ`-complete fine ultrafilter
on `P_κ(λ)`. In the definition of the library `κ` is a cardinal, and `λ` ranges over the cardinals
`λ ≥ κ`. The regularity of `κ` follows: otherwise a `κ`-complete fine ultrafilter on `P_κ(κ)` contains
the set of the `σ` with `σ = κ`. -/
theorem definition1_19_1 {κ : V} : IsStronglyCompact κ ↔ IsReg κ ∧ omega ∈ κ ∧
    ∀ lam, IsOrd lam → κ ∈ lam →
      ∃ U, IsUF U (Pk κ lam) ∧ IsCompl U (Pk κ lam) κ ∧ IsFine U κ lam := by
  constructor
  · rintro ⟨hκ, hω, h⟩
    have hO := hκ.1
    have hωκ : omega ⊆ κ := hO.1 _ hω
    refine ⟨⟨hκ.isLim hωκ, fun α hα f hf => ?_⟩, hω, fun lam hl hκl => ?_⟩
    · -- if `f : α → κ` were cofinal, then `κ` would belong to the ultrafilter
      obtain ⟨U, hU⟩ := h κ hκ (Subset.refl _)
      obtain ⟨hU, hc, hfi⟩ := (isFineUltrafilter_iff_isUF hω).1 hU
      by_contra hne
      push Not at hne
      have hm : ∀ x σ, σ ∈ sep (Pk κ κ) (fun σ => x ∈ σ) ↔ σ ∈ Pk κ κ ∧ x ∈ σ := fun x σ => mem_sep
      have h1 : ∀ β, β ∈ κ → sep (Pk κ κ) (fun σ => β ⊆ σ) ∈ U := fun β hβ => by
        refine hU.mono _ _ (hc (repl β fun x => sep (Pk κ κ) fun σ => x ∈ σ) (fun A hA => ?_)
          ⟨β, hβ, repl_leC _⟩) (fun σ hσ => ?_) fun σ hσ => ((mem_sep).1 hσ).1
        · obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hA
          exact hfi x (hO.trans hx hβ)
        · obtain ⟨h1, h2⟩ := mem_interIn.1 hσ
          exact (mem_sep).2 ⟨h1, fun x hx => ((hm x σ).1 (h2 _ ((mem_repl).2 ⟨x, hx, rfl⟩))).2⟩
      have h2 := hc (repl α fun ξ => sep (Pk κ κ) fun σ => app f ξ ⊆ σ) (fun A hA => by
        obtain ⟨ξ, hξ, rfl⟩ := (mem_repl).1 hA
        exact h1 _ (hf.app_mem hξ)) ⟨α, hα, repl_leC _⟩
      have hne2 : ∃ σ, σ ∈ interIn (Pk κ κ) (repl α fun ξ => sep (Pk κ κ) fun σ => app f ξ ⊆ σ) := by
        by_contra h3
        push Not at h3
        exact hU.empty_notMem (eq_empty_iff.2 h3 ▸ h2)
      obtain ⟨σ, hσ⟩ := hne2
      obtain ⟨h3, h4⟩ := mem_interIn.1 hσ
      obtain ⟨-, μ, hμ, h5⟩ := mem_Pk.1 h3
      refine hκ.2 μ hμ ((leC_of_subset fun x hx => ?_).trans h5)
      obtain ⟨ξ, hξ, h6⟩ := hne _ ((hκ.isLim hωκ).2.2 x hx)
      refine ((mem_sep (P := fun σ => app f ξ ⊆ σ)).1 (h4 _ ((mem_repl).2 ⟨ξ, hξ, rfl⟩))).2 x ?_
      exact ((hO.mem (hf.app_mem hξ)).not_mem_iff ((hκ.isLim hωκ).2.2 x hx |> hO.mem)).1 h6 x
        (mem_succ.2 (.inr rfl))
    · -- project from a cardinal above `λ`
      obtain ⟨l, hl', hll⟩ := exists_isReg_mem lam hl
      obtain ⟨U, hU⟩ := h l hl'.isCard fun x hx =>
        hl'.1.1.trans (hl.trans hx hκl) hll
      obtain ⟨h1, h2, h3⟩ := (isFineUltrafilter_iff_isUF hω).1 hU
      exact lc_exists_fine_of_subset (hl'.1.1.1 _ hll) h1 h2 h3
  · rintro ⟨hκ, hω, h⟩
    have hO := hκ.1.1
    refine ⟨hκ.isCard, hω, fun l hl hκl => ?_⟩
    obtain ⟨U, h1, h2, h3⟩ := h (succ l) hl.1.succ (hO.mem_of_subset_of_mem hl.1.succ hκl
      (mem_succ.2 (.inr rfl)))
    obtain ⟨W, hW⟩ := lc_exists_fine_of_subset (fun x hx => mem_succ.2 (.inl hx)) h1 h2 h3
    exact ⟨W, (isFineUltrafilter_iff_isUF hω).2 hW⟩

/-- **Remark 1.20, the theorem of Menas** (`rem:1.20-menas`). A measurable cardinal that is a limit
of strongly compact cardinals is strongly compact.

Let `D` be a `κ`-complete non-principal ultrafilter on `κ`. For `α < κ` let `δ_α` be a strongly
compact cardinal with `α < δ_α < κ`, and let `W_α` be a `δ_α`-complete fine ultrafilter on
`P_{δ_α}(λ)`. Then `{A ⊆ P_κ(λ) | {α < κ | A ∩ P_{δ_α}(λ) ∈ W_α} ∈ D}` is a `κ`-complete fine
ultrafilter on `P_κ(λ)`. -/
theorem remark1_20_menas {κ : V} (hκ : IsMeasurable κ)
    (h : ∀ α, α ∈ κ → ∃ δ, δ ∈ κ ∧ α ∈ δ ∧ IsStronglyCompact δ) : IsStronglyCompact κ := by
  obtain ⟨hκ, hω, D, hD, hDn, hDc⟩ := hκ
  have hDu := text1_3_uniform hκ hD hDn hDc
  have hO := hκ.1.1
  have hDω := hD.isCompleteUltrafilter hDc hω
  refine definition1_19_1.2 ⟨hκ, hω, fun lam hl hκl => ?_⟩
  obtain ⟨d, -, hd⟩ := exists_fn (R := fun α δ => δ ∈ κ ∧ α ∈ δ ∧ IsStronglyCompact δ) κ h
  obtain ⟨w, -, hw⟩ := exists_fn (R := fun α w => IsUF w (Pk (app d α) lam) ∧
    IsCompl w (Pk (app d α) lam) (app d α) ∧ IsFine w (app d α) lam) κ fun α hα =>
      (definition1_19_1.1 (hd α hα).2.2).2.2 lam hl (hl.trans (hd α hα).1 hκl)
  have hPk : ∀ α, α ∈ κ → Pk (app d α) lam ⊆ Pk κ lam := fun α hα σ hσ => by
    obtain ⟨h1, μ, hμ, h2⟩ := mem_Pk.1 hσ
    exact mem_Pk.2 ⟨h1, μ, hO.trans hμ (hd α hα).1, h2⟩
  have hW : ∀ A, A ∈ sep (power (Pk κ lam)) (fun A =>
      sep κ (fun α => A ∩ Pk (app d α) lam ∈ app w α) ∈ D) ↔
      A ⊆ Pk κ lam ∧ AE D κ fun α => A ∩ Pk (app d α) lam ∈ app w α := fun A => by
    rw [mem_sep, mem_power]; rfl
  refine ⟨_, ⟨fun A hA => ((hW A).1 hA).1, fun h0 => ?_, fun A B hA hB => ?_,
    fun A B hA hAB hB => ?_, fun A hA => ?_⟩, fun Z hZ hZs => ?_, fun x hx => ?_⟩
  · obtain ⟨α, hα, h1⟩ := hDω.ae_exists ((hW _).1 h0).2
    refine (hw α hα).1.empty_notMem ?_
    rwa [eq_empty_iff.2 fun σ hσ => notMem_empty _ (mem_inter.1 hσ).1] at h1
  · obtain ⟨h1, h2⟩ := (hW A).1 hA
    obtain ⟨-, h4⟩ := (hW B).1 hB
    refine (hW _).2 ⟨fun σ hσ => h1 σ (mem_inter.1 hσ).1, hDω.ae_mono (hDω.ae_and h2 h4)
      fun α hα h5 => ?_⟩
    refine (hw α hα).1.mono _ _ ((hw α hα).1.inter _ _ h5.1 h5.2) (fun σ hσ => ?_)
      fun σ hσ => (mem_inter.1 hσ).2
    obtain ⟨h6, h7⟩ := mem_inter.1 hσ
    exact mem_inter.2 ⟨mem_inter.2 ⟨(mem_inter.1 h6).1, (mem_inter.1 h7).1⟩, (mem_inter.1 h6).2⟩
  · refine (hW B).2 ⟨hB, hDω.ae_mono ((hW A).1 hA).2 fun α hα h5 => ?_⟩
    exact (hw α hα).1.mono _ _ h5 (fun σ hσ => mem_inter.2 ⟨hAB σ (mem_inter.1 hσ).1,
      (mem_inter.1 hσ).2⟩) fun σ hσ => (mem_inter.1 hσ).2
  · by_cases h1 : AE D κ fun α => A ∩ Pk (app d α) lam ∈ app w α
    · exact .inl ((hW A).2 ⟨hA, h1⟩)
    · refine .inr ((hW _).2 ⟨fun σ hσ => (mem_sdiff.1 hσ).1, ?_⟩)
      refine hDω.ae_mono ((hDω.ae_not (P := fun α => A ∩ Pk (app d α) lam ∈ app w α)).2 h1)
        fun α hα h2 => ?_
      have h3 := ((hw α hα).1.ultra (A ∩ Pk (app d α) lam) fun σ hσ =>
        (mem_inter.1 hσ).2).resolve_left h2
      refine (hw α hα).1.mono _ _ h3 (fun σ hσ => ?_) fun σ hσ => (mem_inter.1 hσ).2
      obtain ⟨h4, h5⟩ := mem_sdiff.1 hσ
      exact mem_inter.2 ⟨mem_sdiff.2 ⟨hPk α hα σ h4, fun h6 => h5 (mem_inter.2 ⟨h6, h4⟩)⟩, h4⟩
  · refine (hW _).2 ⟨fun σ hσ => (mem_interIn.1 hσ).1, ?_⟩
    have h1 : AE D κ fun α => ∀ A, A ∈ Z → A ∩ Pk (app d α) lam ∈ app w α :=
      lc_ae_ball hDc hD hZs (R := fun A α => A ∩ Pk (app d α) lam ∈ app w α) (by prove_def)
        fun A hA => ((hW A).1 (hZ A hA)).2
    obtain ⟨μ, hμ, h2⟩ := hZs
    refine hDω.ae_mono (hDω.ae_and h1 (hDu μ hμ)) fun α hα ⟨h3, h4⟩ => ?_
    have h5 : SizeLt Z (app d α) :=
      ⟨μ, (hO.mem (hd α hα).1).trans h4 (hd α hα).2.1, h2⟩
    refine (hw α hα).1.mono _ _ ((hw α hα).2.1 (repl Z fun A => A ∩ Pk (app d α) lam)
      (fun B hB => ?_) (SmallCard.repl (by prove_def) h5)) (fun σ hσ => ?_)
        fun σ hσ => (mem_inter.1 hσ).2
    · obtain ⟨A, hA, rfl⟩ := (mem_repl).1 hB
      exact h3 A hA
    · obtain ⟨h6, h7⟩ := mem_interIn.1 hσ
      exact mem_inter.2 ⟨mem_interIn.2 ⟨hPk α hα σ h6, fun A hA =>
        (mem_inter.1 (h7 _ ((mem_repl).2 ⟨A, hA, rfl⟩))).1⟩, h6⟩
  · have hm : ∀ κ' σ, σ ∈ sep (Pk κ' lam) (fun σ => x ∈ σ) ↔ σ ∈ Pk κ' lam ∧ x ∈ σ :=
      fun κ' σ => mem_sep
    refine (hW _).2 ⟨fun σ hσ => ((hm κ σ).1 hσ).1, hDω.ae_of_forall fun α hα => ?_⟩
    refine (hw α hα).1.mono _ _ ((hw α hα).2.2 x hx) (fun σ hσ => ?_)
      fun σ hσ => (mem_inter.1 hσ).2
    obtain ⟨h1, h2⟩ := (hm _ σ).1 hσ
    exact mem_inter.2 ⟨(hm _ σ).2 ⟨hPk α hα σ h1, h2⟩, h1⟩

@[defnu] protected theorem UP.isUF {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) : UP fun A c => IsUF (f A c) (g A c) := UP.congr (by prove_up) fun _ _ => isUF_iff

/-- If the transitive class `M` contains a `κ`-complete non-principal ultrafilter on the measurable
cardinal `κ`, then `κ` is measurable in `M`. -/
theorem lc_isMeasurable_of_mem {M : V → Prop} (hM : ∀ x y, M x → y ∈ x → M y) [IsZFC (classSub M)]
    {k d : classSub M} (hκ : IsReg (k : V)) (hω : omega ∈ (k : V)) (hD : IsUF (d : V) (k : V))
    (hn : IsNonprincipal (d : V) (k : V)) (hc : IsCompl (d : V) (k : V) (k : V)) :
    IsMeasurable k := by
  let e := classEmb hM
  refine ⟨⟨e.isLim_iff.1 hκ.1, fun α hα f hf => ?_⟩, ?_, d, ⟨fun A hA => ?_, fun h => ?_,
    fun A B hA hB => ?_, fun A B hA hAB hB => ?_, fun A hA => ?_⟩, fun a ha h => ?_,
    fun Z hZ hZs => ?_⟩
  · obtain ⟨β, hβ, h1⟩ := hκ.2 (α : V) (coe_mem_coe.2 hα) (f : V) (e.isFunc_iff.2 hf)
    refine ⟨⟨β, hM _ _ k.2 hβ⟩, coe_mem_coe.1 hβ, fun ξ hξ => coe_mem_coe.1 ?_⟩
    rw [show ((app f ξ : classSub M) : V) = app (f : V) (ξ : V) from e.map_app f ξ]
    exact h1 (ξ : V) (coe_mem_coe.2 hξ)
  · refine e.mem_iff.1 ?_
    rw [e.map_omega]
    exact hω
  · exact e.subset_iff.1 (hD.subset (A : V) (coe_mem_coe.2 hA))
  · have h1 := e.mem_iff.2 h
    rw [e.map_empty] at h1
    exact hD.empty_notMem h1
  · refine e.mem_iff.1 ?_
    rw [e.map_inter]
    exact hD.inter _ _ (coe_mem_coe.2 hA) (coe_mem_coe.2 hB)
  · exact coe_mem_coe.1 (hD.mono (A : V) (B : V) (coe_mem_coe.2 hA) (e.subset_iff.2 hAB)
      (e.subset_iff.2 hB))
  · refine (hD.ultra (A : V) (e.subset_iff.2 hA)).imp (fun h => coe_mem_coe.1 h) fun h => ?_
    refine e.mem_iff.1 ?_
    rw [e.map_sdiff]
    exact h
  · have h1 := e.mem_iff.2 h
    rw [e.map_upair] at h1
    exact hn (a : V) (coe_mem_coe.2 ha) h1
  · obtain ⟨α, hα, f, hf⟩ := hZs
    have h1 := hc (Z : V) (e.subset_iff.2 hZ) ⟨(α : V), coe_mem_coe.2 hα, (f : V), e.isInj_iff.2 hf⟩
    refine e.mem_iff.1 ?_
    have h2 : e (interIn k Z) = interIn (k : V) (Z : V) :=
      e.map_sep fun w _ => (e.forall_mem (P := fun A => (w : V) ∈ A)).trans
        (forall₂_congr fun A _ => e.mem_iff)
    rw [h2]
    exact h1

/-- **Remark 1.20, the least measurable limit of supercompact cardinals** (`rem:1.20-least`). The
least measurable cardinal that is a limit of supercompact cardinals is not supercompact.

Otherwise let `j : V → M` have critical point `κ`, where `M` is closed under `|P(κ)|`-sequences. Then
`κ` is measurable in `M`, and in `M` it is a limit of supercompact cardinals, since `j(δ) = δ` for
`δ < κ`. By elementarity some `μ < κ` is a measurable limit of supercompact cardinals. -/
theorem remark1_20_least {κ : V} (hκ : IsMeasurable κ)
    (h : ∀ α, α ∈ κ → ∃ δ, δ ∈ κ ∧ α ∈ δ ∧ IsSupercompact δ)
    (hmin : ∀ μ, μ ∈ κ →
      ¬ (IsMeasurable μ ∧ ∀ α, α ∈ μ → ∃ δ, δ ∈ μ ∧ α ∈ δ ∧ IsSupercompact δ)) :
    ¬ IsSupercompact κ := by
  intro hsc
  obtain ⟨hκ, hω, D, hD, hDn, hDc⟩ := hκ
  have hO := hκ.1.1
  obtain ⟨lam, hl, hl1⟩ := exists_isReg_mem _ (isCard_crd (power κ)).1
  have hPl : power κ ≼ᶜ lam := (leC_crd _).trans (leC_of_subset (hl.1.1.1 _ hl1))
  have hκl : κ ∈ lam := (hO.mem_or_subset hl.1.1).resolve_right fun h1 =>
    not_power_leC κ (hPl.trans (leC_of_subset h1))
  have h1 := ((lemma1_21 hκ hω).out 1 3).1 hsc
  obtain ⟨j, M, hj, hcr, -, hcl⟩ := h1 lam hl.1.1 hκl
  rw [lc_isClosedSeq_iff hj hl.1.1] at hcl
  have := hj.isZFC
  have hκM := hj.ord_mem hO
  have hDM : M D := hcl D (fun A hA => hcl A (fun x hx => hj.trans _ _ hκM (hD.subset A hA x hx))
    ((leC_of_subset (hD.subset A hA)).trans (leC_of_subset (hl.1.1.1 _ hκl))))
      ((leC_of_subset fun A hA => mem_power.2 (hD.subset A hA)).trans hPl)
  have hP : UP fun (A : ZModel.{u}) (c : Fin 1 → A) => ∃ μ, μ ∈ c 0 ∧ (IsMeasurable μ ∧
      ∀ α, α ∈ μ → ∃ δ, δ ∈ μ ∧ α ∈ δ ∧ IsSupercompact δ) := by
    unfold IsMeasurable IsNonprincipal IsCompl interIn IsSupercompact
    prove_up
  obtain ⟨μ, hμ, h2⟩ := (hj.up_iff hP ![κ]).1 ⟨⟨κ, hκM⟩, coe_mem_coe.1 (hj.lc_crit_mem hcr),
    lc_isMeasurable_of_mem hj.trans (d := ⟨D, hDM⟩) hκ hω hD hDn hDc, fun α hα => by
      obtain ⟨δ, hδ, h2, h3⟩ := h (α : V) (coe_mem_coe.2 hα)
      have h4 := (hj.up_iff UP.isSupercompact ![δ]).2 h3
      have h5 : ((hj.toFun δ : classSub M) : V) = δ := hcr.2.1 δ hδ
      refine ⟨hj.toFun δ, coe_mem_coe.1 ?_, coe_mem_coe.1 ?_, h4⟩
      · rw [h5]; exact hδ
      · rw [h5]; exact h2⟩
  exact hmin μ hμ h2

end Woodin2019
