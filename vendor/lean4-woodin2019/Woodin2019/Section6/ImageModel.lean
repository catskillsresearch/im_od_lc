module

public import Woodin2019.Section6.ClassMaps
public import Woodin2019.Section6.ClassTransfer
public import Woodin2019.Section6.Uniqueness
public import Woodin2019.Section6.GenericityMeasure
public import Woodin2019.Section1.LargeCardinalsUltrapower
public import Woodin2019.Section1.InnerModelsEmbeddings
public import SetModel.SetTheory.Bijections
public import SetModel.Suslin.TraceList

/-!
# The image of an inner model under a supercompactness embedding

Let `N` be an inner model, let `U` be a `δ`-complete normal fine ultrafilter on `P_δ(l)` with
`P_δ(l) ∩ N ∈ U` and `U ∩ N ∈ N`, and let `j : V → M` be the ultrapower embedding.

* `S1T.col`, `IsEmbedding.map_s1T`, `IsEmbedding.isElemEmb_lam`: absolute functions and restrictions
  of `j` to sets.
* `imCls_of_mem`, `imCls_lam`: if `j[l] ∈ j(N)`, then `j ↾ T ∈ j(N)` for every transitive set `T ∈ N`
  that `N` enumerates in length at most `l`.
* `IsNormalMeasure.imCls_image`: `j[l] ∈ j(N)`.
* `IsNormalMeasure.mem_of_imCls`: `j(N) ∩ V_λ ⊆ N`, if `l` contains the ordinals that inject into
  `V_λ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

theorem S1T.col {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) (hg : S1T g) :
    S1T fun A c => col (f A c) (g A c) := by
  have hf' := hf.comp_init
  have hf'' := hf'.comp_init
  unfold SetModel.col; prove_s1

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.col ?_ ?_)

variable {V : Type u} [L.Structure V] [IsZFC V] {N M : V → Prop} {j : V → V} {δ : V}

section Embedding

variable (hj : IsEmbedding j M)

include hj

theorem _root_.SetModel.IsEmbedding.isInnerModel : IsInnerModel M :=
  ⟨hj.def_M, hj.trans, fun _ hα => hj.ord_mem hα, hj.isZFC⟩

theorem _root_.SetModel.IsEmbedding.isClassEmb_true : IsClassEmb j (fun _ => True) M := by
  have := hj.isZFC
  have h := isClassEmb_imCls hj isInnerModel_true
  obtain ⟨θ, p, hθ⟩ := exists_inCls (N := fun _ : V => True) isInnerModel_true.definable
  have h1 : imCls j (fun _ => True) = M := funext fun y => propext ⟨imCls_subset hj, fun hy =>
    (imCls_iff hj hθ).2 ⟨hy, (hj.up_iff (P := fun A (c : Fin 1 → A) => ∀ x, inCls θ A (c 0) x)
      (by prove_up) ![p]).2 (fun x => (hθ x).1 trivial) _⟩⟩
  rwa [h1] at h

/-- An elementary embedding commutes with every absolute function. -/
theorem _root_.SetModel.IsEmbedding.map_s1T {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : S1T f) (c : Fin n → V) : j (f ⟨V⟩ c) = f ⟨V⟩ fun i => j (c i) :=
  hj.isClassEmb_true.map_s1T isInnerModel_true hj.isInnerModel hf c fun _ => trivial

/-- The restriction of an elementary embedding to a set is an elementary embedding. -/
theorem _root_.SetModel.IsEmbedding.isElemEmb_lam (X : V) : IsElemEmb (lam X j) X (j X) :=
  ld_isElemEmb_lam isInnerModel_true hj.isInnerModel hj.isClassEmb_true trivial

/-- The transitive collapse of `j[T]` is the inverse of `j ↾ T`, for a transitive set `T`. -/
theorem _root_.SetModel.IsEmbedding.col_image {T x : V} (hT : IsTrans T) (hx : x ∈ T) :
    col (repl T j) (j x) = x := by
  have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := hj.dt
  have hm : ∀ z, z ∈ repl T j ↔ ∃ x, x ∈ T ∧ z = j x := fun z => mem_repl hj.def_j
  refine mem_induction (P := fun x => x ∈ T → col (repl T j) (j x) = x) ?_ (fun x ih hx => ?_) x hx
  · exact (by prove_def : DP fun c : Fin 1 → V => c 0 ∈ T).imp
      (DP.eq (DT.col (.const _) (hd (.var 0))) (.var 0))
  · refine SetModel.ext fun z => ?_
    rw [mem_col]
    constructor
    · rintro ⟨y, hy, hyj, rfl⟩
      obtain ⟨y, hyT, rfl⟩ := (hm y).1 hyj
      have h1 := hj.mem_iff.1 hy
      rwa [ih y h1 hyT]
    · intro hz
      have hzT := hT x hx z hz
      exact ⟨j z, hj.mem_iff.2 hz, (hm _).2 ⟨z, hzT, rfl⟩, (ih z hz hzT).symm⟩

theorem imCls_of_mem (hN : IsInnerModel N) {x y : V} (hx : x ∈ j y) (hy : ∀ z, z ∈ y → N z) :
    imCls j N x :=
  ⟨rk y, isOrd_rk y, hj.subset_iff.2 (fun z hz => (mem_sep hN.definable).2
    ⟨(mem_Vs (isOrd_rk y)).2 (rk_mem hz), hy z hz⟩) x hx⟩

/-- The set `j[l] ∩ j(ξ)` is `j[ξ]`, and its order type is `ξ`. -/
theorem _root_.SetModel.IsEmbedding.otp_image_inter {l ξ : V} (hξ : IsOrd ξ) (h : ξ ⊆ l) :
    col (repl l j ∩ j ξ) (repl l j ∩ j ξ) = ξ := by
  have h1 : repl l j ∩ j ξ = repl ξ j := SetModel.ext fun z => by
    rw [mem_inter, mem_repl hj.def_j, mem_repl hj.def_j]
    constructor
    · rintro ⟨⟨x, -, rfl⟩, hx⟩; exact ⟨x, hj.mem_iff.1 hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, h x hx, rfl⟩, hj.mem_iff.2 hx⟩
  rw [h1, hj.lc_otp_image hξ]

/-- If `j[l] ∈ j(N)`, then `j ↾ T ∈ j(N)` for every transitive set `T` that a function `g ∈ N` on an
ordinal `ζ ≤ l` enumerates. -/
theorem imCls_lam (hN : IsInnerModel N) {l T ζ g : V} (hl : imCls j N (repl l j)) (hT : IsTrans T)
    (hg : N g) (hgb : IsBij g ζ T) (hζO : IsOrd ζ) (hζ : ζ ⊆ l) : imCls j N (lam T j) := by
  have hc := isClassEmb_imCls hj hN
  have hP := isInnerModel_imCls hj hN
  have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := hj.dt
  have hm : ∀ {T : V} z, z ∈ repl T j ↔ ∃ x, x ∈ T ∧ z = j x := fun z => mem_repl hj.def_j
  have h1 : repl T j = repl (repl l j ∩ j ζ) (app (j g)) := SetModel.ext fun z => by
    rw [hm, mem_repl]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨ξ, hξ, rfl⟩ := hgb.2 x hx
      exact ⟨j ξ, mem_inter.2 ⟨(hm _).2 ⟨ξ, hζ ξ hξ, rfl⟩, hj.mem_iff.2 hξ⟩, hj.map_app _ _⟩
    · rintro ⟨β, hβ, rfl⟩
      obtain ⟨hβl, hβ⟩ := mem_inter.1 hβ
      obtain ⟨ξ, -, rfl⟩ := (hm _).1 hβl
      exact ⟨app g ξ, hgb.1.1.app_mem (hj.mem_iff.1 hβ), (hj.map_app _ _).symm⟩
  have h2 : lam T j = repl (repl T j) fun z => opair (col (repl T j) z) z := SetModel.ext fun z => by
    rw [mem_lam hj.def_j, mem_repl]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨j x, (hm _).2 ⟨x, hx, rfl⟩, by rw [hj.col_image hT hx]⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (hm _).1 hy
      exact ⟨x, hx, by rw [hj.col_image hT hx]⟩
  have h3 : imCls j N (repl T j) := by
    rw [h1]
    exact hP.s1T_mem₄ (F := fun _ a b c _ => repl (a ∩ b) (app c)) (by prove_s1) hl
      (hc.mem _ (hN.ord _ hζO)) (hc.mem _ hg) hP.empty
  rw [h2]
  exact hP.s1T_mem₄ (F := fun _ a _ _ _ => repl a fun z => opair (col a z) z) (by prove_s1) h3
    h3 h3 h3

end Embedding

/-! ### Supercompactness embeddings -/

section Measure

variable {U l : V}

/-- If `P_δ(l) ∩ N ∈ U`, then `j[l] ∈ j(N)` for the ultrapower embedding `j` by `U`. -/
theorem _root_.SetModel.IsNormalMeasure.imCls_image (hU : IsNormalMeasure U δ l) (hω : omega ∈ δ)
    (hN : IsInnerModel N) (h : sep (Pk δ l) N ∈ U) :
    imCls (jUlt U (Pk δ l)) N (repl l (jUlt U (Pk δ l))) :=
  imCls_of_mem (hU.lc_isEmbedding hω) hN
    ((hU.lc_mem_iff hω fun _ hs => ((mem_sep hN.definable).1 hs).1).1 h)
    fun _ hs => ((mem_sep hN.definable).1 hs).2

/-- Let `U` be a normal fine ultrafilter on `P_δ(l)` with `P_δ(l) ∩ N ∈ U` and `U ∩ N ∈ N`, and let `j`
be the ultrapower embedding. If every ordinal that injects into `V_λ` is contained in `l`, then
`j(N) ∩ V_λ ⊆ N`. -/
theorem _root_.SetModel.IsNormalMeasure.mem_of_imCls (hU : IsNormalMeasure U δ l) (hω : omega ∈ δ)
    (hδ : IsCard δ) (hl : IsOrd l) (hN : IsInnerModel N) (h1 : sep (Pk δ l) N ∈ U)
    (h2 : N (sep U N)) {lam : V} (hlam : IsOrd lam) (hll : lam ⊆ l)
    (hcard : ∀ μ, IsOrd μ → μ ≼ᶜ Vs lam → μ ⊆ l) {x : V} (hx : imCls (jUlt U (Pk δ l)) N x)
    (hxl : x ∈ Vs lam) : N x := by
  have hj := hU.lc_isEmbedding hω
  set j := jUlt U (Pk δ l) with hjdef
  have hc := isClassEmb_imCls hj hN
  have hP := isInnerModel_imCls hj hN
  have hz1 := hN.zfc
  have hz2 := hP.zfc
  have hS := sep_Pk_mem hN hδ (hN.ord l hl)
  have hSm : ∀ s, s ∈ sep (Pk δ l) N ↔ s ∈ Pk δ l ∧ N s := fun s => mem_sep hN.definable
  -- a function `F ∈ N` such that `F(σ)` enumerates `N ∩ V_α`, where `α` is the order type of `σ ∩ λ`
  let S' : classSub N := ⟨_, hS⟩
  let lam' : classSub N := ⟨lam, hN.ord _ hlam⟩
  obtain ⟨F, hF, hF'⟩ := exists_fn (V := classSub N) S' (R := fun σ f => ∃ ζ, IsOrd ζ ∧ IsFn f ζ ∧
    ran f = Vs (col (σ ∩ lam') (σ ∩ lam')) ∧ ∀ β γ, β ∈ ζ → γ ∈ ζ → app f β = app f γ → β = γ)
    (fun σ _ => by
      obtain ⟨ζ, f, h⟩ := exists_ordinal_enum (Vs (col (σ ∩ lam') (σ ∩ lam')))
      exact ⟨f, ζ, h⟩) (by prove_def)
  -- the same in `j(N)` for the function `j(F)`, at `j[l]`
  have h3 := (UP.map_iff (P := fun A (c : Fin 3 → A) => ∀ σ, σ ∈ c 0 → ∃ ζ, IsOrd ζ ∧
    IsFn (app (c 1) σ) ζ ∧ ran (app (c 1) σ) = Vs (col (σ ∩ c 2) (σ ∩ c 2)) ∧
      ∀ β γ, β ∈ ζ → γ ∈ ζ → app (app (c 1) σ) β = app (app (c 1) σ) γ → β = γ) (by prove_up)
    (ldEmb hc) ![S', F, lam']).2 hF'
  have hjS : repl l j ∈ j (sep (Pk δ l) N) := (hU.lc_mem_iff hω fun s hs => ((hSm s).1 hs).1).1 h1
  let s' : classSub (imCls j N) := ⟨repl l j, hU.imCls_image hω hN h1⟩
  obtain ⟨ζ', hζ', hw1, hw2, hw3⟩ := h3 s' (coe_mem_coe.1 hjS)
  change IsFn (app (ldEmb hc F) s') ζ' at hw1
  change ran (app (ldEmb hc F) s') = Vs (col (s' ∩ ldEmb hc lam') (s' ∩ ldEmb hc lam')) at hw2
  change ∀ β γ, β ∈ ζ' → γ ∈ ζ' → app (app (ldEmb hc F) s') β = app (app (ldEmb hc F) s') γ → β = γ
    at hw3
  set ζ : V := (ζ' : V) with hζdef
  have hζ : IsOrd ζ := hP.emb.isOrd_iff.2 hζ'
  set w : V := app (j F) (repl l j) with hwdef
  have hww : ((app (ldEmb hc F) s' : classSub (imCls j N)) : V) = w := hP.emb.map_app _ _
  have hwF : IsFn w ζ := hww ▸ hP.emb.isFn_iff.2 hw1
  have hotp : ((col (s' ∩ ldEmb hc lam') (s' ∩ ldEmb hc lam') : classSub (imCls j N)) : V) = lam := by
    have h4 := (S1T.col.{u} (n := 2) (S1T.inter (.var 0) (.var 1)) (S1T.inter (.var 0) (.var 1))).map_endEmb
      hP.emb ![s', ldEmb hc lam']
    exact h4.trans (hj.otp_image_inter hlam hll)
  have hran : ∀ y, y ∈ ran w ↔ y ∈ Vs lam ∧ imCls j N y := fun y => by
    rw [← hww, show ran ((app (ldEmb hc F) s' : classSub (imCls j N)) : V) =
      ((ran (app (ldEmb hc F) s') : classSub (imCls j N)) : V) from (hP.emb.map_ran _).symm, hw2]
    have h5 : IsOrd (col (s' ∩ ldEmb hc lam') (s' ∩ ldEmb hc lam')) :=
      hP.emb.isOrd_iff.1 (show IsOrd ((col (s' ∩ ldEmb hc lam') (s' ∩ ldEmb hc lam') :
        classSub (imCls j N)) : V) by rw [hotp]; exact hlam)
    constructor
    · intro hy
      have hyP := hP.trans _ _ (Subtype.property _) hy
      refine ⟨?_, hyP⟩
      have h6 := (hP.emb.mem_Vs_iff (x := ⟨y, hyP⟩) h5).2 (coe_mem_coe.1 hy)
      exact hotp ▸ h6
    · rintro ⟨hy, hyP⟩
      refine coe_mem_coe.2 ((hP.emb.mem_Vs_iff (x := ⟨y, hyP⟩) h5).1 ?_)
      change y ∈ Vs ((col (s' ∩ ldEmb hc lam') (s' ∩ ldEmb hc lam') : classSub (imCls j N)) : V)
      rwa [hotp]
  have hwr : ∀ ξ, ξ ∈ ζ → app w ξ ∈ ran w := fun ξ hξ => hwF.mem_ran_iff.2 ⟨ξ, hξ, rfl⟩
  have hinj : ∀ β γ, β ∈ ζ → γ ∈ ζ → app w β = app w γ → β = γ := fun β γ hβ hγ h => by
    obtain ⟨β, hβ', rfl⟩ := hP.emb.mem_map.1 hβ
    obtain ⟨γ, hγ', rfl⟩ := hP.emb.mem_map.1 hγ
    refine congrArg _ (hw3 β γ hβ' hγ' (hP.emb.inj ?_))
    simp only [hP.emb.map_app]
    exact h
  have hζl : ζ ⊆ l := hcard ζ hζ ⟨w, hwF.isFunc fun ξ hξ => ((hran _).1 (hwr ξ hξ)).1, hinj⟩
  -- the relation on `ζ` that `w` collapses belongs to `N`
  have hFN : N (F : V) := F.property
  let R : V → V → V := fun η ξ => sep (sep (Pk δ l) N) fun σ =>
    app (app (F : V) σ) (col (σ ∩ η) (σ ∩ η)) ∈ app (app (F : V) σ) (col (σ ∩ ξ) (σ ∩ ξ))
  have hR : ∀ η ξ, η ∈ ζ → ξ ∈ ζ → (R η ξ ∈ sep U N ↔ app w η ∈ app w ξ) := fun η ξ hη hξ => by
    have hηO := hζ.mem hη
    have hξO := hζ.mem hξ
    have h4 : N (R η ξ) := hN.s1T_mem₄ (F := fun _ a b c d => sep a fun σ =>
      app (app b σ) (col (σ ∩ c) (σ ∩ c)) ∈ app (app b σ) (col (σ ∩ d) (σ ∩ d))) (by prove_s1) hS hFN
        (hN.ord _ hηO) (hN.ord _ hξO)
    have h5 : j (R η ξ) = sep (j (sep (Pk δ l) N)) fun σ => app (app (j F) σ) (col (σ ∩ j η) (σ ∩ j η)) ∈
        app (app (j F) σ) (col (σ ∩ j ξ) (σ ∩ j ξ)) :=
      hj.isClassEmb_true.map_s1T₄ isInnerModel_true hj.isInnerModel (F := fun _ a b c d => sep a fun σ =>
        app (app b σ) (col (σ ∩ c) (σ ∩ c)) ∈ app (app b σ) (col (σ ∩ d) (σ ∩ d))) (by prove_s1)
          trivial trivial trivial trivial
    rw [mem_sep hN.definable, and_iff_left h4,
      hU.lc_mem_iff hω fun s hs => ((hSm s).1 ((mem_sep (by prove_def)).1 hs).1).1, ← hjdef, h5, mem_sep,
      hj.otp_image_inter hηO (Subset.trans (hζ.1 η hη) hζl), hj.otp_image_inter hξO (Subset.trans (hζ.1 ξ hξ) hζl),
      and_iff_right hjS]
  let E := sep (prod ζ ζ) fun p => ∃ η, η ∈ ζ ∧ ∃ ξ, ξ ∈ ζ ∧ p = opair η ξ ∧ R η ξ ∈ sep U N
  have hE : N E := hN.s1T_mem₄ (F := fun _ a b c d => sep (prod a a) fun p => ∃ η, η ∈ a ∧ ∃ ξ, ξ ∈ a ∧
    p = opair η ξ ∧ (sep b fun σ => app (app c σ) (col (σ ∩ η) (σ ∩ η)) ∈
      app (app c σ) (col (σ ∩ ξ) (σ ∩ ξ))) ∈ d) (by prove_s1) (hN.ord _ hζ) hS hFN h2
  have hEm : ∀ η ξ, η ∈ ζ → ξ ∈ ζ → (opair η ξ ∈ E ↔ app w η ∈ app w ξ) := fun η ξ hη hξ => by
    rw [← hR η ξ hη hξ]
    refine (mem_sep (by prove_def)).trans ⟨?_, fun h => ⟨opair_mem_prod.2 ⟨hη, hξ⟩, η, hη, ξ, hξ, rfl, h⟩⟩
    rintro ⟨-, η', -, ξ', -, h, h'⟩
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h
    exact h'
  have hcoll : IsRelCollapse ζ E w := by
    refine ⟨hwF, fun ξ hξ z => ⟨fun hz => ?_, fun ⟨η, hη, h, hz⟩ => hz ▸ (hEm η ξ hη hξ).1 h⟩⟩
    obtain ⟨h4, h5⟩ := (hran _).1 (hwr ξ hξ)
    obtain ⟨η, hη, rfl⟩ := hwF.mem_ran_iff.1
      ((hran z).2 ⟨isTrans_Vs hlam _ h4 z hz, hP.trans _ _ h5 hz⟩)
    exact ⟨η, hη, (hEm η ξ hη hξ).2 hz, rfl⟩
  obtain ⟨ξ, hξ, rfl⟩ := hwF.mem_ran_iff.1 ((hran x).2 ⟨hxl, hx⟩)
  exact hN.coll_mem (hN.ord _ hζ) hE hcoll hξ

end Measure

end Woodin2019
