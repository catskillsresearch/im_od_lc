module

public import Woodin2019.Section6.BukovskyAdjoin
public import Woodin2019.Section6.BukovskyModelsConsistent
public import Woodin2019.Section6.BukovskyNewSubset

/-!
# Bukovský's theorem

* `exists_adjoin`: the model `N[A]` for a set `A` of ordinals, from an infinitary language of `N`.
* `text6_5_adjoin`: the claim (1.1) in the proof of Theorem 6.5, on the models `N[A]` for a set `A` of
  ordinals; `text6_5_adjoin_calculus`: its proof with an infinitary calculus.
* `exists_factor`, `text6_5_factor`: the factor of a `δ`-cc extension over an intermediate model.
* `text6_5_newSubset`: a nontrivial `δ`-cc extension has a new subset of `δ`.
* `theorem6_5`: Bukovský's theorem.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop} {δ : V}

/-- The generic extension `N[A]` of an inner model `N`, from an infinitary language of `N`. The set `S ∈ N` of sentences
and the set `J ∈ N` of the inconsistent theories have the closure properties of `exists_generic_theory`, the predicate
`Tr` is a truth predicate for the sentences, and the sentences of an inconsistent theory are not all true. The language
has letters: the sentences `f(α)` for `α < γ`, where `f(α)` is true if and only if `α ∈ A`. The truth predicate is
definable in every inner model that contains `N` and `A`. -/
theorem exists_adjoin (hN : IsInnerModel N) [IsZFC (classSub N)] {δ θ γ S J f : classSub N} (hθ : SmallCard θ)
    (hS : IsLang S θ) (hJ : IsIncon S J) (hδθ : δ ∈ θ) (hδ : IsReg (δ : V)) (hω : omega ∈ (δ : V))
    (hc : HasUniformCover N δ) {Tr : V → Prop} (hTr : IsTruth Tr)
    (hsound : ∀ {T : classSub N}, T ∈ J → ¬ ∀ φ, φ ∈ T → Tr (hN.emb φ)) {A : V} (hγ : IsOrd (γ : V)) (hA : A ⊆ (γ : V))
    (hf : ∀ α, α ∈ γ → app f α ∈ S ∧ (Tr (app f α : classSub N) ↔ (α : V) ∈ A))
    (hdef : ∀ M : V → Prop, IsInnerModel M → (∀ x, N x → M x) → M A → DP fun c : Fin 1 → classSub M => Tr (c 0)) :
    ∃ P R G, N P ∧ N R ∧ IsPoset P R ∧ IsGenericOver N P R G ∧ IsCCIn N P R δ ∧
      IsInnerModel (extCls N G) ∧ extCls N G A ∧
      ∀ M : V → Prop, IsInnerModel M → (∀ x, N x → M x) → M A → ∀ x, extCls N G x → M x := by
  obtain ⟨T, P, R, hT, -, -, hD, hcc, hG⟩ := exists_generic_theory hN hθ hS hJ hδθ hδ hω hc hTr hsound
  refine ⟨P, R, sep (P : V) Tr, hD.mem_P, hD.mem_R, hD.isPoset, hD.generic, hcc, hD.isInnerModel, ?_,
    fun M hM hNM hMA x hx => ?_⟩
  · -- `A` is the set of the `α` whose letter belongs to `G`
    refine hD.extCls_of_app_mem f.property hγ hA fun α hα => ?_
    obtain ⟨a, ha, rfl⟩ := hN.emb.mem_map.1 (show α ∈ hN.emb γ from hα)
    have h1 : app (f : V) (hN.emb a) = (app f a : classSub N) := (hN.emb.map_app _ _).symm
    rw [h1, hG, and_iff_right (hf a ha).1]
    exact (hf a ha).2
  · -- the filter `G` is definable from `A`
    have := hM.zfc
    exact GenData.extCls_least hM hNM (hM.sep_mem (hNM _ P.property) (P := Tr) (hdef M hM hNM hMA) hTr.definable) hx

/-- **The claim (1.1) in the proof of Theorem 6.5** (`txt:6.5-adjoin`). Let `N` have the uniform `δ`-cover property, for
an uncountable regular cardinal `δ`, and let `A` be a set of ordinals. Then `N[A]` is a `δ`-cc generic extension of `N`:
there is an `N`-generic filter `G` on a forcing notion of `N` that is `δ`-cc in `N`, and `N[G]` is the least inner model
that contains `N` and `A`.

The proof is that of the notes. The language is `L_{γ⁺,ω}` as defined in `N`, for an ordinal `γ` with `A ⊆ γ`, with its
quantifiers (`bkS`). A theory `T ∈ N` is consistent if it has a model after `T × γ` is collapsed to be countable
(`bkCon`), and this is absolute between `N` and `V` by the absoluteness of `Σ¹₁` statements (`bkCon_iff_coe`). The
choice of the theory `T` with the functions `e`, `F` and `H` is in `exists_theory`, and `G` is the set of the sentences
that are true in `(γ, A, <)`. The forcing notion is the set of the sentences that are consistent with `T`, which is the
algebra `B_T` without its zero, before the quotient. The ordinal `γ` is chosen with `δ ≤ γ`, so that the disjunctions of
the antichains `e(T)` of size `δ` belong to the language. -/
theorem text6_5_adjoin (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ)
    (hc : HasUniformCover N δ) {A : V} (hA : ∀ α, α ∈ A → IsOrd α) :
    ∃ P R G, N P ∧ N R ∧ IsPoset P R ∧ IsGenericOver N P R G ∧ IsCCIn N P R δ ∧
      IsInnerModel (extCls N G) ∧ extCls N G A ∧
      ∀ M : V → Prop, IsInnerModel M → (∀ x, N x → M x) → M A → ∀ x, extCls N G x → M x := by
  have := hN.zfc
  let d : classSub N := ⟨δ, hN.ord δ hδ.1.1⟩
  have hγ : IsOrd (rk A ∪ δ) := (isOrd_rk A).union hδ.1.1
  let γ : classSub N := ⟨rk A ∪ δ, hN.ord _ hγ⟩
  have hAγ : A ⊆ (γ : V) := fun α hα => by
    have := rk_mem hα
    rw [rk_ord (hA α hα)] at this
    exact mem_union.2 (.inl this)
  have hdo : IsOrd d := hN.emb.isOrd_iff.1 hδ.1.1
  have hγo : IsOrd γ := hN.emb.isOrd_iff.1 hγ
  have hωd : omega ∈ d := hN.emb.mem_iff.1 (by rw [hN.emb.map_omega]; exact hω)
  have hdγ : d ⊆ γ := hN.emb.subset_iff.1 fun x hx => mem_union.2 (.inr hx)
  have hωγ : omega ⊆ γ := fun x hx => hdγ x (hdo.1 _ hωd x hx)
  -- the conjunctions have size less than `γ⁺`
  obtain ⟨hθ, hωθ⟩ := isReg_cardSucc hωγ
  have hd : DT fun c : Fin 1 → classSub N => fAt (bkCst (c 0)) := by prove_def
  refine exists_adjoin hN (δ := d) (γ := γ) (f := lam γ fun α => fAt (bkCst α)) (hθ.smallCard hωθ)
    (isLang_bkS hωγ hγo) (isIncon_bkJ hωγ hγo) (hdo.mem_of_subset_of_mem hθ.1.1 hdγ (mem_cardSucc_self hγo hωγ)) hδ hω
    hc (isTruth_bkTr (γ : V) A) (fun h => not_bkTr_of_mem_bkJ hN hωγ hγo hAγ h) hγ hAγ (fun α hα => ?_)
    fun M hM hNM hMA => ?_
  · rw [app_lam hα hd]
    refine ⟨fAt_bkCst_mem hωγ hγo hα, ?_⟩
    have h1 : ((fAt (bkCst α) : classSub N) : V) = fAt (bkCst (α : V)) :=
      (hN.emb.map_fAt _).trans (congrArg fAt (hN.emb.map_bkCst α))
    rw [h1]; exact bkTr_fAt (hN.emb.mem_iff.2 hα)
  · have := hM.zfc
    let a : classSub M := ⟨A, hMA⟩
    let g : classSub M := ⟨γ, hNM _ γ.property⟩
    have h1 : DP fun c : Fin 1 → classSub M => bkTr g a (c 0) := by prove_def
    exact h1.congr fun c => hM.emb.bkTr_iff (γ := g) (A := a) (φ := c 0)

/-- The proof of the claim (1.1) of Theorem 6.5 (`text6_5_adjoin`) with an infinitary calculus. The sentences are the
ones without quantifiers, with conjunctions over the elements of `V_θ`, for a regular cardinal `θ` of `N` above `δ` and
`A`. A theory is consistent if a calculus with infinitary rules does not derive a contradiction from it (`Incon`), and
the calculus is sound for the truth in `V` (`EndEmb.not_tru_of_incon`). This definition needs neither a generic
extension nor the absoluteness of `Σ¹₁` statements. The choice of the theory (`exists_theory`) is the same. -/
theorem text6_5_adjoin_calculus (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ)
    (hc : HasUniformCover N δ) {A : V} (hA : ∀ α, α ∈ A → IsOrd α) :
    ∃ P R G, N P ∧ N R ∧ IsPoset P R ∧ IsGenericOver N P R G ∧ IsCCIn N P R δ ∧
      IsInnerModel (extCls N G) ∧ extCls N G A ∧
      ∀ M : V → Prop, IsInnerModel M → (∀ x, N x → M x) → M A → ∀ x, extCls N G x → M x := by
  have := hN.zfc
  let d : classSub N := ⟨δ, hN.ord δ hδ.1.1⟩
  have hγ : IsOrd (rk A ∪ δ) := (isOrd_rk A).union hδ.1.1
  let γ : classSub N := ⟨rk A ∪ δ, hN.ord _ hγ⟩
  have hAγ : A ⊆ (γ : V) := fun α hα => by
    have := rk_mem hα
    rw [rk_ord (hA α hα)] at this
    exact mem_union.2 (.inl this)
  have hdo : IsOrd d := hN.emb.isOrd_iff.1 hδ.1.1
  have hγo : IsOrd γ := hN.emb.isOrd_iff.1 hγ
  -- the set `V_θ` of formulas
  obtain ⟨θ, hθ, hγθ⟩ := exists_isReg_mem γ hγo
  have hdθ : d ∈ θ := hdo.mem_of_subset_of_mem hθ.1.1
    (hN.emb.subset_iff.1 fun x hx => mem_union.2 (.inr hx)) hγθ
  have hωd : omega ∈ d := hN.emb.mem_iff.1 (by rw [hN.emb.map_omega]; exact hω)
  have hsm : SmallCard θ := hθ.smallCard (hθ.1.1.trans hωd hdθ)
  have hd : DT fun c : Fin 1 → classSub N => fAt (c 0) := by prove_def
  refine exists_adjoin hN (δ := d) (γ := γ) (f := lam γ fAt) hsm (isLang_Vs hsm) (isIncon_incon (Vs θ)) hdθ hδ hω hc
    (isTruth_tru A) (fun h => hN.emb.not_tru_of_incon h A) hγ hAγ (fun α hα => ?_) fun M hM _ hMA => ?_
  · rw [app_lam hα hd]
    refine ⟨fAt_mem_Vs hθ.1 (hθ.1.1.trans hα hγθ), ?_⟩
    have h1 : ((fAt α : classSub N) : V) = fAt (α : V) := hN.emb.map_fAt α
    rw [h1]; exact tru_fAt
  · have := hM.zfc
    let a : classSub M := ⟨A, hMA⟩
    have h1 : DP fun c : Fin 1 → classSub M => Tru a (c 0) := by prove_def
    exact h1.congr fun c => hM.emb.truth_iff (A := a) (φ := c 0)

/-- **Factoring**, for two generic extensions `N[H] ⊆ N[G]` of an inner model `N` with the uniform `δ`-cover property:
`N[G]` is a generic extension of `N[H]` by a forcing notion that is `δ`-cc in `N[H]`.

The model `N[H]` has the uniform `δ`-cover property (`GenData.hasUniformCover_extCls`), so the claim (1.1) applies to
`N[H]` and to a set of ordinals that codes `G`. -/
theorem exists_factor (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasUniformCover N δ) {P R G Q S H : V}
    (hG : GenData N P R G) (hH : GenData N Q S H) (hHG : ∀ x, extCls N H x → extCls N G x) :
    ∃ P' R' G', GenData (extCls N H) P' R' G' ∧ IsCCIn (extCls N H) P' R' δ ∧
      ∀ x, extCls (extCls N H) G' x ↔ extCls N G x := by
  have := hG.inner.zfc
  have hI := hH.isInnerModel
  have := hI.zfc
  obtain ⟨A, hA, hA'⟩ := exists_ord_code_subset hG.inner hG.mem_P hG.generic.subset
  obtain ⟨P', R', G', h1, h2, h3, h4, h5, h6, h7, h8⟩ := text6_5_adjoin hI hδ hω (hH.hasUniformCover_extCls hc) hA
  have hD' : GenData (extCls N H) P' R' G' := ⟨hI, h1, h2, h3, h4⟩
  refine ⟨P', R', G', hD', h5, fun x => ⟨h8 _ hG.isInnerModel hHG ?_ x, fun hx => ?_⟩⟩
  · exact (hA' _ hG.isInnerModel fun y hy => hG.extCls_of_mem hy).2 hG.extCls_filter
  · have h9 : ∀ y, N y → extCls (extCls N H) G' y := fun y hy => hD'.extCls_of_mem (hH.extCls_of_mem hy)
    have := h6.zfc
    exact GenData.extCls_least h6 h9 ((hA' _ h6 h9).1 h7) hx

/-- **Factoring** (`txt:6.5-factor`). Let `V = N[G]` for an `N`-generic filter `G` on a forcing notion
that is `δ`-cc in `N`, for an uncountable regular cardinal `δ` of `N`, and let `N[H]` be a generic
extension of `N`. Then `V` is a generic extension of `N[H]` by a forcing notion that is `δ`-cc in
`N[H]`.

The notes use this without proof. The model `N` has the uniform `δ`-cover property, so this is a case of
`exists_factor`. -/
theorem text6_5_factor (hN : IsInnerModel N) (hδ : IsRegIn N δ) (hω : omega ∈ δ) {P R G : V}
    (h : IsForcingExt N P R G) (hcc : IsCCIn N P R δ) {Q S H : V} (hQ : N Q) (hS : N S)
    (hQS : IsPoset Q S) (hH : IsGenericOver N Q S H) :
    ∃ P' R' G', IsForcingExt (extCls N H) P' R' G' ∧ IsCCIn (extCls N H) P' R' δ := by
  obtain ⟨P', R', G', h1, h2, h3⟩ := exists_factor (h.isReg_of_cc hN hδ hω hcc) hω (h.hasUniformCover hN hδ hω hcc)
    (h.genData hN) ⟨hN, hQ, hS, hQS, hH⟩ fun x _ => h.exists_name x
  exact ⟨P', R', G', ⟨h1.mem_P, h1.mem_R, h1.isPoset, h1.generic, fun x => (h3 x).2 (h.exists_name x)⟩, h2⟩

/-- **New subsets of `δ`** (`txt:6.5-new-subset`). Let `δ` be an uncountable regular cardinal of `N`
and let `V = N[G]` for an `N`-generic filter `G` on a forcing notion that is `δ`-cc in `N`. If
`V ≠ N`, then there is a subset of `δ` that is not in `N`.

The proof is that of the notes, for an extension `N[G]` that need not be `V`
(`GenData.exists_new_subset`). -/
theorem text6_5_newSubset (hN : IsInnerModel N) (hδ : IsRegIn N δ) (hω : omega ∈ δ) {P R G : V}
    (h : IsForcingExt N P R G) (hcc : IsCCIn N P R δ) (hne : ∃ x, ¬ N x) :
    ∃ Z, Z ⊆ δ ∧ ¬ N Z := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨Z, h1, -, h2⟩ := (h.genData hN).exists_new_subset hδ hω hcc ⟨x, h.exists_name x, hx⟩
  exact ⟨Z, h1, h2⟩

/-- **Theorem 6.5 (Bukovský)** (`thm:6.5`). Let `δ` be an uncountable regular cardinal and let `N` be
an inner model. Then `N` has the uniform `δ`-cover property if and only if `V = N[G]` for an
`N`-generic filter `G` on a forcing notion of `N` that is `δ`-cc in `N`.

The proof is that of the notes: the claim (1.1) is `text6_5_adjoin`, and the claim (7.1), `V = N[A]`, follows by
factoring (`exists_factor`) from the fact that a nontrivial `δ`-cc extension has a new subset of `δ`
(`GenData.exists_new_subset`). The notes use factoring without proof. -/
theorem theorem6_5 (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) :
    HasUniformCover N δ ↔ ∃ P R G, IsForcingExt N P R G ∧ IsCCIn N P R δ := by
  have hregIn : ∀ {M : V → Prop}, IsRegIn M δ := ⟨hδ.1, fun α hα f _ hf => hδ.2 α hα f hf⟩
  constructor
  · intro hc
    have := hN.zfc
    -- a set `A` of ordinals such that `P(δ) ⊆ L[A]`
    obtain ⟨A, hA, hA'⟩ : ∃ A : V, (∀ α, α ∈ A → IsOrd α) ∧ ∀ Z, Z ⊆ δ → InL A Z := by
      obtain ⟨A, hA, h⟩ := exists_ord_code_inL (power δ)
      exact ⟨A, hA, fun Z hZ => h.mem (mem_power.2 hZ)⟩
    obtain ⟨P, R, G, hP, hR, hPR, hG, hcc, hI, hAG, hleast⟩ := text6_5_adjoin hN hδ hω hc hA
    have hD : GenData N P R G := ⟨hN, hP, hR, hPR, hG⟩
    have hpow : ∀ Z, Z ⊆ δ → extCls N G Z := fun Z hZ => hI.of_inL hAG (hA' Z hZ)
    refine ⟨P, R, G, ⟨hP, hR, hPR, hG, fun x => ?_⟩, hcc⟩
    -- the claim (7.1): `V = N[A]`
    by_contra hx
    -- a set `B` of ordinals such that `A ∈ L[B]`, and `L[B]` contains a set that is not in `N[A]`
    obtain ⟨B, hB, hB'⟩ := exists_ord_code_inL (opair A x)
    obtain ⟨Q, S, H, hQ, hS, hQS, hH, -, hI', hBH, -⟩ := text6_5_adjoin hN hδ hω hc hB
    have hE : GenData N Q S H := ⟨hN, hQ, hS, hQS, hH⟩
    have hNH : ∀ y, N y → extCls N H y := fun y hy => hE.extCls_of_mem hy
    obtain ⟨hAH, hxH⟩ := hI'.of_opair (hI'.of_inL hBH hB')
    -- by factoring, `N[B]` is an extension of `N[A]` by a forcing notion that is `δ`-cc in `N[A]`
    obtain ⟨P', R', G', hD', hcc', h1⟩ := exists_factor hδ hω hc hE hD (hleast _ hI' hNH hAH)
    have := hI.zfc
    obtain ⟨Z, hZ, -, hZN⟩ := hD'.exists_new_subset hregIn hω hcc' ⟨x, (h1 x).2 hxH, hx⟩
    exact hZN (hpow Z hZ)
  · rintro ⟨P, R, G, h, hcc⟩
    exact h.hasUniformCover hN hregIn hω hcc

end Woodin2019
