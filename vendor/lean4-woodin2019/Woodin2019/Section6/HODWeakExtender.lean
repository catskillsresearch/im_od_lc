module

public import Woodin2019.Section6.HODReflectionEmbedding
public import Woodin2019.Section6.HODCofinality
public import Woodin2019.Section6.WeakExtenderCover
public import Woodin2019.Section6.WeakExtenderMeasurable
public import Woodin2019.Section6.UniquenessSmall

/-!
# HOD and weak extender models (Section 6)

Let `δ` be an extendible cardinal.

* `lc_not_isOmegaStronglyMeasurable_cardSucc`: if `γ⁺ = (γ⁺)^N` for an inner model `N ⊆ HOD` and a singular
  cardinal `γ`, then `γ⁺` is not `ω`-strongly measurable in HOD.
* `theorem6_33`: the HOD Hypothesis holds if and only if HOD is a weak extender model for the
  supercompactness of `δ`.
* `text6_34`: the equivalences in the proof of Theorem 6.34.
* `lc_not_isOmegaStronglyMeasurable_of_gt`, `lc_not_isOmegaStronglyMeasurable_self`: under the HOD
  Hypothesis no regular cardinal `κ ≥ δ` is `ω`-strongly measurable in HOD.
* `theorem6_34`: the HOD Dichotomy Theorem.
* `theorem6_35`: every measurable cardinal `κ ≥ δ` is a measurable cardinal in HOD.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ : V}

/-! ### Successors of singular cardinals -/

/-- Let `N ⊆ HOD` be an inner model and let `γ` be a singular cardinal with `γ⁺ = (γ⁺)^N`. Then `γ⁺` is not
`ω`-strongly measurable in HOD: it is a successor cardinal in HOD, and hence not a measurable cardinal in
HOD, so Remark 3.4 applies. -/
theorem lc_not_isOmegaStronglyMeasurable_cardSucc {N : V → Prop} (hN : IsInnerModel N)
    (hNH : ∀ x, N x → HD ∅ x) {γ : V} (hγ : IsSing γ) (hs : cardSucc γ = cardSuccIn N γ) :
    IsReg (cardSucc γ) ∧ γ ∈ cardSucc γ ∧ ¬ IsOmegaStronglyMeasurable (cardSucc γ) := by
  have hωγ := hγ.2.1
  have hγO := hγ.1.1
  have h1 := (cardSucc_spec (leC_of_subset hωγ)).1
  have hγs : γ ∈ cardSucc γ := mem_cardSucc_self hγO hωγ
  refine ⟨h1.1, hγs, fun h2 => ?_⟩
  have h3 := isMeasurable_iff_isMeas.1 (remark3_4 h2).2.2.2
  let e := HM.emb (∅ : V)
  let γ' : HM (∅ : V) := ⟨γ, .ord hγO⟩
  -- in HOD, the power set of `γ` injects into some `β < γ⁺`, and `β` injects into `γ`
  obtain ⟨β, hβ, h4⟩ := h3.1.2.2 γ' (coe_mem_coe.1 hγs)
  have h5 : (β : V) ∈ cardSucc γ := coe_mem_coe.2 hβ
  rw [hs, mem_cardSuccIn hN hωγ hγO] at h5
  obtain ⟨-, g, hg, hg'⟩ := h5
  let g' : HM (∅ : V) := ⟨g, hNH g hg⟩
  have h6 : IsInj (e g') (e β) (e γ') := hg'
  exact not_power_leC γ' (h4.trans ⟨g', e.isInj_iff.1 h6⟩)

/-- There are arbitrarily large singular cardinals. -/
theorem lc_exists_isSing {α : V} (hα : IsOrd α) : ∃ γ : V, IsSing γ ∧ α ∈ γ := by
  obtain ⟨a, ha, h1, h2⟩ := lc_exists_ord₂ hα isOrd_omega
  obtain ⟨κ, hκ, haκ⟩ := exists_isReg_mem a ha
  have hκc := hκ.isCard
  have hω : omega ⊆ κ := Subset.trans h2 (hκc.1.1 a haκ)
  have h3 := isSing_cardSuccOmega hκc hω
  exact ⟨_, h3, h3.1.1.trans (hα.mem_of_subset_of_mem hκc.1 h1 haκ) (self_mem_cardSuccOmega hκc hω)⟩

/-- If `γ⁺ = (γ⁺)^N` for an inner model `N ⊆ HOD` and all singular cardinals `γ > δ`, then the HOD
Hypothesis holds. -/
theorem lc_hodHypothesis_of_cardSucc {N : V → Prop} (hN : IsInnerModel N) (hNH : ∀ x, N x → HD ∅ x)
    (hδ : IsOrd δ) (h : ∀ γ, IsSing γ → δ ∈ γ → cardSucc γ = cardSuccIn N γ) : HODHypothesis V := by
  intro α hα
  obtain ⟨a, haO, h1, h2⟩ := lc_exists_ord₂ hα hδ
  obtain ⟨γ, hγ, haγ⟩ := lc_exists_isSing haO
  obtain ⟨h3, h4, h5⟩ := lc_not_isOmegaStronglyMeasurable_cardSucc hN hNH hγ
    (h γ hγ (hδ.mem_of_subset_of_mem hγ.1.1 h2 haγ))
  exact ⟨_, h3.1.1.trans (hα.mem_of_subset_of_mem hγ.1.1 h1 haγ) h4, h3, h5⟩

/-- **Theorem 6.33** (`thm:6.33`). Let `δ` be an extendible cardinal. The HOD Hypothesis holds if and
only if HOD is a weak extender model for the supercompactness of `δ`.

Assume the HOD Hypothesis. Let `λ > δ` be such that `V_λ ≺_{Σ₃} V`, so that `HOD^{V_λ} = HOD ∩ V_λ`, and let
`π : V_{λ+1} → V_{π(λ)+1}` be an elementary embedding with critical point `δ` and `π(δ) > λ`. Let `l` be an
ordinal with `δ < l < λ`. For every `ρ < λ` there are a regular `κ < λ` and a partition
`⟨T_α | α < ρ⟩ ∈ HOD ∩ V_λ` of `{α < κ | cof(α) = ω}` into stationary sets. So the sets `π[ρ]` belong to
`HOD^{V_{π(λ)}}`, and the ultrafilter `{A ⊆ P_δ(l) | π[l] ∈ π(A)}` is as required
(`IsSigmaEmb.exists_measure`). Since `V_λ ≺_{Σ₃} V`, there are such ultrafilters for all ordinals `l > δ`
(`lc_exists_measure_of_isSigma3Elem`). For the converse, `γ⁺ = (γ⁺)^HOD` for all singular cardinals `γ > δ`
by Theorem 6.27, so `γ⁺` is not a measurable cardinal in HOD, and by Remark 3.4 it is not `ω`-strongly
measurable in HOD. -/
theorem theorem6_33 (hδ : IsExtendible δ) :
    HODHypothesis V ↔ IsWeakExtenderModel (HD (∅ : V)) δ := by
  have hsc := (lemma1_27 hδ).1
  constructor
  · intro hH
    exact ⟨isInnerModel_HD ∅, hsc, fun l hl hδl => lc_exists_measure_of_isSigma3Elem hδ hH hl hδl⟩
  · exact fun hN => lc_hodHypothesis_of_cardSucc hN.toIsInnerModel (fun _ h => h) hδ.1.1.1
      fun γ hγ hδγ => (theorem6_27 hN hγ hδγ).2

/-- **The equivalences in the proof of Theorem 6.34** (`txt:6.34-equiv`). Let `δ` be an extendible
cardinal. The following are equivalent:

1. the HOD Hypothesis;
2. some regular cardinal `κ ≥ δ` is not `ω`-strongly measurable in HOD;
3. HOD is a weak extender model for the supercompactness of `δ`;
4. there is an inner model `N ⊆ HOD` with the `δ`-approximation property and the `δ`-cover property.

For the implication from 2 to 1 let `η` be an ordinal and let `λ > κ, η` be such that `V_λ ≺_{Σ₃} V`. For an
elementary embedding `π : V_{λ+1} → V_{π(λ)+1}` with critical point `δ` and `π(δ) > λ`, the cardinal `π(κ) > η`
is not `ω`-strongly measurable in HOD (`lc_hodHypothesis_of_isSigma3Elem`).

For the implication from 4 the notes cite Theorem 6.27, which is on weak extender models. The equation
`γ⁺ = (γ⁺)^N` for the model `N` in 4 is Theorem 6.8, of which Theorem 6.27 is a corollary. -/
theorem text6_34 (hδ : IsExtendible δ) : List.TFAE [HODHypothesis V,
    ∃ κ : V, IsReg κ ∧ δ ⊆ κ ∧ ¬ IsOmegaStronglyMeasurable κ,
    IsWeakExtenderModel (HD (∅ : V)) δ,
    ∃ N : V → Prop, IsInnerModel N ∧ (∀ x, N x → HD ∅ x) ∧ HasApprox N δ ∧ HasCover N δ] := by
  tfae_have 1 → 2 := fun h => by
    obtain ⟨κ, hδκ, hκ, hn⟩ := h δ hδ.1.1.1
    exact ⟨κ, hκ, hκ.1.1.1 δ hδκ, hn⟩
  tfae_have 2 → 1 := fun ⟨κ, hκ, hδκ, hn⟩ => lc_hodHypothesis_of_isSigma3Elem hδ hκ hδκ hn
  tfae_have 1 ↔ 3 := theorem6_33 hδ
  tfae_have 3 → 4 := fun h => ⟨HD ∅, h.toIsInnerModel, fun _ h => h, theorem6_26 h⟩
  tfae_have 4 → 1 := fun ⟨N, hN, hNH, ha, hc⟩ => lc_hodHypothesis_of_cardSucc hN hNH hδ.1.1.1
    fun γ hγ hδγ => (theorem6_8 hN hδ.1 hδ.2.1 hc ha hγ hδγ).2
  tfae_finish

/-! ### The second alternative of the dichotomy -/

/-- If HOD has the `δ`-cover property, then no regular cardinal `κ > δ` is `ω`-strongly measurable in
HOD.

Otherwise there is a stationary set `T ⊆ S = {α < κ | cof(α) = ω}` in HOD that is not the union of two
disjoint stationary sets in HOD. The club filter restricted to `T` gives an ultrafilter `U` on `κ` in
HOD with `T ∈ U` that is normal in HOD. By the `δ`-cover property every `α ∈ S` has cofinality less
than `δ` in HOD. Since `κ > δ`, this contradicts the normality of `U`. -/
theorem lc_not_isOmegaStronglyMeasurable_of_gt (hδ : IsReg δ) (hω : omega ∈ δ)
    (hc : HasCover (HD (∅ : V)) δ) {κ : V} (hκ : IsReg κ) (hδκ : δ ∈ κ) :
    ¬ IsOmegaStronglyMeasurable κ := by
  intro hκm
  have hO := hκ.1.1
  let e := HM.emb (∅ : V)
  have hreg : ∀ {μ : V} (hμ : IsReg μ), IsReg (⟨μ, .ord hμ.1.1⟩ : HM (∅ : V)) := fun hμ =>
    (isRegIn_iff (fun _ _ h hy => h.mem hy) _).1 ⟨hμ.1, fun α hα f _ hf => hμ.2 α hα f hf⟩
  obtain ⟨T, hTS, hT⟩ := (remark3_4 hκm).2.1 _ (HD.lc_cofOmega hO) (fun x hx => hx)
    (isStationary_cofOmega (hκ.smallCard hκm.2.1))
  obtain ⟨hU, h1, hUc, h2⟩ := hT.isNormalUF hκ hκm.2.1 fun x hx => (mem_cofOmega.1 (hTS x hx)).1
  refine h1.lc_notMem_of_cof (hreg hκ) (e.mem_iff.1 (by rw [e.map_omega]; exact hκm.2.1)) hUc
    (δ := ⟨δ, .ord hδ.1.1⟩) (coe_mem_coe.1 hδκ) (fun α hα => ?_) h2
  obtain ⟨hακ, -, a, ha, haα, h3⟩ := mem_cofOmega.1 (hTS α (coe_mem_coe.2 hα))
  have hαO := hO.mem hακ
  obtain ⟨σ, hσ, haσ, h4⟩ := hc a (fun _ hx => .ord (hαO.mem (haα _ hx))) ⟨_, hω, ha⟩
  let b : HM (∅ : V) := ⟨σ ∩ α, .of_subset (hσ.isOD.inter (.ord hαO)) fun x hx =>
    hσ.mem (mem_inter.1 hx).1⟩
  have hbO : ∀ x, x ∈ (b : V) → IsOrd x := fun x hx => hαO.mem (mem_inter.1 hx).2
  have h5 : SizeLt (b : V) δ := h4.mono (leC_of_subset fun x hx => (mem_inter.1 hx).1)
  have h6 := (hδ.isCard.sizeLt_iff_col hbO).1 h5
  obtain ⟨β, hβ, h7⟩ : SizeLt b (⟨δ, .ord hδ.1.1⟩ : HM (∅ : V)) :=
    ((hreg hδ).isCard.sizeLt_iff_col fun x hx => e.isOrd_iff.1 (hbO x (coe_mem_coe.2 hx))).2
      (coe_mem_coe.1 (by
        change ((col b b : HM (∅ : V)) : V) ∈ δ
        rwa [show ((col b b : HM (∅ : V)) : V) = col (b : V) b from e.map_col b b]))
  refine ⟨b, fun x hx => coe_mem_coe.1 (mem_inter.1 (coe_mem_coe.2 hx)).2, fun β hβ => ?_,
    h7.trans (leC_of_subset ((hreg hδ).1.1.1 β hβ))⟩
  obtain ⟨x, hx, h8⟩ := h3 β (coe_mem_coe.2 hβ)
  exact ⟨⟨x, .ord (hαO.mem (haα x hx))⟩, coe_mem_coe.1 (mem_inter.2 ⟨haσ x hx, haα x hx⟩),
    coe_mem_coe.1 h8⟩

/-- Let `δ` be a limit of supercompact cardinals and assume the HOD Hypothesis. Then `δ` is not
`ω`-strongly measurable in HOD.

Let `ω < μ < δ` be a supercompact cardinal, and let `⟨S_β | β < δ⟩ ∈ HOD` be a partition of
`{α < θ | cof(α) = ω}` into stationary sets, where `θ > δ` is regular. A normal fine ultrafilter on
`P_μ(θ)` shows that every countable subset of `δ` is covered by a set in HOD of size less than `μ`. So
every `α < δ` of cofinality `ω` has cofinality less than `μ` in HOD. -/
theorem lc_not_isOmegaStronglyMeasurable_self (hω : omega ∈ δ) (hδ : IsOrd δ)
    (hlim : ∀ α, α ∈ δ → ∃ μ, μ ∈ δ ∧ α ∈ μ ∧ IsSupercompact μ) (hH : HODHypothesis V) :
    ¬ IsOmegaStronglyMeasurable δ := by
  obtain ⟨μ, hμδ, hωμ, hμ⟩ := hlim omega hω
  obtain ⟨θ, S, hθ, hωθ, hδθ, hSH, hS⟩ := lc_exists_partition_hD hH hδ (hδ.lc_empty_mem hω)
  have hO := hθ.1.1
  obtain ⟨U, hU⟩ := hμ.2.2 θ hO (hO.1 μ (hO.trans hμδ hδθ))
  refine lc_not_isOmegaStronglyMeasurable hμ.isInacc.1.isCard hμδ fun A hA hAω => ?_
  obtain ⟨σ, h1, -, h2, h3⟩ := lc_exists_cover_hD hωμ hθ hωθ hU hδθ hSH hS hA ⟨_, hωμ, hAω⟩
  exact ⟨σ, h1, h2, h3⟩

/-- **Theorem 6.34, the HOD Dichotomy Theorem** (`thm:6.34`). Let `δ` be an extendible cardinal. Then
one of the following holds:

1. every regular cardinal `κ ≥ δ` is `ω`-strongly measurable in HOD, and there is no inner model
   `N ⊆ HOD` with the `δ`-approximation property and the `δ`-cover property;
2. no regular cardinal `κ ≥ δ` is `ω`-strongly measurable in HOD, and HOD has the `δ`-approximation
   property and the `δ`-cover property.

If some regular cardinal `κ ≥ δ` is not `ω`-strongly measurable in HOD, then the HOD Hypothesis holds and
HOD is a weak extender model for the supercompactness of `δ` (`text6_34`). For `κ > δ` the second
alternative follows from the `δ`-cover property (`lc_not_isOmegaStronglyMeasurable_of_gt`).

Departure from the notes: the notes do not treat the case `κ = δ` of the second alternative. Their
argument uses that a normal ultrafilter on `κ` in HOD does not contain `{α < κ | cof(α) < δ}`, which
needs `κ > δ`. For `κ = δ` the proof uses a supercompact cardinal `μ < δ`
(`lc_not_isOmegaStronglyMeasurable_self`). -/
theorem theorem6_34 (hδ : IsExtendible δ) :
    ((∀ κ : V, IsReg κ → δ ⊆ κ → IsOmegaStronglyMeasurable κ) ∧
      ¬ ∃ N : V → Prop, IsInnerModel N ∧ (∀ x, N x → HD ∅ x) ∧ HasApprox N δ ∧ HasCover N δ) ∨
    ((∀ κ : V, IsReg κ → δ ⊆ κ → ¬ IsOmegaStronglyMeasurable κ) ∧
      HasApprox (HD (∅ : V)) δ ∧ HasCover (HD (∅ : V)) δ) := by
  have h12 := (text6_34 hδ).out 1 2
  have h14 := (text6_34 hδ).out 1 4
  by_cases hH : HODHypothesis V
  · obtain ⟨ha, hc⟩ := theorem6_26 ((theorem6_33 hδ).1 hH)
    refine .inr ⟨fun κ hκ hδκ => ?_, ha, hc⟩
    rcases hδ.1.1.1.mem_or_subset hκ.1.1 with h | h
    · exact lc_not_isOmegaStronglyMeasurable_of_gt hδ.1 hδ.2.1 hc hκ h
    · rw [Subset.antisymm h hδκ]
      exact lc_not_isOmegaStronglyMeasurable_self hδ.2.1 hδ.1.1.1 (lemma1_27 hδ).2 hH
  · refine .inl ⟨fun κ hκ hδκ => ?_, fun h => hH (h14.2 h)⟩
    by_contra hn
    exact hH (h12.2 ⟨κ, hκ, hδκ, hn⟩)

/-! ### Measurable cardinals in HOD -/

/-- Let `U` be a non-principal `κ`-complete ultrafilter on `κ` with `U ∩ HOD ∈ HOD`. Then `κ` is a
measurable cardinal in HOD. -/
theorem lc_isMeasurable_hD {κ U : V} (hκ : IsReg κ) (hω : omega ∈ κ) (hU : IsUF U κ)
    (hn : IsNonprincipal U κ) (hc : IsCompl U κ κ) (hUH : HD ∅ (sep U (HD ∅))) :
    IsMeasurable (⟨κ, .ord hκ.1.1⟩ : HM (∅ : V)) := by
  let e := HM.emb (∅ : V)
  let κ' : HM (∅ : V) := ⟨κ, .ord hκ.1.1⟩
  let W : HM (∅ : V) := ⟨_, hUH⟩
  have hm : ∀ X : HM (∅ : V), X ∈ W ↔ (X : V) ∈ U := fun X => by
    rw [HM.lc_mem_iff hUH, mem_sep (by prove_def)]
    exact and_iff_left X.property
  have hsub : ∀ {X Y : HM (∅ : V)}, X ⊆ Y ↔ (X : V) ⊆ Y := fun {X Y} => (e.subset_iff).symm
  refine ⟨(isRegIn_iff (fun _ _ h hy => h.mem hy) κ').1 ⟨hκ.1, fun α hα f _ hf => hκ.2 α hα f hf⟩,
    e.mem_iff.1 (by rw [e.map_omega]; exact hω), W, ⟨fun A hA => hsub.2 (hU.subset _ ((hm A).1 hA)),
    fun h => ?_, fun A B hA hB => (hm _).2 ?_, fun A B hA hAB hB => (hm B).2 (hU.mono _ _
      ((hm A).1 hA) (hsub.1 hAB) (hsub.1 hB)), fun A hA => (hU.ultra _ (hsub.1 hA)).imp (hm A).2
      fun h => (hm _).2 ?_⟩, fun a ha h => ?_, fun Z hZ hZs => (hm _).2 ?_⟩
  · have h1 := (hm _).1 h
    rw [show ((∅ : HM (∅ : V)) : V) = ∅ from e.map_empty] at h1
    exact hU.empty_notMem h1
  · rw [show ((A ∩ B : HM (∅ : V)) : V) = (A : V) ∩ B from e.map_inter A B]
    exact hU.inter _ _ ((hm A).1 hA) ((hm B).1 hB)
  · rw [show ((κ' \ A : HM (∅ : V)) : V) = κ \ (A : V) from e.map_sdiff κ' A]
    exact h
  · have h1 := (hm _).1 h
    rw [show ((upair a a : HM (∅ : V)) : V) = upair (a : V) a from e.map_upair a a] at h1
    exact hn a (coe_mem_coe.2 ha) h1
  · rw [HM.lc_coe_interIn]
    exact hc _ (fun A hA => (hm ⟨A, Z.property.mem hA⟩).1 (hZ _ (coe_mem_coe.1 hA)))
      (HM.lc_sizeLt hZs)

/-- **Theorem 6.35** (`thm:6.35`). Let `δ` be an extendible cardinal. Then every measurable cardinal
`κ ≥ δ` is a measurable cardinal in HOD. In the first case of Theorem 6.34 the cardinal `κ` is
`ω`-strongly measurable in HOD, and so it is measurable in HOD by Remark 3.4. In the second case the HOD
Hypothesis holds, and HOD is a weak extender model for the supercompactness of `δ` by Theorem 6.33. Then
`U ∩ HOD ∈ HOD` for every `κ`-complete ultrafilter `U` on `κ` by Theorem 6.29. -/
theorem theorem6_35 (hδ : IsExtendible δ) {κ : V} (hκ : IsMeasurable κ) (hδκ : δ ⊆ κ) :
    IsMeasurable (⟨κ, .ord hκ.1.1.1⟩ : HM (∅ : V)) := by
  obtain ⟨hκr, hω, U, hU, hn, hc⟩ := hκ
  rcases theorem6_34 hδ with ⟨h, -⟩ | ⟨h, -⟩
  · exact (remark3_4 (h κ hκr hδκ)).2.2.2
  · have hH : HODHypothesis V := fun α hα => by
      obtain ⟨a, haO, h1, h2⟩ := lc_exists_ord₂ hα hδ.1.1.1
      obtain ⟨μ, hμ, haμ⟩ := exists_isReg_mem a haO
      exact ⟨μ, hα.mem_of_subset_of_mem hμ.1.1 h1 haμ, hμ, h μ hμ (Subset.trans h2 (hμ.1.1.1 a haμ))⟩
    have hN := (theorem6_33 hδ).1 hH
    exact lc_isMeasurable_hD hκr hω hU hn hc (theorem6_29 hN hκr.1.1 hδκ hU fun Z hZ hZs =>
      hc Z hZ (let ⟨α, hα, h1⟩ := hZs; ⟨α, hδκ α hα, h1⟩))

end Woodin2019
