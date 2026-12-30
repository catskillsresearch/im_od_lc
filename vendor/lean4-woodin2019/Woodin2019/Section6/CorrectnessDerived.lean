module

public import Woodin2019.Section6.CorrectnessSuslin
public import Woodin2019.Basic.WeakExtenderModels

/-!
# The universally Baire sets of `N(ℝ_G)`

Let `N` be a weak extender model of `δ` is supercompact with the `δ`-genericity property, and let `G ⊆ Coll(ω, <δ)` be
`V`-generic.

* `cr_isUB_of_ground`: let `W` be a generic extension of a model `A` with a proper class of Woodin cardinals, and let
  `M` be a submodel of `W` that contains `A` and the `ω`-sequences of its elements. The universally Baire sets of `W`
  are universally Baire sets of `M`.
* `text6_67_collapse`: `(Γ^∞)^{N(ℝ_G)} = (Γ^∞)^{N(ℝ_G)[H]}` for a `V[G]`-generic filter `H ⊆ Coll(ω₁, ℝ_G)`. This is the
  claim (3.2) in the proof of Theorem 6.67.
* `text6_67_derived_inner`: `(Γ^∞)^{N(ℝ_G)}` is the set of the sets of reals in `N(ℝ_G)` that are Suslin and co-Suslin
  in `N(ℝ_G)`. This is the claim (3.1).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Ground

variable {A M W : Type u} [L.Structure A] [L.Structure M] [L.Structure W] [IsZFC A] [IsZF M] [IsZFC W] [Countable M]
  [Countable W]

/-- **Universally Baire sets from measures of a ground model.** Let `W` be a generic extension of `A`, where `A` has a
proper class of Woodin cardinals, and let `M` be a submodel of `W` that contains `A` and the `ω`-sequences of its
elements. Then the universally Baire sets of `W` belong to `M`, and they are universally Baire in `M`.

For arbitrarily large `κ`, a universally Baire set of `W` is given by countably many `κ`-complete measures of `A`. This
is the form of weak homogeneity that `cr_isUB_of_closed` uses: the trees that these measures give are defined from
`ω`-sequences of elements of `A`, so they belong to `M`. -/
theorem cr_isUB_of_ground {n : EndEmb A W} (hW : ManyWoodin A) (hI : IsInnerModel (crRange n))
    (hg : ∃ P R g, IsForcingExt (crRange n) P R g) {i : EndEmb M W} (hi : CrClosed i) (hiN : ∀ r, ∃ y, n r = i y)
    {B : W} (hB : IsUB B) : ∃ B₀, IsUB B₀ ∧ i B₀ = B := by
  obtain ⟨P, R, g, h⟩ := hg
  have := hI.zfc
  let D := h.genData hI
  let e : EndEmb D.filter.Ext W := D.emb
  have hW' : ManyWoodin (classSub (crRange n)) :=
    (UP.manyWoodin.map_iff (crRangeEquiv n).toElementaryEmbedding (![] : Fin 0 → A)).2 hW
  have hs : ∀ x : W, ∃ y, e y = x := fun x =>
    let ⟨y, hy⟩ := h.exists_emb hI x; ⟨y, hy.symm⟩
  obtain ⟨B, rfl⟩ := hs B
  have hB' : IsUB B := (h.up_iff hI UP.isUB₁ ![B]).1 hB
  obtain ⟨δ, hδ, hω⟩ := exists_isReg_mem (omega : classSub (crRange n)) isOrd_omega
  let i' : EndEmb M D.filter.Ext := i.factor e fun x => hs (i x)
  have hi' : ∀ x, e (i' x) = i x := fun x => EndEmb.factor_spec _ _ _ x
  have hcl : CrClosed i' := fun F hF hv => by
    obtain ⟨y, hy⟩ := hi (e F) (by rw [← e.map_omega]; exact e.isFn_iff.2 hF) fun m hm => by
      obtain ⟨m, hm', rfl⟩ := e.exists_omega hm
      obtain ⟨y, hy⟩ := hv m hm'
      exact ⟨y, by rw [← e.map_app, hy, hi']⟩
    exact ⟨y, e.inj (hy.trans (hi' y).symm)⟩
  obtain ⟨B₀, hB₀, h1⟩ := (cr_isUB_of_closed D.filter hW' isInnerModel_true hδ hω
    (fun σ _ hσ => ⟨σ, trivial, Subset.refl _, hσ⟩) (fun _ _ _ => trivial) hcl (fun r _ => by
      obtain ⟨a, rfl⟩ := (crRangeEquiv n).surjective r
      obtain ⟨y, hy⟩ := hiN a
      exact ⟨y, e.inj ((D.emb_chk _).trans (hy.trans (hi' y).symm))⟩) hB').1
  exact ⟨B₀, hB₀, by rw [← hi', h1]⟩

end Ground

/-- **Transfer between embeddings with the same range.** A uniformly definable property holds for an element of the
range in one of the two models if and only if it holds in the other one. -/
theorem cr_up_range_iff {A B U : Type u} [L.Structure A] [L.Structure B] [L.Structure U] [IsZF A] [IsZF B] [IsZF U]
    {Q : ∀ M : ZModel.{u}, (Fin 1 → M) → Prop} (hQ : UP Q) {e : EndEmb A U} {e' : EndEmb B U}
    (h : crRange e = crRange e') {a : A} {b : B} (hab : e a = e' b) : Q ⟨A⟩ ![a] ↔ Q ⟨B⟩ ![b] := by
  have key : ∀ {C : U → Prop} [IsZF (classSub C)] {X : Type u} [L.Structure X] [IsZF X] (f : EndEmb X U)
      (hC : crRange f = C) (x : X) (z : classSub C), z.1 = f x → (Q ⟨classSub C⟩ ![z] ↔ Q ⟨X⟩ ![x]) := by
    intro C _ X _ _ f hC x z hz
    subst hC
    obtain rfl : crRangeEquiv f x = z := Subtype.ext hz.symm
    refine Iff.trans (iff_of_eq (congrArg _ ?_)) (hQ.map_iff (crRangeEquiv f).toElementaryEmbedding ![x])
    funext i
    fin_cases i
    rfl
  have : IsZF (classSub (crRange e)) := IsZF.of_equiv (crRangeEquiv e)
  exact (key e rfl a ⟨e a, a, rfl⟩ rfl).symm.trans (key e' h.symm b ⟨e a, a, rfl⟩ hab)

/-- Every real of `W[H]` belongs to a model `W[H↾α]`, `α < δ`, for an inaccessible cardinal `δ` and a `W`-generic filter
`H ⊆ Coll(ω, <δ)`. -/
theorem crSymRl_eq {W : Type u} [L.Structure W] [IsZFC W] {δ : W} (hδ : IsInacc δ) (H : Generic (levyCol δ)) :
    crSymRl H = Rl H.Ext := by
  refine ext fun y => (mem_crSymRl hδ.1.1.1).trans (and_iff_left_of_imp fun hy => ?_)
  obtain ⟨γ, hγ, h1⟩ := cr_exists_stage hδ H (mem_Rl.1 hy).isFn fun n hn => by
    obtain ⟨m, -, hm⟩ := H.chkEmb.exists_omega ((mem_Rl.1 hy).app_mem hn)
    exact ⟨m, hm⟩
  obtain ⟨k, e, he, heg, -⟩ := cr_exists_restrict hδ.1.1.1 H hγ
  obtain ⟨a, rfl⟩ := h1 γ hγ (Subset.refl _) k e he heg
  obtain ⟨a, rfl⟩ := k.val_surjective a
  exact ⟨γ, hγ, a, by rw [← heg, ← he, ← e.map_ev, k.ev_gen]⟩

section Claims

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {N : V → Prop} {δ : V}

/-- **The claim (3.2) in the proof of Theorem 6.67** (`txt:6.67-collapse`). Suppose that there is a proper class of
Woodin cardinals, that `N` is a weak extender model of `δ` is supercompact and that `N` has the `δ`-genericity property.
Let `G ⊆ Coll(ω, <δ)` be `V`-generic and let `H ⊆ Coll(ω₁^{V[G]}, ℝ_G)` be `V[G]`-generic. Then
`(Γ^∞)^{N(ℝ_G)} = (Γ^∞)^{N(ℝ_G)[H]}`. The equation is an equation between sets of `V[G][H]`, with the embeddings
`crMemb` of `N(ℝ_G)` in `V[G]` and `crMHemb` of `N(ℝ_G)[H]` in `V[G][H]`.

Departure from the notes: they refer to the theorem of Martin and Steel, or to the characterization of the universally
Baire sets as the sets that are `κ`-weakly homogeneously Suslin for all `κ` (`text6_67_weakly_homogeneous`). The
characterization is a theorem of ZFC, and `N(ℝ_G)` does not satisfy the axiom of choice. The proof here applies its
argument with measures of `N`. The model `N(ℝ_G)[H]` is a generic extension of `N`, and so a universally Baire set of
this model is given by homogeneous trees whose measures are generated by measures in `N` (`cr_isUB_of_ground`). An
`ω`-sequence of measures in `N` belongs to `N(ℝ_G)`, and so the set is universally Baire there. Conversely, the filter
`H` adds no `ω`-sequences of elements of `N(ℝ_G)`, and so a universally Baire set of `N(ℝ_G)` is universally Baire in
`N(ℝ_G)[H]` (`cr_isUB_chk`). -/
theorem text6_67_collapse (hW : ManyWoodin V) (hN : IsWeakExtenderModel N δ) (hg : HasGenericity N δ)
    (G : Generic (levyCol δ)) :
    haveI := hN.zfc
    haveI := isZF_crM hN G
    ∀ {κ : G.Ext} (hκ : IsOmega1 κ) (H : Generic (crCol κ (Rl G.Ext))),
      haveI := isZF_crMH hN G hκ H
      crMHemb hN G hκ H (uBs _) = H.chkEmb (crMemb hN G (uBs _)) := by
  have := hN.zfc
  have := isZF_crM hN G
  intro κ hκ H
  have := isZF_crMH hN G hκ H
  have hδ := hN.supercompact.isInacc
  obtain ⟨ha, hc⟩ := theorem6_26 hN
  obtain ⟨ℂ, H₀, E, hE, hr, hcl, hZ, hI', hf⟩ := cr_exists_pull hW hN hg G hκ H
  refine ext fun z => ?_
  rw [EndEmb.mem_map, EndEmb.mem_map]
  refine ((exists_congr fun B => and_congr_left' mem_uBs).trans (cr_isUB_classSub_iff E hr z)).trans ⟨?_, ?_⟩
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨B₀, hB₀, rfl⟩ := cr_isUB_of_ground
      (cr_manyWoodin_classSub hN.toIsInnerModel hδ.1 hδ.2.1 hc ha hW) hI' hf hcl (fun r => ⟨_, rfl⟩) hB
    exact ⟨_, (crMemb hN G).mem_iff.2 (mem_uBs.2 hB₀), hE _⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨B₀, hB₀, rfl⟩ := (crMemb hN G).mem_map.1 hw
    exact ⟨_, cr_isUB_chk H₀ hcl (mem_uBs.1 hB₀), (hE _).symm⟩

/-- A universally Baire set of `N(ℝ_G)` is Suslin and co-Suslin in `N(ℝ_G)`. It is universally Baire in the generic
extension `N(ℝ_G)[H]` of `N`, and there the trees are given by `ω`-sequences of elements of `N`, which belong to
`N(ℝ_G)`. -/
theorem cr_scs_of_isUB_crM (hW : ManyWoodin V) (hN : IsWeakExtenderModel N δ) (hg : HasGenericity N δ)
    (G : Generic (levyCol δ)) [IsZFC (classSub N)] [IsZF (classSub (crM hN G))] {A : classSub (crM hN G)}
    (hA : IsUB A) : SCS A := by
  have hδ := hN.supercompact.isInacc
  obtain ⟨ha, hc⟩ := theorem6_26 hN
  obtain ⟨κ, hκ⟩ := exists_omega1 (V := G.Ext)
  obtain ⟨p, hp⟩ : ∃ p, p ∈ (crCol κ (Rl G.Ext)).P := (crCol κ _).isPoset.1
  obtain ⟨H, -⟩ := exists_generic _ hp
  obtain ⟨ℂ, H₀, E, hE, -, hcl, hZ, hI', hf⟩ := cr_exists_pull hW hN hg G hκ H
  obtain ⟨θ, E, E', ν, ρ, ρ', hθ, hC, hC', h1, h2⟩ := cr_exists_codes
    (cr_manyWoodin_classSub hN.toIsInnerModel hδ.1 hδ.2.1 hc ha hW) hI' hf (cr_isUB_chk H₀ hcl hA)
  obtain ⟨B, hB, h⟩ := cr_scs_of_codes hcl (fun r _ => ⟨crNM hN G r, rfl⟩) hθ trivial hC hC' h1 h2
  exact H₀.chkEmb.inj h ▸ hB

/-- The sets of reals in `V(ℝ_G)` that are Suslin and co-Suslin in `V(ℝ_G)` are universally Baire in `V(ℝ_G)`: by the
claim (2.1) they belong to `Γ_G^∞`. -/
theorem cr_isUB_of_scs_crVM (hW : ManyWoodin V) (hδ : IsSupercompact δ) (G : Generic (levyCol δ))
    [IsZF (classSub (crVM G))] {A : classSub (crVM G)} (hA : SCS A) : IsUB A := by
  obtain ⟨B, hB, h⟩ := (cr_isUB_of_closed G hW isInnerModel_true hδ.isInacc.1 hδ.isInacc.2.1
    (fun σ _ hσ => ⟨σ, trivial, Subset.refl _, hσ⟩) (fun _ _ _ => trivial) (crClosed_crVMemb hδ G)
    (fun r _ => ⟨crVV G r, (crVV_spec G r).symm⟩)
    (mem_uBs.1 ((text6_67_derived hW hδ G _).2 ⟨A, ⟨hA.subset, hA⟩, rfl⟩))).1
  exact (crVMemb G).inj h ▸ hB

/-- **The claim (3.1) in the proof of Theorem 6.67** (`txt:6.67-derived-inner`). Suppose that there is a proper class of
Woodin cardinals, that `N` is a weak extender model of `δ` is supercompact and that `N` has the `δ`-genericity property.
Let `G ⊆ Coll(ω, <δ)` be `V`-generic. Then `(Γ^∞)^{N(ℝ_G)}` is the set of all `A ∈ P(ℝ_G) ∩ N(ℝ_G)` such that `A` is
Suslin and co-Suslin in `N(ℝ_G)`.

As in the notes, this is the claim (2.1) for `N`. By Theorem 6.67(1) the class `N(ℝ_G)` is `N(ℝ_K)` for an `N`-generic
filter `K ⊆ Coll(ω, <δ)`, the cardinal `δ` is supercompact in `N`, and `N` has a proper class of Woodin cardinals. The
claim (2.1) speaks of the universally Baire sets of `N[K]`. Those of `N(ℝ_G)` are treated with the measures of `N`: for
the sets that are Suslin and co-Suslin see `cr_isUB_of_scs_crVM`, and for the other direction see `cr_scs_of_isUB_crM`.
-/
theorem text6_67_derived_inner (hW : ManyWoodin V) (hN : IsWeakExtenderModel N δ) (hg : HasGenericity N δ)
    (G : Generic (levyCol δ)) :
    haveI := hN.zfc
    haveI := isZF_crM hN G
    ∀ A : classSub (crM hN G), A ∈ uBs (classSub (crM hN G)) ↔ A ⊆ Rl (classSub (crM hN G)) ∧ SCS A := by
  have := hN.zfc
  have := isZF_crM hN G
  refine fun A => mem_uBs.trans ⟨fun hA => ⟨hA.1, cr_scs_of_isUB_crM hW hN hg G hA⟩, fun hA => ?_⟩
  have hI := hN.toIsInnerModel
  have hδ := hN.supercompact.isInacc
  obtain ⟨ha, hc⟩ := theorem6_26 hN
  -- the class `N(ℝ_G)` is the class `N(ℝ_H)` for an `N`-generic filter `H`
  obtain ⟨ℍ, K, H, E, hE, hR, h1⟩ := theorem6_67_1 hW hN hg G
  rw [crSymRl_eq (isInacc_classSub hI (crD hI hδ.1.1.1) hδ)] at hR h1
  have := isZF_crVM H
  have hr : crRange (K.chkEmb.comp (crMemb hN G)) = crRange (E.comp (crVMemb H)) := funext fun z => propext (by
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨y, hy, h⟩ := (h1 _).1 ⟨x.1, x.2, rfl⟩
      exact ⟨⟨y, hy⟩, h⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, hx, h⟩ := (h1 _).2 ⟨y.1, y.2, rfl⟩
      exact ⟨⟨x, hx⟩, h⟩)
  obtain ⟨A', hA'⟩ : crRange (E.comp (crVMemb H)) ((K.chkEmb.comp (crMemb hN G)) A) := hr ▸ ⟨A, rfl⟩
  have h2 : SCS A' := (cr_up_range_iff (Q := fun _ c => SCS (c 0)) (by prove_up) hr hA').1 hA.2
  have hs : IsSupercompact (crD hI hN.supercompact.1) := hN.isSupercompact
  exact (cr_up_range_iff UP.isUB₁ hr hA').2 (cr_isUB_of_scs_crVM
    (cr_manyWoodin_classSub hI hδ.1 hδ.2.1 hc ha hW) hs H h2)

end Claims

end Woodin2019
