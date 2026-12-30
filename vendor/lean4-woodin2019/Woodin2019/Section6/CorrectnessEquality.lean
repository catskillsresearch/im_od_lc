module

public import Woodin2019.Section6.CorrectnessCodes
public import Woodin2019.Section6.SymmetricOverInner
public import Woodin2019.Section2.CountableTransfer

/-!
# The universally Baire sets of `N(ℝ_G)` and of `N(ℝ_G)[H]`

Let `N` be a weak extender model of `δ` is supercompact with the `δ`-genericity property, let `G ⊆ Coll(ω, <δ)` be
`V`-generic, and let `H ⊆ Coll(ω₁, ℝ_G)` be `V[G]`-generic.

* `cr_exists_pull`: the class `N(ℝ_G)[H]` as the generic extension of `N(ℝ_G)` by the restriction of `H`. It satisfies
  the axiom of choice, it is a generic extension of `N`, and an `ω`-sequence of elements of `N(ℝ_G)` that belongs to it
  belongs to `N(ℝ_G)`.
* `cr_isUB_pull_iff`: the universally Baire sets of this extension are the universally Baire sets of `V[G]`.
* `cr_isUB_crMemb_iff`: the universally Baire sets of `N(ℝ_G)` are the universally Baire sets of `V[G]`.

The two equivalences give a proof of Theorem 6.67(2) from Bukovský's theorem and the reflection at `δ`, without the
claims (2.1) and (3.1) on Suslin and co-Suslin sets. The proof of `theorem6_67_2` uses these claims.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

/-- An embedding with the values of a ground model embedding is a ground model embedding. -/
theorem CrGround.congr {A C : Type u} [L.Structure A] [L.Structure C] [IsZFC A] [IsZFC C] {e e' : EndEmb A C}
    (h : CrGround e) (he : ∀ x, e' x = e x) : CrGround e' := by
  have : e' = e := by
    cases e; cases e'
    congr
    exact funext he
  rwa [this]

/-- The universally Baire sets of the range of an embedding, as a class, are the images of universally Baire sets. -/
theorem cr_isUB_classSub_iff {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)
    {C : U → Prop} (hC : crRange e = C) [IsZF (classSub C)] (z : U) :
    (∃ B : classSub C, IsUB B ∧ z = B.1) ↔ ∃ B, IsUB B ∧ z = e B := by
  subst hC
  have key : ∀ B, IsUB (crRangeEquiv e B) ↔ IsUB B := fun B =>
    UP.isUB₁.map_iff (crRangeEquiv e).toElementaryEmbedding ![B]
  constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨B, rfl⟩ := (crRangeEquiv e).surjective B
    exact ⟨B, (key B).1 hB, rfl⟩
  · rintro ⟨B, hB, rfl⟩
    exact ⟨_, (key B).2 hB, rfl⟩

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {N : V → Prop} {δ : V}

section Pull

variable (hW : ManyWoodin V) (hN : IsWeakExtenderModel N δ) (hg : HasGenericity N δ) (G : Generic (levyCol δ))

include hW hg in
/-- **The model `N(ℝ_G)[H]`.** It is the extension of `N(ℝ_G)` by a generic filter `H₀ ⊆ Coll(ω₁, ℝ_G)`, it satisfies
the axiom of choice, and it is a generic extension of `N`. -/
theorem cr_exists_pull [IsZFC (classSub N)] [IsZF (classSub (crM hN G))] {κ : G.Ext} (hκ : IsOmega1 κ)
    (H : Generic (crCol κ (Rl G.Ext))) :
    ∃ (ℂ : ForcingNotion (classSub (crM hN G))) (H₀ : Generic ℂ) (E : EndEmb H₀.Ext H.Ext),
      (∀ x, E (H₀.chkEmb x) = H.chkEmb (crMemb hN G x)) ∧ crRange E = crMH hN G H ∧ CrClosed H₀.chkEmb ∧
        ∃ _ : IsZFC H₀.Ext, IsInnerModel (crRange (H₀.chkEmb.comp (crNM hN G))) ∧
          ∃ P R g, IsForcingExt (crRange (H₀.chkEmb.comp (crNM hN G))) P R g := by
  obtain ⟨κ', hκ', hcol⟩ := exists_crColM hN G hκ
  obtain ⟨H₀, E, -, hE, -, hr⟩ := exists_crPull hcol H
  have hZ : IsZFC H₀.Ext := isZFC_crColM_ext hN G (hκ' ▸ hκ) H₀
  have hI := hN.toIsInnerModel
  have hδ := hN.supercompact.isInacc
  obtain ⟨ha, hc⟩ := theorem6_26 hN
  have hE' : ∀ x, E ((H₀.chkEmb.comp (crNM hN G)) x) = (H.chkEmb.comp (crInner hI G)) x := fun x =>
    (hE _).trans (congrArg _ (crNM_spec hN G x))
  have hI' : IsInnerModel (crRange (H₀.chkEmb.comp (crNM hN G))) :=
    CrGround.isInnerModel_of_comp (g := E) (CrGround.congr
      ((crGround_crInner hI hδ.1 hδ.2.1 ha hc G).comp (crGround_chk H)) hE')
  refine ⟨_, H₀, E, hE, hr, (crClosed_crMemb hN G).pull (crClosed_chk_crCol hκ H) E hE, hZ, hI', ?_⟩
  obtain ⟨ℍ, K, S, E', h1, -, h3⟩ := theorem6_67_1 hW hN hg G
  let j : EndEmb (classSub (crM hN G)) S.Ext := (K.chkEmb.comp (crMemb hN G)).factor E' fun x =>
    let ⟨y, _, hy⟩ := (h3 _).1 ⟨x.1, x.2, rfl⟩
    ⟨y, hy.symm⟩
  have hj : ∀ x, E' (j x) = K.chkEmb (crMemb hN G x) := fun x => EndEmb.factor_spec _ _ _ x
  refine cr_exists_generic j (fun x => E'.inj ?_) (fun a ha' => ?_) hI'
  · rw [hj, crNM_spec, h1]
  · obtain ⟨b, hb⟩ := H.exists_eq_chk_of_isOrd (E.isOrd_iff.2 ha')
    obtain ⟨c, rfl⟩ := crInner_ord hI G b (H.chkEmb.isOrd_iff.1 (hb ▸ E.isOrd_iff.2 ha'))
    exact ⟨c, E.inj (hb.symm.trans (hE' c).symm)⟩

omit hg in
include hW in
/-- **The universally Baire sets of `N(ℝ_G)[H]`** are the universally Baire sets of `V[G]`. By Bukovský's theorem
(Theorem 6.5) the model `N(ℝ_G)[H]` is a generic extension of `N`, so that trees for a universally Baire set of this
model are given by `ω`-sequences of measures of `N`, which belong to `V[G]`. By the reflection at the supercompact
cardinal `δ` the set is universally Baire in `V[G]` (`cr_exists_uB_of_generic`). -/
theorem cr_isUB_pull_iff [IsZFC (classSub N)] [IsZF (classSub (crM hN G))] {κ : G.Ext}
    (H : Generic (crCol κ (Rl G.Ext))) (hκ : IsOmega1 κ) {ℂ : ForcingNotion (classSub (crM hN G))} (H₀ : Generic ℂ)
    (E : EndEmb H₀.Ext H.Ext) (hE : ∀ x, E (H₀.chkEmb x) = H.chkEmb (crMemb hN G x)) [IsZFC H₀.Ext]
    (hI' : IsInnerModel (crRange (H₀.chkEmb.comp (crNM hN G))))
    (hf : ∃ P R g, IsForcingExt (crRange (H₀.chkEmb.comp (crNM hN G))) P R g) (z : H.Ext) :
    (∃ B, IsUB B ∧ z = E B) ↔ ∃ A, IsUB A ∧ z = H.chkEmb A := by
  have hI := hN.toIsInnerModel
  have hδ := hN.supercompact.isInacc
  obtain ⟨ha, hc⟩ := theorem6_26 hN
  have hr : ∀ x : H.Ext, IsFunc x omega omega → ∃ y, x = H.chkEmb y := fun x hx => by
    refine crClosed_chk_crCol hκ H x hx.isFn fun n hn => ?_
    obtain ⟨m, -, hm⟩ := H.chkEmb.exists_omega (hx.app_mem hn)
    exact ⟨m, hm⟩
  constructor
  · rintro ⟨B, hB, rfl⟩
    refine cr_exists_uB_of_generic hW hN G H (crClosed_chk_crCol hκ H) E (H₀.chkEmb.comp (crNM hN G)) (fun x => ?_) ?_
      hI' hf hB
    · exact (hE _).trans (congrArg _ (crNM_spec hN G x))
    · refine ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨y, hy, rfl⟩ := E.mem_map.1 hx
        obtain ⟨x, hx'⟩ := hr _ (E.isReal_iff.2 (mem_Rl.1 hy))
        rw [hx']
        exact H.chkEmb.mem_iff.2 (mem_Rl.2 (H.chkEmb.isReal_iff.1 (hx' ▸ E.isReal_iff.2 (mem_Rl.1 hy))))
      · obtain ⟨y, hy, rfl⟩ := H.chkEmb.mem_map.1 hx
        obtain ⟨y, rfl⟩ := crMemb_real hN G y (mem_Rl.1 hy)
        rw [← hE]
        exact E.mem_iff.2 (mem_Rl.2 (E.isReal_iff.1 (hE y ▸ H.chkEmb.isReal_iff.2 (mem_Rl.1 hy))))
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨B, hB, h⟩ := (cr_isUB_of_closed G hW hI hδ.1 hδ.2.1 hc ha (crClosed_crMemb hN G)
      (fun r hr => ⟨crNM hN G ⟨r, hr⟩, (crNM_spec hN G ⟨r, hr⟩).symm⟩) hA).2 H hr H₀.chkEmb E hE
    exact ⟨B, hB, h.symm⟩

include hW hg in
/-- **The universally Baire sets of `N(ℝ_G)`** are the universally Baire sets of `V[G]`. A universally Baire set of
`N(ℝ_G)` is universally Baire in `N(ℝ_G)[H]`, and `cr_isUB_pull_iff` applies: this direction is the argument by
Bukovský's theorem and the reflection at `δ`. -/
theorem cr_isUB_crMemb_iff [IsZFC (classSub N)] [IsZF (classSub (crM hN G))] (z : G.Ext) :
    (∃ B, IsUB B ∧ z = crMemb hN G B) ↔ IsUB z := by
  have hI := hN.toIsInnerModel
  have hδ := hN.supercompact.isInacc
  obtain ⟨ha, hc⟩ := theorem6_26 hN
  constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨κ, hκ⟩ := exists_omega1 (V := G.Ext)
    obtain ⟨p, hp⟩ : ∃ p, p ∈ (crCol κ (Rl G.Ext)).P := (crCol κ _).isPoset.1
    obtain ⟨H, -⟩ := exists_generic _ hp
    obtain ⟨ℂ, H₀, E, hE, -, hcl, hZ, hI', hf⟩ := cr_exists_pull hW hN hg G hκ H
    obtain ⟨A, hA, h⟩ := (cr_isUB_pull_iff hW hN G H hκ H₀ E hE hI' hf _).1 ⟨_, cr_isUB_chk H₀ hcl hB, rfl⟩
    rw [hE] at h
    rwa [H.chkEmb.inj h]
  · intro hz
    obtain ⟨B, hB, h⟩ := (cr_isUB_of_closed G hW hI hδ.1 hδ.2.1 hc ha (crClosed_crMemb hN G)
      (fun r hr => ⟨crNM hN G ⟨r, hr⟩, (crNM_spec hN G ⟨r, hr⟩).symm⟩) hz).1
    exact ⟨B, hB, h.symm⟩

end Pull

end Woodin2019
