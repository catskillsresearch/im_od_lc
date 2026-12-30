module

public import Woodin2019.Section6.ChainConditionCover
public import SetModel.SetTheory.Bijections
public import SetModel.Embeddings.SetEmbeddings

/-!
# Supercompact cardinals in small generic extensions

Let `V = N[g]` for an `N`-generic filter `g` on a forcing notion of size less than `δ`, where `δ` is
supercompact in `N`.

* `exists_ae_eq`: a function of the extension on `P_δ(X)^N` with values in the ground model agrees on a set
  of measure one with a function of the ground model.
* `IsForcingExt.exists_normalMeasure`: a normal fine ultrafilter `u` of `N` on `P_δ(l)^N` generates a normal
  fine ultrafilter `W` on `P_δ(l)`, with `W ∩ N = u`.
* `IsForcingExt.isWeakExtenderModel`: `N` is a weak extender model for the supercompactness of `δ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- Let `G` be a generic filter on a forcing notion of size less than `δ`, and let `U` be a normal fine
ultrafilter on `P_δ(X)` in the ground model. A function `f` of the extension from `P_δ(X)` to a set of the
ground model agrees on a set `Z ∈ U` with a function `f₀` of the ground model: by the completeness of `U`
there is one condition of `G` that forces the value of `f` at almost all arguments. -/
theorem exists_ae_eq {ℙ : ForcingNotion V} {G : Generic ℙ} {U δ X B : V} (hU : IsNormalMeasure U δ X)
    (hP : SizeLt ℙ.P δ) {f : G.Ext} (hf : IsFunc f (G.chkEmb (Pk δ X)) (G.chkEmb B)) :
    ∃ f₀ Z, Z ∈ U ∧ ∀ s, s ∈ Z → app f (G.chkEmb s) = G.chkEmb (app f₀ s) := by
  obtain ⟨a, rfl⟩ := G.val_surjective f
  obtain ⟨p, hp, hs⟩ := exists_singleValued hf
  -- a condition below `p` that forces the value at almost all `s`
  have key : ∃ q, q ∈ G ∧ Le ℙ.P ℙ.R q p ∧
      AEs U δ X fun s => ∃ b, b ∈ B ∧ FMem ℙ.P ℙ.R q (chk (opair s b)) a := by
    by_contra hcon
    push Not at hcon
    have h1 := hU.ae_ball (I := sep ℙ.P fun q => ¬ AEs U δ X fun s =>
      ∃ b, b ∈ B ∧ FMem ℙ.P ℙ.R q (chk (opair s b)) a) (SmallCard.subset (fun q hq => ((mem_sep).1 hq).1) hP)
      (R := fun q s => ¬ ∃ b, b ∈ B ∧ FMem ℙ.P ℙ.R q (chk (opair s b)) a) (by prove_def)
      fun q hq => hU.ae_not (by prove_def) ((mem_sep (by prove_def)).1 hq).2
    obtain ⟨s, hsS, h2⟩ := hU.ae_exists (by prove_def) h1
    have h3 := G.chkEmb.mem_iff.2 hsS
    obtain ⟨b, hb, hb'⟩ := G.chkEmb.mem_map.1 (hf.app_mem h3)
    have h4 : G.chkEmb (opair s b) ∈ G.val a := by
      rw [G.chkEmb.map_opair, ← hb']; exact hf.opair_app_mem h3
    obtain ⟨q, hq, h5⟩ := h4
    obtain ⟨r, hr, h6, h7⟩ := G.dir hq hp
    exact h2 r ((mem_sep (by prove_def)).2 ⟨G.mem_P hr, hcon r hr h7⟩) ⟨b, hb, h5.mono ℙ.isPoset h6⟩
  obtain ⟨q, hq, hqp, h1⟩ := key
  let F : V → V := fun s => sUnion (sep B fun b => FMem ℙ.P ℙ.R q (chk (opair s b)) a)
  have hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def
  refine ⟨lam (Pk δ X) F, _, h1, fun s hsZ => ?_⟩
  obtain ⟨hsS, b, hb, h2⟩ := (mem_sep (by prove_def)).1 hsZ
  have h3 : F s = b := SetModel.ext fun z => by
    simp only [F, mem_sUnion]
    constructor
    · rintro ⟨c, hc, hz⟩
      rwa [hs q s c b hqp ((mem_sep (by prove_def)).1 hc).2 h2] at hz
    · exact fun hz => ⟨b, (mem_sep (by prove_def)).2 ⟨hb, h2⟩, hz⟩
  rw [app_lam hsS hF, h3]
  have h4 : G.chkEmb (opair s b) ∈ G.val a := ⟨q, hq, h2⟩
  rw [G.chkEmb.map_opair] at h4
  exact ((hf.opair_mem_iff (G.chkEmb.mem_iff.2 hsS)).1 h4).symm

variable {N : V → Prop} {P R g : V}

namespace IsForcingExt

variable (h : IsForcingExt N P R g) (hN : IsInnerModel N) [IsZFC (classSub N)]

include h hN

/-- Let `V = N[g]` for a forcing notion of size less than `δ`. A normal fine ultrafilter `u` of `N` on
`P_δ(l)^N` generates a normal fine ultrafilter `W` on `P_δ(l)`, and `W ∩ N = u`. -/
theorem exists_normalMeasure {d l u : classSub N} (hu : IsNormalMeasure u d l) (hω : omega ∈ d)
    (hd : IsCard (d : V)) (hP : SizeLt (h.genData hN).notion.P d) :
    ∃ W, IsNormalMeasure W (d : V) (l : V) ∧ sep (Pk (d : V) l) N ∈ W ∧ N (sep W N) := by
  have he : ∀ x, (h.genData hN).emb ((h.genData hN).filter.chkEmb x) = (x : V) := (h.genData hN).emb_chk
  have hNm : ∀ {X z : V}, z ∈ sep X N ↔ z ∈ X ∧ N z := fun {X z} => mem_sep hN.definable
  have hPk : ∀ s : classSub N, s ∈ Pk d l ↔ (s : V) ∈ Pk (d : V) l := fun s => by
    rw [mem_Pk, mem_Pk, ← hN.emb.subset_iff, ← sizeLtIn_iff hN.trans, hN.sizeLtIn_iff_sizeLt s.2 hd]
    rfl
  -- functions with values in `N` agree almost everywhere with functions of `N`
  have key : ∀ (f : V) (B : classSub N), IsFunc f ((Pk d l : classSub N) : V) B →
      ∃ f₀ Z : classSub N, Z ∈ u ∧ ∀ s, s ∈ Z → app f (s : V) = (app f₀ s : classSub N) := fun f B hf => by
    obtain ⟨f, rfl⟩ := h.exists_emb hN f
    rw [← he, ← he, (h.genData hN).emb.isFunc_iff] at hf
    obtain ⟨f₀, Z, hZ, h1⟩ := exists_ae_eq hu hP hf
    exact ⟨f₀, Z, hZ, fun s hs => by rw [← he s, ← (h.genData hN).emb.map_app, h1 s hs, he]⟩
  have hsub : ∀ A : classSub N, A ⊆ Pk d l → (A : V) ⊆ Pk (d : V) l := fun A hA z hz => by
    have h1 := hN.trans _ _ A.2 hz
    exact (hPk ⟨z, h1⟩).1 (hA _ ((coe_mem_coe (x := ⟨z, h1⟩)).1 hz))
  set W := sep (power (Pk (d : V) l)) fun A => ∃ B, B ∈ (u : V) ∧ B ⊆ A with hWdef
  have hW : ∀ A, A ∈ W ↔ A ⊆ Pk (d : V) l ∧ ∃ B : classSub N, B ∈ u ∧ (B : V) ⊆ A := fun A => by
    rw [hWdef, mem_sep (by prove_def), mem_power]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨B, hB, hBA⟩
      exact ⟨⟨B, hN.trans _ _ u.2 hB⟩, coe_mem_coe.1 hB, hBA⟩
    · rintro ⟨B, hB, hBA⟩
      exact ⟨B, coe_mem_coe.2 hB, hBA⟩
  -- a property that holds almost everywhere in `N` gives an element of `W`
  have hbig : ∀ {Q : classSub N → Prop} {A : V}, (DP fun c : Fin 1 → classSub N => Q (c 0)) →
      AEs u d l Q → A ⊆ Pk (d : V) l → (∀ s : classSub N, s ∈ Pk d l → Q s → (s : V) ∈ A) → A ∈ W :=
    fun {Q A} hQ h1 hA h2 => (hW A).2 ⟨hA, _, h1, fun z hz => by
      have h3 := hN.trans _ _ (Subtype.property _) hz
      obtain ⟨h4, h5⟩ := (mem_sep hQ).1 ((coe_mem_coe (x := ⟨z, h3⟩)).1 hz)
      exact h2 ⟨z, h3⟩ h4 h5⟩
  have hae : ∀ {Z : classSub N}, Z ∈ u → AEs u d l fun s => s ∈ Z := fun {Z} hZ =>
    hu.mono _ _ hZ (fun s hs => (mem_sep (by prove_def)).2 ⟨hu.subset _ hZ s hs, hs⟩)
      fun s hs => ((mem_sep (by prove_def)).1 hs).1
  have hsm : ∀ {Q : V → Prop}, DP (fun c : Fin 1 → V => Q (c 0)) → sep (Pk (d : V) l) Q ⊆ Pk (d : V) l :=
    fun hQ s hs => ((mem_sep hQ).1 hs).1
  have hSm : ∀ s : V, s ∈ ((Pk d l : classSub N) : V) → N s := fun s hs => hN.trans _ _ (Subtype.property _) hs
  have hSd : ∀ {F : V → V}, (DT fun c : Fin 1 → V => F (c 0)) → ∀ s : classSub N, s ∈ Pk d l →
      app (lam ((Pk d l : classSub N) : V) F) (s : V) = F s := fun hF s hs => app_lam (coe_mem_coe.2 hs) hF
  refine ⟨W, ⟨fun A hA => ((hW A).1 hA).1, fun h1 => ?_, fun A B hA hAB hB => ?_, fun A hA => ?_,
    fun α f hα hf => ?_, fun x hx => ?_, fun f hf hfs => ?_⟩, ?_, ?_⟩
  · obtain ⟨-, B, hB, h2⟩ := (hW _).1 h1
    obtain ⟨s, -, hs⟩ := hu.ae_exists (by prove_def) (hae hB)
    exact notMem_empty _ (h2 _ (coe_mem_coe.2 hs))
  · obtain ⟨-, Z, hZ, h1⟩ := (hW _).1 hA
    exact (hW _).2 ⟨hB, Z, hZ, Subset.trans h1 hAB⟩
  · -- the characteristic function of `A`
    let F : V → V := fun s => sep (succ ∅) fun _ => s ∈ A
    have hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def
    have hB : N (sep (power (succ (∅ : V))) N) := hN.power_mem (hN.ord _ isOrd_empty.succ)
    have hF1 : ∀ s, ∅ ∈ F s ↔ s ∈ A := fun s =>
      (mem_sep (by prove_def)).trans (and_iff_right (mem_succ.2 (.inr rfl)))
    obtain ⟨f₀, Z, hZ, h1⟩ := key (lam ((Pk d l : classSub N) : V) F) ⟨_, hB⟩
      ((isFn_lam _ hF).isFunc fun s hs => by
        rw [app_lam hs hF]
        have h2 : F s ⊆ succ ∅ := fun z hz => ((mem_sep (by prove_def)).1 hz).1
        refine hNm.2 ⟨mem_power.2 h2, ?_⟩
        by_cases h3 : s ∈ A
        · rw [show F s = succ ∅ from SetModel.ext fun z =>
            (mem_sep (by prove_def)).trans (and_iff_left h3)]
          exact hN.ord _ isOrd_empty.succ
        · rw [show F s = ∅ from eq_empty_iff.2 fun z hz => h3 ((mem_sep (by prove_def)).1 hz).2]
          exact hN.empty)
    have h2 : ∀ s : classSub N, s ∈ Pk d l → s ∈ Z → (∅ ∈ app f₀ s ↔ (s : V) ∈ A) := fun s hs hsZ => by
      rw [← hF1, ← hSd hF s hs, h1 s hsZ, ← hN.emb.map_empty]
      exact coe_mem_coe.symm
    by_cases h3 : AEs u d l fun s => ∅ ∈ app f₀ s
    · exact .inl (hbig (by prove_def) (hu.ae_and hω (by prove_def) (by prove_def) h3 (hae hZ)) hA
        fun s hs h4 => (h2 s hs h4.2).1 h4.1)
    · exact .inr (hbig (by prove_def) (hu.ae_and hω (by prove_def) (by prove_def)
        (hu.ae_not (by prove_def) h3) (hae hZ)) (fun s hs => (mem_sdiff.1 hs).1)
        fun s hs h4 => mem_sdiff.2 ⟨(hPk s).1 hs, fun h5 => h4.1 ((h2 s hs h4.2).2 h5)⟩)
  · -- the least `ξ < α` with `s ∉ f(ξ)`, or `α`
    have hαO : IsOrd α := hd.1.mem hα
    have hαN : N α := hN.ord _ hαO
    let F : V → V := fun s => lst fun ξ => ξ = α ∨ ξ ∈ α ∧ s ∉ app f ξ
    have hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def
    have hF1 : ∀ s, F s ∈ succ α ∧ (F s = α ∨ F s ∈ α ∧ s ∉ app f (F s)) ∧ ∀ ξ, ξ ∈ F s → s ∈ app f ξ :=
      fun s => by
        obtain ⟨h1, h2, h3⟩ := lst_spec (P := fun ξ => ξ = α ∨ ξ ∈ α ∧ s ∉ app f ξ) hαO (.inl rfl)
        have h4 : F s ⊆ α := lst_subset (P := fun ξ => ξ = α ∨ ξ ∈ α ∧ s ∉ app f ξ) hαO (.inl rfl)
        exact ⟨h2.elim (fun h => mem_succ.2 (.inr h)) fun h => mem_succ.2 (.inl h.1), h2, fun ξ hξ =>
          by_contra fun h5 => h3 ξ hξ (.inr ⟨h4 ξ hξ, h5⟩)⟩
    obtain ⟨f₀, Z, hZ, h1⟩ := key (lam ((Pk d l : classSub N) : V) F) ⟨succ α, hN.ord _ hαO.succ⟩
      ((isFn_lam _ hF).isFunc fun s hs => by rw [app_lam hs hF]; exact (hF1 s).1)
    have h2 : ∀ s : classSub N, s ∈ Pk d l → s ∈ Z → (app f₀ s : classSub N) = F (s : V) :=
      fun s hs hsZ => by rw [← hSd hF s hs, h1 s hsZ]
    have h3 : SizeLt (⟨succ α, hN.ord _ hαO.succ⟩ : classSub N) d := by
      refine (sizeLtIn_iff hN.trans _ _).1 ((hN.sizeLtIn_iff_sizeLt (hN.ord _ hαO.succ) hd).2 ?_)
      exact ⟨succ α, (hd.isLim (hd.1.1 _ (by
        have := coe_mem_coe.2 hω; rwa [show ((omega : classSub N) : V) = omega from hN.emb.map_omega] at this))).2.2 _ hα,
        .refl _⟩
    obtain ⟨y, hy, h4⟩ := hu.ae_const hω h3 (F := app f₀) (by prove_def)
      (hu.ae_mono (by prove_def) (by prove_def) (hae hZ) fun s hs hsZ =>
        coe_mem_coe.1 (by rw [h2 s hs hsZ]; exact (hF1 _).1))
    have h5 := hu.ae_and hω (by prove_def) (by prove_def) h4 (hae hZ)
    have hy' : (y : V) = α := by
      rcases mem_succ.1 (coe_mem_coe.2 hy) with h6 | h6
      · obtain ⟨-, Z', hZ', h7⟩ := (hW _).1 (hf.app_mem h6)
        obtain ⟨s, hs, ⟨h8, h9⟩, h10⟩ := hu.ae_exists (by prove_def)
          (hu.ae_and hω (by prove_def) (by prove_def) h5 (hae hZ'))
        have h11 : F (s : V) = y := by rw [← h2 s hs h9, h8]
        rcases (hF1 (s : V)).2.1 with h12 | h12
        · exact h11.symm.trans h12
        · exact (h12.2 (h11 ▸ h7 _ (coe_mem_coe.2 h10))).elim
      · exact h6
    refine hbig (by prove_def) h5 (hsm (by prove_def)) fun s hs h6 => ?_
    refine (mem_sep (by prove_def)).2 ⟨(hPk s).1 hs, fun ξ hξ => (hF1 (s : V)).2.2 ξ ?_⟩
    rwa [← h2 s hs h6.2, h6.1, hy']
  · have h1 : N x := hN.trans _ _ l.2 hx
    exact hbig (by prove_def) (hu.ae_fine (x := ⟨x, h1⟩) (coe_mem_coe.1 hx)) (hsm (by prove_def))
      fun s hs h2 => (mem_sep (by prove_def)).2 ⟨(hPk s).1 hs, coe_mem_coe.2 h2⟩
  · have hF : DT fun c : Fin 1 → V => app f (c 0) := by prove_def
    obtain ⟨f₀, Z, hZ, h1⟩ := key (lam ((Pk d l : classSub N) : V) (app f)) l
      ((isFn_lam _ hF).isFunc fun s hs => by
        rw [app_lam hs hF]
        exact hf.app_mem ((hPk ⟨s, hSm s hs⟩).1 (coe_mem_coe.1 hs)))
    have h2 : ∀ s : classSub N, s ∈ Pk d l → s ∈ Z → (app f₀ s : classSub N) = app f (s : V) :=
      fun s hs hsZ => by rw [← hSd hF s hs, h1 s hsZ]
    obtain ⟨-, Z', hZ', h3⟩ := (hW _).1 hfs
    have h4 := hu.ae_and hω (by prove_def) (by prove_def) (hae hZ) (hae hZ')
    obtain ⟨x, -, h5⟩ := hu.ae_eq_of_mem hω (F := app f₀) (by prove_def)
      (hu.ae_mono (by prove_def) (by prove_def) h4 fun s hs h6 => coe_mem_coe.1 (by
        rw [h2 s hs h6.1]
        exact ((mem_sep (by prove_def)).1 (h3 _ (coe_mem_coe.2 h6.2))).2))
    refine ⟨x, hbig (by prove_def) (hu.ae_and hω (by prove_def) (by prove_def) h5 (hae hZ))
      (hsm (by prove_def)) fun s hs h6 => (mem_sep (by prove_def)).2 ⟨(hPk s).1 hs, ?_⟩⟩
    rw [← h2 s hs h6.2, h6.1]
  · refine hbig (Q := fun _ => True) (by prove_def) (hu.ae_of_forall (by prove_def) fun _ _ => trivial)
      (fun s hs => (hNm.1 hs).1) fun s hs _ => hNm.2 ⟨(hPk s).1 hs, s.2⟩
  · have h1 : sep W N = u := SetModel.ext fun A => by
      rw [hNm, hW]
      constructor
      · rintro ⟨⟨h2, B, hB, h3⟩, h4⟩
        have h5 : B ⊆ (⟨A, h4⟩ : classSub N) := fun s hs => coe_mem_coe.1 (h3 _ (coe_mem_coe.2 hs))
        refine (coe_mem_coe (x := ⟨A, h4⟩)).2 (hu.mono B _ hB h5 fun s hs => ?_)
        exact (hPk s).2 (h2 _ (coe_mem_coe.2 hs))
      · intro hA
        have h4 := hN.trans _ _ u.2 hA
        have h5 := (coe_mem_coe (x := ⟨A, h4⟩)).1 hA
        exact ⟨⟨hsub _ (hu.subset _ h5), ⟨A, h4⟩, h5, Subset.refl _⟩, h4⟩
    exact h1 ▸ u.2

/-- Let `V = N[g]` for a filter `g` that is `N`-generic on a forcing notion `P ∈ V_δ`, where `δ` is
supercompact in `N`. Then `N` is a weak extender model for the supercompactness of `δ`. In particular `δ` is
supercompact in `V`. -/
theorem isWeakExtenderModel {δ : classSub N} (hδ : IsSupercompact δ) (hP : P ∈ Vs (δ : V)) :
    IsWeakExtenderModel N (δ : V) := by
  have hω := hδ.2.1
  have hω' : omega ∈ (δ : V) := by
    have := coe_mem_coe.2 hω; rwa [show ((omega : classSub N) : V) = omega from hN.emb.map_omega] at this
  have hP' : SizeLt (h.genData hN).notion.P δ := by
    have h1 : (h.genData hN).notion.P ∈ Vs δ := (hN.emb.mem_Vs_iff hδ.1).1 hP
    have h2 := (mem_Vs hδ.1).1 h1
    refine SizeLt.mono (leC_of_subset fun p hp => ?_)
      (hδ.isInacc.sizeLt_Vs (hδ.isInacc.1.1.2.2 _ h2))
    exact isTrans_Vs (isOrd_rk _).succ _ (mem_Vs_succ_rk _) p hp
  have hr : IsReg (δ : V) := h.isReg_of_cc hN ((isRegIn_iff hN.trans δ).2 hδ.isInacc.1) hω'
    ((isCCIn_iff hN.trans (h.genData hN).notion.P (h.genData hN).notion.R δ).2 fun A hA =>
      SmallCard.subset hA.1 hP')
  have key : ∀ l, IsOrd l → (δ : V) ⊆ l → ∃ U, IsNormalMeasure U (δ : V) l ∧ sep (Pk (δ : V) l) N ∈ U ∧
      N (sep U N) := fun l hl hδl => by
    obtain ⟨u, hu⟩ := hδ.2.2 ⟨l, hN.ord _ hl⟩ (hN.emb.isOrd_iff.1 hl) (hN.emb.subset_iff.1 hδl)
    exact h.exists_normalMeasure hN hu hω hr.isCard hP'
  exact ⟨hN, ⟨hr.1.1, hω', fun l hl hδl => let ⟨U, hU, _⟩ := key l hl hδl; ⟨U, hU⟩⟩,
    fun l hl hδl => key l hl (hl.1 _ hδl)⟩

end IsForcingExt

end Woodin2019
