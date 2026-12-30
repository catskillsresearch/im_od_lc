module

public import Woodin2019.Section6.ChainConditionBasic

/-!
# Covering in extensions by a forcing notion with the `δ`-chain condition

Let `δ` be a regular cardinal and let `G` be a generic filter on a `δ`-cc forcing notion.

* `IsCC.sizeLt_of`: a set whose elements have pairwise incompatible conditions as witnesses has size
  less than `δ`.
* `exists_singleValued`: a condition of `G` forces that a function of the extension is single valued.
* `IsCC.exists_cover`: a function of the extension from `θ` to `B` is covered by a function `H` of
  the ground model whose values are subsets of `B` of size less than `δ`.
* `IsCC.isReg_chk`: `δ` is a regular cardinal of the extension.
* `IsCC.exists_uniform_cover`: a function of the extension on `θ` whose values are subsets of `B`
  of size less than `δ` is covered by such a function of the ground model.

For `h : IsForcingExt N P R g` ("`V = N[g]`") with `(P, R)` `δ`-cc in `N`:

* `h.isReg_of_cc`: a regular uncountable cardinal `δ` of `N` is a regular cardinal.
* `h.hasUniformCover`: `N` has the uniform `δ`-cover property.
* `HasUniformCover.hasCover`: the uniform `δ`-cover property implies the `δ`-cover property.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- If every element `i` of `I` has a condition with the property `Q i`, and conditions that belong
to different elements are incompatible, then `I` has size less than `δ`. -/
theorem IsCC.sizeLt_of {P R δ I : V} (h : IsCC P R δ) (hP : IsPoset P R) {Q : V → V → Prop}
    (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1)) (hI : ∀ i, i ∈ I → ∃ p, p ∈ P ∧ Q i p)
    (hinc : ∀ i j p q r, i ∈ I → j ∈ I → Q i p → Q j q → Le P R r p → Le P R r q → i = j) :
    SizeLt I δ := by
  have hQ' : ∀ {n} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
    fun hf hg => DP.comp₂ hQ hf hg
  obtain ⟨g, hg, hg'⟩ := exists_fn (R := fun i p => p ∈ P ∧ Q i p) I hI (by prove_def)
  have hFd : DT fun c : Fin 1 → V => app g (c 0) := by prove_def
  have hA : IsAC P R (repl I (app g)) := by
    refine ⟨fun p hp => ?_, fun p q hp hq hr => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := (mem_repl hFd).1 hp; exact (hg' i hi).1
    · obtain ⟨i, hi, rfl⟩ := (mem_repl hFd).1 hp
      obtain ⟨j, hj, rfl⟩ := (mem_repl hFd).1 hq
      obtain ⟨r, h1, h2⟩ := hr
      rw [hinc i j _ _ r hi hj (hg' i hi).2 (hg' j hj).2 h1 h2]
  refine (h _ hA).mono (leC_of (F := app g) (fun i hi => mem_repl_of_mem hi hFd)
    (fun i j hi hj hij => ?_) hFd)
  exact hinc i j _ _ (app g i) hi hj (hg' i hi).2 (hg' j hj).2 (hP.refl (hg' i hi).1)
    (hij ▸ hP.refl (hg' i hi).1)

variable {ℙ : ForcingNotion V} {G : Generic ℙ}

/-- A condition of `G` forces that a function `f` of the extension on a set of the ground model with
values in the ground model is single valued. -/
theorem exists_singleValued {a θ B : V} (hf : IsFunc (G.val a) (G.chkEmb θ) (G.chkEmb B)) :
    ∃ p, p ∈ G ∧ ∀ q ξ b c, Le ℙ.P ℙ.R q p → FMem ℙ.P ℙ.R q (chk (opair ξ b)) a →
      FMem ℙ.P ℙ.R q (chk (opair ξ c)) a → b = c := by
  obtain ⟨p, hp, h | h⟩ := G.meets' (D := fun p =>
      (∀ q ξ b c, Le ℙ.P ℙ.R q p → FMem ℙ.P ℙ.R q (chk (opair ξ b)) a →
        FMem ℙ.P ℙ.R q (chk (opair ξ c)) a → b = c) ∨
      ∃ ξ b c, FMem ℙ.P ℙ.R p (chk (opair ξ b)) a ∧ FMem ℙ.P ℙ.R p (chk (opair ξ c)) a ∧ b ≠ c)
      (by prove_def) (fun q hq => by
        by_cases h : ∀ q', ∀ ξ b c, Le ℙ.P ℙ.R q' q → FMem ℙ.P ℙ.R q' (chk (opair ξ b)) a →
          FMem ℙ.P ℙ.R q' (chk (opair ξ c)) a → b = c
        · exact ⟨q, ℙ.isPoset.refl hq, .inl h⟩
        · push Not at h
          obtain ⟨q', ξ, b, c, h1, h2, h3, h4⟩ := h
          exact ⟨q', h1, .inr ⟨ξ, b, c, h2, h3, h4⟩⟩)
  · exact ⟨p, hp, h⟩
  · obtain ⟨ξ, b, c, h1, h2, h3⟩ := h
    have k1 : G.chkEmb (opair ξ b) ∈ G.val a := ⟨p, hp, h1⟩
    have k2 : G.chkEmb (opair ξ c) ∈ G.val a := ⟨p, hp, h2⟩
    rw [G.chkEmb.map_opair] at k1 k2
    have k3 := (opair_mem_prod.1 (hf.1 _ k1)).1
    exact (h3 (G.chkEmb.inj (((hf.opair_mem_iff k3).1 k1).trans
      ((hf.opair_mem_iff k3).1 k2).symm))).elim

/-- **Covering of functions.** Let `(P, R)` be `δ`-cc. A function of the extension from `θ` to `B` is
covered by a function `H` of the ground model whose values are subsets of `B` of size less than
`δ`. -/
theorem IsCC.exists_cover {δ θ B : V} (hcc : IsCC ℙ.P ℙ.R δ) {f : G.Ext}
    (hf : IsFunc f (G.chkEmb θ) (G.chkEmb B)) :
    ∃ H, IsFn H θ ∧ ∀ ξ, ξ ∈ θ → app H ξ ⊆ B ∧ SizeLt (app H ξ) δ ∧
      app f (G.chkEmb ξ) ∈ G.chkEmb (app H ξ) := by
  obtain ⟨a, rfl⟩ := G.val_surjective f
  obtain ⟨p, hp, hs⟩ := exists_singleValued hf
  let H : V → V := fun ξ => sep B fun b => ∃ q, Le ℙ.P ℙ.R q p ∧ FMem ℙ.P ℙ.R q (chk (opair ξ b)) a
  have hHd : DT fun c : Fin 1 → V => H (c 0) := by prove_def
  have hH : ∀ ξ b, b ∈ H ξ ↔ b ∈ B ∧ ∃ q, Le ℙ.P ℙ.R q p ∧ FMem ℙ.P ℙ.R q (chk (opair ξ b)) a :=
    fun ξ b => mem_sep
  refine ⟨lam θ H, isFn_lam θ hHd, fun ξ hξ => ?_⟩
  rw [app_lam hξ hHd]
  refine ⟨fun b hb => ((hH ξ b).1 hb).1, ?_, ?_⟩
  · refine hcc.sizeLt_of ℙ.isPoset (Q := fun b q => Le ℙ.P ℙ.R q p ∧
      FMem ℙ.P ℙ.R q (chk (opair ξ b)) a) (by prove_def) (fun b hb => ?_) ?_
    · obtain ⟨-, q, h1, h2⟩ := (hH ξ b).1 hb; exact ⟨q, h1.1, h1, h2⟩
    · intro b c q q' r _ _ h1 h2 h3 h4
      exact hs r ξ b c (ℙ.isPoset.trans h3 h1.1) (h1.2.mono ℙ.isPoset h3) (h2.2.mono ℙ.isPoset h4)
  · have h1 := hf.app_mem (G.chkEmb.mem_iff.2 hξ)
    obtain ⟨b, hb, hb'⟩ := G.chkEmb.mem_map.1 h1
    have h2 : G.chkEmb (opair ξ b) ∈ G.val a := by
      rw [G.chkEmb.map_opair, ← hb']; exact hf.opair_app_mem (G.chkEmb.mem_iff.2 hξ)
    rw [hb', G.chkEmb.mem_iff, hH]
    obtain ⟨q, hq, h3⟩ := h2
    obtain ⟨r, hr, h4, h5⟩ := G.dir hq hp
    exact ⟨hb, r, h5, h3.mono ℙ.isPoset h4⟩

/-- A regular uncountable cardinal `δ` stays regular in an extension by a `δ`-cc forcing notion. -/
theorem IsCC.isReg_chk {δ : V} (hcc : IsCC ℙ.P ℙ.R δ) (hδ : SmallCard δ) :
    IsReg (G.chkEmb δ) := by
  refine ⟨G.chkEmb.isLim_iff.2 hδ.1.1, fun α hα f hf => ?_⟩
  obtain ⟨α, hα', rfl⟩ := G.chkEmb.mem_map.1 hα
  obtain ⟨H, hH, h⟩ := hcc.exists_cover hf
  have hHd : DT fun c : Fin 1 → V => app H (c 0) := by prove_def
  have h1 : SizeLt (bigU α (app H)) δ :=
    hδ.bigU ⟨α, hα', .refl _⟩ hHd fun ξ hξ => (h ξ hξ).2.1
  obtain ⟨β, hβ, h2⟩ := hδ.bounded h1 (F := fun x => x) (by prove_def) fun x hx => by
    obtain ⟨ξ, hξ, hx⟩ := (mem_bigU hHd).1 hx; exact (h ξ hξ).1 x hx
  refine ⟨G.chkEmb β, G.chkEmb.mem_iff.2 hβ, fun ξ hξ => ?_⟩
  obtain ⟨ξ, hξ', rfl⟩ := G.chkEmb.mem_map.1 hξ
  obtain ⟨x, hx, hx'⟩ := G.chkEmb.mem_map.1 (h ξ hξ').2.2
  rw [hx']
  exact G.chkEmb.mem_iff.2 (h2 x ((mem_bigU hHd).2 ⟨ξ, hξ', hx⟩))

/-- **Uniform covering.** Let `(P, R)` be `δ`-cc. A function `F` of the extension on `θ` whose
values are subsets of `B` of size less than `δ` is covered by such a function of the ground model. -/
theorem IsCC.exists_uniform_cover {δ θ B : V} (hcc : IsCC ℙ.P ℙ.R δ) (hδ : SmallCard δ)
    {F : G.Ext} (hF : ∀ α, α ∈ θ → app F (G.chkEmb α) ⊆ G.chkEmb B ∧
      SizeLt (app F (G.chkEmb α)) (G.chkEmb δ)) :
    ∃ H, IsFn H θ ∧ ∀ α, α ∈ θ → app H α ⊆ B ∧ SizeLt (app H α) δ ∧
      app F (G.chkEmb α) ⊆ G.chkEmb (app H α) := by
  have h1 : ∀ x, x ∈ G.chkEmb θ → SizeLt (app F x) (G.chkEmb δ) := fun x hx => by
    obtain ⟨α, hα, rfl⟩ := G.chkEmb.mem_map.1 hx; exact (hF α hα).2
  obtain ⟨ρ, hρ, hρ'⟩ := exists_fn (R := fun x μ => μ ∈ G.chkEmb δ ∧ app F x ≼ᶜ μ) (G.chkEmb θ) h1
    (by prove_def)
  obtain ⟨i, hi, hi'⟩ := exists_fn (R := fun x f => IsInj f (app F x) (app ρ x)) (G.chkEmb θ)
    (fun x hx => (hρ' x hx).2) (by prove_def)
  let B' := B ∪ upair ∅ ∅
  let g : G.Ext → G.Ext := fun z => sUnion (sep (app F (pfst z)) fun b =>
    app (app i (pfst z)) b = psnd z)
  have hgd : DT fun c : Fin 1 → G.Ext => g (c 0) := by prove_def
  have hg1 : ∀ x b, x ∈ G.chkEmb θ → b ∈ app F x → g (opair x (app (app i x) b)) = b := by
    intro x b hx hb
    refine ext fun z => ?_
    simp only [g, pfst_opair, psnd_opair, mem_sUnion]
    constructor
    · rintro ⟨y, hy, hz⟩
      rw [mem_sep] at hy
      rwa [(hi' x hx).2 y b hy.1 hb hy.2] at hz
    · exact fun hz => ⟨b, (mem_sep).2 ⟨hb, rfl⟩, hz⟩
  have hg2 : ∀ z, z ∈ G.chkEmb (prod θ δ) → g z ∈ G.chkEmb B' := by
    intro z hz
    rw [G.chkEmb.map_prod, mem_prod] at hz
    obtain ⟨x, μ, hx, hμ, rfl⟩ := hz
    by_cases h : ∃ b, b ∈ app F x ∧ app (app i x) b = μ
    · obtain ⟨b, hb, rfl⟩ := h
      rw [hg1 x b hx hb]
      obtain ⟨α, hα, rfl⟩ := G.chkEmb.mem_map.1 hx
      exact G.chkEmb.subset_iff.2 (fun z hz => mem_union.2 (.inl hz)) _ ((hF α hα).1 b hb)
    · have : g (opair x μ) = ∅ := by
        refine eq_empty_iff.2 fun z hz => ?_
        simp only [g, pfst_opair, psnd_opair, mem_sUnion] at hz
        obtain ⟨y, hy, -⟩ := hz
        rw [mem_sep] at hy
        exact h ⟨y, hy⟩
      rw [this, ← G.chkEmb.map_empty, G.chkEmb.mem_iff]
      exact mem_union.2 (.inr (mem_upair.2 (.inl rfl)))
  obtain ⟨H1, hH1, h2⟩ := hcc.exists_cover (f := lam (G.chkEmb (prod θ δ)) g)
    ((isFn_lam _ hgd).isFunc fun z hz => by rw [app_lam hz hgd]; exact hg2 z hz)
  obtain ⟨H2, hH2, h3⟩ := hcc.exists_cover (f := ρ) (hρ.isFunc fun x hx => (hρ' x hx).1)
  have hb : ∀ α, α ∈ θ → ∃ β, β ∈ δ ∧ ∀ x, x ∈ app H2 α → x ∈ β := fun α hα =>
    hδ.bounded (h3 α hα).2.1 (F := fun x => x) (by prove_def) (h3 α hα).1
  obtain ⟨s, hs, hs'⟩ := exists_fn θ hb (by prove_def)
  let H : V → V := fun α => B ∩ bigU (app s α) fun β => app H1 (opair α β)
  have hHd : DT fun c : Fin 1 → V => H (c 0) := by prove_def
  have hd : ∀ α, DT fun c : Fin 1 → V => app H1 (opair α (c 0)) := fun α => by prove_def
  refine ⟨lam θ H, isFn_lam _ hHd, fun α hα => ?_⟩
  rw [app_lam hα hHd]
  have hsub : ∀ β, β ∈ app s α → opair α β ∈ prod θ δ := fun β hβ =>
    opair_mem_prod.2 ⟨hα, hδ.isOrd.trans hβ (hs' α hα).1⟩
  refine ⟨fun z hz => (mem_inter.1 hz).1, SmallCard.subset (fun z hz => (mem_inter.1 hz).2)
    (hδ.bigU ⟨_, (hs' α hα).1, .refl _⟩ (hd α) fun β hβ => (h2 _ (hsub β hβ)).2.1), fun b hb => ?_⟩
  obtain ⟨b, hbB, rfl⟩ := G.chkEmb.mem_map.1 ((hF α hα).1 b hb)
  have hα' := G.chkEmb.mem_iff.2 hα
  have h4 : app (app i (G.chkEmb α)) (G.chkEmb b) ∈ app ρ (G.chkEmb α) :=
    (hi' _ hα').1.app_mem hb
  obtain ⟨μ, hμ, hμ'⟩ := G.chkEmb.mem_map.1 (h3 α hα).2.2
  rw [hμ'] at h4
  obtain ⟨β, hβ, hβ'⟩ := G.chkEmb.mem_map.1 h4
  have h5 : β ∈ app s α := (hδ.isOrd.mem (hs' α hα).1).trans hβ ((hs' α hα).2 μ hμ)
  have h6 := (h2 _ (hsub β h5)).2.2
  rw [app_lam (G.chkEmb.mem_iff.2 (hsub β h5)) hgd, G.chkEmb.map_opair, ← hβ',
    hg1 _ _ hα' hb, G.chkEmb.mem_iff] at h6
  exact G.chkEmb.mem_iff.2 (mem_inter.2 ⟨hbB, (mem_bigU (hd α)).2 ⟨β, h5, h6⟩⟩)

/-! ### Extensions of inner models -/

variable {N : V → Prop} {P R g δ : V}

/-- The uniform `δ`-cover property implies the `δ`-cover property. -/
theorem HasUniformCover.hasCover (h : HasUniformCover N δ) (hN : IsInnerModel N) :
    HasCover N δ := fun σ hσ hs => by
  have h0 : (∅ : V) ∈ succ (∅ : V) := mem_succ.2 (.inr rfl)
  have hd : DT fun _ : Fin 1 → V => σ := by prove_def
  obtain ⟨H, hH, -, h2⟩ := h (succ ∅) (lam (succ ∅) fun _ => σ) isOrd_empty.succ (isFn_lam _ hd)
    fun α hα => by rw [app_lam hα hd]; exact ⟨hσ, hs⟩
  have h3 := h2 ∅ h0
  rw [app_lam h0 hd] at h3
  exact ⟨_, hN.app hH hN.empty, h3⟩

namespace IsForcingExt

variable (h : IsForcingExt N P R g) (hN : IsInnerModel N)

include h hN

/-- A regular uncountable cardinal `δ` of `N` stays regular in a `δ`-cc extension. -/
theorem isReg_of_cc (hδ : IsRegIn N δ) (hω : omega ∈ δ) (hcc : IsCCIn N P R δ) : IsReg δ := by
  have := hN.zfc
  let G := (h.genData hN).filter
  let d : classSub N := ⟨δ, hN.ord δ hδ.1.1⟩
  have hd : (h.genData hN).emb (G.chkEmb d) = δ := (h.genData hN).emb_chk d
  have h1 : SmallCard d := ((isRegIn_iff hN.trans d).1 hδ).smallCard
    (hN.emb.mem_iff.1 (by rw [hN.emb.map_omega]; exact hω))
  rw [← hd, (h.full hN).isReg_iff]
  exact ((isCCIn_iff hN.trans (h.genData hN).notion.P (h.genData hN).notion.R d).1 hcc).isReg_chk h1

/-- If `V = N[g]` for a forcing notion that is `δ`-cc in `N`, then `N` has the uniform `δ`-cover
property. -/
theorem hasUniformCover (hδ : IsRegIn N δ) (hω : omega ∈ δ) (hcc : IsCCIn N P R δ) :
    HasUniformCover N δ := by
  have := hN.zfc
  intro θ F hθ hF hval
  let G := (h.genData hN).filter
  let e := (h.genData hN).emb
  let d : classSub N := ⟨δ, hN.ord δ hδ.1.1⟩
  have he : ∀ x, e (G.chkEmb x) = (x : V) := (h.genData hN).emb_chk
  have h1 : SmallCard d := ((isRegIn_iff hN.trans d).1 hδ).smallCard
    (hN.emb.mem_iff.1 (by rw [hN.emb.map_omega]; exact hω))
  have hcc' := (isCCIn_iff hN.trans (h.genData hN).notion.P (h.genData hN).notion.R d).1 hcc
  have hFd : DT fun c : Fin 1 → V => app F (c 0) := by prove_def
  obtain ⟨B, hB, hFB⟩ := hN.exists_superset (x := bigU θ (app F)) fun y hy => by
    obtain ⟨α, hα, hy⟩ := (mem_bigU hFd).1 hy; exact (hval α hα).1 y hy
  let B : classSub N := ⟨B, hB⟩
  let t : classSub N := ⟨θ, hN.ord θ hθ⟩
  obtain ⟨F, rfl⟩ := h.exists_emb hN F
  have happ : ∀ α : classSub N, app (e F) (α : V) = e (app F (G.chkEmb α)) := fun α => by
    rw [e.map_app, he]
  obtain ⟨H, hH, h2⟩ := hcc'.exists_uniform_cover h1 (θ := t) (B := B) (F := F) fun α hα => by
    have hα' : (α : V) ∈ θ := hN.emb.mem_iff.2 hα
    constructor
    · rw [← e.subset_iff, ← happ, he]
      exact fun z hz => hFB z ((mem_bigU hFd).2 ⟨_, hα', hz⟩)
    · rw [← (h.full hN).sizeLt_iff, ← happ, (h.genData hN).emb_chk]
      exact (hval _ hα').2
  have hH' := hN.emb.isFn_iff.2 hH
  refine ⟨H, H.property, hH', fun α hα => ?_⟩
  obtain ⟨α, hα', rfl⟩ := (hN.emb.mem_map (x := t)).1 hα
  obtain ⟨h3, h4, h5⟩ := h2 α hα'
  have h6 : app (H : V) (α : V) = (app H α : classSub N) := (hN.emb.map_app H α).symm
  have h7 : app (e F) (α : V) ⊆ app (H : V) (α : V) := by
    rw [h6, happ, ← he, e.subset_iff]; exact h5
  have h8 : SizeLt (app (H : V) (α : V)) δ := by
    rw [h6]; exact ((sizeLtIn_iff hN.trans (app H α) d).2 h4).sizeLt
  exact ⟨h7, h8⟩

end IsForcingExt

end Woodin2019
