module

public import Woodin2019.Basic.HereditaryOrdinalDefinability
public import Woodin2019.Section6.BukovskyNewSubset
public import Woodin2019.Section6.GenericityMeasure
public import SetModel.HODWoodin.Vopenka

/-!
# The `δ`-genericity property

* `lemma6_52`: the `δ`-cover property together with the `δ`-genericity property.
* `lemma6_53`: the `δ`-genericity property of a weak extender model.
* `remark6_50`: `HOD` has the `δ`-genericity property, for a strongly inaccessible cardinal `δ`. The
  relation `voM P μ` computes a subset of `μ` from its filter on the Vopěnka algebra.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section ZF

variable {V : Type u} [L.Structure V] [IsZF V]

/-- For an ordinal `μ`, the relation between the ordinals `α < μ` and the indices of the sets
`{A ⊆ μ : α ∈ A}` in the Vopěnka algebra of the subsets of `μ`. -/
noncomputable def voM (P μ : V) : V :=
  sep (prod μ (voN P (power μ))) fun w =>
    voI P (power μ) (psnd w) = sep (power μ) fun A => pfst w ∈ A

@[defn] protected theorem DT.voM {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => voM (f c) (g c) := by unfold voM; prove_def

theorem opair_mem_voM {P μ α ξ : V} : opair α ξ ∈ voM P μ ↔ (α ∈ μ ∧ ξ ∈ voN P (power μ)) ∧
    voI P (power μ) ξ = sep (power μ) fun A => α ∈ A := by
  have h : opair α ξ ∈ voM P μ ↔ opair α ξ ∈ prod μ (voN P (power μ)) ∧
      voI P (power μ) (psnd (opair α ξ)) = sep (power μ) fun A => pfst (opair α ξ) ∈ A := mem_sep
  rw [h, opair_mem_prod, pfst_opair, psnd_opair]

theorem HD.voM {P μ : V} (hμ : IsOrd μ) : HD P (voM P μ) :=
  .of_subset_prod hμ (isOrd_voN P _) (fun _ hw => ((mem_sep).1 hw).1)
    (IsOD.op₂ (F := fun _ P μ => Woodin2019.voM P μ) (by unfold Woodin2019.voM; prove_up) (.self P)
      (.ord hμ))

end ZF

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop} {δ : V}

/-- **Lemma 6.52** (`lem:6.52`). Let `N` be an inner model and let `δ` be an uncountable regular
cardinal. Then `N` has the `δ`-cover property and the `δ`-genericity property if and only if every
`σ ⊆ N` with `|σ| < δ` belongs to `N[G]` for an `N`-generic filter `G` on a forcing notion `P ∈ N`
with `|P| < δ`. -/
theorem lemma6_52 (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) :
    (HasCover N δ ∧ HasGenericity N δ) ↔
      ∀ σ, (∀ x, x ∈ σ → N x) → SizeLt σ δ →
        ∃ P R G : V, N P ∧ N R ∧ IsPoset P R ∧ SizeLt P δ ∧ IsGenericOver N P R G ∧
          ∃ τ, N τ ∧ σ = ev G τ := by
  have := hN.zfc
  constructor
  · rintro ⟨hc, hg⟩ σ hσ hσδ
    -- a small set `τ ∈ N` that covers `σ`, enumerated by an ordinal `ζ < δ`
    obtain ⟨τ, hτ, hστ, hτδ⟩ := hc σ hσ hσδ
    obtain ⟨ζ, f, hζ, hf, hbij, hζδ⟩ := hN.exists_enum hτ
    have hfd : DT fun c : Fin 1 → V => app f (c 0) := by prove_def
    have hs : ∀ ξ, ξ ∈ sep ζ (fun ξ => app f ξ ∈ σ) ↔ ξ ∈ ζ ∧ app f ξ ∈ σ := fun ξ => mem_sep
    have hζ' := hζδ δ hδ.isCard hτδ
    obtain ⟨P, R, G, hP, hR, hPR, hPδ, hG, hname⟩ := hg (sep ζ fun ξ => app f ξ ∈ σ)
      (fun ξ hξ => hδ.1.1.trans ((hs ξ).1 hξ).1 hζ')
      (SmallCard.subset (fun ξ hξ => ((hs ξ).1 hξ).1) ⟨ζ, hζ', .refl _⟩)
    refine ⟨P, R, G, hP, hR, hPR, hPδ, hG, ?_⟩
    have hD : GenData N P R G := ⟨hN, hP, hR, hPR, hG⟩
    have hI := hD.isInnerModel
    have := hI.zfc
    let s : classSub (extCls N G) := ⟨_, hname⟩
    let f' : classSub (extCls N G) := ⟨f, hD.extCls_of_mem hf⟩
    have h1 : hI.emb (repl s (app f')) = σ := by
      rw [hI.emb.map_repl (F' := app f) fun ξ _ => hI.emb.map_app f' ξ]
      refine ext fun x => ?_
      rw [mem_repl hfd]
      constructor
      · rintro ⟨ξ, hξ, rfl⟩; exact ((hs ξ).1 hξ).2
      · intro hx
        obtain ⟨ξ, hξ, rfl⟩ := hbij.2 x (hστ x hx)
        exact ⟨ξ, (hs ξ).2 ⟨hξ, hx⟩, rfl⟩
    exact h1 ▸ (repl s (app f')).property
  · intro h
    refine ⟨fun σ hσ hσδ => ?_, fun σ hσ hσδ => h σ (fun x hx => hN.ord x (hδ.1.1.mem (hσ x hx))) hσδ⟩
    obtain ⟨P, R, G, hP, hR, hPR, hPδ, hG, hname⟩ := h σ hσ hσδ
    have hD : GenData N P R G := ⟨hN, hP, hR, hPR, hG⟩
    have hI := hD.isInnerModel
    have := hI.zfc
    let d : classSub N := ⟨δ, hN.ord δ hδ.1.1⟩
    have hd : hD.emb (hD.filter.chkEmb d) = δ := hD.emb_chk d
    have hregIn : IsRegIn N δ := ⟨hδ.1, fun α hα f _ hf => hδ.2 α hα f hf⟩
    have hsm : SmallCard d := ((isRegIn_iff hN.trans d).1 hregIn).smallCard
      (hN.emb.mem_iff.1 (by rw [hN.emb.map_omega]; exact hω))
    -- the antichains of a small forcing notion are small
    have hcc : IsCC hD.notion.P hD.notion.R d := fun A hA => SmallCard.subset hA.1
      ((sizeLtIn_iff hN.trans hD.notion.P d).1 ((hN.sizeLtIn_iff_sizeLt hP hδ.isCard).2 hPδ))
    obtain ⟨B, hB, hσB⟩ := hN.exists_superset hσ
    let B' : classSub N := ⟨B, hB⟩
    have hB' : hD.emb (hD.filter.chkEmb B') = B := hD.emb_chk B'
    obtain ⟨Y, rfl⟩ := hD.extCls_iff.1 hname
    -- the set `σ` is small in `N[G]`
    obtain ⟨α, hα, f, hf, hinj⟩ := (hI.sizeLtIn_iff_sizeLt hname hδ.isCard).2 hσδ
    obtain ⟨f, rfl⟩ := hD.extCls_iff.1 hf
    have hYδ : SizeLt Y (hD.filter.chkEmb d) := by
      rw [← hd] at hα
      obtain ⟨α, hα', rfl⟩ := hD.emb.mem_map.1 hα
      exact ⟨α, hα', f, hD.emb.isInj_iff.1 hinj⟩
    obtain ⟨C, -, hCδ, hYC⟩ := IsCC.exists_cover_set hsm hcc (B := B')
      (by rw [← hD.emb.subset_iff, hB']; exact hσB) hYδ
    refine ⟨C, C.property, ?_, ((sizeLtIn_iff hN.trans C d).2 hCδ).sizeLt⟩
    have h1 := hD.emb.subset_iff.2 hYC
    rwa [hD.emb_chk C] at h1

/-- **Lemma 6.53** (`lem:6.53`). Let `N` be a weak extender model for the supercompactness of `δ`. Then
`N` has the `δ`-genericity property if and only if every `σ ⊆ δ` with `|σ| < δ` belongs to `N[G]` for
an `N`-generic filter `G` on a forcing notion `P ∈ N`.

Let `Y ∈ N` contain `P` and the subsets of `P` in `N`, and let `U` be a normal measure on `P_δ(Y)` as in
the definition of a weak extender model. For almost all `s ∈ P_δ(Y) ∩ N`, the filter `G ∩ s` is
`N`-generic on `P ∩ s`, since every subset of `P ∩ s` in `N` is of the form `D ∩ s` with `D ∈ s`, and
it computes `σ`. -/
theorem lemma6_53 (hN : IsWeakExtenderModel N δ) :
    HasGenericity N δ ↔
      ∀ σ, σ ⊆ δ → SizeLt σ δ →
        ∃ P R G : V, N P ∧ N R ∧ IsPoset P R ∧ IsGenericOver N P R G ∧ ∃ τ, N τ ∧ σ = ev G τ := by
  refine ⟨fun h σ hσ hσδ => let ⟨P, R, G, hP, hR, hPR, _, hG, hτ⟩ := h σ hσ hσδ
    ⟨P, R, G, hP, hR, hPR, hG, hτ⟩, fun h σ hσ hσδ => ?_⟩
  have hI := hN.toIsInnerModel
  have := hI.zfc
  have hδ := hN.supercompact
  have hω := hδ.2.1
  have hN' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := fun h => hI.dp h
  obtain ⟨P, R, G, hP, hR, hPR, hG, τ, hτ, hστ⟩ := h σ hσ hσδ
  have hD : GenData N P R G := ⟨hI, hP, hR, hPR, hG⟩
  obtain ⟨μ, hμ, hσμ⟩ := hδ.smallCard.bounded hσδ (F := fun x => x) (by prove_def) hσ
  have hμN := hI.ord μ (hδ.1.mem hμ)
  -- the set `A ∈ N` of the pairs `⟨p, α⟩` such that `p` forces `α ∈ τ`
  obtain ⟨A, hA, hσA⟩ : ∃ A, N A ∧ ∀ α, α ∈ μ → (α ∈ σ ↔ ∃ p, p ∈ G ∧ opair p α ∈ A) := by
    let P' : classSub N := ⟨P, hP⟩
    let μ' : classSub N := ⟨μ, hμN⟩
    let A' : classSub N := sep (prod P' μ') fun w =>
      FMem P' (⟨R, hR⟩ : classSub N) (pfst w) (chk (psnd w)) (⟨τ, hτ⟩ : classSub N)
    have hA' : ∀ p α : classSub N, opair p α ∈ A' ↔ (p ∈ P' ∧ α ∈ μ') ∧
        FMem P' (⟨R, hR⟩ : classSub N) p (chk α) (⟨τ, hτ⟩ : classSub N) := fun p α => by
      have h1 : opair p α ∈ A' ↔ opair p α ∈ prod P' μ' ∧ FMem P' (⟨R, hR⟩ : classSub N)
        (pfst (opair p α)) (chk (psnd (opair p α))) (⟨τ, hτ⟩ : classSub N) := mem_sep
      rw [h1, opair_mem_prod, pfst_opair, psnd_opair]
    refine ⟨A', A'.property, fun α hα => ?_⟩
    have hαN : N α := hI.trans _ _ hμN hα
    rw [hστ]
    refine (hD.mem_ev_iff (x := ⟨α, hαN⟩) (τ := ⟨τ, hτ⟩)).trans ⟨?_, ?_⟩
    · rintro ⟨p, hp, h1⟩
      refine ⟨p, hp, ?_⟩
      have h2 := hI.emb.mem_iff.2 ((hA' p ⟨α, hαN⟩).2 ⟨⟨hI.emb.mem_iff.1 (hG.subset _ hp),
        hI.emb.mem_iff.1 hα⟩, h1⟩)
      rwa [hI.emb.map_opair] at h2
    · rintro ⟨p, hp, h1⟩
      have hpN : N p := hI.trans _ _ hP (hG.subset _ hp)
      refine ⟨⟨p, hpN⟩, hp, ((hA' ⟨p, hpN⟩ ⟨α, hαN⟩).1 (hI.emb.mem_iff.1 ?_)).2⟩
      rw [hI.emb.map_opair]; exact h1
  -- a set `Y ∈ N` that contains `P` and its subsets in `N`, and a normal measure on `P_δ(Y)`
  have hYu : N (P ∪ sep (power P) N) := hI.union hP (hI.power_mem hP)
  obtain ⟨p₀, hp₀⟩ := hPR.1
  let Y := P ∪ sep (power P) N
  have hPY : ∀ p, p ∈ P → p ∈ Y := fun p hp => mem_union.2 (.inl hp)
  obtain ⟨U, hU, h1, h2⟩ := hN.exists_measure_mem hYu (hPY p₀ hp₀)
  have h3 := ae_exists_inter hI hδ hP hYu
    (fun z hz hzP => mem_union.2 (.inr ((mem_sep hI.definable).2 ⟨mem_power.2 hzP, hz⟩))) hU h1 h2
  -- `G ∩ s` is a filter that computes `σ`, for almost all `s`
  have h4 : AEs U δ Y fun s => ∀ p, p ∈ s → ∀ q, q ∈ s → p ∈ G → q ∈ G →
      ∃ r, r ∈ s ∧ r ∈ G ∧ Le P R r p ∧ Le P R r q := by
    refine hU.ae_diag hω (R := fun p s => ∀ q, q ∈ s → p ∈ G → q ∈ G →
      ∃ r, r ∈ s ∧ r ∈ G ∧ Le P R r p ∧ Le P R r q) (by prove_def) fun p _ => ?_
    refine hU.ae_diag hω (R := fun q s => p ∈ G → q ∈ G →
      ∃ r, r ∈ s ∧ r ∈ G ∧ Le P R r p ∧ Le P R r q) (by prove_def) fun q _ => ?_
    by_cases hpq : p ∈ G ∧ q ∈ G
    · obtain ⟨r, hr, hrp, hrq⟩ := hG.dir p q hpq.1 hpq.2
      exact hU.ae_mono (by prove_def) (by prove_def) (hU.ae_fine (hPY r (hG.subset r hr)))
        fun s _ hs _ _ => ⟨r, hs, hr, hrp, hrq⟩
    · exact hU.ae_of_forall (by prove_def) fun s _ hp hq => absurd ⟨hp, hq⟩ hpq
  have h5 : AEs U δ Y fun s => ∀ α, α ∈ σ → ∃ p, p ∈ s ∧ p ∈ G ∧ opair p α ∈ A := by
    refine hU.ae_ball hσδ (R := fun α s => ∃ p, p ∈ s ∧ p ∈ G ∧ opair p α ∈ A) (by prove_def)
      fun α hα => ?_
    obtain ⟨p, hp, hpA⟩ := (hσA α (hσμ α hα)).1 hα
    exact hU.ae_mono (by prove_def) (by prove_def) (hU.ae_fine (hPY p (hG.subset p hp)))
      fun s _ hs => ⟨p, hs, hp, hpA⟩
  -- it meets the dense sets in `N`
  have h6 : AEs U δ Y fun s => ∀ D, N D → D ⊆ P ∩ s →
      (∀ p, p ∈ P ∩ s → ∃ q, q ∈ D ∧ Le P R q p) → ∃ p, p ∈ G ∧ p ∈ D := by
    by_contra hcon
    obtain ⟨D, hDY, h7⟩ := hU.ae_normal hω (R := fun z s => z ⊆ P ∧
        (∀ p, p ∈ P ∩ s → ∃ q, q ∈ z ∩ s ∧ Le P R q p) ∧ ∀ p, p ∈ G → p ∉ z ∩ s) (by prove_def)
      (hU.ae_mono (by prove_def) (by prove_def) (hU.ae_and hω (by prove_def) (by prove_def) h3
        (hU.ae_not (by prove_def) hcon)) fun s _ ⟨h7, h8⟩ => by
          obtain ⟨D, hDN, hDs, hDd, hDG⟩ : ∃ D, N D ∧ D ⊆ P ∩ s ∧
              (∀ p, p ∈ P ∩ s → ∃ q, q ∈ D ∧ Le P R q p) ∧ ∀ p, p ∈ G → p ∉ D :=
            by_contra fun h9 => h8 fun D h10 h11 h12 => by_contra fun h13 =>
              h9 ⟨D, h10, h11, h12, fun p hp hpD => h13 ⟨p, hp, hpD⟩⟩
          obtain ⟨z, hz, hzP, rfl⟩ := h7 D hDN (fun x hx => (mem_inter.1 (hDs x hx)).2)
            fun x hx => (mem_inter.1 (hDs x hx)).1
          exact ⟨z, hz, hzP, hDd, hDG⟩)
    obtain ⟨-, -, hDP, -⟩ := hU.ae_exists (by prove_def) h7
    -- the set `D` is dense in `P`, so that it meets `G`
    obtain ⟨p, hp, hpD⟩ := hG.meets D (hI.trans _ _ hYu hDY) hDP fun p hp => by
      obtain ⟨s, -, h8, h9⟩ := hU.ae_exists (by prove_def)
        (hU.ae_and hω (by prove_def) (by prove_def) h7 (hU.ae_fine (hPY p hp)))
      obtain ⟨q, hq, hqp⟩ := h8.2.1 p (mem_inter.2 ⟨hp, h9⟩)
      exact ⟨q, (mem_inter.1 hq).1, hqp⟩
    obtain ⟨s, -, h8, h9⟩ := hU.ae_exists (by prove_def)
      (hU.ae_and hω (by prove_def) (by prove_def) h7 (hU.ae_fine (hPY p (hG.subset p hp))))
    exact h8.2.2 p hp (mem_inter.2 ⟨hpD, h9⟩)
  -- the forcing notion `P ∩ s`, for a set `s ∈ N` with these properties
  obtain ⟨s, hs, ⟨⟨hsN, hps⟩, h7⟩, h8, h9⟩ := hU.ae_exists (by prove_def)
    (hU.ae_and hω (by prove_def) (by prove_def) (hU.ae_and hω (by prove_def) (by prove_def)
      (hU.ae_and hω hI.definable (by prove_def) h1 (hU.ae_fine (hPY p₀ hp₀))) h4)
      (hU.ae_and hω (by prove_def) (by prove_def) h5 h6))
  have hle : ∀ p q, Le (P ∩ s) R p q ↔ p ∈ s ∧ q ∈ s ∧ Le P R p q := fun p q => by
    unfold Le; rw [mem_inter, mem_inter]; tauto
  have hQ : N (P ∩ s) := hI.inter hP hsN
  have hQR : IsPoset (P ∩ s) R := ⟨⟨p₀, mem_inter.2 ⟨hp₀, hps⟩⟩, fun p hp => (hle p p).2
      ⟨(mem_inter.1 hp).2, (mem_inter.1 hp).2, hPR.2.1 p (mem_inter.1 hp).1⟩,
    fun p q r h h' => (hle p r).2 ⟨((hle p q).1 h).1, ((hle q r).1 h').2.1,
      hPR.2.2 p q r ((hle p q).1 h).2.2 ((hle q r).1 h').2.2⟩⟩
  have hH : IsGenericOver N (P ∩ s) R (G ∩ s) :=
    ⟨fun p hp => mem_inter.2 ⟨hG.subset p (mem_inter.1 hp).1, (mem_inter.1 hp).2⟩,
      fun p q hp hpq => mem_inter.2 ⟨hG.up p q (mem_inter.1 hp).1 ((hle p q).1 hpq).2.2,
        ((hle p q).1 hpq).2.1⟩,
      fun p q hp hq => by
        obtain ⟨hp, hp'⟩ := mem_inter.1 hp
        obtain ⟨hq, hq'⟩ := mem_inter.1 hq
        obtain ⟨r, hr, hrG, hrp, hrq⟩ := h7 p hp' q hq' hp hq
        exact ⟨r, mem_inter.2 ⟨hrG, hr⟩, (hle r p).2 ⟨hr, hp', hrp⟩, (hle r q).2 ⟨hr, hq', hrq⟩⟩,
      fun D hDN hDs hDd => by
        obtain ⟨p, hp, hpD⟩ := h9 D hDN hDs fun p hp =>
          let ⟨q, hq, hqp⟩ := hDd p hp
          ⟨q, hq, ((hle q p).1 hqp).2.2⟩
        exact ⟨p, mem_inter.2 ⟨hp, (mem_inter.1 (hDs p hpD)).2⟩, hpD⟩⟩
  refine ⟨P ∩ s, R, G ∩ s, hQ, hR, hQR,
    SmallCard.subset (fun x hx => (mem_inter.1 hx).2) (mem_Pk.1 hs).2, hH, ?_⟩
  have hD' : GenData N (P ∩ s) R (G ∩ s) := ⟨hI, hQ, hR, hQR, hH⟩
  have hI' := hD'.isInnerModel
  have := hI'.zfc
  have hσ' : σ = sep μ fun α => ∃ p, p ∈ G ∩ s ∧ opair p α ∈ A := ext fun α => by
    rw [mem_sep (by prove_def)]
    constructor
    · intro hα
      obtain ⟨p, hps, hp, hpA⟩ := h8 α hα
      exact ⟨hσμ α hα, p, mem_inter.2 ⟨hp, hps⟩, hpA⟩
    · rintro ⟨hα, p, hp, hpA⟩
      exact (hσA α hα).2 ⟨p, (mem_inter.1 hp).1, hpA⟩
  let g : classSub (extCls N (G ∩ s)) := ⟨_, hD'.extCls_filter⟩
  let a : classSub (extCls N (G ∩ s)) := ⟨_, hD'.extCls_of_mem hA⟩
  have h10 : DP fun c : Fin 1 → classSub (extCls N (G ∩ s)) =>
      ∃ p, p ∈ g ∧ opair p (c 0) ∈ a := by prove_def
  have key := hI'.sep_mem (hI'.ord μ (hδ.1.mem hμ))
    (P := fun α => ∃ p, p ∈ G ∩ s ∧ opair p α ∈ A) (h10.congr fun c => by
      constructor
      · rintro ⟨p, hp, h11⟩
        have hp' := hI'.trans _ _ hD'.extCls_filter hp
        refine ⟨⟨p, hp'⟩, hI'.emb.mem_iff.1 hp, hI'.emb.mem_iff.1 ?_⟩
        rw [hI'.emb.map_opair]; exact h11
      · rintro ⟨p, hp, h11⟩
        have h12 := hI'.emb.mem_iff.2 h11
        rw [hI'.emb.map_opair] at h12
        exact ⟨p, hI'.emb.mem_iff.2 hp, h12⟩)
  rw [← hσ'] at key
  exact key

/-- **Remark 6.50** (`rem:6.50`). If `δ` is strongly inaccessible, then the class `HOD` of the
hereditarily ordinal definable sets has the `δ`-genericity property.

Departure from the notes: the notes cite Theorem 1.12. That theorem gives no bound on the size of the
forcing notion, and the `δ`-genericity property needs a forcing notion of size less than `δ`. The Vopěnka
algebra is therefore taken for the subsets of an ordinal below `δ`.

A set `σ ⊆ δ` of size less than `δ` is a subset of some `μ < δ`. The Vopěnka algebra of the ordinal
definable subsets of `P(μ)` has size less than `δ`, and `σ` belongs to the extension of HOD by the
filter of the sets that contain `σ`. -/
theorem remark6_50 (hδ : IsInacc δ) : HasGenericity (HD (∅ : V)) δ := by
  intro σ hσ hσδ
  have hsm := hδ.smallCard
  obtain ⟨μ, hμ, h1⟩ := hsm.bounded hσδ (F := fun x => x) (by prove_def) hσ
  have hμo := hδ.1.1.1.mem hμ
  have hR : IsOD (∅ : V) (power μ) := IsOD.power (.ord hμo)
  have hσR : σ ∈ power μ := mem_power.2 h1
  have h0 : power μ ≠ ∅ := nonempty_iff.2 ⟨σ, hσR⟩
  have hPδ : SizeLt (voN (∅ : V) (power μ)) δ :=
    (hδ.power (hδ.power ⟨μ, hμ, .refl _⟩)).mono
      (enN_leC (isOD_of_mem_voS _ _) |>.trans (leC_of_subset fun A hA =>
        mem_power.2 (mem_voS.1 hA).1))
  have hG : IsGenericOver (HD (∅ : V)) (voN ∅ (power μ)) (voR ∅ (power μ))
      (voG ∅ (power μ) σ) :=
    ⟨fun ξ hξ => (mem_voG.1 hξ).1, fun _ _ h h' => voG_up h h', fun _ _ h h' => voG_dir h h',
      fun D hD _ hd => let ⟨ξ, h, h'⟩ := voG_meets hR hσR hD.isOD hd; ⟨ξ, h', h⟩⟩
  have hP := isPoset_vo hR h0
  refine ⟨_, _, _, HD.voN _ _, HD.voR hR, hP, hPδ, hG, ?_⟩
  have hD : GenData (HD (∅ : V)) (voN ∅ (power μ)) (voR ∅ (power μ)) (voG ∅ (power μ) σ) :=
    ⟨isInnerModel_HD ∅, HD.voN _ _, HD.voR hR, hP, hG⟩
  have hI := hD.isInnerModel
  have := hI.zfc
  -- `σ` is the set of the `α < μ` such that the index of `{A : α ∈ A}` belongs to the filter
  have hσ' : σ = sep μ fun α => ∃ ξ, ξ ∈ voG ∅ (power μ) σ ∧ opair α ξ ∈ voM ∅ μ := ext fun α => by
    have h2 : α ∈ sep μ (fun α => ∃ ξ, ξ ∈ voG ∅ (power μ) σ ∧ opair α ξ ∈ voM ∅ μ) ↔
      α ∈ μ ∧ ∃ ξ, ξ ∈ voG ∅ (power μ) σ ∧ opair α ξ ∈ voM ∅ μ := mem_sep
    have h3 : ∀ A, A ∈ sep (power μ) (fun A => α ∈ A) ↔ A ∈ power μ ∧ α ∈ A := fun A => mem_sep
    rw [h2]
    constructor
    · intro hα
      have hαμ := h1 α hα
      have hOD : IsOD (∅ : V) (sep (power μ) fun A => α ∈ A) :=
        IsOD.op₂ (F := fun _ μ α => sep (power μ) fun A => α ∈ A) (by prove_up) (.ord hμo)
          (.ord (hμo.mem hαμ))
      obtain ⟨ξ, hξ, h4⟩ := exists_voI (fun A hA => ((h3 A).1 hA).1)
        (nonempty_iff.2 ⟨σ, (h3 σ).2 ⟨hσR, hα⟩⟩) hOD
      exact ⟨hαμ, ξ, mem_voG.2 ⟨hξ, h4 ▸ (h3 σ).2 ⟨hσR, hα⟩⟩, opair_mem_voM.2 ⟨⟨hαμ, hξ⟩, h4⟩⟩
    · rintro ⟨-, ξ, h4, h5⟩
      have h6 := (mem_voG.1 h4).2
      rw [(opair_mem_voM.1 h5).2] at h6
      exact ((h3 σ).1 h6).2
  let g : classSub (extCls (HD (∅ : V)) (voG ∅ (power μ) σ)) := ⟨_, hD.extCls_filter⟩
  let m : classSub (extCls (HD (∅ : V)) (voG ∅ (power μ) σ)) :=
    ⟨_, hD.extCls_of_mem (HD.voM hμo)⟩
  have h2 : DP fun c : Fin 1 → classSub (extCls (HD (∅ : V)) (voG ∅ (power μ) σ)) =>
      ∃ ξ, ξ ∈ g ∧ opair (c 0) ξ ∈ m := by prove_def
  have key := hI.sep_mem (hI.ord μ hμo)
    (P := fun α => ∃ ξ, ξ ∈ voG ∅ (power μ) σ ∧ opair α ξ ∈ voM ∅ μ) (h2.congr fun c => ?_)
    (by prove_def)
  · rw [← hσ'] at key; exact key
  have h3 := hI.emb.exists_mem (x := g) (P := fun ξ => opair (hI.emb (c 0)) ξ ∈ hI.emb m)
  refine h3.trans (exists_congr fun ξ => and_congr_right fun _ => ?_)
  rw [← hI.emb.map_opair, hI.emb.mem_iff]

end Woodin2019
