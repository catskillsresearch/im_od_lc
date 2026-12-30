module

public import Woodin2019.Section6.ExtenderClosed
public import Woodin2019.Section6.ExtenderSpace
public import Woodin2019.Section6.NormalFine

/-!
# Towers of ultrapower embeddings and inner models with cover and approximation

Let `N` be an inner model with the `δ`-cover and the `δ`-approximation property, and let `E` be a `δ`-closed
extender with critical point `κ_E > δ` and with the ultrapower embedding `j_E : V → M_E`. The cardinal `ι_E`
of the proof of Theorem 6.66 is `extSpace j M`: the least cardinal `γ` with
`M_E = {j_E(f)(s) | f ∈ V, s ∈ [j_E(γ)]^{<ω}}`.

* `IsUltExt.map_mem_of_isStrongLimit`: if `γ > LTH(E)` is a strong limit cardinal, then `j_E(θ) < γ` for all
  `θ < γ`.
* `theorem6_66_1`: `j_E(N) ⊆ N`, and `N` contains the restrictions of `j_E` to the sets `N ∩ V_α`.
* `theorem6_66_2`: for a strong limit cardinal `γ > LTH(E)`, the restriction `j_E ↾ N : N → j_E(N)` is the
  ultrapower embedding by the `N`-extender of length `γ` that it defines.
* `derExt_mem_of_hasCover`: if `π : P → Q` is an embedding of inner models `P, Q ⊆ N` that fixes the ordinals
  below `δ`, and `P` has the `δ`-cover property, then `N` contains the `P`-extenders given by `π`.
* `IsClassEmb.lam_mem_of_derExt`: `N` computes a restriction of `π : P → Q` from an extender given by `π`.
* `theorem6_66_4`: the same as (2) for an embedding `π : M_E → M_F` with `j_F = π ∘ j_E`: the restriction
  `π ↾ j_E(N) : j_E(N) → j_F(N)` is the ultrapower embedding by an extender that belongs to `N`.
* `theorem6_66_3`: the same as (1) for `π`, from (4).
* `IsUltExt.isUltExt_imCls_direct`, `theorem6_66_3_direct`: shorter proofs of (2) and (3), without the factor
  embedding and without the extender of (4).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

variable {V : Type u} [L.Structure V] [IsZFC V] {N M P Q : V → Prop} {j π : V → V} {E η δ κ γ θ : V}

/-! ### The ultrapower embedding below a strong limit cardinal -/

theorem IsStrongLimit.sizeLt_power {x : V} (hγ : IsStrongLimit γ) (hx : SizeLt x γ) :
    SizeLt (power x) γ := by
  obtain ⟨α, hα, h⟩ := hx
  exact SizeLt.mono (power_leC h) (hγ.2.2 α hα)

theorem IsStrongLimit.sizeLt_prod {x y : V} (hγ : IsStrongLimit γ) (hω : omega ∈ γ) (hx : SizeLt x γ)
    (hy : SizeLt y γ) : SizeLt (prod x y) γ := by
  obtain ⟨α, hα, hx⟩ := hx
  obtain ⟨β, hβ, hy⟩ := hy
  obtain ⟨μ, hμ, h1, h2, h3, h4, -⟩ := hγ.exists_reg₂ hω (ord_mem_Hc hγ.1 hγ.2.1 hα)
    (ord_mem_Hc hγ.1 hγ.2.1 hβ)
  have h5 : ∀ {α}, α ∈ Hc μ → SizeLt α μ := fun h => ((mem_Hc h1.isCard).1 h).elim fun T hT =>
    SizeLt.mono (leC_of_subset fun x hx => hT.1 _ hT.2.2 x hx) hT.2.1
  obtain ⟨ν, hν, h6⟩ := (h1.smallCard h2).2.2 _ _ (SizeLt.mono hx (h5 h3)) (SizeLt.mono hy (h5 h4))
  exact ⟨ν, hγ.1.1.trans hν hμ, h6⟩

theorem mem_of_sizeLt_card {α : V} (hγ : IsCard γ) (hα : IsOrd α) (h : SizeLt α γ) : α ∈ γ := by
  rcases hα.mem_or_subset hγ.1 with h1 | h1
  · exact h1
  · obtain ⟨β, hβ, h2⟩ := h
    exact (hγ.2 β hβ ((leC_of_subset h1).trans h2)).elim

/-- Let `E` be an extender and let `γ > LTH(E)` be a strong limit cardinal. Then `j_E(θ) < γ` for all
`θ < γ`, since every ordinal less than `j_E(θ)` is `j_E(f)(s)` for a finite set `s ⊆ LTH(E)` and a function
`f` from `[η̄]^{<ω}` to `θ`, where `η̄ ≤ LTH(E)`. In particular `sup j_E[γ] = γ`. -/
theorem IsUltExt.map_mem_of_isStrongLimit (hU : IsUltExt (fun _ => True) E η j M) (hγ : IsStrongLimit γ)
    (hω : omega ∈ γ) (hηγ : η ∈ γ) (hθ : θ ∈ γ) : j θ ∈ γ := by
  have hT := isInnerModel_true (V := V)
  have hM := hU.isInnerModel hT
  have hj := hU.isEmbedding
  have hjd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := hj.dt
  have hθO := hγ.1.1.mem hθ
  obtain ⟨hl, -, hl2⟩ := lc_lenBase hU.emb hT hM hU.isOrd
  obtain ⟨-, hD, hD'⟩ := lc_fins_base hU.emb hT hM hU.isOrd
  have hlη : lenBase j η ⊆ η := (hU.isOrd.mem_or_subset hl).resolve_left fun h =>
    hl2 η h (hU.emb.subset_map hT hM hU.isOrd)
  have hs : ∀ {x}, x ∈ γ → SizeLt x γ := fun {x} hx => ⟨x, hx, .refl _⟩
  have hf : ∀ {x}, x ⊆ η → SizeLt (fins x) γ := fun {x} hx => SizeLt.mono (leC_of_subset fun s hs =>
    mem_power.2 (Subset.trans (fins_subset hs) hx)) (hγ.sizeLt_power (hs hηγ))
  refine mem_of_sizeLt_card hγ.1 (hj.isOrd_iff.2 hθO) (SizeLt.mono (leC_of_surj
    (x := prod (power (prod (fins (lenBase j η)) θ)) (fins η))
    (F := fun p => sUnion (sep (j θ) fun ξ => opair (psnd p) ξ ∈ j (pfst p))) (fun ξ hξ => ?_) ?_)
    (hγ.sizeLt_prod hω (hγ.sizeLt_power (hγ.sizeLt_prod hω (hf hlη) (hs hθ))) (hf (Subset.refl _))))
  · obtain ⟨f, s, -, h1, h2, h3⟩ := hU.exists_rep ξ (hM.trans _ _ (hj.mem θ) hξ)
    refine ⟨opair (f ∩ prod (fins (lenBase j η)) θ) s, opair_mem_prod.2 ⟨mem_power.2 fun z hz =>
      (mem_inter.1 hz).2, h2⟩, ?_⟩
    rw [pfst_opair, psnd_opair, hj.map_inter]
    have hsD : s ∈ j (fins (lenBase j η)) := hD ▸ hD' s h2
    have h4 : j (prod (fins (lenBase j η)) θ) = prod (j (fins (lenBase j η))) (j θ) :=
      hj.map_s1T (f := fun _ c => prod (c 0) (c 1)) (by prove_s1) ![fins (lenBase j η), θ]
    have h5 : sep (j θ) (fun ξ => opair s ξ ∈ j f ∩ j (prod (fins (lenBase j η)) θ)) = upair ξ ξ :=
      SetModel.ext fun ζ => by
        rw [mem_sep, mem_inter, (hj.isFn_iff.2 h1).opair_mem_iff hsD, ← h3, h4, opair_mem_prod]
        constructor
        · rintro ⟨-, h, -⟩
          simp [h]
        · intro h
          obtain rfl : ζ = ξ := by simpa using h
          exact ⟨hξ, rfl, hsD, hξ⟩
    rw [h5, lc_sUnion_singleton]
  · prove_def

/-- If `γ > LTH(E)` is a strong limit cardinal, then `ι_E < γ`. -/
theorem IsUltExt.extSpace_mem (hU : IsUltExt (fun _ => True) E η j M) (hγ : IsStrongLimit γ)
    (hω : omega ∈ γ) (hηγ : η ∈ γ) : extSpace j M ∈ γ := by
  have hT := isInnerModel_true (V := V)
  have hM := hU.isInnerModel hT
  obtain ⟨h1, -, h2⟩ := hU.extSpace_spec
  have hη := ord_mem_Hc hγ.1 hγ.2.1 hηγ
  obtain ⟨μ, hμ, h3, h4, h5, -⟩ := hγ.exists_reg₂ hω hη hη
  have hημ : η ⊆ μ := by
    refine (hU.isOrd.mem_or_subset h3.1.1).elim (h3.1.1.1 η) fun h => ?_
    obtain ⟨T, hT, hTs, hηT⟩ := (mem_Hc h3.isCard).1 h5
    obtain ⟨ν, hν, h7⟩ := hTs
    exact (h3.isCard.2 ν hν ((leC_of_subset fun x hx => hT _ hηT x (h x hx)).trans h7)).elim
  rcases h1.1.mem_or_subset hγ.1.1 with h | h
  · exact h
  · refine (h2 μ (h μ hμ) h3.isCard fun y hy => ?_).elim
    obtain ⟨f, s, -, -, hs, rfl⟩ := hU.exists_rep y hy
    exact ⟨f, s, fins_mono (Subset.trans hημ (hU.emb.subset_map hT hM h3.1.1)) s hs, rfl⟩

/-! ### Theorem 6.66 (1) and (2) -/

section Main

variable (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ) (ha : HasApprox N δ)

include hN hδ hω hc ha

/-- **Theorem 6.66 (1)** (`thm:6.66(1)`). Let `δ` be an uncountable regular cardinal, and let `N` be an inner
model with the `δ`-cover and the `δ`-approximation property. Let `E` be a `δ`-closed extender with critical
point `κ_E > δ`, with the ultrapower embedding `j_E : V → M_E`. Then `j_E(N) ⊆ N`, and
`j_E ↾ (N ∩ V_α) ∈ N` for all ordinals `α`. -/
theorem theorem6_66_1 (hU : IsUltExt (fun _ => True) E η j M) (hE : IsClosedExt E η δ) (hκ : IsCritP j κ)
    (hδκ : δ ∈ κ) :
    (∀ x, imCls j N x → N x) ∧ ∀ α, IsOrd α → N (lam (sep (Vs α) N) j) :=
  theorem6_22 hN hδ hω hc ha hU.isEmbedding hκ hδκ
    (hU.isClosedSeq hκ hδ.isCard (hκ.1.1 δ hδκ) hE)

/-- The step of the proof of Theorem 6.66 (2) that uses the cover property: every element `y` of `j_E(N)`
belongs to `j_E(τ)` for a set `τ ∈ N` that is enumerated by a function `h ∈ N` in a length `ζ` with
`j_E(ζ) < γ`.

Let `y = j_E(f)(s)`, where `s ∈ [j_E(ι_E)]^{<ω}`. The set `σ` of the values of `f` on `[ι_E]^{<ω}` that belong
to `N` has size at most `ι_E`. By Lemma 6.7, `N` has the `ι_E⁺`-cover property, so there is `τ ∈ N` with
`σ ⊆ τ` and `|τ| ≤ ι_E`. Since `ι_E < γ` and `γ` is a strong limit cardinal, `j_E(ζ) < γ` for `ζ = |τ|`. -/
theorem IsUltExt.exists_enum_cover (hU : IsUltExt (fun _ => True) E η j M) (hκ : IsCritP j κ)
    (hδκ : δ ∈ κ) (hγ : IsStrongLimit γ) (hηγ : η ∈ γ) {y : V} (hy : imCls j N y) :
    ∃ ζ h, IsOrd ζ ∧ N h ∧ j ζ ∈ γ ∧ y ∈ j (repl ζ (app h)) := by
  have hj := hU.isEmbedding
  have hγO := hγ.1.1
  -- the cardinal `ι_E`
  obtain ⟨hι, hιr, -⟩ := hU.extSpace_spec
  have hκι := hU.crit_subset_extSpace hκ
  have hηη : IsOrd η := hU.isOrd
  have hωγ : omega ∈ γ := by
    -- `ω < κ_E ≤ LTH(E)`, for otherwise `M_E = V`
    rcases hκ.1.mem_or_subset hηη with h | h
    · exact hγO.trans (hκ.1.trans hω hδκ) (hγO.trans h hηγ)
    · refine (hU.exists_not_rep hκ h fun y hy => ?_).elim
      obtain ⟨f, s, -, -, hs, h1⟩ := hU.exists_rep y hy
      exact ⟨f, s, hs, h1⟩
  have hιγ := hU.extSpace_mem hγ hωγ hηγ
  generalize extSpace j M = ι at *
  have hωκ := hκ.1.trans hω hδκ
  have hωι : omega ⊆ ι := fun x hx => hκι x (hκ.1.trans hx hωκ)
  obtain ⟨hS, hωS⟩ := isReg_cardSucc hωι
  have hιS := mem_cardSucc_self hι.1 hωι
  have hδS : δ ⊆ cardSucc ι := hS.1.1.1 _ (hS.1.1.trans (hκι δ hδκ) hιS)
  obtain ⟨f, s, hs, hys⟩ := hιr y (imCls_subset hj hy)
  obtain ⟨α, hα, hyα⟩ := hy
  -- the set `σ` of the values of `f` in `N ∩ V_α`, and its cover `τ`
  have hyσ : y ∈ j (sep (Vs α) N ∩ repl (fins ι) (app f)) := by
    rw [hj.map_inter, show j (repl (fins ι) (app f)) = repl (fins (j ι)) (app (j f)) from
      hj.map_s1T (f := fun _ c => repl (fins (c 0)) (app (c 1))) (by prove_s1) ![ι, f] ]
    exact mem_inter.2 ⟨hyα, (mem_repl).2 ⟨s, hs, hys⟩⟩
  have hσS : SizeLt (sep (Vs α) N ∩ repl (fins ι) (app f)) (cardSucc ι) :=
    SmallCard.subset (fun x hx => (mem_inter.1 hx).2) (SmallCard.repl (by prove_def)
      (fins_sizeLt (hS.smallCard hωS) ⟨ι, hιS, .refl _⟩))
  obtain ⟨τ, hτ, hστ, hτS⟩ := lemma6_7_3 hN hδ hω ha hc hS hδS _
    (fun x hx => ((mem_sep hN.definable).1 (mem_inter.1 hx).1).2) hσS
  obtain ⟨ζ, h, hζ, hh, hb, h1⟩ := hN.exists_enum hτ
  have hζγ : ζ ∈ γ := mem_of_sizeLt_card hγ.1 hζ
    ⟨ι, hιγ, (((cardSucc_spec (leC_of_subset hωι)).2 ζ).1 (h1 _ hS.isCard hτS)).2⟩
  have h2 : τ = repl ζ (app h) := SetModel.ext fun x => by
    rw [mem_repl]
    exact ⟨fun hx => let ⟨ξ, hξ, h⟩ := hb.2 x hx; ⟨ξ, hξ, h.symm⟩, fun ⟨ξ, hξ, h⟩ => h ▸ hb.1.1.app_mem hξ⟩
  exact ⟨ζ, h, hζ, hh, hU.map_mem_of_isStrongLimit hγ hωγ hηγ hζγ, h2 ▸ hj.subset_iff.2 hστ y hyσ⟩

/-- **Theorem 6.66 (2)** (`thm:6.66(2)`). Let `δ` be an uncountable regular cardinal, and let `N` be an inner
model with the `δ`-cover and the `δ`-approximation property. Let `E` be an extender with critical point
`κ_E > δ` and with the ultrapower embedding `j_E : V → M_E`. Let `γ > LTH(E)` be a strong limit cardinal, let
`E*` be the `N`-extender of length `γ` given by `j_E ↾ N`, and let `j^N_{E*} : N → N_{E*} ≅ Ult₀(N, E*)` be the
ultrapower embedding. Then

(a) `N_{E*} = j_E(N)`;
(b) `j^N_{E*} = j_E ↾ N`.

The notes assume also that `E` is `δ`-closed, as in Theorem 6.66 (1). This hypothesis is not needed for (2).

The proof is that of the notes. Let `k : N_{E*} → j_E(N)` be the factor embedding. If `k` is not the identity,
then `CRT(k) ≥ γ`. There is a set `τ ∈ N` with `CRT(k) ∈ j_E(τ)` that is enumerated in a length `ζ` with
`j_E(ζ) < γ` (`IsUltExt.exists_enum_cover`). Hence `j_E(τ) = k[j^N_{E*}(τ)]`, but `CRT(k)` is not a value of
`k`. -/
theorem theorem6_66_2 (hU : IsUltExt (fun _ => True) E η j M) (hκ : IsCritP j κ) (hδκ : δ ∈ κ)
    (hγ : IsStrongLimit γ) (hηγ : η ∈ γ) {jN : V → V} {NE : V → Prop}
    (hN' : IsUltExt N (derExt N j γ) γ jN NE) : (∀ y, NE y ↔ imCls j N y) ∧ ∀ x, N x → jN x = j x := by
  have hj := hU.isEmbedding
  have hjN := isClassEmb_imCls hj hN
  have hP := isInnerModel_imCls hj hN
  have hNE := hN'.isInnerModel hN
  have hjNE := hN'.emb
  obtain ⟨k, hk, hkj, hkγ, -⟩ := lc_factor_map hjN hN hP hN'
  -- `k` is the identity
  have hid : ∀ x, NE x → k x = x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨μ, hμ⟩ := text1_4_moved hk hNE hP hcon
    have hγμ : γ ⊆ μ := (hμ.1.mem_or_subset hγ.1.1).resolve_left fun h => hμ.2.2 (hkγ μ h)
    obtain ⟨ζ, h, hζ, hh, hζγ, hμτ⟩ := hU.exists_enum_cover hN hδ hω hc ha hκ hδκ hγ hηγ (hP.ord μ hμ.1)
    rw [show j (repl ζ (app h)) = repl (j ζ) (app (j h)) from
      hj.map_s1T (f := fun _ c => repl (c 0) (app (c 1))) (by prove_s1) ![ζ, h] ] at hμτ
    obtain ⟨ξ, hξ, hμξ⟩ := (mem_repl).1 hμτ
    -- `CRT(k) = j_E(h)(ξ)` is the value of `k` at `j^N_{E*}(h)(ξ)`
    have hξμ := hγμ ξ (hγ.1.1.trans hξ hζγ)
    have hξ' : NE ξ := hNE.ord ξ (hμ.1.mem hξμ)
    have hx : NE (app (jN h) ξ) := hNE.app (hjNE.mem h hh) hξ'
    have h1 : μ = k (app (jN h) ξ) := by
      rw [hk.map_app hNE hP (hjNE.mem h hh) hξ', hμ.2.1 ξ hξμ, ← hkj h hh]
      exact hμξ
    generalize app (jN h) ξ = x at hx h1
    have hxO : IsOrd x := (hk.isOrd_iff hNE hP hx).1 (h1 ▸ hμ.1)
    rcases hxO.mem_or_subset hμ.1 with h2 | h2
    · rw [hμ.2.1 x h2] at h1
      exact mem_irrefl x (h1 ▸ h2)
    · have h3 := (hk.subset_iff hNE hP (hNE.ord μ hμ.1) hx).2 h2
      rw [← h1] at h3
      exact hμ.2.2 (Subset.antisymm h3 (hk.subset_map hNE hP hμ.1))
  have hj' : ∀ x, N x → jN x = j x := fun x hx => by rw [hkj x hx, hid _ (hjNE.mem x hx)]
  refine ⟨fun y => ⟨fun hy => hid y hy ▸ hk.mem y hy, fun hy => ?_⟩, hj'⟩
  obtain ⟨α, hα, hyα⟩ := hy
  have hV := hN.Vs_mem hα
  exact hNE.trans _ _ (hjNE.mem _ hV) (hj' _ hV ▸ hyα)

/-- The restriction `j_E ↾ N : N → j_E(N)` is the ultrapower embedding by the `N`-extender of length `γ` that
it defines. This is Theorem 6.66 (2) in terms of `j_E`. -/
theorem IsUltExt.isUltExt_imCls (hU : IsUltExt (fun _ => True) E η j M) (hκ : IsCritP j κ) (hδκ : δ ∈ κ)
    (hγ : IsStrongLimit γ) (hηγ : η ∈ γ) : IsUltExt N (derExt N j γ) γ j (imCls j N) := by
  have hjN := isClassEmb_imCls hU.isEmbedding hN
  have hP := isInnerModel_imCls hU.isEmbedding hN
  have hγO := hγ.1.1
  obtain ⟨jN, NE, -, hNE, -⟩ := hjN.exists_isUltExt hN hP hγO
  obtain ⟨h1, h2⟩ := theorem6_66_2 hN hδ hω hc ha hU hκ hδκ hγ hηγ hNE
  refine ⟨hjN, hP.definable, hP.trans, hγO, ⟨γ, hγO, hjN.subset_map hN hP hγO⟩, rfl, fun y hy => ?_⟩
  obtain ⟨f, s, h3, -, h5, h6⟩ := hNE.exists_rep y ((h1 y).2 hy)
  obtain ⟨g, t, h7, h8, h9, h10⟩ := (lc_seedHull_iff hjN hN hP hγO).2 ⟨f, s, h3, h5, h2 f h3 ▸ h6⟩
  exact ⟨g, t, h7, h8, h9, h10⟩

/-- A direct proof of `IsUltExt.isUltExt_imCls`, without the factor embedding: every element of `j_E(N)` is
`j_E(h)(ξ)` for a function `h ∈ N` with an ordinal `ζ` as domain and for some `ξ < j_E(ζ) < γ`. -/
theorem IsUltExt.isUltExt_imCls_direct (hU : IsUltExt (fun _ => True) E η j M) (hκ : IsCritP j κ)
    (hδκ : δ ∈ κ) (hγ : IsStrongLimit γ) (hηγ : η ∈ γ) : IsUltExt N (derExt N j γ) γ j (imCls j N) := by
  have hj := hU.isEmbedding
  have hjN := isClassEmb_imCls hj hN
  have hP := isInnerModel_imCls hj hN
  have hγO := hγ.1.1
  refine ⟨hjN, hP.definable, hP.trans, hγO, ⟨γ, hγO, hjN.subset_map hN hP hγO⟩, rfl, fun y hy => ?_⟩
  suffices h : ∃ f s, N f ∧ s ∈ fins γ ∧ y = app (j f) s by
    obtain ⟨g, t, h1, h2, h3, h4⟩ := (lc_seedHull_iff hjN hN hP hγO).2 h
    exact ⟨g, t, h1, h2, h3, h4⟩
  obtain ⟨ζ, h, hζ, hh, hjζ, hyτ⟩ := hU.exists_enum_cover hN hδ hω hc ha hκ hδκ hγ hηγ hy
  rw [show j (repl ζ (app h)) = repl (j ζ) (app (j h)) from
    hj.map_s1T (f := fun _ c => repl (c 0) (app (c 1))) (by prove_s1) ![ζ, h] ] at hyτ
  obtain ⟨ξ, hξ, rfl⟩ := (mem_repl).1 hyτ
  refine ⟨lam (fins ζ) fun t => app h (sUnion t), upair ξ ξ, hN.s1T_mem₄ (F := fun _ a b _ _ =>
    lam (fins a) fun t => app b (sUnion t)) (by prove_s1) (hN.ord ζ hζ) hh hh hh,
    singleton_mem_fins (hγO.trans hξ hjζ), ?_⟩
  rw [show j (lam (fins ζ) fun t => app h (sUnion t)) = lam (fins (j ζ)) fun t => app (j h) (sUnion t) from
    hj.map_s1T (f := fun _ c => lam (fins (c 0)) fun t => app (c 1) (sUnion t)) (by prove_s1) ![ζ, h],
    app_lam (singleton_mem_fins hξ), lc_sUnion_singleton]

end Main

/-! ### Theorem 6.66 (3) and (4) -/

/-- If `M` is closed under `δ`-sequences and `j(δ) = δ`, then `j(N)` has the `δ`-cover property. -/
theorem hasCover_imCls (hN : IsInnerModel N) (hc : HasCover N δ) (hj : IsEmbedding j M) (hδ : IsCard δ)
    (hjδ : j δ = δ) (hcl : IsClosedSeq M δ) : HasCover (imCls j N) δ := fun σ hσ hs => by
  have hM := hj.lc_isInnerModel
  have h1 := hasCoverIn_imCls hj hN hc
  rw [hjδ] at h1
  obtain ⟨α, hα, h2⟩ := id hs
  have hσM : M σ := hcl.mem_of_leC hM (fun x hx => imCls_subset hj (hσ x hx))
    (h2.trans (leC_of_subset (hδ.1.1 α hα)))
  obtain ⟨τ, hτ, hστ, h3⟩ := h1 σ hσM hσ ((hM.sizeLtIn_iff_sizeLt hσM hδ).2 hs)
  exact ⟨τ, hτ, hστ, h3.sizeLt⟩

private theorem ld_mem_sUnion_opair {a b x : V} : x ∈ sUnion (opair a b) ↔ x = a ∨ x = b := by
  rw [mem_sUnion]
  constructor
  · rintro ⟨y, hy, hx⟩
    rcases mem_upair.1 hy with rfl | rfl
    · exact .inl ((mem_upair.1 hx).elim id id)
    · exact mem_upair.1 hx
  · exact fun h => ⟨upair a b, mem_upair.2 (.inr rfl), mem_upair.2 h⟩

/-- The step of the proof of Theorem 6.66 (4) that uses the cover and the approximation property. Let `N` have
the `δ`-approximation property, and let `π : P → Q` be an elementary embedding of inner models `P, Q ⊆ N` that
fixes the ordinals below `δ`. If `P` has the `δ`-cover property, then `N` contains the `P`-extenders that are
given by `π`.

Let `H` be the extender of length `γ`, and let `D ⊆ P` be `H` as a set of pairs: the set of all `(s, Z)` with
`s ∈ [γ]^{<ω}` and `s ∈ π(Z)`. By the approximation property it suffices to prove (3.1): `D ∩ σ ∈ N` for all
`σ ∈ N` of size less than `δ`. Let `τ ∈ P` be a cover of `σ ∩ P` of size less than `δ`, and let `g ∈ P`
enumerate `τ` in a length `ζ < δ`. Then `π(g) ∈ Q` enumerates `π(τ) = π[τ]`, with `π(g)(ξ) = π(g(ξ))`. Hence
`N` contains `π ↾ τ` and `D ∩ σ`. -/
theorem derExt_mem_of_hasCover (hN : IsInnerModel N) (hδ : IsReg δ) (ha : HasApprox N δ)
    (hP : IsInnerModel P) (hQ : IsInnerModel Q) (hPN : ∀ x, P x → N x) (hQN : ∀ x, Q x → N x)
    (h : IsClassEmb π P Q) (hfix : ∀ α, α ∈ δ → π α = α) (hc : HasCover P δ) (hγ : IsOrd γ) :
    N (derExt P π γ) := by
  obtain ⟨hl, -, -⟩ := lc_lenBase h hP hQ hγ
  have hR := hP.power_mem (hP.fins (hP.ord _ hl))
  have hR1 : ∀ Z, Z ∈ sep (power (fins (lenBase π γ))) P ↔ Z ⊆ fins (lenBase π γ) ∧ P Z := fun Z => by
    rw [mem_sep hP.definable, mem_power]
  generalize hRd : sep (power (fins (lenBase π γ))) P = R at hR hR1
  have hγP : P (fins γ) := hP.fins (hP.ord γ hγ)
  have hW : P (prod (fins γ) R) := hP.s1T_mem₄ (F := fun _ a b _ _ => prod a b) (by prove_s1) hγP hR hR hR
  have hπd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => π (f c) := h.lc_dt
  -- `H` as a set of pairs
  obtain ⟨D, hDd⟩ : ∃ D, D = sep (prod (fins γ) R) fun p => ∃ s Z, p = opair s Z ∧ s ∈ π Z := ⟨_, rfl⟩
  have hm : ∀ s Z, opair s Z ∈ D ↔ s ∈ fins γ ∧ Z ∈ R ∧ s ∈ π Z := fun s Z => by
    rw [hDd, mem_sep (by prove_def), opair_mem_prod]
    constructor
    · rintro ⟨h1, s', Z', h2, h3⟩
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
      exact ⟨h1.1, h1.2, h3⟩
    · exact fun h1 => ⟨⟨h1.1, h1.2.1⟩, s, Z, rfl, h1.2.2⟩
  have hDW : D ⊆ prod (fins γ) R := fun p hp => ((mem_sep (by prove_def)).1 (hDd ▸ hp)).1
  have hD : N D := by
    refine ha D (fun p hp => hPN p (hP.trans _ _ hW (hDW p hp))) fun σ hσ hσδ => ?_
    obtain ⟨τ, hτ, hστ, hτδ⟩ := hc (σ ∩ prod (fins γ) R) (fun p hp => hP.trans _ _ hW (mem_inter.1 hp).2)
      (SmallCard.subset (fun x hx => (mem_inter.1 hx).1) hσδ)
    obtain ⟨ζ, g, hζ, hg, hb, h1⟩ := hP.exists_enum hτ
    have hζδ := h1 δ hδ.isCard hτδ
    have hπg : ∀ ξ, ξ ∈ ζ → app (π g) ξ = π (app g ξ) := fun ξ hξ => by
      rw [h.map_app hP hQ hg (hP.ord ξ (hζ.mem hξ)), hfix ξ (hδ.1.1.trans hξ hζδ)]
    have hpair : ∀ s Z, opair s Z ∈ prod (fins γ) R → π (opair s Z) = opair (π s) (π Z) := fun s Z hp =>
      have hsZ := opair_mem_prod.1 hp
      ld_emb_opair hP hQ h (hP.trans _ _ hγP hsZ.1) (hP.trans _ _ hR hsZ.2)
    have h2 : D ∩ σ = sep (σ ∩ prod (fins γ) R) fun p => ∃ ξ, ξ ∈ ζ ∧ p = app g ξ ∧
        ∃ s, s ∈ sUnion p ∧ ∃ Z, Z ∈ sUnion p ∧ p = opair s Z ∧
          ∃ t, t ∈ sUnion (app (π g) ξ) ∧ ∃ W, W ∈ sUnion (app (π g) ξ) ∧ app (π g) ξ = opair t W ∧ s ∈ W :=
      SetModel.ext fun p => by
        rw [mem_inter, mem_sep]
        constructor
        · rintro ⟨hp, hpσ⟩
          have hpW := hDW p hp
          have hpσ' := mem_inter.2 ⟨hpσ, hpW⟩
          obtain ⟨s, Z, -, -, rfl⟩ := mem_prod.1 hpW
          obtain ⟨ξ, hξ, h3⟩ := hb.2 _ (hστ _ hpσ')
          have h4 : app (π g) ξ = opair (π s) (π Z) := by rw [hπg ξ hξ, h3, hpair s Z hpW]
          exact ⟨hpσ', ξ, hξ, h3.symm, s, ld_mem_sUnion_opair.2 (.inl rfl), Z,
            ld_mem_sUnion_opair.2 (.inr rfl), rfl, π s, h4 ▸ ld_mem_sUnion_opair.2 (.inl rfl), π Z,
            h4 ▸ ld_mem_sUnion_opair.2 (.inr rfl), h4, ((hm s Z).1 hp).2.2⟩
        · rintro ⟨hpσ, ξ, hξ, h3, s, -, Z, -, rfl, t, -, W, -, h4, h5⟩
          obtain ⟨hpσ, hpW⟩ := mem_inter.1 hpσ
          rw [hπg ξ hξ, ← h3, hpair s Z hpW] at h4
          have hsZ := opair_mem_prod.1 hpW
          exact ⟨(hm s Z).2 ⟨hsZ.1, hsZ.2, (opair_inj.1 h4).2 ▸ h5⟩, hpσ⟩
    rw [h2]
    exact hN.s1T_mem₄ (F := fun _ ρ ζ g k => sep ρ fun p => ∃ ξ, ξ ∈ ζ ∧ p = app g ξ ∧
      ∃ s, s ∈ sUnion p ∧ ∃ Z, Z ∈ sUnion p ∧ p = opair s Z ∧
        ∃ t, t ∈ sUnion (app k ξ) ∧ ∃ W, W ∈ sUnion (app k ξ) ∧ app k ξ = opair t W ∧ s ∈ W)
      (by prove_s1) (hN.inter hσ (hPN _ hW)) (hN.ord ζ hζ) (hPN g hg) (hQN _ (h.mem g hg))
  have h3 : derExt P π γ = lam (fins γ) fun s => sep R fun Z => opair s Z ∈ D := by
    have h8 : IsFn (derExt P π γ) (fins γ) := isFn_lam _ (lc_dt_derExt_body h hP _)
    refine h8.ext (isFn_lam _) fun s hs => SetModel.ext fun Z => ?_
    refine (lc_app_derExt h hP hs).trans ?_
    rw [app_lam hs, mem_sep, hm, hR1]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, hs, ⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2.2⟩⟩
  rw [h3]
  exact hN.s1T_mem₄ (F := fun _ a R D _ => lam a fun s => sep R fun Z => opair s Z ∈ D) (by prove_s1)
    (hPN _ hγP) (hPN R hR) hD hD

/-- The step of the proof of Theorem 6.66 (3) from (4). Let `π : P → Q` be an elementary embedding of inner
models `P, Q ⊆ N`, and let `g ∈ P` be a bijection from an ordinal `θ` to `x`. If `N` contains the `P`-extender
`H` of length `γ ≥ π(θ)` that is given by `π`, then `N` contains `π ↾ x`: for `ξ < θ`, the ordinal `π(ξ)` is the
`β` with `{{ξ}} ∈ H({β})`, and `π(g(ξ)) = π(g)(π(ξ))`. -/
theorem IsClassEmb.lam_mem_of_derExt (h : IsClassEmb π P Q) (hN : IsInnerModel N) (hP : IsInnerModel P)
    (hQ : IsInnerModel Q) (hPN : ∀ x, P x → N x) (hQN : ∀ x, Q x → N x) {g x : V} (hγ : IsOrd γ)
    (hH : N (derExt P π γ)) (hθ : IsOrd θ) (hθγ : π θ ⊆ γ) (hg : P g) (hb : IsBij g θ x) :
    N (lam x π) := by
  obtain ⟨hl, hl1, -⟩ := lc_lenBase h hP hQ hγ
  have hθP := hP.ord θ hθ
  have hgx : ∀ ξ, ξ ∈ θ → P ξ ∧ P (app g ξ) := fun ξ hξ =>
    have h1 := hP.ord ξ (hθ.mem hξ)
    ⟨h1, hP.app hg h1⟩
  have hπg : IsFn (π g) (π θ) := (h.d1_iff hP hQ (P := fun A (c : Fin 2 → A) => IsFn (c 0) (c 1))
    (by prove_s1) ![g, θ] fun i => by fin_cases i <;> assumption).2 hb.1.1.isFn
  have hsing : ∀ x, P x → π (upair x x) = upair (π x) (π x) := fun x hx => ld_emb_upair hP hQ h hx hx
  -- `π(ξ)` is the ordinal `β < γ` with `{{ξ}} ∈ H({β})`
  have h1 : ∀ ξ, ξ ∈ θ → ∀ β, β ∈ π θ → (upair (upair ξ ξ) (upair ξ ξ) ∈
      app (derExt P π γ) (upair β β) ↔ β = π ξ) := fun ξ hξ β hβ => by
    have hξP := (hgx ξ hξ).1
    rw [lc_app_derExt h hP (singleton_mem_fins (hθγ β hβ)), hsing _ (hP.upair hξP hξP), hsing _ hξP]
    constructor
    · rintro ⟨-, -, h⟩
      have h2 : upair β β = upair (π ξ) (π ξ) := (mem_upair.1 h).elim id id
      exact (mem_upair.1 (h2 ▸ mem_upair.2 (.inl rfl) : β ∈ upair (π ξ) (π ξ))).elim id id
    · rintro rfl
      have hξl : ξ ∈ lenBase π γ := (h.mem_iff hP hQ hξP (hP.ord _ hl)).1 (hl1 _ (hθγ _ hβ))
      refine ⟨fun y hy => ?_, hP.upair (hP.upair hξP hξP) (hP.upair hξP hξP), mem_upair.2 (.inl rfl)⟩
      rcases mem_upair.1 hy with rfl | rfl <;> exact singleton_mem_fins hξl
  have h2 : lam x π = sep (prod (ran g) (ran (π g))) fun z => ∃ ξ, ξ ∈ dom g ∧ ∃ β, β ∈ dom (π g) ∧
      upair (upair ξ ξ) (upair ξ ξ) ∈ app (derExt P π γ) (upair β β) ∧
        z = opair (app g ξ) (app (π g) β) := by
    refine SetModel.ext fun z => ?_
    rw [mem_lam h.def_j, mem_sep, hb.1.1.isFn.dom_eq, hπg.dom_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨ξ, hξ, rfl⟩ := hb.2 y hy
      have hξ' := (h.mem_iff hP hQ (hgx ξ hξ).1 hθP).2 hξ
      have h3 := h.map_app hP hQ hg (hgx ξ hξ).1
      exact ⟨opair_mem_prod.2 ⟨(hb.1.1.isFn.mem_ran_iff).2 ⟨ξ, hξ, rfl⟩, h3 ▸ hπg.mem_ran_iff.2 ⟨_, hξ', rfl⟩⟩,
        ξ, hξ, π ξ, hξ', (h1 ξ hξ _ hξ').2 rfl, by rw [h3]⟩
    · rintro ⟨-, ξ, hξ, β, hβ, h4, rfl⟩
      rw [(h1 ξ hξ β hβ).1 h4]
      exact ⟨_, hb.1.1.app_mem hξ, by rw [h.map_app hP hQ hg (hgx ξ hξ).1]⟩
  rw [h2]
  exact hN.s1T_mem₄ (F := fun _ a b c _ => sep (prod (ran a) (ran b)) fun z => ∃ ξ, ξ ∈ dom a ∧
    ∃ β, β ∈ dom b ∧ upair (upair ξ ξ) (upair ξ ξ) ∈ app c (upair β β) ∧
      z = opair (app a ξ) (app b β)) (by prove_s1) (hPN g hg) (hQN _ (h.mem g hg)) hH hH

/-- Let `j_E : V → M` and `j_F : V → K` be elementary embeddings, and let `π : M → K` be an elementary
embedding with `j_F = π ∘ j_E`. If `j_E ↾ N : N → j_E(N)` is the ultrapower embedding by an extender, then `π`
restricts to an elementary embedding `j_E(N) → j_F(N)`. By Łoś's theorem, the truth in `j_E(N)` of a formula at
the values `j_E(g_i)(s)` is the statement `s ∈ j_E(B)` for a set `B ∈ N`, and `π` maps it to `π(s) ∈ j_F(B)`,
which is the truth in `j_F(N)` of the formula at the values `j_F(g_i)(π(s))`. -/
theorem isClassEmb_factor {jE jF : V → V} {K : V → Prop} {E' : V} (hN : IsInnerModel N)
    (hE : IsEmbedding jE M) (hF : IsEmbedding jF K) (hπ : IsClassEmb π M K) (hc : ∀ x, jF x = π (jE x))
    (hU : IsUltExt N E' γ jE (imCls jE N)) : IsClassEmb π (imCls jE N) (imCls jF N) := by
  have hM := hE.lc_isInnerModel
  have hK := hF.lc_isInnerModel
  have hP := isInnerModel_imCls hE hN
  have hQ := isInnerModel_imCls hF hN
  have hE' := isClassEmb_imCls hE hN
  have hF' := isClassEmb_imCls hF hN
  refine ⟨hπ.def_j, fun x hx => ?_, fun φ c hcP => ?_⟩
  · have hxM := imCls_subset hE hx
    obtain ⟨α, hα, h⟩ := hx
    exact ⟨α, hα, by rw [hc]; exact (hπ.mem_iff hM hK hxM (hE.mem _)).2 h⟩
  · obtain ⟨s, hs, g, hg⟩ := lc_common hE' hN hP hU.isOrd (y := c) fun i => by
      obtain ⟨f, t, h1, h2, h3, h4⟩ := hU.exists_rep _ (hcP i)
      exact ⟨f, t, h1, h2, h3, h4⟩
    obtain ⟨hD, hD1, hD2⟩ := lc_fins_base hE' hN hP hU.isOrd
    have hsD : s ∈ jE (fins (lenBase jE γ)) := hD1 ▸ hD2 s hs
    have hsM := hM.trans _ _ (hE.mem _) hsD
    have hmem : ∀ B, π s ∈ jF B ↔ s ∈ jE B := fun B => by
      rw [hc]; exact hπ.mem_iff hM hK hsM (hE.mem B)
    have h1 := lc_los hE' hN hP φ hD hsD (g := g) fun i => (hg i).1
    have h2 := lc_los hF' hN hQ φ hD ((hmem _).2 hsD) (g := g) fun i => (hg i).1
    have h3 : (fun i => π (c i)) = fun i => app (jF (g i)) (π s) := funext fun i => by
      rw [(hg i).2.2, hπ.map_app hM hK (hE.mem _) hsM, hc]
    have h4 : c = fun i => app (jE (g i)) s := funext fun i => (hg i).2.2
    rw [h3, h2.2, hmem, ← h1.2, ← h4]

/-- Let `N` have the `δ`-approximation property, and let `π : P → Q` be an elementary embedding of inner
models `P, Q ⊆ N` that fixes the ordinals below `δ`. If `P` has the `δ`-cover property, then `N` contains the
restriction of `π` to every set `X ∈ P`.

Let `σ ∈ N` have size less than `δ`. There is a set `τ ∈ P` with `τ ⊆ X` of size less than `δ` that contains
the first coordinates of the elements of `(π ↾ X) ∩ σ`. If `g ∈ P` enumerates `τ` in a length `ζ < δ`, then
`π(g) ∈ Q` enumerates `π[τ]`, and `π ↾ τ = {(g(ξ), π(g)(ξ)) | ξ < ζ}`. -/
theorem lam_mem_of_hasCover (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (ha : HasApprox N δ)
    (hP : IsInnerModel P) (hQ : IsInnerModel Q) (hPN : ∀ x, P x → N x) (hQN : ∀ x, Q x → N x)
    (h : IsClassEmb π P Q) (hfix : ∀ α, α ∈ δ → π α = α) (hc : HasCover P δ) {X : V} (hX : P X) :
    N (lam X π) := by
  have hm : ∀ p, p ∈ lam X π ↔ ∃ x, x ∈ X ∧ p = opair x (π x) := fun p => mem_lam h.def_j
  have hS := hδ.smallCard hω
  refine ha _ (fun p hp => ?_) fun σ hσ hσδ => ?_
  · obtain ⟨x, hx, rfl⟩ := (hm p).1 hp
    have hxP := hP.trans _ _ hX hx
    exact hN.opair (hPN _ hxP) (hQN _ (h.mem x hxP))
  obtain ⟨τ, hτ, hστ, hτδ⟩ := hc (X ∩ repl σ pfst) (fun x hx => hP.trans _ _ hX (mem_inter.1 hx).1)
    (SmallCard.subset (fun x hx => (mem_inter.1 hx).2) (SmallCard.repl (by prove_def) hσδ))
  have hτX := hP.inter hτ hX
  obtain ⟨ζ, g, hζ, hg, hb, h1⟩ := hP.exists_enum hτX
  have hζδ := h1 δ hδ.isCard (SmallCard.subset (fun x hx => (mem_inter.1 hx).1) hτδ)
  have hπg : ∀ ξ, ξ ∈ ζ → app (π g) ξ = π (app g ξ) := fun ξ hξ => by
    rw [h.map_app hP hQ hg (hP.ord ξ (hζ.mem hξ)), hfix ξ (hδ.1.1.trans hξ hζδ)]
  have h2 : lam X π ∩ σ = sep σ fun p => ∃ ξ, ξ ∈ ζ ∧ p = opair (app g ξ) (app (π g) ξ) :=
    SetModel.ext fun p => by
      rw [mem_inter, hm, mem_sep]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hp⟩
        obtain ⟨ξ, hξ, rfl⟩ := hb.2 x (mem_inter.2 ⟨hστ x (mem_inter.2 ⟨hx, (mem_repl).2
          ⟨_, hp, (pfst_opair _ _).symm⟩⟩), hx⟩)
        exact ⟨hp, ξ, hξ, by rw [hπg ξ hξ]⟩
      · rintro ⟨hp, ξ, hξ, rfl⟩
        exact ⟨⟨_, (mem_inter.1 (hb.1.1.app_mem hξ)).2, by rw [hπg ξ hξ]⟩, hp⟩
  rw [h2]
  exact hN.s1T_mem₄ (F := fun _ σ ζ g k => sep σ fun p => ∃ ξ, ξ ∈ ζ ∧ p = opair (app g ξ) (app k ξ))
    (by prove_s1) hσ (hN.ord ζ hζ) (hPN g hg) (hQN _ (h.mem g hg))

omit [IsZFC V] in
/-- If `j_F = π ∘ j_E` and `δ` is less than the critical points of `j_E` and `j_F`, then `π` fixes the ordinals
below `δ`, since `π(α) = π(j_E(α)) = j_F(α) = α`. -/
theorem ld_tower_fix {jE jF : V → V} {κE κF : V} (hκE : IsCritP jE κE) (hδE : δ ∈ κE) (hκF : IsCritP jF κF)
    (hδF : δ ∈ κF) (hj : ∀ x, jF x = π (jE x)) : ∀ α, α ∈ δ → π α = α := fun α hα => by
  have h2 := hj α
  rw [hκE.2.1 α (hκE.1.trans hα hδE), hκF.2.1 α (hκF.1.trans hα hδF)] at h2
  exact h2.symm

section Tower

variable {jE jF : V → V} {ME MF : V → Prop} {F ηE ηF κE κF : V}
  (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ) (ha : HasApprox N δ)
  (hE : IsUltExt (fun _ => True) E ηE jE ME) (hEc : IsClosedExt E ηE δ) (hκE : IsCritP jE κE)
  (hδE : δ ∈ κE)
  (hF : IsUltExt (fun _ => True) F ηF jF MF) (hFc : IsClosedExt F ηF δ) (hκF : IsCritP jF κF)
  (hδF : δ ∈ κF)
  (hπ : IsClassEmb π ME MF) (hj : ∀ x, jF x = π (jE x))

include hN hδ hω hc ha hE hEc hκE hδE hF hFc hκF hδF hπ hj

omit hEc hFc hκF hδF in
/-- The restriction of `π` to `j_E(N)` is an elementary embedding `j_E(N) → j_F(N)`. -/
theorem isClassEmb_tower : IsClassEmb π (imCls jE N) (imCls jF N) := by
  obtain ⟨γ, hγ, hηγ, -, -⟩ := exists_isStrongLimit hE.isOrd hδ
  exact isClassEmb_factor hN hE.isEmbedding hF.isEmbedding hπ hj
    (hE.isUltExt_imCls hN hδ hω hc ha hκE hδE hγ hηγ)

/-- **Theorem 6.66 (4)** (`thm:6.66(4)`). Let `δ` be an uncountable regular cardinal, and let `N` be an inner
model with the `δ`-cover and the `δ`-approximation property. Let `E` and `F` be `δ`-closed extenders with
critical points greater than `δ` and with the ultrapower embeddings `j_E : V → M_E` and `j_F : V → M_F`, and
let `π : M_E → M_F` be an elementary embedding with `j_F = π ∘ j_E`. Let `γ > LTH(F)` be a strong limit
cardinal with `γ > sup(π[LTH(E)])`. Let `E*` and `F*` be the `N`-extenders of length `γ` given by
`j_E ↾ N` and `j_F ↾ N`, with the ultrapower embeddings `j^N_{E*} : N → N_{E*}` and `j^N_{F*} : N → N_{F*}`. Let
`H` be the `N_{E*}`-extender of length `γ` given by `π ↾ N_{E*}`, with the ultrapower embedding
`π* : N_{E*} → N_H^{E*} ≅ Ult₀(N_{E*}, H)`. Then

(a) `N_{E*} = j_E(N)` and `j^N_{E*} = j_E ↾ N`;
(b) `N_{F*} = j_F(N)` and `j^N_{F*} = j_F ↾ N`;
(c) `H ∈ N`, `N_H^{E*} = j_F(N)` and `π* = π ↾ N_{E*}`.

The notes print `Ult₀(N_{E*}, F*)` for the ultrapower `N_{F*}`. This is a misprint for `Ult₀(N, F*)`, since `F*`
is an `N`-extender and the domain of `j^N_{F*}` is `N`. The item (b) is printed as a second item (a).

The proof is that of the notes. By (2), applied to `E` and to `F`, it suffices to prove `H ∈ N`. The model
`N_{E*} = j_E(N)` has the `δ`-cover property, since it has this property in `M_E` and `M_E` is closed under
`δ`-sequences. By the `δ`-approximation property of `N` it suffices to prove (3.1): `H ∩ σ ∈ N` for all `σ ∈ N`
of size less than `δ` (`derExt_mem_of_hasCover`).

Departure from the notes: the set `H` is replaced by the set of the pairs `(s, Z)` with `s ∈ π(Z)`, because an
extender is a function here and not the set of its measures.

Departure from the notes: they conclude (3.1) from `π[τ] ∈ N`, for a cover `τ` of `σ`. For an arbitrary cover,
the set `π[τ]` does not determine the function `π ↾ τ`. This function is obtained from an enumeration
`g ∈ N_{E*}` of `τ` and its image `π(g)`. The hypothesis `CRT(π) > δ` of the notes is omitted, as in (3). -/
theorem theorem6_66_4 (hγ : IsStrongLimit γ) (hFγ : ηF ∈ γ) (hEγ : sUnion (repl ηE π) ∈ γ)
    {jNE jNF πs : V → V} {NE NF NH : V → Prop} (hNE : IsUltExt N (derExt N jE γ) γ jNE NE)
    (hNF : IsUltExt N (derExt N jF γ) γ jNF NF) (hNH : IsUltExt NE (derExt NE π γ) γ πs NH) :
    ((∀ y, NE y ↔ imCls jE N y) ∧ ∀ x, N x → jNE x = jE x) ∧
    ((∀ y, NF y ↔ imCls jF N y) ∧ ∀ x, N x → jNF x = jF x) ∧
    N (derExt NE π γ) ∧ (∀ y, NH y ↔ imCls jF N y) ∧ ∀ x, NE x → πs x = π x := by
  have hγO := hγ.1.1
  have hME := hE.isInnerModel isInnerModel_true
  have hMF := hF.isInnerModel isInnerModel_true
  -- `LTH(E) < γ`
  have hηγ : ηE ∈ γ := by
    have hS := hγO.mem hEγ
    refine hE.isOrd.mem_of_subset_of_mem hγO (fun ξ hξ => ?_)
      ((hγ.1.isLim hγ.2.1).2.2 _ hEγ)
    have hξO := hE.isOrd.mem hξ
    have h1 : ξ ⊆ sUnion (repl ηE π) := fun x hx => mem_sUnion.2
      ⟨π ξ, (mem_repl hπ.def_j).2 ⟨ξ, hξ, rfl⟩, hπ.subset_map hME hMF hξO x hx⟩
    exact mem_succ.2 ((hξO.subset_iff hS).1 h1)
  -- (2.1) and (2.2)
  have h1 := theorem6_66_2 hN hδ hω hc ha hE hκE hδE hγ hηγ hNE
  have h2 := theorem6_66_2 hN hδ hω hc ha hF hκF hδF hγ hFγ hNF
  obtain rfl : NE = imCls jE N := funext fun y => propext (h1.1 y)
  obtain rfl : NF = imCls jF N := funext fun y => propext (h2.1 y)
  have hP := isInnerModel_imCls hE.isEmbedding hN
  have hQ := isInnerModel_imCls hF.isEmbedding hN
  have h3 := isClassEmb_tower hN hδ hω hc ha hE hκE hδE hF hπ hj
  -- `H ∈ N`
  have hH : N (derExt (imCls jE N) π γ) := derExt_mem_of_hasCover hN hδ ha hP hQ
    (theorem6_66_1 hN hδ hω hc ha hE hEc hκE hδE).1 (theorem6_66_1 hN hδ hω hc ha hF hFc hκF hδF).1 h3
    (ld_tower_fix hκE hδE hκF hδF hj)
    (hasCover_imCls hN hc hE.isEmbedding hδ.isCard (hκE.2.1 δ hδE)
      (hE.isClosedSeq hκE hδ.isCard (hκE.1.1 δ hδE) hEc)) hγO
  -- `π ↾ N_{E*}` is the ultrapower embedding by `H`, since `j_F(f)(s) = π(j_E(f))(s)`
  refine ⟨h1, h2, hH, hNH.unique hP ⟨h3, hQ.definable, hQ.trans, hγO,
    ⟨γ, hγO, h3.subset_map hP hQ hγO⟩, rfl, fun y hy => ?_⟩⟩
  obtain ⟨f, s, hf, -, hs, rfl⟩ := hNF.exists_rep y hy
  rw [h2.2 f hf, hj f]
  obtain ⟨g, t, h5, h6, h7, h8⟩ := (lc_seedHull_iff h3 hP hQ hγO).2
    ⟨jE f, s, (isClassEmb_imCls hE.isEmbedding hN).mem f hf, hs, rfl⟩
  exact ⟨g, t, h5, h6, h7, h8⟩

/-- **Theorem 6.66 (3)** (`thm:6.66(3)`). Let `δ` be an uncountable regular cardinal, and let `N` be an inner
model with the `δ`-cover and the `δ`-approximation property. Let `E` and `F` be `δ`-closed extenders with
critical points greater than `δ` and with the ultrapower embeddings `j_E : V → M_E` and `j_F : V → M_F`, and
let `π : M_E → M_F` be an elementary embedding with `j_F = π ∘ j_E`. Then `π ∘ j_E(N) ⊆ N`, and
`π ↾ (j_E(N) ∩ V_α) ∈ N` for all ordinals `α`.

The notes assume also that `CRT(π) > δ`. This follows from the other hypotheses: `π(α) = π(j_E(α)) = j_F(α) = α`
for all `α ≤ δ`. In particular `π` may be the identity.

The proof derives (3) from (4), as in the notes. Let `g ∈ j_E(N)` enumerate `j_E(N) ∩ V_α` in a length `θ`.
For a large strong limit cardinal `γ`, the `j_E(N)`-extender `H` of length `γ` that is given by `π` belongs to
`N` by (4), and `π(θ) ≤ j_F(θ) < γ`. So `N` computes `π ↾ (j_E(N) ∩ V_α)` from `H`, `g` and `π(g) ∈ j_F(N)`
(`IsClassEmb.lam_mem_of_derExt`). -/
theorem theorem6_66_3 : (∀ x, imCls (fun x => π (jE x)) N x → N x) ∧
    ∀ α, IsOrd α → N (lam (sep (Vs α) (imCls jE N)) π) := by
  have hF1 := (theorem6_66_1 hN hδ hω hc ha hF hFc hκF hδF).1
  refine ⟨fun x hx => hF1 x (by rwa [show jF = fun x => π (jE x) from funext hj]), fun α hα => ?_⟩
  have hME := hE.isInnerModel isInnerModel_true
  have hMF := hF.isInnerModel isInnerModel_true
  have hP := isInnerModel_imCls hE.isEmbedding hN
  have hQ := isInnerModel_imCls hF.isEmbedding hN
  have hE' := isClassEmb_imCls hE.isEmbedding hN
  have hF' := isClassEmb_imCls hF.isEmbedding hN
  have h3 := isClassEmb_tower hN hδ hω hc ha hE hκE hδE hF hπ hj
  obtain ⟨θ, g, hθ, hg, hb, -⟩ := hP.exists_enum (hP.Vs_mem hα)
  have hS : IsOrd (sUnion (repl ηE π)) := isOrd_sUnion fun β hβ => by
    obtain ⟨ξ, hξ, rfl⟩ := (mem_repl hπ.def_j).1 hβ
    have hξO := hE.isOrd.mem hξ
    exact (hπ.isOrd_iff hME hMF (hME.ord ξ hξO)).2 hξO
  -- a strong limit cardinal `γ` greater than `δ`, `LTH(E)`, `LTH(F)`, `sup(π[LTH(E)])` and `θ`
  obtain ⟨γ, hγ, hγ1, -, -⟩ := exists_isStrongLimit
    ((((hδ.1.1.union hE.isOrd).union hF.isOrd).union hS).union hθ) hδ
  have hγO := hγ.1.1
  have hsub : ∀ ξ, IsOrd ξ → ξ ⊆ δ ∪ ηE ∪ ηF ∪ sUnion (repl ηE π) ∪ θ → ξ ∈ γ := fun ξ hξ h =>
    hξ.mem_of_subset_of_mem hγO h hγ1
  have hωγ : omega ∈ γ := hγO.trans hω (hsub δ hδ.1.1 fun z hz => by simp [mem_union, hz])
  have hηγ := hsub ηE hE.isOrd fun z hz => by simp [mem_union, hz]
  have hFγ := hsub ηF hF.isOrd fun z hz => by simp [mem_union, hz]
  have hEγ := hsub _ hS fun z hz => mem_union.2 (.inl (mem_union.2 (.inr hz)))
  have hθγ := hsub θ hθ fun z hz => mem_union.2 (.inr hz)
  -- the ultrapowers of (4)
  obtain ⟨jNE, NE, -, hNE, -⟩ := hE'.exists_isUltExt hN hP hγO
  obtain ⟨jNF, NF, -, hNF, -⟩ := hF'.exists_isUltExt hN hQ hγO
  obtain ⟨πs, NH, -, hNH, -⟩ := h3.exists_isUltExt hP hQ hγO
  obtain rfl : NE = imCls jE N := funext fun y =>
    propext ((theorem6_66_2 hN hδ hω hc ha hE hκE hδE hγ hηγ hNE).1 y)
  obtain ⟨-, -, hH, -⟩ := theorem6_66_4 hN hδ hω hc ha hE hEc hκE hδE hF hFc hκF hδF hπ hj hγ hFγ hEγ
    hNE hNF hNH
  -- `π(θ) ≤ j_F(θ) < γ`
  have hθγ' : π θ ⊆ γ := by
    refine Subset.trans ?_ (hγO.1 _ (hF.map_mem_of_isStrongLimit hγ hωγ hFγ hθγ))
    rw [hj θ]
    exact (hπ.subset_iff hME hMF (hME.ord θ hθ) (hE.isEmbedding.mem θ)).2
      (hE.emb.subset_map isInnerModel_true hME hθ)
  exact h3.lam_mem_of_derExt hN hP hQ (theorem6_66_1 hN hδ hω hc ha hE hEc hκE hδE).1 hF1 hγO hH hθ hθγ' hg hb

/-- A proof of Theorem 6.66 (3) without the extender `H` of (4), by the `δ`-approximation property applied to
the restrictions of `π`: `N` contains `π ↾ X` for every `X ∈ j_E(N)`. -/
theorem theorem6_66_3_direct {X : V} (hX : imCls jE N X) : N (lam X π) :=
  lam_mem_of_hasCover hN hδ hω ha (isInnerModel_imCls hE.isEmbedding hN) (isInnerModel_imCls hF.isEmbedding hN)
    (theorem6_66_1 hN hδ hω hc ha hE hEc hκE hδE).1 (theorem6_66_1 hN hδ hω hc ha hF hFc hκF hδF).1
    (isClassEmb_tower hN hδ hω hc ha hE hκE hδE hF hπ hj)
    (ld_tower_fix hκE hδE hκF hδF hj)
    (hasCover_imCls hN hc hE.isEmbedding hδ.isCard (hκE.2.1 δ hδE)
      (hE.isClosedSeq hκE hδ.isCard (hκE.1.1 δ hδE) hEc)) hX

end Tower

end Woodin2019
