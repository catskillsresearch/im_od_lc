module

public import Woodin2019.Section4.SealingUltrapower
public import Woodin2019.Section4.InterpretationGeneric
public import Woodin2019.Section4.ProjectiveExtensions

/-!
# The truth in `L(Γ^∞, ℝ)` and generic extensions (Section 4)

Let `δ` be supercompact, let there be a proper class of Woodin cardinals, and let `V[G] ⊆ V[H]` be generic
extensions of `V`. The classes `L(Γ^∞, ℝ)` of `V[G]` and `V[H]` satisfy the same formulas of universally Baire
sets of `V[G]` and their interpretations in `V[H]` (`se_rc_interp`). The forcing notions are arbitrary, so `δ`
need not be a cardinal in `V[G]`.

Let `γ > δ` be a limit of Woodin cardinals such that both forcing notions belong to `V_γ`, and let `j : V → N` be
the ultrapower embedding by a normal fine ultrafilter with `γ < j(δ)` and `V_γ ⊆ N`. The models `N[G]` and
`V[G]` have the same ordinals, reals and universally Baire sets, so the truth in `L(Γ^∞, ℝ)` is the same for them,
and this holds also for `N[H]` and `V[H]`. The model `N[H]` is an extension of `N[G]` by a forcing notion that is
small with respect to the supercompact cardinal `j(δ)`, and for small forcing the claim is `se_rc_small`.

`se_exists_truth` is the claim with more parameters: the ordinals that are closed under enough operations, and
functions from hereditarily finite sets to such ordinals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace Woodin2019

universe u

/-! ### Interpretations and inclusions of models -/

/-- Let `A ⊆ B` and `A' ⊆ B'` be models with the same reals, and let `A ⊆ A'` and `B ⊆ B'`. Interpretations with
respect to `A ⊆ A'` are interpretations with respect to `B ⊆ B'`. -/
theorem se_isInterp_push {A B A' B' : Type u} [L.Structure A] [L.Structure B] [L.Structure A'] [L.Structure B']
    [IsZFC A] [IsZFC B] [IsZFC A'] [IsZFC B'] {D : EndEmb A B} {D' : EndEmb A' B'} {E₀ : EndEmb A A'}
    {E : EndEmb B B'} (hE : ∀ x, D' (E₀ x) = E (D x)) (hR : D (Rl A) = Rl B) (hR' : D' (Rl A') = Rl B')
    {X : A} {Y : A'} (h : IsInterp E₀ X Y) : IsInterp E (D X) (D' Y) := by
  obtain ⟨lam, S, T, hl, hS, hT, h1, h2, h3, h4⟩ := h
  have key : ∀ {A B : Type u} [L.Structure A] [L.Structure B] [IsZFC A] [IsZFC B] (D : EndEmb A B)
      (_ : D (Rl A) = Rl B) {S lam : A}, IsOrd lam → IsTreeOn S lam → proj (D S) (D lam) = D (proj S lam) := by
    intro A B _ _ _ _ D hR S lam hl hS
    refine (D.eq_of fun x => ?_).symm
    constructor
    · intro hx
      have h5 : x ∈ D (Rl A) := by rw [hR]; exact mem_Rl.2 (mem_proj.1 hx).1
      obtain ⟨y, -, rfl⟩ := D.mem_map.1 h5
      exact ⟨y, (D.mem_proj_iff_of_ord hS (.of_ord hl)).1 hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact (D.mem_proj_iff_of_ord hS (.of_ord hl)).2 hy
  refine ⟨D lam, D S, D T, D.isOrd_iff.2 hl, D.isTreeOn hS, D.isTreeOn hT, ?_, ?_, ?_, ?_⟩
  · rw [key D hR hl hS, h1]
  · rw [key D hR hl hT, ← h2, D.map_sdiff, hR]
  · rw [← hE, ← hE, ← hE, key D' hR' (E₀.isOrd_iff.2 hl) (E₀.isTreeOn hS),
      key D' hR' (E₀.isOrd_iff.2 hl) (E₀.isTreeOn hT), h3, D'.map_sdiff, hR']
  · rw [← hE, ← hE, key D' hR' (E₀.isOrd_iff.2 hl) (E₀.isTreeOn hS), h4]

/-- A hereditarily finite set, an ordinal, or a function from a hereditarily finite set to the ordinals belongs to
every inner model with the same ordinals. -/
theorem se_exists_std {A B : Type u} [L.Structure A] [L.Structure B] [IsZF A] [IsZF B] (D : EndEmb A B)
    (hD : ∀ α : B, IsOrd α → ∃ β, D β = α) {μ s : B} (hs : Se_Std μ s) : ∃ t, D t = s := by
  rcases hs with h | h | ⟨k, hk, h1, h2⟩
  · rw [← D.map_Vs_omega] at h
    obtain ⟨t, -, ht⟩ := D.mem_map.1 h
    exact ⟨t, ht.symm⟩
  · exact hD s h.1.1
  · obtain ⟨θ, hθ, h3⟩ : ∃ θ : B, IsOrd θ ∧ ∀ i, i ∈ k → app s i ∈ θ :=
      ⟨succ (rk (ran s)), (isOrd_rk _).succ, fun i hi => by
        have h4 : IsOrd (app s i) := (h2 i hi).1.1
        have h5 := rk_mem (mem_ran.2 ⟨i, h1.opair_app_mem hi⟩)
        rw [rk_ord h4] at h5
        exact mem_succ.2 (.inl h5)⟩
    obtain ⟨θ, rfl⟩ := hD θ hθ
    obtain ⟨m, hm, hkm⟩ := mem_Vs'.1 hk
    have h4 : repl k (fun i => opair i (app s i)) ∈ fins (prod (Vs omega) (D θ)) :=
      repl_mem_fins (fins_of_subset (Vs_mem_fins hm) hkm) fun i hi =>
        opair_mem_prod.2 ⟨isTrans_Vs isOrd_omega k hk i hi, h3 i hi⟩
    have h5 : s ∈ fins (D (prod (Vs omega) θ)) := by
      rw [D.map_prod, D.map_Vs_omega]
      refine fins_of_subset h4 fun z hz => ?_
      obtain ⟨x, y, hx, -, rfl⟩ := mem_prod.1 (h1.1 z hz)
      rw [(h1.opair_mem_iff hx).1 hz]
      exact mem_repl_of_mem hx
    rw [← D.map_fins] at h5
    obtain ⟨t, -, ht⟩ := D.mem_map.1 h5
    exact ⟨t, ht.symm⟩

/-! ### The quotient with a bound for its size -/

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V]

/-- If `V[h] ⊆ V[G]`, then `V[G]` is an extension of `V[h]` by a subset of the forcing notion of `G`. -/
theorem se_exists_quotient {ℙ 𝕊 : ForcingNotion V} {G : Generic ℙ} {h : Generic 𝕊} (E : EndEmb h.Ext G.Ext)
    (hE : ∀ x, E (h.chkEmb x) = G.chkEmb x) : ∃ (𝕋 : ForcingNotion h.Ext) (K : Generic 𝕋)
      (F : K.Ext ≃[L] G.Ext), 𝕋.P ⊆ h.chkEmb ℙ.P ∧ ∀ x, F (K.chkEmb x) = E x := by
  obtain ⟨𝕋, hT, K, hK⟩ := G.exists_quotient h (s := E h.gen) fun x => by
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := E.mem_map.1 hx
      obtain ⟨q, hq, rfl⟩ := h.mem_gen.1 hy
      exact ⟨q, hq, hE q⟩
    · rintro ⟨q, hq, rfl⟩
      rw [← hE, E.mem_iff]
      exact h.chk_mem_gen.2 hq
  have hg : ∀ q, E q ∈ G.gen ↔ q ∈ K := fun q => by
    rw [hK, G.mem_gen]
    exact exists_congr fun p => and_congr_right fun _ => by
      change E q = G.chkEmb p ↔ _
      rw [← hE, E.eq_iff]
  let E' : EndEmb K.Ext G.Ext := Generic.evEmb E hg
  have hE' : ∀ x, E' (K.chkEmb x) = E x := fun x => Generic.evEmb_chk E hg x
  obtain ⟨F, hF⟩ := pr_exists_equiv E' (fun x => ⟨K.chkEmb (h.chkEmb x), (hE' _).trans (hE x)⟩)
    ⟨K.gen, SetModel.ext fun w => by
      rw [E'.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨q, hq, rfl⟩ := K.mem_gen.1 hy
        change E' (K.chkEmb q) ∈ _
        rw [hE']; exact (hg q).2 hq
      · intro hw
        obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hw
        exact ⟨_, K.chk_mem_gen.2 ((hK _).2 ⟨p, hp, rfl⟩), ((hE' _).trans (hE p)).symm⟩⟩
  exact ⟨𝕋, K, F, hT, fun x => (hF _).trans (hE' x)⟩

/-! ### The truth lemma -/

section Truth

variable {δ γ : V} {ℙ 𝕊 : ForcingNotion V} {G : Generic ℙ} {H : Generic 𝕊} {E : EndEmb G.Ext H.Ext}
  (hE : ∀ x, E (G.chkEmb x) = H.chkEmb x)

section Square

variable {N : Type u} [L.Structure N] [IsZFC N] {j : V ↪ₑ[L] N} {i : EndEmb N V}
  {ℙ₀ 𝕊₀ : ForcingNotion N} {G₀ : Generic ℙ₀} {H₀ : Generic 𝕊₀} {D : EndEmb G₀.Ext G.Ext} {D' : EndEmb H₀.Ext H.Ext}

include hE

omit [Countable V] in
/-- The inclusion of `V[G]` in `V[H]` restricts to an inclusion of `N[G]` in `N[H]`. -/
theorem se_exists_square (hu : Se_Ult δ γ j i) (hγ : Se_LimW δ γ) (h : Se_UltExt δ γ j i G₀ G D)
    (h' : Se_UltExt δ γ j i H₀ H D') :
    ∃ E₀ : EndEmb G₀.Ext H₀.Ext, (∀ x, E₀ (G₀.chkEmb x) = H₀.chkEmb x) ∧ ∀ x, D' (E₀ x) = E (D x) := by
  have hl := H.chkEmb.isLim_iff.2 hγ.lim
  obtain ⟨g, hg⟩ := h'.exists_stage hu hγ (x := E G.gen) (isTrans_mem_Vs hl (y := H.chkEmb ℙ.P) (fun z hz => by
    obtain ⟨y, hy, rfl⟩ := E.mem_map.1 hz
    obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hy
    change E (G.chkEmb p) ∈ _
    rw [hE, H.chkEmb.mem_iff]
    exact G.mem_P hp) (H.chkEmb_mem_Vs hγ.lim.1 h.memP))
  have hg' : ∀ q, H₀.chkEmb q ∈ g ↔ q ∈ G₀ := fun q => by
    rw [← D'.mem_iff, h'.chk, hg, ← hE, E.mem_iff, h.filter]
    exact G.chk_mem_gen
  refine ⟨Generic.evEmb H₀.chkEmb hg', fun x => Generic.evEmb_chk H₀.chkEmb hg' x, fun x => ?_⟩
  obtain ⟨a, rfl⟩ := G₀.val_surjective x
  rw [Generic.evEmb_val, D'.map_ev, hg, h'.chk, h.val, ← hE, ← E.map_ev]
  exact congrArg E (G.ev_gen _)

end Square

include hE

/-- **The truth in `L(Γ^∞, ℝ)` and generic extensions.** Let `δ` be supercompact, let there be a proper class of
Woodin cardinals, and let `V[G] ⊆ V[H]` be generic extensions of `V`. Then there is an ordinal `μ` of `V[H]` such that
`L(Γ^∞, ℝ)` of `V[G]` and `L(Γ^∞, ℝ)` of `V[H]` satisfy the same formulas with the following parameters: universally
Baire sets of `V[G]` with their interpretations in `V[H]`, hereditarily finite sets, ordinals that are closed under
enough operations with respect to `μ`, and functions from hereditarily finite sets to such ordinals. The hypothesis
`hTS` is Tower Sealing at supercompact cardinals (`TowerSealingAtSupercompacts`). -/
theorem se_exists_truth (hTS : TowerSealingAtSupercompacts.{u}) (hδ : IsSupercompact δ) (hW : ManyWoodin V) :
    ∃ μ : H.Ext, IsOrd μ ∧ ∀ {n : ℕ} (φ : FirstOrder.Language.BoundedFormula SetModel.L Empty n)
      {c : Fin n → G.Ext} {c' : Fin n → H.Ext},
      (∀ k, (IsUB (c k) ∧ c' k = interp E (c k)) ∨ (c' k = E (c k) ∧ Se_Std μ (c' k))) →
        (RC (LGam G.Ext) φ c ↔ RC (LGam H.Ext) φ c') := by
  obtain ⟨γ, hγ, ha⟩ := se_exists_limW hδ.1 hW (upair (upair ℙ.P ℙ.R) (upair 𝕊.P 𝕊.R))
  have hl := hγ.lim
  have ht := isTrans_Vs hl.1
  have hP := ht _ (ht _ ha _ (mem_upair.2 (.inl rfl))) _ (mem_upair.2 (.inl rfl))
  have hR := ht _ (ht _ ha _ (mem_upair.2 (.inl rfl))) _ (mem_upair.2 (.inr rfl))
  have hP' := ht _ (ht _ ha _ (mem_upair.2 (.inr rfl))) _ (mem_upair.2 (.inl rfl))
  have hR' := ht _ (ht _ ha _ (mem_upair.2 (.inr rfl))) _ (mem_upair.2 (.inr rfl))
  obtain ⟨N, _, _, _, j, i, hu⟩ := se_exists_ult hδ hl.1
  obtain ⟨ℙ₀, G₀, D, h⟩ := hu.exists_ext G hP hR
  obtain ⟨𝕊₀, H₀, D', h'⟩ := hu.exists_ext H hP' hR'
  obtain ⟨E₀, hE₀, hDE⟩ := se_exists_square hE hu hγ h h'
  obtain ⟨𝕋, K, F, hT, hF⟩ := se_exists_quotient E₀ hE₀
  have hδj : IsSupercompact (j δ) := (UP.isSupercompact.map_iff j ![δ]).2 hδ
  have hWj : ManyWoodin N := (se_manyWoodin j).2 hW
  have hδG : IsSupercompact (G₀.chkEmb (j δ)) := se_isSupercompact_chk G₀ hδj (h.small hu hl hδ.isInacc.1.1).1
  have hWG : ManyWoodin G₀.Ext := ld_manyWoodin_ext hWj G₀
  have hTδ : 𝕋.P ∈ Vs (G₀.chkEmb (j δ)) := isTrans_mem_Vs hδG.isInacc.1.1 hT
    (G₀.chkEmb_mem_Vs hδj.1 (h'.small hu hl hδ.isInacc.1.1).1)
  have hδK : IsSupercompact (K.chkEmb (G₀.chkEmb (j δ))) := se_isSupercompact_chk K hδG hTδ
  let F' : EndEmb K.Ext H₀.Ext := se_equivEmb F
  have hF' : ∀ x, F' (K.chkEmb x) = E₀ x := hF
  have hRG := h.map_Rl hu hγ hδ.2.1
  have hRH := h'.map_Rl hu hγ hδ.2.1
  let d : EndEmb K.Ext H.Ext := D'.comp F'
  have hd : ∀ x, d (K.chkEmb x) = E (D x) := fun x => by
    rw [show d (K.chkEmb x) = D' (F' (K.chkEmb x)) from D'.comp_apply F' _, hF', hDE]
  have hRK : d (Rl K.Ext) = Rl H.Ext := by
    rw [show d (Rl K.Ext) = D' (F' (Rl K.Ext)) from D'.comp_apply F' _, ← hRH]
    exact congrArg D' (UT.map_eq (f := fun A _ => Rl A) (by prove_up) F.toElementaryEmbedding ![])
  have hor : ∀ α : H.Ext, IsOrd α → ∃ β, (E.comp D) β = α := fun α hα => by
    obtain ⟨α, rfl⟩ := H.exists_eq_chk_of_isOrd hα
    obtain ⟨β, hβ⟩ := h.exists_ord hu (G.chkEmb.isOrd_iff.2 (H.chkEmb.isOrd_iff.1 hα))
    exact ⟨β, by rw [E.comp_apply, hβ, hE]⟩
  refine ⟨E (D (G₀.chkEmb (j δ))), E.isOrd_iff.2 (D.isOrd_iff.2 hδG.1), fun {n} φ {c c'} hc => ?_⟩
  -- the parameters in the extensions of the ultrapower
  have hex : ∀ k, ∃ (a : G₀.Ext) (b : K.Ext), D a = c k ∧ d b = c' k ∧
      ((IsUB a ∧ IsInterp K.chkEmb a b) ∨ (b = K.chkEmb a ∧ Se_Fix (G₀.chkEmb (j δ)) a ∧
        Se_Fix (K.chkEmb (G₀.chkEmb (j δ))) (K.chkEmb a))) := fun k => by
    rcases hc k with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have h5 : c k ∈ D (uBs G₀.Ext) := by rw [h.map_uBs hu hγ hδ hW]; exact mem_uBs.2 h3
      obtain ⟨a, ha, h6⟩ := D.mem_map.1 h5
      obtain ⟨⟨b, h7⟩, -⟩ := remark4_1 (mem_uBs.1 ha) K
      refine ⟨a, _, h6.symm, ?_, .inl ⟨mem_uBs.1 ha, h7⟩⟩
      have h8 : IsInterp E (D a) (d b) := se_isInterp_push hd hRG hRK h7
      rw [h4, h6]
      exact h8.unique (ld_exists_interp_ext G H E hE (h6 ▸ h3)).1
    · obtain ⟨a, ha⟩ := se_exists_std (E.comp D) hor h4
      rw [E.comp_apply] at ha
      have h5 : D a = c k := E.inj (ha.trans h3)
      rw [← ha] at h4
      have h6 := se_std_down (E.comp D) (μ := G₀.chkEmb (j δ)) (s := a) (by simpa only [E.comp_apply] using h4)
      have h7 := se_std_down d (μ := K.chkEmb (G₀.chkEmb (j δ))) (s := K.chkEmb a) (by rwa [hd, hd])
      exact ⟨a, K.chkEmb a, h5, (hd a).trans ha, .inr ⟨rfl, h6.fix hδG.isInacc, h7.fix hδK.isInacc⟩⟩
  choose a b ha hb hab using hex
  have h3 := h.rc_iff hu hγ hδ hW φ a
  have h4 := h'.rc_iff hu hγ hδ hW φ (fun k => F' (b k))
  have h5 : RC (LGam H₀.Ext) φ (fun k => F' (b k)) ↔ RC (LGam K.Ext) φ b :=
    se_rc_lGam_elem F.toElementaryEmbedding φ b
  have h6 := se_rc_small hTS hδG hWG K hTδ φ hab
  rw [show (fun k => D (a k)) = c from funext ha] at h3
  rw [show (fun k => D' (F' (b k))) = c' from funext hb] at h4
  exact h3.trans (h6.symm.trans (h5.symm.trans h4.symm))

/-- **The truth in `L(Γ^∞, ℝ)` and generic extensions**, for universally Baire parameters. Let `δ` be supercompact,
let there be a proper class of Woodin cardinals, and let `V[G] ⊆ V[H]` be generic extensions of `V`. Then
`(L(Γ^∞_G, ℝ_G), A : A ∈ Γ^∞_G) ≡ (L(Γ^∞_H, ℝ_H), A_H : A ∈ Γ^∞_G)`. The hypothesis `hTS` is Tower Sealing at
supercompact cardinals (`TowerSealingAtSupercompacts`). -/
theorem se_rc_interp (hTS : TowerSealingAtSupercompacts.{u}) (hδ : IsSupercompact δ) (hW : ManyWoodin V) {n : ℕ}
    (φ : FirstOrder.Language.BoundedFormula SetModel.L Empty n) {A : Fin n → G.Ext} (hA : ∀ k, IsUB (A k)) :
    RC (LGam G.Ext) φ A ↔ RC (LGam H.Ext) φ (fun k => interp E (A k)) := by
  obtain ⟨μ, -, h⟩ := se_exists_truth hE hTS hδ hW
  exact h φ fun k => .inl ⟨hA k, rfl⟩

end Truth

end Woodin2019
