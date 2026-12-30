module

public import Woodin2019.Section1.LargeCardinalsUltrapower
public import Woodin2019.Section4.SealingBelow
public import Woodin2019.Section4.SealingFixed

/-!
# Universally Baire sets and the ultrapower by a normal measure (Section 4)

Let `δ` be supercompact, and let `γ` be an ordinal. The ultrapower of `V` by a normal fine ultrafilter on
`P_δ(λ)` is an inner model `N` with an elementary embedding `j : V → N`. If `λ` is large enough, then
`γ < j(δ)`, `V_γ ⊆ N`, and `N` contains its subsets of size at most `|V_γ|` (`Se_Ult`, `se_exists_ult`).

Let `V[G]` be a generic extension by a forcing notion `ℙ ∈ V_γ`. Then `G` is generic over `N`.

* `Se_UltExt.exists_seq`: the `ω`-sequences in `V[G]` of elements of a set of `N` belong to `N[G]`.
* `Se_UltExt.map_Vs`: `V_γ[G]` is the same for both models, if `γ` is a limit of Woodin cardinals.
* `Se_UltExt.isUB_iff`: `N[G]` and `V[G]` have the same universally Baire sets, if there is a proper class of
  Woodin cardinals and `δ < γ`. From `N[G]` to `V[G]` this is Theorem 4.3(2). In the other direction, the set is
  given in `V[G]` by measures on a cardinal `κ > δ`. The embedding `j` transfers them to measures on
  `j(κ) > j(δ)` that give the same set in `N[G]`, and `j(δ)` is supercompact in `N`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ γ : V}

/-- The elementary embedding `j : V → N` in an inner model `N ⊆ V` has the properties of the ultrapower
embeddings by normal fine ultrafilters: `γ < j(δ)`, `V_γ ⊆ N`, and `N` contains its subsets of size at most
`|V_γ|`. The inclusion of `N` in `V` is `i`. -/
structure Se_Ult {N : Type u} [L.Structure N] [IsZFC N] (δ γ : V) (j : V ↪ₑ[L] N) (i : EndEmb N V) :
    Prop where
  ord : ∀ α : V, IsOrd α → ∃ β, i β = α
  crit : γ ∈ i (j δ)
  stage : ∀ x, x ∈ Vs γ → ∃ y, i y = x
  closed : ∀ Y : V, (∀ z, z ∈ Y → ∃ y, i y = z) → Y ≼ᶜ Vs γ → ∃ y, i y = Y
  nat : ∀ n, n ∈ (omega : V) → i (j n) = n
  fn : ∀ a : V, ∃ D : V, ∀ z, z ∈ a → app D z = i (j z)

/-- **The ultrapower by a normal fine ultrafilter.** -/
theorem se_exists_ult [Countable V] (hδ : IsSupercompact δ) (hγ : IsOrd γ) :
    ∃ (N : Type u) (_ : L.Structure N) (_ : Countable N) (_ : IsZFC N) (j : V ↪ₑ[L] N) (i : EndEmb N V),
      Se_Ult δ γ j i := by
  obtain ⟨α, f, hα, hf, hran, hinj⟩ := exists_ordinal_enum (Vs γ)
  let l : V := α ∪ (δ ∪ γ)
  have hl : IsOrd l := hα.union (hδ.1.union hγ)
  obtain ⟨U, hU⟩ := hδ.2.2 l hl fun z hz => mem_union.2 (.inr (mem_union.2 (.inl hz)))
  have hω := hδ.2.1
  have hj := hU.lc_isEmbedding hω
  have := hj.isZFC
  have hVl : Vs γ ≼ᶜ l := by
    have h1 : Vs γ ≼ᶜ α := by
      rw [← hran, show ran f = repl α (app f) from SetModel.ext fun z => by
        rw [mem_repl]
        constructor
        · intro hz
          obtain ⟨x, hx, h2⟩ := hf.mem_ran_iff.1 hz
          exact ⟨x, hx, h2.symm⟩
        · rintro ⟨x, hx, rfl⟩
          exact hf.mem_ran_iff.2 ⟨x, hx, rfl⟩]
      exact repl_leC _
    exact h1.trans (leC_of_subset fun z hz => mem_union.2 (.inl hz))
  refine ⟨classSub (Ult U (Pk δ l)), inferInstance, inferInstance, hj.isZFC, hj.toEmb, classEmb hj.trans,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun α hα => ⟨⟨α, hj.ord_mem hα⟩, rfl⟩
  · exact hγ.mem_of_subset_of_mem (hj.lc_isOrd_map hδ.1)
      (fun z hz => mem_union.2 (.inr (mem_union.2 (.inr hz)))) (hU.lc_mem_map hω hδ.isInacc.1.isCard hl)
  · intro x hx
    have key : x ∈ Vs γ → Ult U (Pk δ l) x := by
      refine mem_induction (P := fun x => x ∈ Vs γ → Ult U (Pk δ l) x) (.imp (by prove_def)
        (hj.dp (.var 0))) (fun x ih hx => ?_) x
      have h2 := isTrans_Vs hγ x hx
      exact hU.lc_mem_of_subset hω (fun y hy => ih y hy (h2 y hy)) ((leC_of_subset h2).trans hVl)
    exact ⟨⟨x, key hx⟩, rfl⟩
  · exact fun Y hY hs => ⟨⟨Y, hU.lc_mem_of_subset hω (fun y hy => by
      obtain ⟨w, rfl⟩ := hY y hy; exact w.property) (hs.trans hVl)⟩, rfl⟩
  · exact fun n hn => hU.lc_fix hω hδ.1 (hδ.1.trans hn hω)
  · exact fun a => ⟨lam a (jUlt U (Pk δ l)), fun z hz => app_lam hz hj.def_j⟩

/-! ### Generic extensions of the ultrapower -/

/-- The ordinal `γ` is a limit of Woodin cardinals above `δ`. -/
structure Se_LimW (δ γ : V) : Prop where
  lim : IsLim γ
  mem : δ ∈ γ
  woodin : ∀ α, α ∈ γ → ∃ κ, κ ∈ γ ∧ α ∈ κ ∧ IsWoodin κ

section Extension

variable {N : Type u} [L.Structure N] [IsZFC N] {j : V ↪ₑ[L] N} {i : EndEmb N V}

/-- The extension `N[G]` of the ultrapower is contained in the extension `V[G]` by the inclusion `D`. -/
structure Se_UltExt (δ γ : V) (j : V ↪ₑ[L] N) (i : EndEmb N V) {ℙ₀ : ForcingNotion N} {ℙ : ForcingNotion V}
    (G₀ : Generic ℙ₀) (G : Generic ℙ) (D : EndEmb G₀.Ext G.Ext) : Prop where
  P : ℙ.P = i ℙ₀.P
  R : ℙ.R = i ℙ₀.R
  memP : ℙ.P ∈ Vs γ
  memR : ℙ.R ∈ Vs γ
  filter : ∀ q, q ∈ G₀ ↔ i q ∈ G
  val : ∀ x, D (G₀.val x) = G.val (i x)

/-- The extension of the inner model is contained in the extension of the universe, and the inclusion carries the
value of a name to its value. -/
theorem se_exists_pull {ℙ₀ : ForcingNotion N} (G : Generic (i.mapF ℙ₀)) :
    ∃ D : EndEmb (G.pull i).Ext G.Ext, ∀ x, D ((G.pull i).val x) = G.val (i x) :=
  ⟨Generic.evEmb (G := G.pull i) (G.chkEmb.comp i) (g := G.gen) fun q => by
    rw [EndEmb.comp_apply]; exact G.chk_mem_gen, fun x => by
      rw [Generic.evEmb_val, EndEmb.comp_apply]; exact G.ev_gen _⟩

/-- A filter that is generic over `V` for a forcing notion in `V_γ` is generic over the ultrapower. -/
theorem Se_Ult.exists_ext (h : Se_Ult δ γ j i) {ℙ : ForcingNotion V} (G : Generic ℙ) (hP : ℙ.P ∈ Vs γ)
    (hR : ℙ.R ∈ Vs γ) : ∃ (ℙ₀ : ForcingNotion N) (G₀ : Generic ℙ₀) (D : EndEmb G₀.Ext G.Ext),
      Se_UltExt δ γ j i G₀ G D := by
  obtain ⟨P, R, hPR⟩ := ℙ
  obtain ⟨P, rfl⟩ := h.stage _ hP
  obtain ⟨R, rfl⟩ := h.stage _ hR
  let ℙ₀ : ForcingNotion N := ⟨P, R, i.isPoset_iff.1 hPR⟩
  obtain ⟨D, hD⟩ := se_exists_pull (i := i) (ℙ₀ := ℙ₀) G
  exact ⟨ℙ₀, Generic.pull i (ℙ := ℙ₀) G, D, rfl, rfl, hP, hR, fun _ => Iff.rfl, hD⟩

namespace Se_UltExt

variable {ℙ₀ : ForcingNotion N} {ℙ : ForcingNotion V} {G₀ : Generic ℙ₀} {G : Generic ℙ}
  {D : EndEmb G₀.Ext G.Ext} (h : Se_UltExt δ γ j i G₀ G D) (hu : Se_Ult δ γ j i) (hγ : Se_LimW δ γ)

include h

theorem chk (x : N) : D (G₀.chkEmb x) = G.chkEmb (i x) := by
  rw [show G₀.chkEmb x = G₀.val (SetModel.chk x) from rfl, h.val, i.map_chk]; rfl

include hu

/-- The two extensions have the same ordinals. -/
theorem exists_ord {α : G.Ext} (hα : IsOrd α) : ∃ β, D β = α := by
  obtain ⟨β, rfl⟩ := G.exists_eq_chk_of_isOrd hα
  obtain ⟨β, rfl⟩ := hu.ord β (G.chkEmb.isOrd_iff.1 hα)
  exact ⟨_, h.chk β⟩

include hγ

/-- The `ω`-sequences in `V[G]` of elements of a set of `N` belong to `N[G]`. -/
theorem exists_seq {b : N} {x : G.Ext} (hω : (omega : V) ∈ δ) (hx : IsFunc x omega (D (G₀.chkEmb b))) :
    ∃ y, x = D y := by
  have hl := hγ.lim
  have hωγ : (omega : V) ∈ γ := hl.1.trans hω hγ.mem
  rw [h.chk] at hx
  obtain ⟨Q, hQ, hQ'⟩ := G.exists_decides_mem x
  have hQd : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
    fun hf hg => DP.comp₂ hQ hf hg
  let T : V := sep (prod (prod omega (i b)) ℙ.P) fun w => Q (psnd w) (pfst w) ∧
    ∀ z, z ∈ i b → Q (psnd w) (opair (pfst (pfst w)) z) → z = psnd (pfst w)
  have hT : ∀ n z p, opair (opair n z) p ∈ T ↔ (n ∈ omega ∧ z ∈ i b ∧ p ∈ ℙ.P) ∧ Q p (opair n z) ∧
      ∀ z', z' ∈ i b → Q p (opair n z') → z' = z := fun n z p => by
    rw [mem_sep, opair_mem_prod, opair_mem_prod, pfst_opair, psnd_opair, pfst_opair, psnd_opair]
    tauto
  have hTe : ∀ w, w ∈ T → ∃ n z p, w = opair (opair n z) p := fun w hw => by
    obtain ⟨a, p, ha, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hw).1
    obtain ⟨n, z, -, -, rfl⟩ := mem_prod.1 ha
    exact ⟨n, z, p, rfl⟩
  obtain ⟨T₀, hT₀⟩ := hu.closed T (fun w hw => by
    obtain ⟨n, z, p, rfl⟩ := hTe w hw
    obtain ⟨⟨hn, hz, hp⟩, -⟩ := (hT n z p).1 hw
    obtain ⟨n, -, rfl⟩ := i.exists_omega hn
    obtain ⟨z, -, rfl⟩ := i.mem_map.1 hz
    obtain ⟨p, rfl⟩ := hu.stage p (isTrans_Vs hl.1 _ h.memP _ hp)
    exact ⟨opair (opair n z) p, by rw [i.map_opair, i.map_opair]⟩) (by
    refine LeC.trans ⟨lam T fun w => opair (pfst (pfst w)) (psnd w), ?_, ?_⟩
      (leC_of_subset (isTrans_Vs hl.1 _ (prod_mem_Vs hl (ord_mem_Vs hl hωγ) h.memP)))
    · refine (isFn_lam _).isFunc fun w hw => ?_
      rw [app_lam hw]
      obtain ⟨n, z, p, rfl⟩ := hTe w hw
      obtain ⟨⟨hn, hz, hp⟩, -⟩ := (hT n z p).1 hw
      simp only [pfst_opair, psnd_opair]
      exact opair_mem_prod.2 ⟨hn, hp⟩
    · intro w w' hw hw' h1
      rw [app_lam hw, app_lam hw'] at h1
      obtain ⟨n, z, p, rfl⟩ := hTe w hw
      obtain ⟨n', z', p', rfl⟩ := hTe w' hw'
      simp only [pfst_opair, psnd_opair] at h1
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
      obtain ⟨⟨-, hz, -⟩, -, h2⟩ := (hT n z p).1 hw
      obtain ⟨⟨-, hz', -⟩, h3, -⟩ := (hT n z' p).1 hw'
      rw [h2 z' hz' h3])
  have hsel : ∀ w p, opair w p ∈ T → p ∈ G → G.chkEmb w ∈ x := fun w p h1 h2 => by
    obtain ⟨n, z, p', h3⟩ := hTe _ h1
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h3
    exact (hQ' _).1 ⟨p, h2, ((hT n z p).1 h1).2.1⟩
  refine ⟨G₀.sel T₀, (D.eq_of fun u => ?_).symm⟩
  constructor
  · intro hu'
    obtain ⟨n, z, hn, hz, rfl⟩ := mem_prod.1 (hx.1 u hu')
    obtain ⟨n, hn', rfl⟩ := G.chkEmb.exists_omega hn
    obtain ⟨z, hz', rfl⟩ := G.chkEmb.mem_map.1 hz
    rw [← G.chkEmb.map_opair] at hu'
    obtain ⟨p, hp, h1⟩ := (hQ' _).2 hu'
    have h2 : opair (opair n z) p ∈ T := (hT n z p).2 ⟨⟨hn', hz', G.mem_P hp⟩, h1, fun z' _ h3 => by
      have h4 := (hQ' _).1 ⟨p, hp, h3⟩
      rw [G.chkEmb.map_opair] at h4 hu'
      exact G.chkEmb.inj (((IsFunc.opair_mem_iff hx hn).1 h4).trans
        ((IsFunc.opair_mem_iff hx hn).1 hu').symm)⟩
    rw [← hT₀] at h2
    obtain ⟨w, q, h4, h3, rfl⟩ := i.opair_mem.1 h2
    exact ⟨_, (G₀.mem_sel).2 ⟨w, q, h4, (h.filter q).2 hp, rfl⟩, by
      rw [← G.chkEmb.map_opair, h3]; exact (h.chk w).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, q, h1, hq, rfl⟩ := (G₀.mem_sel).1 hy
    have h2 := hsel (i w) (i q) (by rw [← hT₀, i.opair_mem]; exact ⟨w, q, h1, rfl, rfl⟩) ((h.filter q).1 hq)
    rw [← h.chk] at h2
    exact h2

/-- The sets of rank below `γ` are the same in the two extensions. -/
theorem exists_stage {x : G.Ext} (hx : x ∈ Vs (G.chkEmb γ)) : ∃ y, D y = x := by
  have hl := hγ.lim
  obtain ⟨β, hβ, h1⟩ := mem_Vs'.1 hx
  obtain ⟨β, hβ', rfl⟩ := G.chkEmb.mem_map.1 hβ
  obtain ⟨α, hα, h2⟩ := exists_common_stage hl ![β, ℙ.P] (Fin.forall_fin_two.2 ⟨ord_mem_Vs hl hβ', h.memP⟩)
  obtain ⟨μ, hμγ, hαμ, hμ⟩ := hγ.woodin α hα
  have hμr : IsReg μ := hμ.1.1
  have hsub := Vs_mono (hl.1.mem hα) hμr.1.1 (hμr.1.1.1 _ hαμ)
  have hβμ : β ∈ μ := by
    have h3 := (SetModel.mem_Vs hμr.1.1).1 (hsub _ (h2 0))
    rwa [show (![β, ℙ.P] : Fin 2 → V) 0 = β from rfl, rk_ord (hl.1.mem hβ')] at h3
  obtain ⟨c, hc, rfl⟩ := G.exists_name_of_isReg hμr (hsub _ (h2 1))
    (mem_Vs'.2 ⟨_, G.chkEmb.mem_iff.2 hβμ, h1⟩)
  obtain ⟨c, rfl⟩ := hu.stage c (Vs_mono hμr.1.1 hl.1 (hl.1.1 _ hμγ) _ hc)
  exact ⟨_, h.val c⟩

/-- The sets of rank below `γ` are the same in the two extensions. -/
theorem map_Vs {γ₀ : N} (hγ₀ : i γ₀ = γ) : D (Vs (G₀.chkEmb γ₀)) = Vs (G.chkEmb γ) := D.eq_of fun x => by
  have h1 : IsOrd (G₀.chkEmb γ₀) := G₀.chkEmb.isOrd_iff.2 (i.isOrd_iff.1 (hγ₀ ▸ hγ.lim.1))
  have h2 : D (G₀.chkEmb γ₀) = G.chkEmb γ := by rw [h.chk, hγ₀]
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := h.exists_stage hu hγ hx
    exact ⟨y, (D.mem_Vs_iff h1).1 (h2 ▸ hx), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact h2 ▸ (D.mem_Vs_iff h1).2 hy

/-- The two extensions have the same reals. -/
theorem map_Rl (hω : (omega : V) ∈ δ) : D (Rl G₀.Ext) = Rl G.Ext := D.map_Rl_eq fun x hx =>
  h.exists_stage hu hγ (isTrans_Vs (G.chkEmb.isOrd_iff.2 hγ.lim.1) _ (Rl_mem_Vs_of_isLim
    (G.chkEmb.isLim_iff.2 hγ.lim) (by rw [← G.chkEmb.map_omega, G.chkEmb.mem_iff]
                                      exact hγ.lim.1.trans hω hγ.mem)) _ hx)

/-- **The transfer of measures to the ultrapower.** -/
theorem lift (hω : (omega : V) ∈ δ) : Se_Lift j G G₀ (EndEmb.id G.Ext) D where
  seqL _ u _ := ⟨u, rfl⟩
  seqR _ _ hx := h.exists_seq hu hγ hω hx
  nat n hn := by rw [h.chk, hu.nat n hn]; rfl
  fn a := by
    obtain ⟨F, hF⟩ := hu.fn a
    exact ⟨G.chkEmb F, fun z hz => by rw [h.chk, ← hF z hz, G.chkEmb.map_app]; rfl⟩

omit hγ in
/-- The forcing notion is small with respect to `j(δ)` in the ultrapower. -/
theorem small (hγ : IsLim γ) (hδ : IsLim δ) : ℙ₀.P ∈ Vs (j δ) ∧ opair ℙ₀.P ℙ₀.R ∈ j (Vs δ) := by
  have h1 : IsLim (j δ) := (UP.map_iff (P := fun _ c => IsLim (c 0)) (by prove_up) j ![δ]).2 hδ
  have h2 : j (Vs δ) = Vs (j δ) := UT.map_eq (f := fun _ c => Vs (c 0)) (by prove_up) j ![δ]
  have h3 := Vs_mono hγ.1 (i.isOrd_iff.2 h1.1) ((i.isOrd_iff.2 h1.1).1 _ hu.crit)
  have h4 : ∀ {x}, i x ∈ Vs γ → x ∈ Vs (j δ) := fun hx => (i.mem_Vs_iff h1.1).1 (h3 _ hx)
  have hP := h.memP
  have hR := h.memR
  rw [h.P] at hP
  rw [h.R] at hR
  exact ⟨h4 hP, h2 ▸ opair_mem_Vs h1 (h4 hP) (h4 hR)⟩

/-- **The universally Baire sets of the two extensions.** Let `δ` be supercompact and let there be a proper
class of Woodin cardinals. Then `N[G]` and `V[G]` have the same universally Baire sets. -/
theorem isUB_iff [Countable V] [Countable N] (hδ : IsSupercompact δ) (hW : ManyWoodin V) {A : G₀.Ext} :
    IsUB (D A) ↔ IsUB A := by
  have hω := hδ.2.1
  have hl := hγ.lim
  have hωγ := hl.1.trans hω hγ.mem
  have hlG : IsLim (G.chkEmb γ) := G.chkEmb.isLim_iff.2 hl
  have hωG : (omega : G.Ext) ∈ G.chkEmb γ := by rw [← G.chkEmb.map_omega, G.chkEmb.mem_iff]; exact hωγ
  have hRl := h.map_Rl hu hγ hω
  obtain ⟨γ₀, hγ₀⟩ := hu.ord γ hl.1
  have hγD : D (G₀.chkEmb γ₀) = G.chkEmb γ := by rw [h.chk, hγ₀]
  constructor
  · intro hA
    obtain ⟨hPj, hPR⟩ := h.small hu hγ.lim hδ.isInacc.1.1
    obtain ⟨α, hα, h1⟩ := exists_common_stage hl ![δ, ℙ.P, ℙ.R] (Fin.forall_fin_succ.2 ⟨ord_mem_Vs hl hγ.mem,
      Fin.forall_fin_succ.2 ⟨h.memP, Fin.forall_fin_succ.2 ⟨h.memR, fun i => i.elim0⟩⟩⟩)
    obtain ⟨μ, hμγ, hαμ, hμ⟩ := hγ.woodin α hα
    have hμO : IsOrd μ := hμ.1.1.1.1
    have hsub := Vs_mono (hl.1.mem hα) hμO (hμO.1 _ hαμ)
    have hδμ : δ ∈ μ := by
      have h3 := (SetModel.mem_Vs hμO).1 (hsub _ (h1 0))
      rwa [show (![δ, ℙ.P, ℙ.R] : Fin 3 → V) 0 = δ from rfl, rk_ord hδ.1] at h3
    obtain ⟨κ, hδκ, hPκ, hκ, h2⟩ := G.exists_measures hμ.hasStrongEmb (hsub _ (h1 1)) (hsub _ (h1 2)) hA hδμ
    obtain h2 | ⟨σ, E, h3, h4, h5⟩ := h2
    · have : A = ∅ := eq_empty_iff.2 fun x hx => h2 (D x) (D.mem_iff.2 hx)
      exact this ▸ isUB_empty
    · obtain ⟨E, rfl⟩ := h.exists_stage hu hγ (isTrans_mem_Vs hlG h4 (prod_mem_Vs hlG (ord_mem_Vs hlG hωG)
        (isTrans_mem_Vs hlG (fun s hs => mem_power.2 (mem_fins.1 hs).1) (power_mem_Vs hlG (prod_mem_Vs hlG
          (ord_mem_Vs hlG hωG) (ord_mem_Vs hlG hωG))))))
      obtain ⟨σ', hσ'⟩ := (h.lift hu hγ hω).isCode hκ (hκ.1.trans hω hδκ) hPκ (T := Vs δ)
        (Vs_mem_Vs hκ hδκ) hPR ⟨h3, h4, hA.1, h5⟩ (E' := E) (X' := A) rfl rfl
      have hκj : IsLim (j κ) := (UP.map_iff (P := fun _ c => IsLim (c 0)) (by prove_up) j ![κ]).2 hκ
      have hjκ : j δ ∈ j κ := (UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) j ![δ, κ]).2 hδκ
      exact G₀.se_isUB_of_code ((UP.isSupercompact.map_iff j ![δ]).2 hδ) ((se_manyWoodin j).2 hW)
        hκj hjκ
        (Vs_mono (hκj.1.mem hjκ) hκj.1 (hκj.1.1 _ hjκ) _ hPj) hσ'
  · intro hA
    refine se_isUB_of_ubBelow' G hδ hW hl hγ.woodin hγ.mem h.memP h.memR
      (by rw [← hRl]; exact D.subset_iff.2 hA.1) ?_
    have h1 : UBForm.UBIn (Vs (G₀.chkEmb γ₀)) omega A :=
      (ubIn_iff (D.isLim_iff.1 (hγD ▸ hlG)) (by rw [← D.mem_iff, D.map_omega, hγD]; exact hωG)).2
        fun X τ f _ _ _ => hA.2 X τ f
    have h2 := (UBForm.d0_ubIn.endEmb D ![Vs (G₀.chkEmb γ₀), omega, A]).2 h1
    change UBForm.UBIn (D (Vs (G₀.chkEmb γ₀))) (D omega) (D A) at h2
    rw [h.map_Vs hu hγ hγ₀, D.map_omega] at h2
    exact (ubIn_iff hlG hωG).1 h2

/-- `N[G]` and `V[G]` have the same set of universally Baire sets. -/
theorem map_uBs [Countable V] [Countable N] (hδ : IsSupercompact δ) (hW : ManyWoodin V) :
    D (uBs G₀.Ext) = uBs G.Ext := D.eq_of fun A => by
  constructor
  · intro hA
    have h1 := mem_uBs.1 hA
    have hlG : IsLim (G.chkEmb γ) := G.chkEmb.isLim_iff.2 hγ.lim
    obtain ⟨A, rfl⟩ := h.exists_stage hu hγ (isTrans_mem_Vs hlG h1.1 (Rl_mem_Vs_of_isLim hlG (by
      rw [← G.chkEmb.map_omega, G.chkEmb.mem_iff]; exact hγ.lim.1.trans hδ.2.1 hγ.mem)))
    exact ⟨A, mem_uBs.2 ((h.isUB_iff hu hγ hδ hW).1 h1), rfl⟩
  · rintro ⟨A, hA, rfl⟩
    exact mem_uBs.2 ((h.isUB_iff hu hγ hδ hW).2 (mem_uBs.1 hA))

/-- The classes `L(Γ^∞, ℝ)` of `N[G]` and `V[G]` satisfy the same formulas. -/
theorem rc_iff [Countable V] [Countable N] (hδ : IsSupercompact δ) (hW : ManyWoodin V) {n : ℕ}
    (φ : FirstOrder.Language.BoundedFormula SetModel.L Empty n) (c : Fin n → G₀.Ext) :
    RC (LGam G.Ext) φ (fun k => D (c k)) ↔ RC (LGam G₀.Ext) φ c :=
  (se_rc_lGam_congr D (EndEmb.id G.Ext) (fun _ hα => h.exists_ord hu hα) (fun α _ => ⟨α, rfl⟩)
    (h.map_Rl hu hγ hδ.2.1) (h.map_uBs hu hγ hδ hW) φ fun _ => rfl).symm

end Se_UltExt

end Extension

/-- There are arbitrarily large limits of Woodin cardinals. -/
theorem se_exists_limW (hδ : IsOrd δ) (hW : ManyWoodin V) (a : V) : ∃ γ, Se_LimW δ γ ∧ a ∈ Vs γ := by
  have hG : ∀ β : V, IsOrd β → IsOrd (lst fun κ : V => β ∈ κ ∧ IsWoodin κ) ∧
      β ∈ (lst fun κ : V => β ∈ κ ∧ IsWoodin κ) ∧ IsWoodin (lst fun κ : V => β ∈ κ ∧ IsWoodin κ) := fun β hβ => by
    obtain ⟨κ, h1, h2⟩ := hW β hβ
    obtain ⟨h3, h4, -⟩ := lst_spec (P := fun κ : V => β ∈ κ ∧ IsWoodin κ) h2.1.1.1.1 ⟨h1, h2⟩
    exact ⟨h3, h4⟩
  have hα : IsOrd (δ ∪ rk a) := hδ.union (isOrd_rk a)
  obtain ⟨γ, h1, h2, h3⟩ := se_exists_cl isOrd_omega hα (G := fun β => lst fun κ : V => β ∈ κ ∧ IsWoodin κ)
    (by prove_def) fun β hβ => (hG β hβ).1
  have hγ := h1.1.1
  have h4 : ∀ {α : V}, IsOrd α → α ⊆ δ ∪ rk a → α ∈ γ := fun hα' h => hα'.mem_of_subset_of_mem hγ h h2
  exact ⟨γ, ⟨h1.1, h4 hδ fun z hz => mem_union.2 (.inl hz), fun α hα => ⟨_, h3 α hα, (hG α (hγ.mem hα)).2⟩⟩,
    (SetModel.mem_Vs hγ).2 (h4 (isOrd_rk a) fun z hz => mem_union.2 (.inr hz))⟩

end Woodin2019
