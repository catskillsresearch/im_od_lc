module

public import SetModel.UniversallyBaire.CollapseReduction
public import SetModel.Forcing.Ordinals
public import Woodin2019.Section4.SealingTransfer
public import Woodin2019.Section4.WoodinGeneric
public import Woodin2019.Section6.CorrectnessBaire

/-!
# Sets of reals given by measures on one cardinal (Section 4)

Let `G` be `V`-generic for `ℙ ∈ V_κ`, and let `A` be a set of reals of `V[G]` that is given by a sequence
`σ : ω → meas(κ)` of ultrafilters of `V` on `V_κ`, closed under intersections of families that are indexed
by elements of `V_κ`, and a set `E` (`Coded`).

* `Generic.se_isCompl_of_measures`: there are complementing trees for `A` and each forcing notion `𝕊` of
  `V[G]` such that the iteration of `ℙ` and `𝕊` is in `V_κ`.
* `Generic.se_exists_iteration`: for an inaccessible cardinal `δ` with `ℙ ∈ V_δ` and `𝕊 ∈ V_δ[G]` the
  iteration is in `V_δ`.
* `Generic.se_witBP_of_measures`: so `A` has the property of Baire in the spaces of filters on the forcing
  notions of `V_δ[G]`, for `δ < κ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace SetModel.OpenForcing

namespace Woodin2019

universe u v

section Trees

variable {V : Type u} [L.Structure V] [IsZFC V] {ℙ : ForcingNotion V} (G : Generic ℙ) {κ μ : V}

/-- `A` is the set of reals that is given by the sequence `σ` of ultrafilters on `V_κ` and the set `E`. -/
structure Se_IsCode (G : Generic ℙ) (κ : V) (σ E A : G.Ext) : Prop where
  func : IsFunc σ omega (G.chkEmb (cms κ (Vs κ)))
  sub : E ⊆ prod omega (fins (prod omega omega))
  subR : A ⊆ Rl G.Ext
  mem_iff : ∀ x, IsFunc x omega omega → (x ∈ A ↔ Coded σ E x)

/-- **Complementing trees from measures on one cardinal.** The proof is that of the theorem that countable
systems of measures define universally Baire sets, for one forcing notion. -/
theorem _root_.SetModel.Generic.se_isCompl_of_measures [Countable V] (hκ : IsLim κ) (hω : omega ∈ κ)
    (hP : ℙ.P ∈ Vs κ) {σ E A : G.Ext} (h : Se_IsCode G κ σ E A) {𝕊 : ForcingNotion G.Ext}
    {ℙ' : ForcingNotion V} (hP' : ℙ'.P ∈ Vs κ) (hℙ' : ∀ H : Generic 𝕊, ∃ K : Generic ℙ',
      ∃ E : EndEmb H.Ext K.Ext, ∀ x, E (H.chkEmb (G.chkEmb x)) = K.chkEmb x) :
    ∃ T₀ T₁ α, SetModel.IsCompl 𝕊 A T₀ T₁ α := by
  obtain ⟨hσ, hE, hA, hσE⟩ := h
  let i := G.chkEmb
  have hYt := isTrans_Vs hκ.1
  obtain ⟨B, hB, hB'⟩ := G.exists_uniform hκ hω hP hσ
  -- a cardinal above the ranks
  obtain ⟨μ, hμc, hμm⟩ := exists_hartogs (Vs κ)
  have hμ : SmallCard μ :=
      smallCard_hartogs (A := Vs κ) (leC_of_subset fun n hn => ord_mem_Vs hκ (hκ.1.trans hn hω))
        (leC_of_subset fun z hz => by
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz; exact opair_mem_Vs hκ ha hb) hμc.1 hμm
  have hκμ : SizeLt (Vs κ) μ := by
    obtain ⟨β, hβ, h1, h2⟩ := exists_card (Vs κ)
    exact ⟨β, (hμm β).2 ⟨hβ.1, h2⟩, h1⟩
  -- the enumerations
  let S : G.Ext := prod (prod omega omega) (i (Vs κ)) ∪ i (funcs (Vs κ) (succ μ))
  obtain ⟨α, π, hα, hπ, hran, -⟩ := exists_ordinal_enum S
  obtain ⟨ρ, -, hρ⟩ := exists_fn (R := fun z ξ => ξ ∈ α ∧ app π ξ = z) S fun z hz => by
    obtain ⟨ξ, hξ⟩ := mem_ran.1 (hran ▸ hz)
    obtain ⟨ξ', hξ', h1⟩ := hπ.mem_iff.1 hξ
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    exact ⟨ξ, hξ', rfl⟩
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := G.Ext)
  have hs := hω₁.smallCard
  have hω' : SizeLt (omega : G.Ext) ω₁ := SmallCard.of_countable hs (.refl _)
  obtain ⟨ν, hν, hν1, hν2⟩ :=
    exists_enum_omega ∅ (hω₁.sizeLt_iff.1 (fins_sizeLt hs (SmallCard.prod hs hω' hω')))
  have hνf : IsFunc ν omega (fins (prod omega omega)) :=
    hν.isFunc fun n hn => (hν1 n hn).elim (fun h => h) fun h => by rw [h]; exact empty_mem_fins _
  let T₀ : G.Ext := iniTree α (Cond₁ π E B)
  let T₁ : G.Ext := iniTree α (Cond₂ π E ν (i (decR κ (funcs (Vs κ) (succ μ)))) σ)
  have hT₀ : IsTreeOn T₀ α := isTreeOn_iniTree (by prove_def)
  have hT₁ : IsTreeOn T₁ α := isTreeOn_iniTree (by prove_def)
  refine ⟨T₀, T₁, α, SetModel.IsCompl.of_forall hA hα hT₀ hT₁
    (fun x hx => (hσE x (mem_proj.1 hx).1).2 (exists_of_mem_proj₁ hE hB' hx)) (fun x hx hxA => ?_)
    fun H x hx => ?_⟩
  · obtain ⟨e, he, hcc, heE⟩ := (hσE x (mem_proj.1 hx).1).1 hxA
    refine i.not_cc_of_mem_proj₂ hν2 (fun a ha => ?_) hx he heE hcc
    obtain ⟨U, hU, h1⟩ := i.mem_map.1 (hσ.app_mem ha)
    exact ⟨i (Vs κ), by
        rw [h1]
        exact i.mem_iff.2 ((mem_cms.1 hU).self_mem (ord_mem_Vs hκ (hκ.1.trans empty_mem_omega hω)))⟩
  obtain ⟨K, e', he'⟩ := hℙ' H
  let j : EndEmb G.Ext K.Ext := e'.comp H.chkEmb
  have hx' : IsFunc (e' x) omega omega := e'.isReal_iff.2 hx
  have h1 : ∀ T, IsTreeOn T α → (e' x ∈ proj (j T) (j α) ↔ x ∈ proj (H.chkEmb T) (H.chkEmb α)) :=
    fun T hT => e'.mem_proj_iff (H.chkEmb.isTreeOn hT)
  by_cases h2 : ∃ e, IsFunc e omega omega ∧
    (∀ n, n ∈ (omega : K.Ext) → opair (app e n) (rst (e' x) n) ∈ j E) ∧
      CC (lam omega fun n => app (j σ) (app e n))
  · obtain ⟨e, he, heE, hcc⟩ := h2
    have h3 : ∀ n, n ∈ (omega : K.Ext) → app (j B) (rst e (succ n)) ∈ app (j σ) (app e n) ∧
        app (j B) (rst e (succ n)) ⊆ j (i (Vs κ)) := fun n hn => by
      obtain ⟨n, hn', rfl⟩ := j.exists_omega hn
      have hn1 := succ_mem_omega hn'
      have hns : j n ∈ succ (j n) := mem_succ.2 (.inr rfl)
      obtain ⟨s, hs, h4⟩ :=
        j.exists_fin_func hn1 (t := rst e (j (succ n)))
          (by rw [j.map_omega]; exact he.rst (mem_omega_subset (j.mem_omega_iff.2 hn1)))
      rw [j.map_succ] at h4
      have h5 : app e (j n) = j (app s n) := by
        rw [j.map_app, ← h4, he.app_rst (mem_omega_subset (succ_mem_omega hn)) hns]
      rw [h4, h5, ← j.map_app, ← j.map_app, j.mem_iff, j.subset_iff]
      have h6 := hB n s hn' hs
      refine ⟨h6, ?_⟩
      obtain ⟨U, hU, h7⟩ :=
        i.mem_map.1 (hσ.app_mem (hs.app_mem (mem_succ.2 (.inr rfl) : n ∈ succ n)))
      rw [h7] at h6
      obtain ⟨Z, hZ, h8⟩ := i.mem_map.1 h6
      rw [h8]; exact i.subset_iff.2 ((mem_cms.1 hU).sub _ hZ)
    refine .inl ((h1 T₀ hT₀).1
      (j.mem_proj₁ (i.isTrans_iff.2 hYt) (fun z hz => mem_union.2 (.inl hz)) hρ hx' he heE
        (fun n hn => (h3 n hn).2) (hcc _ fun n hn => ?_)))
    rw [app_lam hn, app_lam hn]; exact (h3 n hn).1
  · push Not at h2
    exact .inr ((h1 T₁ hT₁).1 (K.mem_proj₂ hκ hω hP' hμ hκμ (SmallCard.subset (hYt _ hP') hκμ) j he'
      hσ (fun z hz => mem_union.2 (.inr hz)) hρ hνf hx' h2))

theorem se_mem_of_NE {P A c s t : V} (ht : IsTrans t) (hA : A ∈ t) (h : NE P A c s) :
    c ∈ t ∪ prod (upair ∅ ∅) t := by
  have h2 : ∀ {u v : V}, opair u v ∈ t → u ∈ t ∧ v ∈ t := fun h => ⟨se_fst_mem ht h, ht.snd_mem h⟩
  obtain ⟨-, ⟨τ, rfl, hτ⟩ | ⟨x, y, rfl, rfl, hy⟩⟩ := h
  · exact mem_union.2 (.inl (h2 (ht _ (h2 hA).2 _ hτ)).1)
  · exact mem_union.2 (.inr (opair_mem_prod.2 ⟨by simp, ht _ (h2 hA).2 _ hy⟩))

open Iteration in
/-- **The iteration of small forcing notions is small.** -/
theorem _root_.SetModel.Generic.se_exists_iteration [Countable V] {δ : V} (hδ : IsReg δ)
    (hP : ℙ.P ∈ Vs δ) {𝕊 : ForcingNotion G.Ext} (hS : 𝕊.P ∈ Vs (G.chkEmb δ))
    (hS' : 𝕊.R ∈ Vs (G.chkEmb δ)) : ∃ ℙ' : ForcingNotion V, ℙ'.P ∈ Vs δ ∧
      ∀ H : Generic 𝕊, ∃ K : Generic ℙ', ∃ E : EndEmb H.Ext K.Ext,
        ∀ x, E (H.chkEmb (G.chkEmb x)) = K.chkEmb x := by
  obtain ⟨A, hAδ, hA⟩ := G.exists_name_of_isReg hδ hP hS
  obtain ⟨R, -, hR⟩ := G.exists_name_of_isReg hδ hP hS'
  have hl := hδ.1
  let t : V := Vs (succ (rk A))
  have ht : IsTrans t := isTrans_Vs (isOrd_rk A).succ
  have htδ : t ∈ Vs δ := Vs_mem_Vs hl (hl.2.2 _ ((SetModel.mem_Vs hl.1).1 hAδ))
  let N : V := t ∪ prod (upair ∅ ∅) t
  have h0 : (∅ : V) ∈ Vs δ := ord_mem_Vs hl (empty_mem_lim hl)
  have hN : N ∈ Vs δ := union_mem_Vs hl htδ (prod_mem_Vs hl (upair_mem_Vs hl h0 h0) htδ)
  have hU : UP.{u} fun _ (c : Fin 2 → _) => IsPoset (c 0) (c 1) := by prove_up
  obtain ⟨q₀, hq₀, h0⟩ :=
    hU.exists_forced G ![A, R] (by change IsPoset (G.val A) (G.val R); rw [← hA, ← hR]; exact 𝕊.isPoset)
  refine ⟨itF (N := N) (G.mem_P hq₀) (fun c s h => se_mem_of_NE ht (mem_Vs_succ_rk A) h) h0, ?_,
    fun H => ⟨itG G hq₀ hA hR H, exists_emb _ rfl⟩⟩
  refine isTrans_mem_Vs hl (fun z (hz : z ∈ itP ℙ q₀ N A) => ?_) (prod_mem_Vs hl hP hN)
  obtain ⟨q, s, rfl⟩ := exists_of_mem_itP hz
  obtain ⟨h1, h2, -⟩ := mem_itP.1 hz
  exact opair_mem_prod.2 ⟨h2.1, h1⟩

/-- **The property of Baire from measures on one cardinal.** Let `δ < κ`, let `δ` be regular and
`ℙ ∈ V_δ`. A set of reals of `V[G]` that is given by ultrafilters on `V_κ` has the property of Baire in the
spaces of filters on the forcing notions of `V_δ[G]`. -/
theorem _root_.SetModel.Generic.se_witBP_of_measures [Countable V] {δ : V} (hδ : IsReg δ)
    (hP : ℙ.P ∈ Vs δ) (hκ : IsLim κ) (hω : omega ∈ κ) (hδκ : δ ∈ κ) {σ E A : G.Ext}
    (h : Se_IsCode G κ σ E A) {P R : G.Ext} (hPR : IsPoset P R) (hPδ : P ∈ Vs (G.chkEmb δ))
    (τ : G.Ext) : ∃ U N, WitBP P R τ A U N := by
  have hl : IsLim (G.chkEmb δ) := G.chkEmb.isLim_iff.2 hδ.1
  by_cases hX : ∃ x, x ∈ spc P R τ
  · let 𝕊 : ForcingNotion G.Ext := opF isTop_opn hX
    have hspc : spc P R τ ∈ Vs (G.chkEmb δ) := isTrans_mem_Vs hl
      (fun g hg => mem_power.2 (mem_spc.1 hg).1.1) (power_mem_Vs hl hPδ)
    have hS : 𝕊.P ∈ Vs (G.chkEmb δ) := isTrans_mem_Vs hl
      (fun U hU => mem_power.2 (mem_opn.1 (mem_opF.1 hU).1).1) (power_mem_Vs hl hspc)
    have hS' : 𝕊.R ∈ Vs (G.chkEmb δ) := isTrans_mem_Vs hl
      (fun z (hz : z ∈ opR (opn P R τ)) => ((mem_sep).1 hz).1) (prod_mem_Vs hl hS hS)
    obtain ⟨ℙ', hP', hℙ'⟩ := G.se_exists_iteration hδ hP hS hS'
    have hδκ' := Vs_mono hδ.1.1 hκ.1 (hκ.1.1 _ hδκ)
    obtain ⟨T₀, T₁, α, hT⟩ := G.se_isCompl_of_measures hκ hω (hδκ' _ hP) h (hδκ' _ hP') hℙ'
    obtain ⟨U, hU, N, -, h1, h2⟩ := cr_isCompl_hasBP hT (isContR_rdF hPR)
    refine ⟨U, N, hU, fun k hk q hq => exists_avoid hPR (h1 k hk) hq, fun g hg h3 => ?_⟩
    rw [← h2 g hg h3, mem_pre, and_iff_right hg, show app (rdF P R τ) g = _ from app_lam hg]
  · exact ⟨∅, ∅, mem_opn.2 ⟨fun g hg => (notMem_empty g hg).elim,
      fun g hg => (notMem_empty g hg).elim⟩, fun k _ q hq => ⟨q, hPR.refl hq, fun g hg _ =>
        (hX ⟨g, hg⟩).elim⟩, fun g hg => (hX ⟨g, hg⟩).elim⟩

end Trees

end Woodin2019
