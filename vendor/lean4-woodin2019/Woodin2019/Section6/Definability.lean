module

public import Woodin2019.Section6.CoverChains
public import Woodin2019.Section6.DefinabilityFormula
public import Woodin2019.Section6.UniquenessSmall
public import Woodin2019.Basic.LevyHereditary
public import Woodin2019.Basic.StrongLimits
public import SetModel.SetTheory.LevyLevels
public import SetModel.Suslin.OrdinalDeterminacy

/-!
# Definability of inner models with the cover and approximation properties

Theorem 6.15 and Remark 6.16 of the notes: an inner model `N` with the `δ`-cover and the
`δ`-approximation property is definable from the parameter `N ∩ H(δ⁺)`, by one `Σ₂` formula, which also
defines `N ∩ H(γ)` in `H(γ)` for all strong limit cardinals `γ > δ`.

The formula says that `x` belongs to a transitive set `A` that has the closure properties of the inner model
`N₀` that the proof of Lemma 6.12 uses. Its bounded part is `GoodW`.

* `mem_of_goodW`: such a set `A` is contained in `N`, by the proof of Lemma 6.12 with `A` in place of `N₀`.
* `goodW_of_mem`: the sets `A = N ∩ H(μ)` have the closure properties.
* `theorem6_15`: the definability of `N ∩ H(γ)` in `H(γ)`.
* `remark6_16`: the definability of `N` in `V`, by Theorem 6.15 and Lévy's theorem for `H(γ)`.
* `remark6_16_theory`: the theory of `N` is a part of the theory of `V` with the parameter.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop} {δ : V}

/-- If the witnesses satisfy the bounded part of the formula for all `T ⊆ A × A` and `S ⊆ A`, with the
parameter `N ∩ H(δ⁺)`, then `A ⊆ N`.

This is the proof of Lemma 6.12 for the transitive set `A` in place of the inner model `N₀`. The set `A` has
the closure properties `IsChainClass`, for a strong limit cardinal `λ` with `A ∈ H(λ)`: the chain consists
of elementary substructures of `(H(λ), N ∩ H(λ), A)`, with covers in `A` that are elementary substructures
of `A`. This gives the claim (1.1) for `A`, and the elements of `A` are coded by sets of ordinals in `A`. -/
theorem mem_of_goodW (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ)
    (ha : HasApprox N δ) {A d i o W F Q x : V}
    (h : ∀ T S, T ⊆ prod A A → S ⊆ A → GoodW A d i o W F Q T S x (sep (Hc (cardSucc δ)) N)) : N x := by
  have hωδ : omega ⊆ δ := hδ.1.1.1 _ hω
  have h0 := cardSucc_spec (leC_of_subset hωδ)
  have h1 := h0.1.1.isCard
  have hp : ∀ z, z ∈ sep (Hc (cardSucc δ)) N ↔ z ∈ Hc (cardSucc δ) ∧ N z := fun z =>
    mem_sep hN.definable
  have hω' : omega ⊆ cardSucc δ := h1.1.1 _ (h1.1.trans hω (mem_cardSucc_self hδ.1.1 hωδ))
  have hordp : ∀ α, α ∈ cardSucc δ → α ∈ sep (Hc (cardSucc δ)) N := fun α hα =>
    (hp α).2 ⟨ord_mem_Hc h1 hω' hα, hN.ord _ (h1.1.mem hα)⟩
  generalize hpe : sep (Hc (cardSucc δ)) N = p at h hordp hp
  have hE : (∅ : V) ⊆ A := fun z hz => (notMem_empty _ hz).elim
  obtain ⟨⟨hxA, htr, hdO, hdp, hdA, hi⟩, -, hsat, hcode, -, -, hcoll, hint, hsub⟩ := h ∅ ∅
    (fun z hz => (notMem_empty _ hz).elim) hE
  have hdA' : d ⊆ A := htr d hdA
  -- the witness `d` is `δ`
  obtain rfl : d = δ := by
    have hd : IsCard d := ⟨hdO, fun α hα ⟨T, hT⟩ => (h T ∅ (fun w hw => by
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hT.1.1 w hw)
      exact opair_mem_prod.2 ⟨hdA' a ha, hdA' b (hdO.trans hb hα)⟩) hE).2.1
        ⟨α, hα, injW_iff.2 hT⟩⟩
    refine eq_of_leC_of_leC hd hδ.isCard ?_ ?_
    · obtain ⟨α, hα, h2⟩ := sizeLt_of_mem_Hc h1 ((hp d).1 hdp).1
      exact h2.trans ((h0.2 α).1 hα).2
    · obtain ⟨g, -, hg⟩ := hi δ (hordp δ (mem_cardSucc_self hδ.1.1 hωδ)) hδ.1.1
      exact ⟨g, injW_iff.1 hg⟩
  -- a strong limit cardinal `λ` with `A ∈ H(λ)`
  obtain ⟨l, hl, hdl, hAl, hAo⟩ : ∃ l, IsStrongLimit l ∧ d ∈ l ∧ A ∈ Hc l ∧
      ∀ α, α ∈ A → IsOrd α → α ∈ l := by
    obtain ⟨α, hα, h2⟩ := exists_forall_mem_Hc A
    have hO := (hδ.1.1.union hα).union (isOrd_rk A)
    obtain ⟨l, hl, h3, -⟩ := exists_isStrongLimit hO hδ
    have h4 : ∀ ξ, IsOrd ξ → ξ ⊆ d ∪ α ∪ rk A → ξ ∈ l := fun ξ hξ h =>
      hξ.mem_of_subset_of_mem hl.1.1 h h3
    refine ⟨l, hl, h4 d hdO fun z hz => mem_union.2 (.inl (mem_union.2 (.inl hz))),
      h2 l hl.1 (h4 α hα fun z hz => mem_union.2 (.inl (mem_union.2 (.inr hz)))), fun β hβ hβO =>
        h4 β hβO fun z hz => mem_union.2 (.inr ((isOrd_rk A).trans hz ?_))⟩
    exact rk_ord hβO ▸ rk_mem hβ
  have hAH : A ⊆ Hc l := isTrans_Hc hl.1 A hAl
  have hAe : sep (Hc l) (fun z => z ∈ A) = A := SetModel.ext fun z =>
    (mem_sep (by prove_def)).trans (and_iff_right_of_imp (hAH z))
  -- the witnesses for the satisfaction relation of `A`
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (satFW_iff (hdA' _ (hωδ _ empty_mem_omega))).1 hsat
  -- the set `A` has the closure properties that the proof of Lemma 6.12 uses
  have hP : IsChainClass (fun z => z ∈ A) d l := by
    refine ⟨by prove_def, fun x y hx hy => htr x hx y hy, fun X β hX hβ => ?_,
      fun t x ht hx => ?_, fun σ hσ hs => ?_, fun T hT hTA hm => ?_⟩
    · obtain ⟨y, hy, h2, h3⟩ := hint X hX β hβ
      refine (SetModel.ext fun z => ?_ : y = X ∩ β) ▸ hy
      rw [mem_inter]
      exact ⟨h2 z, fun h4 => h3 z h4.1 h4.2⟩
    · obtain ⟨c, -, h2⟩ := hcoll t ht
      obtain ⟨h3, h4⟩ := otpW_iff.1 h2
      exact h4 x hx ▸ h3.app_mem hx
    · obtain ⟨μ, hμ, T, hT⟩ := hs
      rw [hAe] at hσ ⊢
      have hσA : σ ⊆ A := hσ
      obtain ⟨τ, h2, h3, h4, h5⟩ := (h T σ (fun w hw => by
        obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hT.1.1 w hw)
        exact opair_mem_prod.2 ⟨hσA a ha, hdA' b (hdO.trans hb hμ)⟩) hσA).2.2.2.2.1
          hσA ⟨μ, hμ, injW_iff.2 hT⟩
      exact ⟨τ, h3, h2, h4.sizeLt, elemW_iff.1 h5⟩
    · have hT' : IsFunc T d A := hT.isFunc fun ξ hξ => (hTA ξ hξ).1
      have h2 := (h T ∅ (fun w hw => by
        obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hT'.1 w hw)
        exact opair_mem_prod.2 ⟨hdA' a ha, hb⟩) hE).2.2.2.2.2.1 hT' fun η hη ξ hξ u _ v _ h3 h4 => by
          rw [(hT'.opair_mem_iff (hdO.trans hξ hη)).1 h3, (hT'.opair_mem_iff hη).1 h4]
          exact hm ξ η hη hξ
      obtain ⟨b, hb, h3, h4⟩ := h2
      refine (SetModel.ext fun y => ?_ : bigU d (app T) = b) ▸ hb
      rw [mem_bigU]
      constructor
      · rintro ⟨ξ, hξ, hy⟩
        exact h4 ξ hξ _ (hT'.app_mem hξ) (hT'.opair_app_mem hξ) y hy
      · intro hy
        obtain ⟨ξ, hξ, u, -, h5, h6⟩ := h3 y hy
        exact ⟨ξ, hξ, (hT'.opair_mem_iff hξ).1 h5 ▸ h6⟩
  -- the claim (1.1) for the set `A`, and the codes of the elements of `A`
  obtain ⟨θ, hθA, E, -, e, -, hθ, hEθ, h2, ⟨α, hα, h3⟩, D, -, L, -, q, -, h4, F, hF, κ, hκ, h5⟩ :=
    hcode x hxA
  obtain ⟨h6, rfl, rfl, -⟩ := (pairW_iff hθ).1 h4
  obtain ⟨hκO, hFκ, rfl⟩ := (imW_iff h6 (subset_prod_iff.1 hEθ)).1 h5
  have hNF := hP.mem_of_subset hN hδ hω hc ha hl.1 hdl (fun β hβ y hy hyA =>
    ((hp y).1 (hsub β (hordp β hβ) (h1.1.mem hβ) y hyA hy)).2) (hAo κ hκ hκO) hκ hF hFκ
  obtain ⟨h7, h8⟩ := collW_iff.1 h2
  exact (h7.opair_mem_iff hα).1 h3 ▸ hN.coll_mem (hN.ord _ hθ)
    (mem_of_repl_pairOrd hN hθ (subset_prod_iff.1 hEθ) hNF) h8 hα

/-- For `x ∈ N` and a regular `μ > δ` with `x ∈ H(μ)`, the witnesses `A = N ∩ H(μ)`, `d = δ` and
`i = H(δ⁺)`, with `ω`, `V_ω`, the finite sequences and the satisfaction relation of `A`, satisfy the bounded
part of the formula for all `T` and `S`. -/
theorem goodW_of_mem (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ)
    (ha : HasApprox N δ) {μ x : V} (hμ : IsReg μ) (hδμ : δ ∈ μ) (hx : x ∈ Hc μ) (hNx : N x) (T S : V) :
    GoodW (sep (Hc μ) N) δ (Hc (cardSucc δ)) omega (Vs omega) (FinSeq (sep (Hc μ) N))
      (lam (Vs omega) (Sat (sep (Hc μ) N))) T S x (sep (Hc (cardSucc δ)) N) := by
  have hωδ : omega ⊆ δ := hδ.1.1.1 _ hω
  have h0 := cardSucc_spec (leC_of_subset hωδ)
  have h1 := h0.1.1.isCard
  have hδs := mem_cardSucc_self hδ.1.1 hωδ
  have hω₁ : omega ∈ cardSucc δ := h1.1.trans hω hδs
  have hωμ : omega ∈ μ := hμ.1.1.trans hω hδμ
  have hωμ' : omega ⊆ μ := hμ.1.1.1 _ hωμ
  have hA : ∀ z, z ∈ sep (Hc μ) N ↔ z ∈ Hc μ ∧ N z := fun z => mem_sep hN.definable
  have hp : ∀ z, z ∈ sep (Hc (cardSucc δ)) N ↔ z ∈ Hc (cardSucc δ) ∧ N z := fun z =>
    mem_sep hN.definable
  have hδA := ord_mem_Hc hμ.isCard hωμ' hδμ
  have hS := hμ.smallCard hωμ
  have hinj : ∀ u, N u → u ∈ Hc μ → SizeLt u δ → SmallW (sep (Hc μ) N) u δ := by
    intro u hu huμ hs
    obtain ⟨ν, hν, g, hg, hgi⟩ := (hN.sizeLtIn_iff_sizeLt hu hδ.isCard).2 hs
    exact smallW_iff.2 ⟨ν, hν, g, (hA g).2 ⟨rel_mem_Hc hμ hωμ huμ
      (ord_mem_Hc hμ.isCard hωμ' (hμ.1.1.trans hν hδμ)) hgi.1.1, hg⟩, hgi⟩
  have hsub : ∀ u v, u ∈ Hc μ → v ⊆ u → v ∈ Hc μ := fun u v hu hv =>
    mem_Hc_of_subset hμ hωμ (fun z hz => isTrans_Hc hμ.isCard u hu z (hv z hz))
      (SmallCard.subset hv (sizeLt_of_mem_Hc hμ.isCard hu))
  refine ⟨⟨(hA x).2 ⟨hx, hNx⟩, fun y hy z hz => (hA z).2 ⟨isTrans_Hc hμ.isCard y ((hA y).1 hy).1 z hz,
    hN.trans _ _ ((hA y).1 hy).2 hz⟩, hδ.1.1, (hp δ).2 ⟨ord_mem_Hc h1 (h1.1.1 _ hω₁) hδs,
    hN.ord _ hδ.1.1⟩, (hA δ).2 ⟨hδA, hN.ord _ hδ.1.1⟩, fun α hα hαO => ?_⟩, ?_, (satFW_iff
    ((hA _).2 ⟨ord_mem_Hc hμ.isCard hωμ' (hωμ' _ empty_mem_omega), hN.empty⟩)).2 ⟨rfl, rfl, rfl, rfl⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the injections of the ordinals of `p` into `δ`
    have h2 := ((hp α).1 hα).1
    obtain ⟨β, hβ, h3⟩ := sizeLt_of_mem_Hc h1 h2
    obtain ⟨g, hg⟩ := h3.trans ((h0.2 β).1 hβ).2
    exact ⟨g, rel_mem_Hc h0.1.1 hω₁ h2 (ord_mem_Hc h1 (h1.1.1 _ hω₁) hδs) hg.1.1, injW_iff.2 hg⟩
  · rintro ⟨α, hα, hT⟩
    exact hδ.isCard.2 α hα ⟨T, injW_iff.1 hT⟩
  · -- the codes
    intro y hy
    obtain ⟨hy, hNy⟩ := (hA y).1 hy
    obtain ⟨θ, E, e, hθ, hE, he, h2, h3, ⟨α, hα, h4⟩, h5⟩ := hN.exists_code hNy
    have hθμ := h5 μ hμ.isCard (sizeLt_tc_of_mem_Hc hμ.isCard hy)
    have hθH := ord_mem_Hc hμ.isCard hωμ' hθμ
    have hrt : IsTrans (repl θ (app e)) := fun z hz w hw => by
      obtain ⟨β, hβ, rfl⟩ := (mem_repl).1 hz
      obtain ⟨γ, hγ, -, rfl⟩ := (h3.2 β hβ w).1 hw
      exact mem_repl_of_mem hγ
    have hrs : SizeLt (repl θ (app e)) μ := SmallCard.repl (by prove_def) ⟨θ, hθμ, .refl θ⟩
    have hef : IsFunc e θ (sep (Hc μ) N) := h3.1.isFunc fun β hβ => (hA _).2
      ⟨(mem_Hc hμ.isCard).2 ⟨_, hrt, hrs, mem_repl_of_mem hβ⟩, hN.app he (hN.ord _ (hθ.mem hβ))⟩
    have heH : e ∈ Hc μ := by
      have h6 : repl θ (app e) ∈ Hc μ := mem_Hc_of_subset hμ hωμ (fun z hz => by
        obtain ⟨β, hβ, rfl⟩ := (mem_repl).1 hz
        exact ((hA _).1 (hef.app_mem hβ)).1) hrs
      refine rel_mem_Hc hμ hωμ hθH h6 fun w hw => ?_
      obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 (hef.1 w hw)
      exact opair_mem_prod.2 ⟨ha, (hef.opair_mem_iff ha).1 hw ▸ mem_repl_of_mem ha⟩
    -- the pairing function on `θ`
    have hW := isWellOn_pair hθ
    have hθN := hN.ord _ hθ
    have hDH : prod θ θ ∈ Hc μ := rel_mem_Hc hμ hωμ hθH hθH (Subset.refl _)
    have hκμ : ran (pairOrd θ) ∈ μ := by
      refine (hW.isOrd_ran_wrk.mem_or_subset hμ.1.1).resolve_right fun h6 => ?_
      refine hμ.isCard.sizeLt_iff.1 (sizeLt_of_mem_Hc hμ.isCard hDH) ((leC_of_subset h6).trans ?_)
      refine LeC.trans (leC_of_subset fun z hz => ?_) (repl_leC (F := app (pairOrd θ)) (prod θ θ))
      obtain ⟨w, hw, rfl⟩ := hW.mem_ran_wrk.1 hz
      exact mem_repl_of_mem hw
    have hκH := ord_mem_Hc hμ.isCard hωμ' hκμ
    have hq : IsFunc (pairOrd θ) (prod θ θ) (sep (Hc μ) N) := hW.isFunc_wrk.isFn.isFunc fun w hw =>
      (hA _).2 ⟨isTrans_Hc hμ.isCard _ hκH _ (hW.isFunc_wrk.app_mem hw),
        hN.ord _ (hW.isOrd_wrk hw)⟩
    have hLN : N (lexR (memR θ) θ (memR θ) θ) := by
      have := hN.zfc
      let t : classSub N := ⟨θ, hθN⟩
      have h6 : hN.emb (lexR (memR t) t (memR t) t) = lexR (memR θ) θ (memR θ) θ := by
        rw [hN.emb.map_lexR, hN.emb.map_memR]; rfl
      exact h6 ▸ Subtype.property _
    have hFκ : repl E (app (pairOrd θ)) ⊆ ran (pairOrd θ) := fun z hz => by
      obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hz
      exact hW.mem_ran_wrk.2 ⟨w, h2 w hw, rfl⟩
    exact ⟨θ, (hA θ).2 ⟨hθH, hθN⟩, E, (hA E).2 ⟨rel_mem_Hc hμ hωμ hθH hθH h2, hE⟩, e,
      (hA e).2 ⟨heH, he⟩, hθ, subset_prod_iff.2 h2, collW_iff.2 ⟨hef, h3⟩, ⟨α, hα,
      h4 ▸ hef.opair_app_mem hα⟩, _, (hA _).2 ⟨hDH, hN.prod hθN hθN⟩, _,
      (hA _).2 ⟨rel_mem_Hc hμ hωμ hDH hDH fun w hw => ((mem_sep).1 hw).1, hLN⟩, _,
      (hA _).2 ⟨rel_mem_Hc hμ hωμ hDH hκH hW.isFunc_wrk.1, pairOrd_mem hN hθ⟩,
      (pairW_iff hθ).2 ⟨hq, rfl, rfl, fun _ _ _ _ => Iff.rfl⟩, _,
      (hA _).2 ⟨hsub _ _ hκH hFκ, repl_pairOrd_mem hN hθ hE⟩, _,
      (hA _).2 ⟨hκH, hN.ord _ hW.isOrd_ran_wrk⟩, (imW_iff hq h2).2 ⟨hW.isOrd_ran_wrk, hFκ, rfl⟩⟩
  · -- the covers
    rintro hS' ⟨ν, hν, hT⟩
    obtain ⟨τ, h2, h3, h4, h5⟩ :=
      exists_elementary_cover hN hδ hω hc hμ.isCard hS' ⟨ν, hν, T, injW_iff.1 hT⟩
    have h6 : τ ∈ Hc μ := mem_Hc_of_subset hμ hωμ (fun y hy => ((hA y).1 (h5.1 y hy)).1)
      (let ⟨β, hβ, h9⟩ := h4; ⟨β, hμ.1.1.trans hβ hδμ, h9⟩)
    exact ⟨τ, (hA _).2 ⟨h6, h3⟩, h2, hinj _ h3 h6 h4, elemW_iff.2 h5⟩
  · -- the unions of chains
    intro hT hm
    refine ⟨bigU δ (app T), (hA _).2 ⟨mem_Hc_of_subset hμ hωμ (fun y hy => ?_) (hS.bigU
      ⟨δ, hδμ, .refl δ⟩ (by prove_def) fun ξ hξ => sizeLt_of_mem_Hc hμ.isCard
        ((hA _).1 (hT.app_mem hξ)).1), ?_⟩, fun y hy => ?_, fun ξ hξ u _ h3 y hy => ?_⟩
    · obtain ⟨ξ, hξ, hy⟩ := (mem_bigU).1 hy
      exact isTrans_Hc hμ.isCard _ ((hA _).1 (hT.app_mem hξ)).1 y hy
    · exact bigU_mem_of_approx hN hδ hω ha (fun ξ hξ => ((hA _).1 (hT.app_mem hξ)).2)
        fun ξ η hη hξ => hm η hη ξ hξ _ (hT.app_mem (hδ.1.1.trans hξ hη)) _ (hT.app_mem hη)
          (hT.opair_app_mem (hδ.1.1.trans hξ hη)) (hT.opair_app_mem hη)
    · obtain ⟨ξ, hξ, hy⟩ := (mem_bigU).1 hy
      exact ⟨ξ, hξ, _, hT.app_mem hξ, hT.opair_app_mem hξ, hy⟩
    · exact (mem_bigU).2 ⟨ξ, hξ, (hT.opair_mem_iff hξ).1 h3 ▸ hy⟩
  · -- the collapses
    intro τ hτ
    obtain ⟨hτ, hNτ⟩ := (hA τ).1 hτ
    have h2 : SizeLt (clp τ) μ := SmallCard.repl (by prove_def) (sizeLt_of_mem_Hc hμ.isCard hτ)
    have h3 : ∀ a, a ∈ τ → col τ a ∈ Hc μ := fun a ha =>
      (mem_Hc hμ.isCard).2 ⟨_, isTrans_clp τ, h2, mem_clp.2 ⟨a, ha, rfl⟩⟩
    have h4 : clp τ ∈ Hc μ := mem_Hc_of_subset hμ hωμ (fun z hz => by
      obtain ⟨a, ha, rfl⟩ := mem_clp.1 hz
      exact h3 a ha) h2
    have h5 : N (lam τ (col τ)) := by
      have := hN.zfc
      let t : classSub N := ⟨τ, hNτ⟩
      exact (hN.emb.map_lam (x := t) (F := col t) (F' := col τ) (fun w _ => hN.emb.map_col t w)
        (by prove_def) (by prove_def)) ▸ Subtype.property _
    have h6 : ∀ a, a ∈ τ → app (lam τ (col τ)) a = col τ a := fun a ha => app_lam ha
    have h7 : IsFunc (lam τ (col τ)) τ (clp τ) := (isFn_lam τ).isFunc fun a ha => by
      rw [app_lam ha]; exact mem_clp.2 ⟨a, ha, rfl⟩
    exact ⟨_, (hA _).2 ⟨rel_mem_Hc hμ hωμ hτ h4 h7.1, h5⟩, otpW_iff.2 ⟨h7.isFn.isFunc fun a ha =>
      (hA _).2 ⟨h6 a ha ▸ h3 a ha, hN.app h5 (hN.trans _ _ hNτ ha)⟩, h6⟩⟩
  · -- the intersections
    intro X hX β hβ
    obtain ⟨hX, hNX⟩ := (hA X).1 hX
    exact ⟨X ∩ β, (hA _).2 ⟨hsub X _ hX fun z hz => (mem_inter.1 hz).1, hN.inter hNX ((hA β).1 hβ).2⟩,
      fun z hz => mem_inter.1 hz, fun z h2 h3 => mem_inter.2 ⟨h2, h3⟩⟩
  · -- the subsets of the ordinals less than `δ⁺`
    intro β hβ hβO F hF hFβ
    have h2 := ((hp β).1 hβ).1
    exact (hp F).2 ⟨mem_Hc_of_subset h0.1.1 hω₁ (fun z hz => isTrans_Hc h1 β h2 z (hFβ z hz))
      (SmallCard.subset hFβ (sizeLt_of_mem_Hc h1 h2)), ((hA F).1 hF).2⟩

/-! ### The sets `H(μ)` in `H(γ)`, for a strong limit cardinal `γ` -/

/-- The collapse of a relation on `θ` is unique. -/
theorem IsRelCollapse.app_eq {θ E e e' : V} (h : IsRelCollapse θ E e) (h' : IsRelCollapse θ E e')
    {α : V} (hα : α ∈ θ) : app e α = app e' α := by
  suffices ∀ z α, α ∈ θ → app e α = z → app e' α = z from (this _ α hα rfl).symm
  refine mem_induction (P := fun z => ∀ α, α ∈ θ → app e α = z → app e' α = z) (by prove_def)
    fun z ih α hα hz => SetModel.ext fun w => ?_
  rw [← hz, h'.2 α hα w, h.2 α hα w]
  constructor
  · rintro ⟨β, hβ, h1, rfl⟩
    exact ⟨β, hβ, h1, ih _ (hz ▸ (h.2 α hα _).2 ⟨β, hβ, h1, rfl⟩) β hβ rfl⟩
  · rintro ⟨β, hβ, h1, rfl⟩
    exact ⟨β, hβ, h1, (ih _ (hz ▸ (h.2 α hα _).2 ⟨β, hβ, h1, rfl⟩) β hβ rfl).symm⟩

/-- The elements of `H(μ)` are coded by relations on ordinals less than `μ`. -/
theorem Hc_leC {μ : V} (hμ : IsCard μ) :
    Hc μ ≼ᶜ prod (power (prod μ μ)) (prod μ μ) := by
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun x c => ∃ θ E α e, θ ∈ μ ∧ E ⊆ prod θ θ ∧ α ∈ θ ∧
      IsRelCollapse θ E e ∧ app e α = x ∧ c = opair E (opair θ α)) (Hc μ) (fun x hx => by
    obtain ⟨θ, E, e, -, -, -, h2, h3, ⟨α, hα, h4⟩, h5⟩ := isInnerModel_true.exists_code (x := x) trivial
    exact ⟨_, θ, E, α, e, h5 μ hμ (sizeLt_tc_of_mem_Hc hμ hx), h2, hα, h3, h4, rfl⟩)
    (by unfold IsRelCollapse; prove_def)
  refine leC_of (F := app g) (fun x hx => ?_) fun x y hx hy h => ?_
  · obtain ⟨θ, E, α, e, h1, h2, h3, -, -, h4⟩ := hg x hx
    have h5 := hμ.1.1 _ h1
    rw [h4]
    refine opair_mem_prod.2 ⟨mem_power.2 fun w hw => ?_, opair_mem_prod.2 ⟨h1, h5 α h3⟩⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (h2 w hw)
    exact opair_mem_prod.2 ⟨h5 a ha, h5 b hb⟩
  · obtain ⟨θ, E, α, e, -, -, h3, h4, rfl, h5⟩ := hg x hx
    obtain ⟨θ', E', α', e', -, -, -, h4', rfl, h5'⟩ := hg y hy
    rw [h5, h5'] at h
    obtain ⟨rfl, h6⟩ := opair_inj.1 h
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h6
    exact h4.app_eq h4' h3

theorem IsStrongLimit.cardSucc_mem {γ β : V} (hγ : IsStrongLimit γ) (hβ : β ∈ γ) (hω : omega ⊆ β) :
    cardSucc β ∈ γ := by
  have h1 := cardSucc_spec (leC_of_subset hω)
  refine (h1.1.isOrd.mem_or_subset hγ.1.1).resolve_right fun h => ?_
  obtain ⟨α, hα, h2⟩ := hγ.2.2 β hβ
  exact not_power_leC β (h2.trans ((h1.2 α).1 (h α hα)).2)

/-- If `β` is an infinite ordinal and `x` belongs to a transitive set of size at most `β`, then `x`
belongs to `H(β⁺)`. -/
theorem mem_Hc_cardSucc {β M x : V} (hω : omega ⊆ β) (hβ : IsOrd β) (hM : IsTrans M) (h : M ≼ᶜ β)
    (hx : x ∈ M) : x ∈ Hc (cardSucc β) :=
  (mem_Hc (cardSucc_spec (leC_of_subset hω)).1.1.isCard).2 ⟨M, hM, ⟨β, mem_cardSucc_self hβ hω, h⟩, hx⟩

/-- Every element of `H(γ)` belongs to `H(μ)` for a regular `μ < γ` that is greater than `δ`. -/
theorem IsStrongLimit.exists_reg {γ x : V} (hγ : IsStrongLimit γ) (hδ : IsOrd δ) (hω : omega ⊆ δ)
    (hδγ : δ ∈ γ) (hx : x ∈ Hc γ) : ∃ μ, μ ∈ γ ∧ IsReg μ ∧ δ ∈ μ ∧ x ∈ Hc μ := by
  obtain ⟨M, hM, ⟨α, hα, h1⟩, hxM⟩ := (mem_Hc hγ.1).1 hx
  have h2 := hγ.1.1.union_mem hδγ hα
  have h3 : omega ⊆ δ ∪ α := fun z hz => mem_union.2 (.inl (hω z hz))
  have h4 := hγ.1.1.mem h2
  refine ⟨_, hγ.cardSucc_mem h2 h3, (cardSucc_spec (leC_of_subset h3)).1.1, ?_,
    mem_Hc_cardSucc h3 h4 hM (h1.trans (leC_of_subset fun z hz => mem_union.2 (.inr hz))) hxM⟩
  exact ((cardSucc_spec (leC_of_subset h3)).2 δ).2 ⟨hδ, leC_of_subset fun z hz => mem_union.2 (.inl hz)⟩

theorem IsStrongLimit.Hc_mem {γ μ : V} (hγ : IsStrongLimit γ) (hμ : IsCard μ) (hω : omega ⊆ μ)
    (hμγ : μ ∈ γ) : Hc μ ∈ Hc γ := by
  have hωγ : omega ∈ γ := by
    rcases (isOrd_omega (V := V)).mem_or_subset hγ.1.1 with h | h
    · exact h
    · exact (mem_irrefl _ (h _ hμγ |> hω _)).elim
  have h1 : SizeLt (Hc μ) γ := by
    obtain ⟨α, hα, h1⟩ := hγ.2.2 μ hμγ
    refine ⟨μ ∪ α, hγ.1.1.union_mem hμγ hα, ?_⟩
    have h2 : omega ≼ᶜ μ ∪ α := leC_of_subset fun z hz => mem_union.2 (.inl (hω z hz))
    have h3 : prod μ μ ≼ᶜ μ := square_leC (leC_of_subset hω)
    exact (Hc_leC hμ).trans ((prod_leC ((power_leC h3).trans (h1.trans (leC_of_subset fun z hz =>
      mem_union.2 (.inr hz)))) (h3.trans (leC_of_subset fun z hz => mem_union.2 (.inl hz)))).trans
      (square_leC h2))
  refine (mem_Hc hγ.1).2 ⟨succ (Hc μ), fun y hy z hz => ?_, ?_, mem_succ.2 (.inr rfl)⟩
  · rcases mem_succ.1 hy with hy | rfl
    · exact mem_succ.2 (.inl (isTrans_Hc hμ y hy z hz))
    · exact mem_succ.2 (.inl hz)
  · have h2 : SizeLt (upair (Hc μ) (Hc μ)) γ := ⟨omega, hωγ, singleton_leC_omega _⟩
    refine .mono (leC_of_subset fun z hz => ?_) (sizeLt_union hγ.1 hωγ h1 h2)
    rcases mem_succ.1 hz with hz | rfl
    · exact mem_union.2 (.inl hz)
    · exact mem_union.2 (.inr (mem_upair.2 (.inl rfl)))

theorem IsStrongLimit.subset_mem {γ x y : V} (hγ : IsStrongLimit γ) (hω : omega ∈ γ) (hx : x ∈ Hc γ)
    (hy : y ⊆ x) : y ∈ Hc γ := by
  obtain ⟨μ, hμ, h1, h2, h3⟩ := hγ.exists_reg isOrd_omega (Subset.refl _) hω hx
  exact Hc_mono h1.isCard hγ.1 (hγ.1.1.1 _ hμ) _ (mem_Hc_of_subset h1 h2
    (fun z hz => isTrans_Hc h1.isCard x h3 z (hy z hz))
      (SmallCard.subset hy (sizeLt_of_mem_Hc h1.isCard h3)))

theorem IsStrongLimit.rel_mem {γ x r : V} (hγ : IsStrongLimit γ) (hω : omega ∈ γ) (hx : x ∈ Hc γ)
    (hr : r ⊆ prod x x) : r ∈ Hc γ := by
  obtain ⟨μ, hμ, h1, h2, h3⟩ := hγ.exists_reg isOrd_omega (Subset.refl _) hω hx
  exact Hc_mono h1.isCard hγ.1 (hγ.1.1.1 _ hμ) _ (rel_mem_Hc h1 h2 h3 h3 hr)

/-- `H(γ)` contains `V_ω`, and with `A` the set of the finite sequences and the satisfaction relation
of `A`. -/
theorem IsStrongLimit.sat_mem {γ A : V} (hγ : IsStrongLimit γ) (hω : omega ∈ γ) (hA : A ∈ Hc γ) :
    Vs omega ∈ Hc γ ∧ FinSeq A ∈ Hc γ ∧ lam (Vs omega) (Sat A) ∈ Hc γ := by
  obtain ⟨μ, hμ, h1, h2, h3⟩ := hγ.exists_reg isOrd_omega (Subset.refl _) hω hA
  have hS := h1.smallCard h2
  have hωμ : omega ⊆ μ := h1.1.1.1 _ h2
  have hW : SizeLt (Vs omega : V) μ := hS.of_countable Vs_omega_leC
  have h4 : (Vs omega : V) ∈ Hc μ := mem_Hc_of_subset h1 h2 (fun x hx =>
    (mem_Hc h1.isCard).2 ⟨_, isTrans_Vs isOrd_omega, hW, hx⟩) hW
  have h5 : FinSeq A ∈ Hc μ := by
    refine mem_Hc_of_subset h1 h2 (fun s hs => ?_) ?_
    · obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
      exact rel_mem_Hc h1 h2 (ord_mem_Hc h1.isCard hωμ (hωμ _ hk)) h3 hs.1
    · obtain ⟨α, hα, h5⟩ := sizeLt_of_mem_Hc h1.isCard h3
      exact ⟨omega ∪ α, h1.1.1.union_mem h2 hα, FinSeq_leC_of_leC (h5.trans (leC_of_subset fun z hz =>
        mem_union.2 (.inr hz))) (isOrd_omega.union (h1.1.1.mem hα)) fun z hz => mem_union.2 (.inl hz)⟩
  have h6 : lam (Vs omega) (Sat A) ∈ Hc μ := by
    refine mem_Hc_of_subset h1 h2 (fun w hw => ?_) (.mono (repl_leC _) hW)
    obtain ⟨c, hc, rfl⟩ := (mem_lam).1 hw
    exact opair_mem_Hc h1 h2 (isTrans_Hc h1.isCard _ h4 c hc) (mem_Hc_of_subset h1 h2 (fun s hs =>
      isTrans_Hc h1.isCard _ h5 s (Sat_subset _ _ s hs)) (SmallCard.subset (Sat_subset _ _)
        (sizeLt_of_mem_Hc h1.isCard h5)))
  have h7 := Hc_mono h1.isCard hγ.1 (hγ.1.1.1 _ hμ)
  exact ⟨h7 _ h4, h7 _ h5, h7 _ h6⟩

/-! ### The formula -/

/-- One `Σ₂` formula says, in the transitive sets `H`, that there are witnesses in `H` with the property
`GoodW` for all `T` and `S` in `H`. -/
theorem exists_formula : ∃ φ : L.BoundedFormula Empty 2, IsSigma2 φ ∧
    ∀ (V : Type u) [L.Structure V] [IsZF V] (x p H : V), SetModel.IsTrans H → x ∈ H → p ∈ H →
      (RIn H φ ![x, p] ↔
        ∃ A, A ∈ H ∧ ∃ d, d ∈ H ∧ ∃ i, i ∈ H ∧ ∃ o, o ∈ H ∧ ∃ W, W ∈ H ∧ ∃ F, F ∈ H ∧ ∃ Q, Q ∈ H ∧
          ∀ T, T ∈ H → ∀ S, S ∈ H → GoodW A d i o W F Q T S x p) := by
  obtain ⟨χ, hχ, h⟩ := D0.goodW.{u}
  refine ⟨∃' ∃' ∃' ∃' ∃' ∃' ∃' ∀' ∀' χ, .ex (.ex (.ex (.ex (.ex (.ex (.ex (.pi1 (.all (.all (.delta0
    hχ)))))))))), fun V _ _ x p H hH hx hp => ?_⟩
  simp only [rIn_ex]
  refine exists_congr fun A => and_congr_right fun hA => exists_congr fun d => and_congr_right
    fun hd => exists_congr fun i => and_congr_right fun hi => exists_congr fun o => and_congr_right
    fun ho => exists_congr fun W => and_congr_right fun hW => exists_congr fun F => and_congr_right
    fun hF => exists_congr fun Q => and_congr_right fun hQ => forall_congr' fun T =>
    forall_congr' fun hT => forall_congr' fun S => forall_congr' fun hS => ?_
  refine (rIn_iff_of_delta0 hH hχ fun j => ?_).trans (h ⟨V⟩ _).symm
  fin_cases j
  exacts [hx, hp, hA, hd, hi, ho, hW, hF, hQ, hT, hS]

/-- The two directions together: an element `x` of `H(γ)` belongs to `N` if and only if there are witnesses
in `H(γ)`. -/
theorem exists_goodW_Hc (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ)
    (ha : HasApprox N δ) {γ x : V} (hγ : IsStrongLimit γ) (hδγ : δ ∈ γ) (hx : x ∈ Hc γ) :
    (∃ A, A ∈ Hc γ ∧ ∃ d, d ∈ Hc γ ∧ ∃ i, i ∈ Hc γ ∧ ∃ o, o ∈ Hc γ ∧ ∃ W, W ∈ Hc γ ∧ ∃ F, F ∈ Hc γ ∧
      ∃ Q, Q ∈ Hc γ ∧ ∀ T, T ∈ Hc γ → ∀ S, S ∈ Hc γ →
        GoodW A d i o W F Q T S x (sep (Hc (cardSucc δ)) N)) ↔ N x := by
  have hωδ : omega ⊆ δ := hδ.1.1.1 _ hω
  have hωγ := hγ.1.1.trans hω hδγ
  constructor
  · rintro ⟨A, hA, d, -, i, -, o, -, W, -, F, -, Q, -, h⟩
    exact mem_of_goodW hN hδ hω hc ha fun T S hT hS =>
      h T (hγ.rel_mem hωγ hA hT) S (hγ.subset_mem hωγ hA hS)
  · intro hNx
    obtain ⟨μ, hμ, h1, h2, h3⟩ := hγ.exists_reg hδ.1.1 hωδ hδγ hx
    have h4 : ∀ {ν}, IsCard ν → omega ⊆ ν → ν ∈ γ → Hc ν ∈ Hc γ := fun h h' h'' => hγ.Hc_mem h h' h''
    have h5 : sep (Hc μ) N ∈ Hc γ := hγ.subset_mem hωγ (h4 h1.isCard (h1.1.1.1 _ (h1.1.1.trans hω h2)) hμ)
      fun z hz => ((mem_sep hN.definable).1 hz).1
    obtain ⟨h6, h7, h8⟩ := hγ.sat_mem hωγ h5
    exact ⟨_, h5, δ, ord_mem_Hc hγ.1 hγ.2.1 hδγ, _,
      h4 (cardSucc_spec (leC_of_subset hωδ)).1.1.isCard (fun z hz => ((cardSucc_spec
        (leC_of_subset hωδ)).1.isOrd.trans (hωδ z hz) (mem_cardSucc_self hδ.1.1 hωδ)))
        (hγ.cardSucc_mem hδγ hωδ), _, ord_mem_Hc hγ.1 hγ.2.1 hωγ, _, h6, _, h7, _, h8,
      fun T _ S _ => goodW_of_mem hN hδ hω hc ha h1 h2 h3 hNx T S⟩

theorem parameter_mem_Hc (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) {γ : V}
    (hγ : IsStrongLimit γ) (hδγ : δ ∈ γ) : sep (Hc (cardSucc δ)) N ∈ Hc γ := by
  have hωδ : omega ⊆ δ := hδ.1.1.1 _ hω
  have h1 := cardSucc_spec (leC_of_subset hωδ)
  exact hγ.subset_mem (hγ.1.1.trans hω hδγ) (hγ.Hc_mem h1.1.1.isCard (fun z hz =>
    h1.1.isOrd.trans (hωδ z hz) (mem_cardSucc_self hδ.1.1 hωδ)) (hγ.cardSucc_mem hδγ hωδ))
    fun z hz => ((mem_sep hN.definable).1 hz).1

/-! ### The definability theorem -/

/-- **Theorem 6.15, the Definability Theorem** (`thm:6.15`). One `Σ₂` formula `φ(x, p)` defines
`N ∩ H(γ)` in `H(γ)` from the parameter `p = N ∩ H(δ⁺)`, which belongs to `H(γ)`, for all universes `V`,
all uncountable regular cardinals `δ`, all inner models `N` with the `δ`-cover and the
`δ`-approximation property, and all strong limit cardinals `γ > δ`.

As in the notes, the theorem follows from the proof of Lemma 6.12: the formula says that `x` belongs to a
transitive set `A` to which the proof applies in place of the inner model `N₀`, with `N ∩ H(δ⁺)` as the
parameter (`mem_of_goodW`), and the sets `N ∩ H(μ)` are such sets (`goodW_of_mem`).

Departure from the notes: the formula does not say that `A` is a model of ZFC with the `δ`-cover and the
`δ`-approximation property, because the set `N ∩ H(γ)` need not satisfy ZFC. It lists the closure
properties of `N₀` that the proof of Lemma 6.12 uses (`GoodW`, `IsChainClass`): small covers that are
elementary substructures of `A`, unions of increasing sequences of length `δ`, transitive collapses,
intersections, and codes by sets of ordinals. -/
theorem theorem6_15 : ∃ φ : L.BoundedFormula Empty 2, IsSigma2 φ ∧
    ∀ (V : Type u) [L.Structure V] [IsZFC V] (N : V → Prop) (δ : V), IsInnerModel N → IsReg δ →
      omega ∈ δ → HasCover N δ → HasApprox N δ → ∀ γ, IsStrongLimit γ → δ ∈ γ →
      sep (Hc (cardSucc δ)) N ∈ Hc γ ∧
        ∀ x, x ∈ Hc γ → (RIn (Hc γ) φ ![x, sep (Hc (cardSucc δ)) N] ↔ N x) := by
  obtain ⟨φ, hφ, h⟩ := exists_formula.{u}
  refine ⟨φ, hφ, fun V _ _ N δ hN hδ hω hc ha γ hγ hδγ => ?_⟩
  have hp := parameter_mem_Hc hN hδ hω hγ hδγ
  exact ⟨hp, fun x hx => (h V x _ _ (isTrans_Hc hγ.1) hx hp).trans
    (exists_goodW_Hc hN hδ hω hc ha hγ hδγ hx)⟩

/-- **Remark 6.16, the first claim** (`rem:6.16(1)`). One `Σ₂` formula `φ(x, p)` defines `N` in `V` from
the parameter `p = N ∩ H(δ⁺)`, for all uncountable regular cardinals `δ` and all inner models `N` with
the `δ`-cover and the `δ`-approximation property.

It is the formula of Theorem 6.15. By Lévy's theorem, `H(γ)` is a `Σ₁`-elementary submodel of `V` for every
uncountable cardinal `γ`. Hence `φ` is true in `V` if it is true in `H(γ)`, and if `φ` is true in `V`, then it
is true in `H(γ)` for all large strong limit cardinals `γ`. -/
theorem remark6_16 : ∃ φ : L.BoundedFormula Empty 2, IsSigma2 φ ∧
    ∀ (V : Type u) [L.Structure V] [IsZFC V] (N : V → Prop) (δ : V), IsInnerModel N → IsReg δ →
      omega ∈ δ → HasCover N δ → HasApprox N δ →
        ∀ x, N x ↔ φ.Realize Empty.elim ![x, sep (Hc (cardSucc δ)) N] := by
  obtain ⟨φ, hφ, h⟩ := theorem6_15.{u}
  refine ⟨φ, hφ, fun V _ _ N δ hN hδ hω hc ha x => ?_⟩
  obtain ⟨α, hα, hx⟩ := exists_forall_mem_Hc x
  -- the formula in `H(γ)` for a strong limit cardinal `γ` above `δ`, `α` and a given ordinal `β`
  have key : ∀ β : V, IsOrd β → ∃ γ, IsStrongLimit γ ∧ omega ∈ γ ∧ β ∈ γ ∧
      (∀ i, (![x, sep (Hc (cardSucc δ)) N] : Fin 2 → V) i ∈ Hc γ) ∧
      (RIn (Hc γ) φ ![x, sep (Hc (cardSucc δ)) N] ↔ N x) := fun β hβ => by
    have hO := (hδ.1.1.union hα).union hβ
    obtain ⟨γ, hγ, h1, -⟩ := exists_isStrongLimit hO hδ
    have h2 : ∀ ξ, IsOrd ξ → ξ ⊆ δ ∪ α ∪ β → ξ ∈ γ := fun ξ hξ h =>
      hξ.mem_of_subset_of_mem hγ.1.1 h h1
    have hδγ := h2 δ hδ.1.1 fun z hz => mem_union.2 (.inl (mem_union.2 (.inl hz)))
    have hxγ := hx γ hγ.1 (h2 α hα fun z hz => mem_union.2 (.inl (mem_union.2 (.inr hz))))
    obtain ⟨h3, h4⟩ := h V N δ hN hδ hω hc ha γ hγ hδγ
    refine ⟨γ, hγ, hγ.1.1.trans hω hδγ, h2 β hβ fun z hz => mem_union.2 (.inr hz), fun i => ?_, h4 x hxγ⟩
    fin_cases i
    exacts [hxγ, h3]
  constructor
  · intro hNx
    obtain ⟨γ, hγ, h1, -, h2, h3⟩ := key ∅ isOrd_empty
    exact realize_of_rIn_Hc hφ hγ.1 h1 h2 (h3.2 hNx)
  · intro h1
    obtain ⟨β, hβ, h2⟩ := exists_rIn_Hc_of_isSigma2 hφ h1
    obtain ⟨γ, hγ, h3, h4, h5, h6⟩ := key β hβ
    exact h6.1 (h2 γ hγ.1 h3 h4 h5)

/-- **Remark 6.16, the second claim** (`rem:6.16(2)`). The theory of `N` is a part of the theory of `V`
with the parameter `N ∩ H(δ⁺)`: for every sentence `ψ` there is a formula `θ(p)`, the same for all
universes and all inner models `N` with the `δ`-cover and the `δ`-approximation property, that is true
in `V` of `p = N ∩ H(δ⁺)` if and only if `ψ` is true in `N`. -/
theorem remark6_16_theory (ψ : L.Sentence) : ∃ θ : L.BoundedFormula Empty 1,
    ∀ (V : Type u) [L.Structure V] [IsZFC V] (N : V → Prop) (δ : V), IsInnerModel N → IsReg δ →
      omega ∈ δ → HasCover N δ → HasApprox N δ →
        (classSub N ⊨ ψ ↔ θ.Realize Empty.elim ![sep (Hc (cardSucc δ)) N]) := by
  obtain ⟨φ, -, h⟩ := remark6_16.{u}
  have h1 : UP.{u} fun A (c : Fin 2 → A) => φ.Realize Empty.elim ![c 1, c 0] :=
    (UP.rename ⟨φ, fun _ _ => Iff.rfl⟩ ![1, 0]).congr fun A c => by
      refine iff_of_eq (congrArg _ (funext fun i => ?_))
      fin_cases i <;> rfl
  obtain ⟨θ, hθ⟩ := UP.rC (N := fun A p x => φ.Realize Empty.elim ![x, p]) h1 ψ (m := 1)
    (p := fun _ c => c 0) (w := fun i => i.elim0) (.var 0) fun i => i.elim0
  refine ⟨θ, fun V _ _ N δ hN hδ hω hc ha => ?_⟩
  refine Iff.trans ?_ (hθ ⟨V⟩ ![sep (Hc (cardSucc δ)) N])
  have h2 : N = fun x => φ.Realize Empty.elim ![x, sep (Hc (cardSucc δ)) N] :=
    funext fun x => propext (h V N δ hN hδ hω hc ha x)
  change _ ↔ RC (fun x => φ.Realize Empty.elim ![x, sep (Hc (cardSucc δ)) N]) ψ _
  rw [← h2]
  refine Iff.trans ?_ (rC_iff ψ (N := N) fun i => i.elim0).symm |>.trans (iff_of_eq (congrArg _
    (funext fun i => i.elim0)))
  exact iff_of_eq (congrArg₂ _ (funext fun i => i.elim) (funext fun i => i.elim0))

end Woodin2019
