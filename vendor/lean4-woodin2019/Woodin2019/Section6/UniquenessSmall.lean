module

public import Woodin2019.Section6.Uniqueness
public import Woodin2019.Basic.OrdinalPairing

/-!
# The uniqueness theorem with weaker agreement

Remark 6.14 of the notes: inner models `N₀` and `N₁` with the `δ`-cover and the `δ`-approximation
property are equal if they agree on `H(δ)` and compute `δ⁺` correctly, or if they have the same subsets
of `δ⁺` of size less than `δ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ : V}

/-- An ordinal is less than `(δ⁺)^N` if a function of `N` injects it into `δ`. -/
theorem mem_cardSuccIn {N : V → Prop} (hN : IsInnerModel N) {α : V} (hω : omega ⊆ δ) (hδ : IsOrd δ) :
    α ∈ cardSuccIn N δ ↔ IsOrd α ∧ ∃ f, N f ∧ IsInj f α δ := by
  have := hN.zfc
  let c : classSub N := ⟨δ, hN.ord _ hδ⟩
  have hωc : omega ⊆ c := by
    have h : hN.emb omega ⊆ hN.emb c := by rw [EndEmb.map_omega]; exact hω
    exact hN.emb.subset_iff.1 h
  have h1 := cardSucc_spec (leC_of_subset hωc)
  have he : cardSuccIn N δ = ((cardSucc c : classSub N) : V) := cardSuccIn_coe hN.trans c
  rw [he]
  constructor
  · intro hα
    let a : classSub N := ⟨α, hN.trans _ _ (cardSucc c).property hα⟩
    obtain ⟨h2, f, hf⟩ := (h1.2 a).1 (coe_mem_coe.1 hα)
    exact ⟨hN.emb.isOrd_iff.2 h2, f, f.property, (hN.emb.isInj_iff (f := f) (x := a) (y := c)).2 hf⟩
  · rintro ⟨h2, f, hf, h3⟩
    let a : classSub N := ⟨α, hN.ord _ h2⟩
    exact coe_mem_coe.2 ((h1.2 a).2 ⟨hN.emb.isOrd_iff.1 h2, ⟨f, hf⟩,
      (hN.emb.isInj_iff (f := ⟨f, hf⟩) (x := a) (y := c)).1 h3⟩)

/-- An element `x` of `H(γ)` has a transitive closure of size less than `γ`. -/
theorem sizeLt_tc_of_mem_Hc {γ x : V} (hγ : IsCard γ) (hx : x ∈ Hc γ) :
    SizeLt (tc (upair x x)) γ := by
  obtain ⟨M, h1, h2, h3⟩ := (mem_Hc hγ).1 hx
  refine .mono (leC_of_subset (tc_subset h1 fun z hz => ?_)) h2
  rw [mem_upair, or_self] at hz
  exact hz ▸ h3

/-- Every element of `N ∩ H(δ⁺)` is coded by a relation of `N` on `δ`, if `δ⁺ = (δ⁺)^N`. -/
theorem exists_code_card {N : V → Prop} (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ)
    (hs : cardSucc δ = cardSuccIn N δ) {x : V} (hx : x ∈ Hc (cardSucc δ)) (hNx : N x) :
    ∃ E e, N E ∧ E ⊆ prod δ δ ∧ IsRelCollapse δ E e ∧ ∃ α, α ∈ δ ∧ app e α = x := by
  have hωδ : omega ⊆ δ := hδ.1.1.1 _ hω
  have hδN := hN.ord _ hδ.1.1
  have h1 := (cardSucc_spec (leC_of_subset hωδ)).1.1.isCard
  have ht := hN.tc_mem (hN.upair hNx hNx)
  have hxt : x ∈ tc (upair x x) := subset_tc _ _ (mem_upair.2 (.inl rfl))
  -- a function of `N` from an ordinal less than `δ⁺`, and hence from `δ`, onto `TC(x)`
  obtain ⟨ζ, g, hζ, hg, ⟨⟨h2, -⟩, h3⟩, h4⟩ := hN.exists_enum ht
  have h5 := h4 _ h1 (sizeLt_tc_of_mem_Hc h1 hx)
  rw [hs, mem_cardSuccIn hN hωδ hδ.1.1] at h5
  obtain ⟨-, i, hi, h6⟩ := h5
  obtain ⟨β, hβ, -⟩ := h3 x hxt
  obtain ⟨f, hf, h7, h8⟩ := hN.exists_surj_mem (hN.ord _ hζ) hδN hi h6 ⟨β, hβ⟩
  have hNe : N (lam δ fun ξ => app g (app f ξ)) := by
    have := hN.zfc
    let g' : classSub N := ⟨g, hg⟩
    let f' : classSub N := ⟨f, hf⟩
    exact (hN.emb.map_lam (x := ⟨δ, hδN⟩) (F := fun ξ => app g' (app f' ξ))
      (F' := fun ξ => app g (app f ξ)) (fun w _ => (hN.emb.map_app g' _).trans
        (congrArg (app g) (hN.emb.map_app f' w))) (by prove_def) (by prove_def)) ▸
      Subtype.property _
  have h9 : IsFunc (lam δ fun ξ => app g (app f ξ)) δ (tc (upair x x)) :=
    (isFn_lam δ).isFunc fun ξ hξ => by rw [app_lam hξ]; exact h2.app_mem (h7.app_mem hξ)
  have h10 : ∀ z, z ∈ tc (upair x x) → ∃ ξ, ξ ∈ δ ∧ app (lam δ fun ξ => app g (app f ξ)) ξ = z :=
    fun z hz => by
      obtain ⟨β, hβ, rfl⟩ := h3 z hz
      obtain ⟨ξ, hξ, rfl⟩ := h8 β hβ
      exact ⟨ξ, hξ, app_lam hξ⟩
  obtain ⟨E, h11, h12, h13⟩ := hN.exists_code_of_surj hδN hNe (isTrans_tc _) h9 h10
  exact ⟨E, _, h11, h12, h13, h10 x hxt⟩

/-- If `N₀ ∩ H(δ) ⊆ N₁` and `δ⁺ = (δ⁺)^{N₀}`, then `N₀ ∩ H(δ⁺) ⊆ N₁`, by the `δ`-approximation property
of `N₁`. -/
theorem Hc_succ_subset {N₀ N₁ : V → Prop} (hδ : IsReg δ) (hω : omega ∈ δ) (hN₀ : IsInnerModel N₀)
    (hN₁ : IsInnerModel N₁) (ha₁ : HasApprox N₁ δ) (h : ∀ x, x ∈ Hc δ → N₀ x → N₁ x)
    (hs : cardSucc δ = cardSuccIn N₀ δ) : ∀ x, x ∈ Hc (cardSucc δ) → N₀ x → N₁ x := by
  intro x hx hNx
  obtain ⟨E, e, h1, h2, h3, α, hα, rfl⟩ := exists_code_card hN₀ hδ hω hs hx hNx
  have hδN := hN₁.ord _ hδ.1.1
  refine hN₁.coll_mem hδN (ha₁ E (fun w hw => hN₁.trans _ _ (hN₁.prod hδN hδN) (h2 w hw))
    fun s hs hsδ => ?_) h3 hα
  obtain ⟨σ, h4, h5, h6⟩ := exists_small_field hδ hω h2 hsδ
  obtain ⟨γ, hγ, h7⟩ := (hδ.smallCard hω).bounded h5 (F := fun a => a) (.var 0) h4
  have h8 : N₀ (E ∩ prod γ γ) := by
    have h9 := hN₀.ord _ (hδ.1.1.mem hγ)
    exact hN₀.inter h1 (hN₀.prod h9 h9)
  have h9 := ord_mem_Hc hδ.isCard (hδ.1.1.1 _ hω) hγ
  rw [inter_eq_of_subset_prod (Subset.trans h6 fun w hw => by
    obtain ⟨a, b, h2, h3, rfl⟩ := mem_prod.1 hw
    exact opair_mem_prod.2 ⟨h7 a h2, h7 b h3⟩)]
  exact hN₁.inter (h _ (rel_mem_Hc hδ hω h9 h9 fun w hw => (mem_inter.1 hw).2) h8) hs

/-- **Remark 6.14, the first part** (`rem:6.14(1)`). Let `N₀` and `N₁` be inner models with the
`δ`-cover and the `δ`-approximation property. If `N₀ ∩ H(δ) = N₁ ∩ H(δ)` and `δ⁺ = (δ⁺)^{N₀}` or
`δ⁺ = (δ⁺)^{N₁}`, then `N₀ = N₁`. -/
theorem remark6_14_1 {N₀ N₁ : V → Prop} (hδ : IsReg δ) (hω : omega ∈ δ) (hN₀ : IsInnerModel N₀)
    (hc₀ : HasCover N₀ δ) (ha₀ : HasApprox N₀ δ) (hN₁ : IsInnerModel N₁) (hc₁ : HasCover N₁ δ)
    (ha₁ : HasApprox N₁ δ) (h : ∀ x, x ∈ Hc δ → (N₀ x ↔ N₁ x))
    (hs : cardSucc δ = cardSuccIn N₀ δ ∨ cardSucc δ = cardSuccIn N₁ δ) : ∀ x, N₀ x ↔ N₁ x := by
  have hωδ : omega ⊆ δ := hδ.1.1.1 _ hω
  have key : ∀ {N₀ N₁ : V → Prop}, IsInnerModel N₀ → HasCover N₀ δ → HasApprox N₀ δ →
      IsInnerModel N₁ → HasCover N₁ δ → HasApprox N₁ δ → (∀ x, x ∈ Hc δ → (N₀ x ↔ N₁ x)) →
      cardSucc δ = cardSuccIn N₀ δ → ∀ x, N₀ x ↔ N₁ x := by
    intro N₀ N₁ hN₀ hc₀ ha₀ hN₁ hc₁ ha₁ h hs
    have h1 := Hc_succ_subset hδ hω hN₀ hN₁ ha₁ (fun x hx => (h x hx).1) hs
    have hδ' := cardSucc_spec (leC_of_subset hωδ)
    have hδs := mem_cardSucc_self hδ.1.1 hωδ
    have hωs : omega ⊆ cardSucc δ := fun z hz => hδ'.1.isOrd.trans (hωδ z hz) hδs
    -- `N₁` computes `δ⁺` correctly: `H(δ⁺) ∩ N₀ ⊆ N₁` contains an injection into `δ` for every `α < δ⁺`
    have hs' : cardSucc δ = cardSuccIn N₁ δ := by
      refine Subset.antisymm (fun α hα => ?_) (hN₁.cardSuccIn_spec hδ.isCard hωδ).2.2
      have hαH := ord_mem_Hc hδ'.1.1.isCard hωs hα
      rw [hs, mem_cardSuccIn hN₀ hωδ hδ.1.1] at hα
      obtain ⟨h2, f, hf, h3⟩ := hα
      exact (mem_cardSuccIn hN₁ hωδ hδ.1.1).2 ⟨h2, f, h1 f (rel_mem_Hc hδ'.1.1 (hδ'.1.isOrd.trans hω hδs) hαH
        (ord_mem_Hc hδ'.1.1.isCard hωs hδs) h3.1.1) hf, h3⟩
    exact theorem6_13 hδ hω hN₀ hc₀ ha₀ hN₁ hc₁ ha₁ fun x hx => ⟨h1 x hx,
      Hc_succ_subset hδ hω hN₁ hN₀ ha₀ (fun x hx => (h x hx).2) hs' x hx⟩
  rcases hs with hs | hs
  · exact key hN₀ hc₀ ha₀ hN₁ hc₁ ha₁ h hs
  · exact fun x => (key hN₁ hc₁ ha₁ hN₀ hc₀ ha₀ (fun x hx => (h x hx).symm) hs x).symm

/-- A relation of `N₀` on an ordinal `β < δ` belongs to `N₁`, if `P_δ(δ⁺) ∩ N₀ ⊆ N₁`: the function
`pairOrd β`, which belongs to both models, codes it by a set of ordinals. -/
theorem rel_mem_of_Pk {N₀ N₁ : V → Prop} (hδ : IsReg δ) (hω : omega ∈ δ) (hN₀ : IsInnerModel N₀)
    (hN₁ : IsInnerModel N₁) (h : ∀ x, x ∈ Pk δ (cardSucc δ) → N₀ x → N₁ x) {β F : V} (hβ : β ∈ δ)
    (hF : N₀ F) (hFβ : F ⊆ prod β β) : N₁ F := by
  have hβO := hδ.1.1.mem hβ
  have hW := isWellOn_pair hβO
  have hS := hδ.smallCard hω
  have hβs : SizeLt (prod β β) δ := hS.prod ⟨β, hβ, .refl β⟩ ⟨β, hβ, .refl β⟩
  have h2 : ∀ w, w ∈ prod β β → app (pairOrd β) w ∈ δ := fun w hw =>
    hδ.1.1.trans (hW.mem_ran_wrk.2 ⟨w, hw, rfl⟩) (hW.ran_wrk_mem hδ.isCard hβs)
  refine mem_of_repl_pairOrd hN₁ hβO hFβ ?_
  refine h _ (mem_Pk.2 ⟨fun z hz => ?_, SmallCard.repl (by prove_def) (SmallCard.subset hFβ hβs)⟩)
    (repl_pairOrd_mem hN₀ hβO hF)
  obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hz
  exact (cardSucc_spec (leC_of_subset (hδ.1.1.1 _ hω))).1.isOrd.trans (h2 w (hFβ w hw))
      (mem_cardSucc_self hδ.1.1 (hδ.1.1.1 _ hω))

/-- **Remark 6.14, the second part** (`rem:6.14(2)`). Let `N₀` and `N₁` be inner models with the
`δ`-cover and the `δ`-approximation property. If `P_δ(δ⁺) ∩ N₀ = P_δ(δ⁺) ∩ N₁`, then `N₀ = N₁`. -/
theorem remark6_14_2 {N₀ N₁ : V → Prop} (hδ : IsReg δ) (hω : omega ∈ δ) (hN₀ : IsInnerModel N₀)
    (hc₀ : HasCover N₀ δ) (ha₀ : HasApprox N₀ δ) (hN₁ : IsInnerModel N₁) (hc₁ : HasCover N₁ δ)
    (ha₁ : HasApprox N₁ δ) (h : ∀ x, x ∈ Pk δ (cardSucc δ) → (N₀ x ↔ N₁ x)) : ∀ x, N₀ x ↔ N₁ x := by
  have hS := hδ.smallCard hω
  have h1 := (cardSucc_spec (leC_of_subset (hδ.1.1.1 _ hω))).1
  have key : ∀ {N₀ N₁ : V → Prop}, IsInnerModel N₀ → IsInnerModel N₁ → HasCover N₁ δ →
      HasApprox N₁ δ → (∀ x, x ∈ Pk δ (cardSucc δ) → (N₀ x ↔ N₁ x)) →
      ∀ x, x ∈ Hc (cardSucc δ) → N₀ x → N₁ x := by
    intro N₀ N₁ hN₀ hN₁ hc₁ ha₁ h x hx hNx
    obtain ⟨θ, E, e, hθ, hE, -, h2, h3, ⟨α, hα, rfl⟩, h4⟩ := hN₀.exists_code hNx
    have hθ' := h4 _ h1.1.isCard (sizeLt_tc_of_mem_Hc h1.1.isCard hx)
    have hθN := hN₁.ord _ hθ
    refine hN₁.coll_mem hθN (ha₁ E (fun w hw => hN₁.trans _ _ (hN₁.prod hθN hθN) (h2 w hw))
      fun s hs hsδ => ?_) h3 hα
    obtain ⟨σ, h5, h6, h7⟩ := exists_small_field hδ hω h2 hsδ
    -- a cover `τ` of the field, which belongs to both models
    obtain ⟨τ, h8, h9, h10⟩ := hc₁ σ (fun y hy => hN₁.trans _ _ hθN (h5 y hy)) h6
    have hτ : N₁ (τ ∩ θ) := hN₁.inter h8 hθN
    have hτs : SizeLt (τ ∩ θ) δ := SmallCard.subset (fun y hy => (mem_inter.1 hy).1) h10
    have hτ₀ : N₀ (τ ∩ θ) := (h _ (mem_Pk.2 ⟨fun y hy =>
      h1.isOrd.trans (mem_inter.1 hy).2 hθ', hτs⟩)).2 hτ
    have hτO : ∀ a, a ∈ τ ∩ θ → IsOrd a := fun a ha => hθ.mem (mem_inter.1 ha).2
    have h11 : col (τ ∩ θ) (τ ∩ θ) ∈ δ := by
      refine ((isOrd_otp hτO).mem_or_subset hδ.1.1).resolve_right fun h12 => ?_
      refine hδ.isCard.sizeLt_iff.1 hτs ((leC_of_subset h12).trans ?_)
      rw [col_eq]
      exact (repl_leC _).trans (leC_of_subset fun x hx => (mem_inter.1 hx).1)
    have h12 := hN₁.relPull_mem hτ (rel_mem_of_Pk hδ hω hN₀ hN₁ (fun x hx => (h x hx).1) h11
      (hN₀.relCol_mem hτ₀ hE) fun w hw => by
        obtain ⟨a, b, h13, h14, -, rfl⟩ := mem_relCol.1 hw
        exact opair_mem_prod.2 ⟨col_mem_col h13 h13, col_mem_col h14 h14⟩)
    rw [relPull_relCol hτO] at h12
    rw [inter_eq_of_subset_prod (Subset.trans h7 fun w hw => by
      obtain ⟨a, b, h13, h14, rfl⟩ := mem_prod.1 hw
      exact opair_mem_prod.2 ⟨mem_inter.2 ⟨h9 a h13, h5 a h13⟩, mem_inter.2 ⟨h9 b h14, h5 b h14⟩⟩)]
    exact hN₁.inter h12 hs
  exact theorem6_13 hδ hω hN₀ hc₀ ha₀ hN₁ hc₁ ha₁ fun x hx => ⟨key hN₀ hN₁ hc₁ ha₁ h x hx,
    key hN₁ hN₀ hc₀ ha₀ (fun x hx => (h x hx).symm) x hx⟩

end Woodin2019
