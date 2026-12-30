module

public import Woodin2019.Basic.Cardinals
public import Woodin2019.Basic.InnerModels

/-!
# The cover and approximation properties

Section 6 of the notes, from Remark 6.2 to Theorem 6.11: the properties at `ω`, the weak cover property,
the lemma of Hamkins and Reitz, and the cardinals of `V` in an inner model with the `δ`-cover and the
`δ`-approximation property.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop} {δ : V}

section Def

variable {n : ℕ} (hN : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c))

include hN

theorem DP.hasCover {f : (Fin n → V) → V} (hf : DT f) : DP fun c => HasCover N (f c) := by
  unfold HasCover; prove_def

theorem DP.hasApprox {f : (Fin n → V) → V} (hf : DT f) : DP fun c => HasApprox N (f c) := by
  unfold HasApprox; prove_def

theorem DP.hasWeakCover {f : (Fin n → V) → V} (hf : DT f) : DP fun c => HasWeakCover N (f c) := by
  unfold HasWeakCover; prove_def

end Def

/-- A finite set of elements of an inner model belongs to the inner model. -/
theorem mem_of_finite (hN : IsInnerModel N) {σ : V} (hσ : ∀ x, x ∈ σ → N x) (hs : SizeLt σ omega) :
    N σ := by
  obtain ⟨M, hM, h⟩ := hN.exists_superset hσ
  exact hN.trans _ _ (hN.fins hM) (fins_mono h _ (mem_fins_of_sizeLt hs))

/-- **Remark 6.2** (`rem:6.2(1)`). Every inner model has the `ω`-cover property. -/
theorem remark6_2_1 (hN : IsInnerModel N) : HasCover N omega := by
  exact fun σ hσ hs => ⟨σ, mem_of_finite hN hσ hs, Subset.refl _, hs⟩

/-- **Remark 6.2** (`rem:6.2(2)`). An inner model `N` has the `ω`-approximation property if and only if
`N = V`. -/
theorem remark6_2_2 (hN : IsInnerModel N) : HasApprox N omega ↔ ∀ x, N x := by
  refine ⟨fun h x => ?_, fun h X _ _ => h X⟩
  refine mem_induction (P := N) hN.definable (fun x ih => h x ih fun τ _ hs => ?_) x
  exact mem_of_finite hN (fun y hy => ih y (mem_inter.1 hy).1)
    (.mono (leC_of_subset fun y hy => (mem_inter.1 hy).2) hs)

/-- The weak `δ`-cover property is the `δ⁺`-cover property, for an infinite cardinal `δ` (`txt:6.6-pre`). -/
theorem text6_6_weakCover (hN : IsInnerModel N) (hδ : IsCard δ) (hω : omega ⊆ δ) :
    HasWeakCover N δ ↔ HasCover N (cardSucc δ) := by
  have h1 := cardSucc_spec (leC_of_subset hω)
  have h2 : ∀ s : V, SizeLt s (cardSucc δ) ↔ s ≼ᶜ δ := fun s =>
    ⟨fun ⟨α, hα, h⟩ => h.trans ((h1.2 α).1 hα).2, fun h => ⟨δ, mem_cardSucc_self hδ.1 hω, h⟩⟩
  constructor
  · intro h σ hσ hs
    obtain ⟨τ, h3, h4, h5, -⟩ := h (σ ∪ δ) (fun x hx => (mem_union.1 hx).elim (hσ x)
      fun hx => hN.ord _ (hδ.1.mem hx)) (union_leC_card (leC_of_subset hω) ((h2 σ).1 hs) (.refl δ))
      (leC_of_subset fun z hz => mem_union.2 (.inr hz))
    exact ⟨τ, h3, fun x hx => h4 x (mem_union.2 (.inl hx)), (h2 τ).2 h5⟩
  · intro h σ hσ hs hs'
    obtain ⟨τ, h3, h4, h5⟩ := h σ hσ ((h2 σ).2 hs)
    exact ⟨τ, h3, h4, (h2 τ).1 h5, hs'.trans (leC_of_subset h4)⟩

/-- **Lemma 6.7** (`lem:6.7(1)`; Hamkins and Reitz). The `δ`-approximation property implies the
`κ`-approximation property for all regular cardinals `κ > δ`. -/
theorem lemma6_7_1 (h : HasApprox N δ) {κ : V} (hκ : IsReg κ) (hδκ : δ ∈ κ) : HasApprox N κ :=
  fun X hX hτ => h X hX fun τ hN ⟨α, hα, h1⟩ => hτ τ hN ⟨α, hκ.1.1.trans hα hδκ, h1⟩

/-- If every set of elements of `N` of size less than `δ` has a cover, and the weak `μ`-cover property
holds for the cardinals `μ` with `δ ≤ μ < κ`, then every set of elements of `N` of size less than `κ` has
a cover of size less than `κ`. -/
theorem exists_cover_of_lt (hc : HasCover N δ) {κ : V} (hδ : IsCard δ) (hκ : IsCard κ) (hδκ : δ ⊆ κ)
    (hmin : ∀ μ, μ ∈ κ → IsCard μ → δ ⊆ μ → HasWeakCover N μ) {s : V} (hs : ∀ x, x ∈ s → N x)
    (hsκ : SizeLt s κ) : ∃ τ, N τ ∧ s ⊆ τ ∧ SizeLt τ κ := by
  by_cases h : SizeLt s δ
  · obtain ⟨τ, h1, h2, α, hα, h3⟩ := hc s hs h
    exact ⟨τ, h1, h2, α, hδκ _ hα, h3⟩
  · have h1 : δ ≼ᶜ s := by_contra fun h1 => h (hδ.sizeLt_iff.2 h1)
    have h2 : crd s ∈ κ := (crd_mem_iff hκ).2 hsκ
    have h3 : δ ⊆ crd s := ((isCard_crd s).1.mem_or_subset hδ.1).resolve_left fun h3 =>
      h ((crd_mem_iff hδ).1 h3)
    obtain ⟨τ, h4, h5, h6, -⟩ := hmin _ h2 (isCard_crd s) h3 s hs (leC_crd s) (crd_leC s)
    exact ⟨τ, h4, h5, _, h2, h6⟩

/-- **Lemma 6.7** (`lem:6.7(2)`; Hamkins and Reitz). An inner model with the `δ`-approximation and the
`δ`-cover property has the weak `κ`-cover property for all cardinals `κ ≥ δ`. -/
theorem lemma6_7_2 (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (ha : HasApprox N δ)
    (hc : HasCover N δ) {κ : V} (hκ : IsCard κ) (hδκ : δ ⊆ κ) : HasWeakCover N κ := by
  have hNd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  have hWd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => HasWeakCover N (f c) :=
    fun hf => DP.hasWeakCover hNd hf
  by_contra hcon
  -- the least counterexample
  obtain ⟨κ₀, hκ₀O, ⟨hκ₀, hδκ₀, hfail⟩, hmin⟩ := hκ.1.exists_least
    (P := fun κ => IsCard κ ∧ δ ⊆ κ ∧ ¬ HasWeakCover N κ) ⟨hκ, hδκ, hcon⟩
  replace hmin : ∀ μ, μ ∈ κ₀ → IsCard μ → δ ⊆ μ → HasWeakCover N μ := fun μ h1 h2 h3 =>
    by_contra fun h4 => hmin μ h1 ⟨h2, h3, h4⟩
  have hωκ₀ : omega ∈ κ₀ := hδκ₀ _ hω
  have hL := hκ₀.isLim (hκ₀O.1 _ hωκ₀)
  refine hfail fun σ hσN hσ1 hσ2 => ?_
  -- the pieces `σ_α` of `σ`
  obtain ⟨M, hM, hσM⟩ := hN.exists_superset hσN
  obtain ⟨i, hi, hinj⟩ := hσ1
  obtain ⟨f, hf, hcf⟩ := exists_isCofFn hκ₀O
  let S : V → V := fun α => sep σ fun x => app i x ∈ app f α
  have hS : ∀ α x, x ∈ S α ↔ x ∈ σ ∧ app i x ∈ app f α := fun α x => mem_sep
  have hSd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => S (f c) := fun hf => by
    change DT fun c => sep _ _; prove_def
  have hSs : ∀ α, α ∈ cof κ₀ → SizeLt (S α) κ₀ := fun α hα => ⟨app f α, hf.app_mem hα,
    leC_of (F := app i) (fun x hx => ((hS α x).1 hx).2) fun x y hx hy =>
      hinj x y ((hS α x).1 hx).1 ((hS α y).1 hy).1⟩
  -- covers inside `M`
  obtain ⟨C, hC, hC'⟩ := exists_fn (R := fun s τ => N τ ∧ s ⊆ τ ∧ SizeLt τ κ₀ ∧ τ ⊆ M)
    (sep (power M) fun s => SizeLt s κ₀) fun s hs => by
      obtain ⟨h1, h2⟩ := (mem_sep).1 hs
      rw [mem_power] at h1
      obtain ⟨τ, h3, h4, h5⟩ := exists_cover_of_lt hc hδ.isCard hκ₀ hδκ₀ hmin
        (fun x hx => hN.trans _ _ hM (h1 x hx)) h2
      exact ⟨τ ∩ M, hN.inter h3 hM, fun x hx => mem_inter.2 ⟨h4 x hx, h1 x hx⟩,
        .mono (leC_of_subset fun x hx => (mem_inter.1 hx).1) h5, fun x hx => (mem_inter.1 hx).2⟩
  -- the increasing sequence `τ_α` of covers
  let T : V → V := recV fun α g => app C (S α ∪ bigU α (app g))
  have hTd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => T (f c) := fun hf => by
    change DT fun c => recV _ _; prove_def
  have hT : ∀ α, T α = app C (S α ∪ bigU α T) := fun α => by
    change recV _ α = _
    rw [recV_eq]
    congr 2
    exact bigU_congr fun β hβ => app_lam hβ
  have hcO := isOrd_cof κ₀
  have key : ∀ α, IsOrd α → α ∈ cof κ₀ → (N (T α) ∧ SizeLt (T α) κ₀ ∧ T α ⊆ M) ∧ S α ⊆ T α ∧
      ∀ β, β ∈ α → T β ⊆ T α := by
    intro α hα
    refine IsOrd.induction (P := fun α => α ∈ cof κ₀ → (N (T α) ∧ SizeLt (T α) κ₀ ∧ T α ⊆ M) ∧
      S α ⊆ T α ∧ ∀ β, β ∈ α → T β ⊆ T α) (fun α hα ih hακ => ?_) hα
    have h1 : S α ∪ bigU α T ∈ sep (power M) fun s => SizeLt s κ₀ := by
      refine (mem_sep).2 ⟨mem_power.2 fun x hx => ?_, ?_⟩
      · rcases mem_union.1 hx with hx | hx
        · exact hσM _ ((hS α x).1 hx).1
        · obtain ⟨β, hβ, hx⟩ := (mem_bigU).1 hx
          exact (ih β hβ (hcO.trans hβ hακ)).1.2.2 x hx
      · exact sizeLt_union hκ₀ hωκ₀ (hSs α hακ) (sizeLt_bigU hκ₀ hωκ₀ ⟨α, hακ, .refl α⟩
          (hTd (.var 0)) fun β hβ => (ih β hβ (hcO.trans hβ hακ)).1.2.1)
    have h2 := hC' _ h1
    rw [← hT] at h2
    exact ⟨⟨h2.1, h2.2.2⟩, fun x hx => h2.2.1 x (mem_union.2 (.inl hx)),
      fun β hβ x hx => h2.2.1 x (mem_union.2 (.inr ((mem_bigU).2 ⟨β, hβ, hx⟩)))⟩
  replace key := fun α hα => key α (hcO.mem hα) hα
  have hωle : omega ≼ᶜ κ₀ := leC_of_subset (hκ₀O.1 _ hωκ₀)
  have hσT : ∀ x, x ∈ σ → ∃ α, α ∈ cof κ₀ ∧ x ∈ T α := fun x hx => by
    obtain ⟨α, hα, h1⟩ := hcf _ (hL.2.2 _ (hi.app_mem hx))
    exact ⟨α, hα, (key α hα).2.1 _ ((hS α x).2 ⟨hx, h1 _ (mem_succ.2 (.inr rfl))⟩)⟩
  have hle : ∀ τ : V, SizeLt τ κ₀ → τ ≼ᶜ κ₀ := fun τ ⟨α, hα, h⟩ =>
    h.trans (leC_of_subset (hκ₀O.1 _ hα))
  rcases hcO.mem_or_subset hδ.1.1 with hcase | hcase
  · -- `κ = cof κ₀ < δ`: a cover of the sequence of covers
    obtain ⟨X, hX, hTX, hXs⟩ := hc (repl (cof κ₀) T) (fun x hx => by
      obtain ⟨α, hα, rfl⟩ := (mem_repl).1 hx; exact (key α hα).1.1) ⟨_, hcase, repl_leC _⟩
    have hY := hN.sUnion (hN.sep_sizeLt_mem hX hκ₀)
    refine ⟨_, hY, ?_⟩
    have h1 : σ ⊆ sUnion (sep X fun z => SizeLt z κ₀) := fun x hx => by
      obtain ⟨α, hα, h1⟩ := hσT x hx
      exact mem_sUnion.2 ⟨T α, (mem_sep).2 ⟨hTX _ (mem_repl_of_mem hα), (key α hα).1.2.1⟩, h1⟩
    refine ⟨h1, ?_, hσ2.trans (leC_of_subset h1)⟩
    refine LeC.trans (leC_of_subset fun z hz => ?_) (bigU_leC_card hωle
      (a := sep X fun z => SizeLt z κ₀) ?_ (F := fun z => z) (.var 0) fun z hz =>
        hle z ((mem_sep).1 hz).2)
    · obtain ⟨y, hy, h2⟩ := mem_sUnion.1 hz
      exact (mem_bigU).2 ⟨y, hy, h2⟩
    · obtain ⟨α, hα, h2⟩ := hXs
      exact ((leC_of_subset fun z hz => ((mem_sep).1 hz).1).trans h2).trans
        (leC_of_subset (hκ₀O.1 _ (hδκ₀ _ hα)))
  · -- `δ ≤ κ = cof κ₀`: the union of the covers belongs to `N` by approximation
    have h1 : σ ⊆ bigU (cof κ₀) T := fun x hx => (mem_bigU).2 (hσT x hx)
    refine ⟨bigU (cof κ₀) T, ha _ (fun x hx => ?_) fun X hX hXs => ?_, h1, ?_,
      hσ2.trans (leC_of_subset h1)⟩
    · obtain ⟨α, hα, h2⟩ := (mem_bigU).1 hx
      exact hN.trans _ _ (key α hα).1.1 h2
    · -- the part of the union in the small set `X` is contained in one of the covers
      have hreg := isReg_cof hL
      obtain ⟨g, hg, hg'⟩ := exists_fn (R := fun x α => α ∈ cof κ₀ ∧ x ∈ T α)
        (bigU (cof κ₀) T ∩ X) fun x hx => (mem_bigU).1 (mem_inter.1 hx).1
      have h2 : SizeLt (bigU (cof κ₀) T ∩ X) (cof κ₀) := by
        obtain ⟨α, hα, h3⟩ := hXs
        exact ⟨α, hcase _ hα, (leC_of_subset fun z hz => (mem_inter.1 hz).2).trans h3⟩
      have hωc : omega ∈ cof κ₀ := hcase _ hω
      obtain ⟨β, hβ, h3⟩ := (hreg.smallCard hωc).bounded h2 (F := app g) (by prove_def)
        fun x hx => (hg' x hx).1
      have h4 : bigU (cof κ₀) T ∩ X = T β ∩ X := SetModel.ext fun x => by
        rw [mem_inter, mem_inter]
        refine and_congr_left fun hxX => ⟨fun hx => ?_, fun hx => (mem_bigU).2 ⟨β, hβ, hx⟩⟩
        have h5 := mem_inter.2 ⟨hx, hxX⟩
        exact (key β hβ).2.2 _ (h3 x h5) _ (hg' x h5).2
      rw [h4]
      exact hN.inter (key β hβ).1.1 hX
    · exact bigU_leC_card hωle (leC_of_subset (cof_subset hκ₀O)) (hTd (.var 0)) fun α hα =>
        hle _ (key α hα).1.2.1

/-- **Lemma 6.7** (`lem:6.7(3)`; Hamkins and Reitz). An inner model with the `δ`-approximation and the
`δ`-cover property has the `κ`-cover property for all regular cardinals `κ ≥ δ`. -/
theorem lemma6_7_3 (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (ha : HasApprox N δ)
    (hc : HasCover N δ) {κ : V} (hκ : IsReg κ) (hδκ : δ ⊆ κ) : HasCover N κ := fun _ hσ hs =>
  exists_cover_of_lt hc hδ.isCard hκ.isCard hδκ (fun _ _ h1 h2 => lemma6_7_2 hN hδ hω ha hc h1 h2) hσ hs

/-- An unbounded subset `σ` of a regular cardinal `l ≥ δ` of `N` has at least the size of `l`, if `N` has
the `δ`-cover and the `δ`-approximation property: a cover of `σ` in `N` of the size of `σ` is unbounded
in `l`. -/
theorem leC_of_unbounded_regIn (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ)
    (ha : HasApprox N δ) (hc : HasCover N δ) {l σ : V} (hl : IsRegIn N l) (hδl : δ ⊆ l) (hσ : σ ⊆ l)
    (h : ∀ β, β ∈ l → ∃ γ, γ ∈ σ ∧ β ⊆ γ) : l ≼ᶜ σ := by
  have hlN := hN.ord _ hl.1.1
  have hσN : ∀ x, x ∈ σ → N x := fun x hx => hN.trans _ _ hlN (hσ x hx)
  -- a set of `N` that covers `σ` is at least as large as `l`
  have key : ∀ τ, N τ → σ ⊆ τ → l ≼ᶜ τ := fun τ hτ hστ =>
    (hN.leC_of_unbounded hl (hN.inter hτ hlN) (fun x hx => (mem_inter.1 hx).2) fun β hβ => by
      obtain ⟨γ, hγ, h1⟩ := h β hβ
      exact ⟨γ, mem_inter.2 ⟨hστ γ hγ, hσ γ hγ⟩, h1⟩).trans
      (leC_of_subset fun x hx => (mem_inter.1 hx).1)
  by_cases hs : SizeLt σ δ
  · obtain ⟨τ, h1, h2, h3⟩ := hc σ hσN hs
    exact ((hδ.isCard.sizeLt_iff.1 h3) ((leC_of_subset hδl).trans (key τ h1 h2))).elim
  · have h1 : δ ⊆ crd σ := ((isCard_crd σ).1.mem_or_subset hδ.1.1).resolve_left fun h1 =>
      hs ((crd_mem_iff hδ.isCard).1 h1)
    obtain ⟨τ, h2, h3, h4, -⟩ := lemma6_7_2 hN hδ hω ha hc (isCard_crd σ) h1 σ hσN (leC_crd σ)
      (crd_leC σ)
    exact ((key τ h2 h3).trans h4).trans (crd_leC σ)

/-- **Theorem 6.8** (`thm:6.8`). Let `N` be an inner model with the `δ`-cover and the `δ`-approximation
property, and `γ > δ` a singular cardinal. Then `γ` is a singular cardinal in `N` and `γ⁺ = (γ⁺)^N`. -/
theorem theorem6_8 (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ)
    (ha : HasApprox N δ) {γ : V} (hγ : IsSing γ) (hδγ : δ ∈ γ) :
    (IsCardIn N γ ∧ ¬ IsRegIn N γ) ∧ cardSucc γ = cardSuccIn N γ := by
  have hγO := hγ.1.1
  have hγs := cardSucc_spec (leC_of_subset hγ.2.1)
  -- a regular cardinal `l ≥ γ` of `N` has no unbounded subset of size less than `γ`
  have key : ∀ l σ, IsRegIn N l → γ ⊆ l → σ ⊆ l → SizeLt σ γ →
      ¬ ∀ β, β ∈ l → ∃ η, η ∈ σ ∧ β ⊆ η := fun l σ hl hγl hσ hs h =>
    (hγ.1.sizeLt_iff.1 hs) ((leC_of_subset hγl).trans
      (leC_of_unbounded_regIn hN hδ hω ha hc hl (Subset.trans (hγO.1 _ hδγ) hγl) hσ h))
  refine ⟨⟨hγ.1.isCardIn, fun hreg => ?_⟩, ?_⟩
  · obtain ⟨σ, h1, h2, h3⟩ := exists_small_cofinal hγ hγO (.refl γ)
    exact key γ σ hreg (Subset.refl _) h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := hN.cardSuccIn_spec hγ.1 hγ.2.1
    refine Subset.antisymm ?_ h3
    refine (h1.1.1.mem_or_subset hγs.1.isOrd).resolve_left fun h4 => ?_
    obtain ⟨σ, h5, h6, h7⟩ := exists_small_cofinal hγ h1.1.1 ((hγs.2 _).1 h4).2
    exact key _ σ h1 (h1.1.1.1 _ h2) h5 h6 h7

/-- The cofinality of a regular cardinal `l ≥ δ` of `N` is its size: a cofinal set has at least the size
of `l`. -/
theorem cof_eq_crd_of_regIn (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ)
    (ha : HasApprox N δ) {l : V} (hl : IsRegIn N l) (hδl : δ ⊆ l) : cof l = crd l := by
  obtain ⟨f, hf, hcf⟩ := exists_isCofFn hl.1.1
  refine (crd_eq (isReg_cof hl.1).isCard ?_ (leC_of_subset (cof_subset hl.1.1))).symm
  refine (leC_of_unbounded_regIn hN hδ hω ha hc hl hδl (σ := repl (cof l) (app f)) (fun x hx => ?_)
    fun β hβ => ?_).trans (repl_leC _)
  · obtain ⟨ξ, hξ, rfl⟩ := (mem_repl).1 hx; exact hf.app_mem hξ
  · obtain ⟨ξ, hξ, h⟩ := hcf β hβ
    exact ⟨_, mem_repl_of_mem hξ, h⟩

/-- **Theorem 6.11** (`thm:6.11`). Let `N` be an inner model with the `δ`-cover and the `δ`-approximation
property, and `l ≥ δ` a regular cardinal of `N`. Then `(cof l)^V = |l|^V`. -/
theorem theorem6_11 (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ)
    (ha : HasApprox N δ) {l : V} (hl : IsRegIn N l) (hδl : δ ⊆ l) : cof l = crd l :=
  cof_eq_crd_of_regIn hN hδ hω hc ha hl hδl

/-- **Theorem 6.9** (`thm:6.9`). Let `N` be an inner model with the `δ`-cover and the `δ`-approximation
property, and `γ ≥ δ` a regular cardinal with `γ⁺ ≠ (γ⁺)^N`. Then `cof((γ⁺)^N) = γ`. -/
theorem theorem6_9 (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ)
    (ha : HasApprox N δ) {γ : V} (hγ : IsReg γ) (hδγ : δ ⊆ γ) (hne : cardSucc γ ≠ cardSuccIn N γ) :
    cof (cardSuccIn N γ) = γ := by
  have hωγ : omega ⊆ γ := hγ.1.1.1 _ (hδγ _ hω)
  obtain ⟨h1, h2, h3⟩ := hN.cardSuccIn_spec hγ.isCard hωγ
  have hγs := cardSucc_spec (leC_of_subset hωγ)
  have h4 : cardSuccIn N γ ∈ cardSucc γ := (h1.1.1.mem_or_subset hγs.1.isOrd).resolve_right
    fun h => hne (Subset.antisymm h h3)
  have h5 := h1.1.1.1 _ h2
  rw [cof_eq_crd_of_regIn hN hδ hω hc ha h1 (Subset.trans hδγ h5)]
  exact crd_eq hγ.isCard ((hγs.2 _).1 h4).2 (leC_of_subset h5)

/-- **Remark 6.10** (`rem:6.10`). Theorems 6.8 and 6.9 follow from the conclusion of Theorem 6.11. -/
theorem remark6_10 (hN : IsInnerModel N) (hω : omega ∈ δ)
    (h : ∀ l, IsRegIn N l → δ ⊆ l → cof l = crd l) :
    (∀ γ, IsSing γ → δ ∈ γ → (IsCardIn N γ ∧ ¬ IsRegIn N γ) ∧ cardSucc γ = cardSuccIn N γ) ∧
    ∀ γ, IsReg γ → δ ⊆ γ → cardSucc γ ≠ cardSuccIn N γ → cof (cardSuccIn N γ) = γ := by
  have hcrd : ∀ γ l : V, IsCard γ → omega ⊆ γ → γ ∈ l → l ∈ cardSucc γ → crd l = γ :=
    fun γ l hγ hωγ h1 h2 => by
      have h3 := ((cardSucc_spec (leC_of_subset hωγ)).2 l).1 h2
      exact crd_eq hγ h3.2 (leC_of_subset (h3.1.1 _ h1))
  constructor
  · intro γ hγ hδγ
    have hsub := hγ.1.1.1 _ hδγ
    refine ⟨⟨hγ.1.isCardIn, fun hreg => hγ.2.2 ?_⟩, ?_⟩
    · have h1 := h γ hreg hsub
      rw [crd_eq hγ.1 (.refl γ) (.refl γ)] at h1
      exact h1 ▸ isReg_cof hreg.1
    · obtain ⟨h1, h2, h3⟩ := hN.cardSuccIn_spec hγ.1 hγ.2.1
      refine Subset.antisymm ?_ h3
      refine (h1.1.1.mem_or_subset (cardSucc_spec (leC_of_subset hγ.2.1)).1.isOrd).resolve_left
        fun h4 => hγ.2.2 ?_
      have h5 := h _ h1 (Subset.trans hsub (h1.1.1.1 _ h2))
      rw [hcrd γ _ hγ.1 hγ.2.1 h2 h4] at h5
      exact h5 ▸ isReg_cof h1.1
  · intro γ hγ hδγ hne
    have hωγ : omega ⊆ γ := hγ.1.1.1 _ (hδγ _ hω)
    obtain ⟨h1, h2, h3⟩ := hN.cardSuccIn_spec hγ.isCard hωγ
    have h4 : cardSuccIn N γ ∈ cardSucc γ := (h1.1.1.mem_or_subset
      (cardSucc_spec (leC_of_subset hωγ)).1.isOrd).resolve_right
      fun h => hne (Subset.antisymm h h3)
    rw [h _ h1 (Subset.trans hδγ (h1.1.1.1 _ h2)), hcrd γ _ hγ.isCard hωγ h2 h4]

end Woodin2019
