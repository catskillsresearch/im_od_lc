module

public import ImOdLc.Berkeley.Lemmas
public import Woodin2019.Basic.Cardinals

/-!
# Proposition 3.13

If `λ` is a singular limit of extendibles and `N` has the `λ`-cover property, then
`λ` is singular in `N`. If moreover `(λ⁺)^N` is regular in `N`, then `(λ⁺)^N = λ⁺`.
The regularity hypothesis is Woodin's Theorem 227, cited by the paper at this step.
The argument uses the cover property and the order type of a set of ordinals, and
does not use choice in `N`.
-/

@[expose] public section

set_option maxHeartbeats 800000

open FirstOrder FirstOrder.Language

namespace ImOdLc.Berkeley

open SetModel Woodin2019

universe u

variable {V : Type u} [L.Structure V]

/-! ## Injections that belong to `N` -/

/-- The identity function on an ordinal of `N` belongs to `N`. -/
theorem IsZFInner.id_mem [IsZF V] {N : V → Prop} (hN : IsZFInner N) {μ : V}
    (hμ : IsOrd μ) : N (SetModel.lam μ fun ξ => ξ) := by
  have := hN.zf
  let μN : classSub N := ⟨μ, hN.ord _ hμ⟩
  have hmap : hN.emb (SetModel.lam μN fun ξ => ξ) = SetModel.lam μ fun ξ => ξ :=
    hN.emb.map_lam (x := μN) (F := fun ξ => ξ) (F' := fun ξ => ξ) fun _ _ => rfl
  exact hmap ▸ (SetModel.lam μN fun ξ => ξ : classSub N).property

/-- An ordinal contained in `θ` injects into `θ` by a function of `N`. -/
theorem IsZFInner.inj_of_subset [IsZF V] {N : V → Prop} (hN : IsZFInner N) {μ θ : V}
    (hμ : IsOrd μ) (hsub : μ ⊆ θ) : ∃ f, N f ∧ IsInj f μ θ :=
  ⟨SetModel.lam μ fun ξ => ξ, hN.id_mem hμ,
    (isFn_lam _).isFunc fun ξ hξ => by rw [app_lam hξ]; exact hsub ξ hξ,
    fun a b ha hb h => by rwa [app_lam ha, app_lam hb] at h⟩

/-- No function of `N` injects `μ` into `θ`. -/
def noInjN [IsZF V] (N : V → Prop) (θ μ : V) : Prop :=
  ¬ ∃ f, N f ∧ IsInj f μ θ

theorem succN_eq_lst [IsZF V] (N : V → Prop) (θ : V) :
    succN N θ = lst (noInjN N θ) :=
  rfl

theorem exists_noInjN [IsZF V] (N : V → Prop) (θ : V) :
    ∃ κ, IsOrd κ ∧ noInjN N θ κ := by
  obtain ⟨κ, hκ, hchar⟩ := exists_hartogs θ
  refine ⟨κ, hκ.1, ?_⟩
  intro h
  obtain ⟨f, _, hf⟩ := h
  exact mem_irrefl κ ((hchar κ).2 ⟨hκ.1, ⟨f, hf⟩⟩)

theorem lst_noInjN [IsZF V] {N : V → Prop} (hNd : DP fun c : Fin 1 → V => N (c 0)) {θ : V} :
    IsOrd (succN N θ) ∧ noInjN N θ (succN N θ) ∧
      ∀ γ, γ ∈ succN N θ → ¬ noInjN N θ γ := by
  obtain ⟨κ, hκ, hno⟩ := exists_noInjN N θ
  have hDP : DP fun c : Fin 1 → V => noInjN N θ (c 0) := by
    have h1 := hNd
    have h2 : DP fun c : Fin 2 → V => N (c (Fin.last 1)) := DP.comp₁ h1 (.var 1)
    unfold noInjN IsInj IsFunc
    prove_def
  simpa [succN_eq_lst] using lst_spec (P := noInjN N θ) hκ hno hDP

/-- Every ordinal strictly below `succN N θ` injects into `θ` by a function of `N`. -/
theorem inj_of_mem_succN [IsZF V] {N : V → Prop} (hN : IsZFInner N) {θ α : V}
    (hα : α ∈ succN N θ) : ∃ f, N f ∧ IsInj f α θ := by
  have h := (lst_noInjN hN.definable (θ := θ)).2.2 α hα
  unfold noInjN at h
  exact not_not.1 h

theorem mem_succN [IsZF V] {N : V → Prop} (hN : IsZFInner N) {θ : V}
    (hθ : IsOrd θ) : θ ∈ succN N θ := by
  obtain ⟨hsucc, hno, _⟩ := lst_noInjN hN.definable (θ := θ)
  have hsub : ¬ succN N θ ⊆ θ := fun hsub => by
    rcases (hsucc.subset_iff hθ).1 hsub with hlt | heq
    · exact hno (hN.inj_of_subset hsucc (hθ.1 (succN N θ) hlt))
    · rw [heq] at hno
      exact hno (hN.inj_of_subset hθ (Subset.refl _))
  exact (hθ.mem_or_subset hsucc).resolve_right hsub

/-- `(θ⁺)^N` is contained in `θ⁺`. -/
theorem succN_subset_cardSucc [IsZFC V] {N : V → Prop} (hN : IsZFInner N) {θ : V}
    (_hθ : IsCard θ) (hω : omega ⊆ θ) : succN N θ ⊆ cardSucc θ := by
  intro α hα
  have hαO : IsOrd α := (lst_noInjN hN.definable (θ := θ)).1.mem hα
  obtain ⟨f, _, hf⟩ := inj_of_mem_succN hN hα
  exact ((cardSucc_spec (leC_of_subset hω)).2 α).2 ⟨hαO, f, hf⟩

/-! ## Order types of sets of ordinals -/

/-- A set of ordinals is enumerated by its order type. -/
theorem exists_otp_enum [IsZF V] {A : V} (hA : ∀ a, a ∈ A → IsOrd a) :
    ∃ g, IsInj g (col A A) A ∧ ∀ b, b ∈ A → ∃ ξ, ξ ∈ col A A ∧ app g ξ = b := by
  have hExt := isExt_of_isOrd hA
  obtain ⟨g, hg, hg'⟩ := exists_fn_of_unique
    (R := fun ξ a => a ∈ A ∧ col A a = ξ) (col A A)
    (fun ξ hξ => by
      obtain ⟨a, ha, _, heq⟩ := mem_col.1 hξ
      exact ⟨a, ha, heq.symm⟩)
    (fun _ _ a b ha hb => hExt.col_inj ha.1 hb.1 (ha.2.trans hb.2.symm))
    (by prove_def)
  refine ⟨g, ⟨hg.isFunc fun ξ hξ => (hg' ξ hξ).1, fun ξ η hξ hη he => ?_⟩, fun b hb => ?_⟩
  · exact ((hg' ξ hξ).2.symm.trans (congrArg (col A) he)).trans (hg' η hη).2
  · refine ⟨col A b, col_mem_col hb hb, ?_⟩
    have huniq := hg' (col A b) (col_mem_col hb hb)
    exact hExt.col_inj huniq.1 hb huniq.2

/-- The enumeration of a set of ordinals in `N` belongs to `N`. -/
theorem IsZFInner.otp_enum_mem [IsZF V] {N : V → Prop} (hN : IsZFInner N) {A : V}
    (hAN : N A) (hA : ∀ a, a ∈ A → IsOrd a) :
    ∃ g, N g ∧ IsInj g (col A A) A ∧ ∀ b, b ∈ A → ∃ ξ, ξ ∈ col A A ∧ app g ξ = b := by
  have := hN.zf
  let AN : classSub N := ⟨A, hAN⟩
  have hA' : ∀ a : classSub N, a ∈ AN → IsOrd a := fun a ha =>
    hN.emb.isOrd_iff.1 (hA (a : V) (coe_mem_coe.2 ha))
  obtain ⟨g, hg, hsurj⟩ := exists_otp_enum hA'
  have he : hN.emb (col AN AN) = col A A := by
    simpa using hN.emb.map_col AN AN
  have hinj : IsInj (g : V) (col A A) A := by
    have h := (hN.emb.isInj_iff (f := g) (x := col AN AN) (y := AN)).2 hg
    rw [he] at h
    exact h
  refine ⟨g, g.property, hinj, fun b hb => ?_⟩
  let bN : classSub N := ⟨b, hN.trans _ _ hAN hb⟩
  have hbN : bN ∈ AN := coe_mem_coe.1 hb
  obtain ⟨ξ, hξ, happ⟩ := hsurj bN hbN
  refine ⟨ξ, ?_, ?_⟩
  · have hξ' : hN.emb ξ ∈ hN.emb (col AN AN) := coe_mem_coe.2 hξ
    -- `hξ : ξ ∈ col AN AN`, so the coercion is membership in `V`.
    rw [he] at hξ'
    exact hξ'
  · have h := congrArg hN.emb happ
    rw [hN.emb.map_app] at h
    exact h

/-- The order type of a set of ordinals of size less than a cardinal `θ` is an element of `θ`. -/
theorem otp_mem_of_sizeLt [IsZF V] {A θ : V} (hA : ∀ a, a ∈ A → IsOrd a)
    (hθ : IsCard θ) (hs : SizeLt A θ) : col A A ∈ θ := by
  obtain ⟨g, hg, _⟩ := exists_otp_enum hA
  have hle : col A A ≼ᶜ A := ⟨g, hg⟩
  obtain ⟨α, hα, hAα⟩ := hs
  have hleα : col A A ≼ᶜ α := hle.trans hAα
  have hotp : IsOrd (col A A) := isOrd_otp hA
  rcases hotp.mem_or_subset hθ.1 with h | h
  · exact h
  · exact (hθ.2 α hα ((leC_of_subset h).trans hleα)).elim

/-! ## Covering a small cofinal set -/

/-- A small cofinal subset of a regular cardinal of `N` contradicts the cover property. -/
theorem not_regIn_of_small_cofinal [IsZFC V] {N : V → Prop} (hN : IsZFInner N)
    {θ μ σ : V} (hcov : HasCover N θ) (hθ : IsCard θ) (hμ : IsOrd μ)
    (hθμ : θ ⊆ μ) (hreg : IsRegIn N μ) (hσμ : σ ⊆ μ) (hs : SizeLt σ θ)
    (hcof : ∀ β, β ∈ μ → ∃ η, η ∈ σ ∧ β ⊆ η) : False := by
  have := hN.zf
  have hσN : ∀ x, x ∈ σ → N x := fun x hx => hN.ord _ (hμ.mem (hσμ x hx))
  obtain ⟨τ, hτ, hστ, hτs⟩ := hcov σ hσN hs
  have hμN : N μ := hN.ord _ hμ
  let A := τ ∩ μ
  have hAN : N A := hN.inter hτ hμN
  have hA : ∀ a, a ∈ A → IsOrd a := fun a ha => hμ.mem (mem_inter.1 ha).2
  have hAs : SizeLt A θ :=
    SizeLt.mono (leC_of_subset fun x hx => (mem_inter.1 hx).1) hτs
  obtain ⟨g, hgN, hg, hsurj⟩ := hN.otp_enum_mem hAN hA
  have hotp : col A A ∈ θ := otp_mem_of_sizeLt hA hθ hAs
  have hotpμ : col A A ∈ μ := hθμ _ hotp
  have hfun : IsFunc g (col A A) μ :=
    ⟨fun p hp => by
      obtain ⟨x, y, hx, hy, heq⟩ := mem_prod.1 (hg.1.1 p hp)
      subst heq
      exact opair_mem_prod.2 ⟨hx, (mem_inter.1 hy).2⟩,
      hg.1.2⟩
  obtain ⟨β, hβ, hbd⟩ := hreg.2 (col A A) hotpμ g hgN hfun
  obtain ⟨η, hησ, hβη⟩ := hcof β hβ
  have hηA : η ∈ A := mem_inter.2 ⟨hστ η hησ, hσμ η hησ⟩
  obtain ⟨ξ, hξ, happ⟩ := hsurj η hηA
  have hηβ : η ∈ β := by
    have := hbd ξ hξ
    rwa [happ] at this
  exact mem_irrefl η (hβη η hηβ)

/-! ## Proposition 3.13 -/

/-- The `λ`-cover property, for `λ` a singular limit of extendibles, follows from
Theorem 3.7 and the cover half of Theorem 3.6. -/
theorem hasCover_of_singLimExt [IsZFC V] {N : V → Prop} {θ : V}
    (h37 : ∀ δ, IsExtendible δ → IsChoicelessWeakExtender N δ)
    (hθ : SingLimExt θ) : HasCover N θ :=
  hasCover_of_cofinal hθ.1.1.1 fun α hα => by
    obtain ⟨δ, hαδ, hδθ, hδ⟩ := hθ.2 α hα
    exact ⟨δ, hαδ, hδθ, hasCover_of_choicelessWeakExtender (h37 δ hδ)⟩

/-- **Proposition 3.13**, singularity. If `λ` is a singular limit of extendibles and
`N` has the `λ`-cover property, then `λ` is a cardinal of `N` and is not regular in `N`. -/
theorem singular_in_N_of_cover [IsZFC V] {N : V → Prop} (hN : IsZFInner N) {θ : V}
    (hθ : SingLimExt θ) (hcov : HasCover N θ) :
    IsCardIn N θ ∧ ¬ IsRegIn N θ := by
  have := hN.zf
  refine ⟨⟨hθ.1.1.1, fun α hα ⟨f, _, hf⟩ => hθ.1.1.2 α hα ⟨f, hf⟩⟩, fun hreg => ?_⟩
  obtain ⟨σ, hσ, hs, hcof⟩ := exists_small_cofinal hθ.1 hθ.1.1.1 (.refl θ)
  exact not_regIn_of_small_cofinal hN hcov hθ.1.1 hθ.1.1.1 (Subset.refl _) hreg hσ hs hcof

/-- **Proposition 3.13**. If `λ` is a singular limit of extendibles, `N` has the
`λ`-cover property, and `(λ⁺)^N` is regular in `N`, then `λ` is singular in `N` and
`(λ⁺)^N = λ⁺`. -/
theorem proposition_3_13 [IsZFC V] {N : V → Prop} (hN : IsZFInner N) {θ : V}
    (hθ : SingLimExt θ) (hcov : HasCover N θ)
    (h227 : IsRegIn N (succN N θ)) :
    (IsCardIn N θ ∧ ¬ IsRegIn N θ) ∧ succN N θ = cardSucc θ := by
  refine ⟨singular_in_N_of_cover hN hθ hcov, ?_⟩
  have hsub := succN_subset_cardSucc hN hθ.1.1 hθ.1.2.1
  have hcard : IsOrd (cardSucc θ) := (cardSucc_spec (leC_of_subset hθ.1.2.1)).1.isOrd
  have hsucc := (lst_noInjN hN.definable (θ := θ)).1
  rcases hsucc.trichotomy hcard with hlt | heq | hgt
  · have hle : succN N θ ≼ᶜ θ :=
      ((cardSucc_spec (leC_of_subset hθ.1.2.1)).2 _).1 hlt |>.2
    obtain ⟨σ, hσ, hs, hcof⟩ := exists_small_cofinal hθ.1 hsucc hle
    have hθμ : θ ⊆ succN N θ := hsucc.1 θ (mem_succN hN hθ.1.1.1)
    exact (not_regIn_of_small_cofinal hN hcov hθ.1.1 hsucc hθμ h227 hσ hs hcof).elim
  · exact heq
  · obtain ⟨f, _, hf⟩ := inj_of_mem_succN hN hgt
    exact (mem_irrefl (cardSucc θ)
      (((cardSucc_spec (leC_of_subset hθ.1.2.1)).2 (cardSucc θ)).2 ⟨hcard, f, hf⟩)).elim

end ImOdLc.Berkeley
