module

public import ImOdLc.Berkeley.Notions
public import Woodin2019.Basic.Cardinals
public import Woodin2019.Section1.LargeCardinalsExtendible
public import SetModel.Embeddings.SingularCardinals
public import SetModel.SetTheory.OrderType
public import SetModel.SetTheory.Choice

/-!
# Steps of Theorem 3.11 that are proved here

The cover half of Theorem 3.6, the existence of a proper class of singular
limits of extendibles, Proposition 3.13 from covering and Woodin's Theorem 227,
and the non-injection lemma in ZF.
-/

@[expose] public section

set_option maxHeartbeats 2000000

open FirstOrder FirstOrder.Language

namespace ImOdLc.Berkeley

open SetModel Woodin2019

universe u

variable {V : Type u} [L.Structure V]

/-! ## Closure of a ZF inner model -/

theorem IsZFInner.inter [IsZF V] {N : V → Prop} (hN : IsZFInner N) {x y : V}
    (hx : N x) (hy : N y) : N (x ∩ y) := by
  have := hN.zf
  exact (hN.emb.map_inter ⟨x, hx⟩ ⟨y, hy⟩) ▸ Subtype.property _

theorem IsZFInner.col_mem [IsZF V] {N : V → Prop} (hN : IsZFInner N) {m x : V}
    (hm : N m) (hx : N x) : N (col m x) := by
  have := hN.zf
  exact (hN.emb.map_col ⟨m, hm⟩ ⟨x, hx⟩) ▸ Subtype.property _

theorem IsZFInner.rank_mem [IsZF V] {N : V → Prop} (hN : IsZFInner N) {α : V}
    (hα : IsOrd α) : N (rankN N hN.definable α) := by
  have := hN.zf
  let a : classSub N := ⟨α, hN.ord _ hα⟩
  have ha : IsOrd a := hN.emb.isOrd_iff.1 hα
  refine (hN.emb.eq_of (x := Vs a) (y := rankN N hN.definable α) fun u => ?_) ▸
    (Vs a).property
  rw [mem_rankN]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨u, h2⟩, (hN.emb.mem_Vs_iff (x := ⟨u, h2⟩) ha).1 h1, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(hN.emb.mem_Vs_iff ha).2 hw, w.property⟩

/-- A set of elements of `N` is covered by an element of `N`. -/
theorem IsZFInner.exists_superset [IsZF V] {N : V → Prop} (hN : IsZFInner N)
    {σ : V} (hσ : ∀ x, x ∈ σ → N x) : ∃ Y, N Y ∧ σ ⊆ Y :=
  ⟨_, hN.rank_mem (isOrd_rk σ).succ, fun x hx =>
    (mem_rankN (hN := hN.definable)).2
      ⟨(mem_Vs (isOrd_rk σ).succ).2 (mem_succ.2 (.inl (rk_mem hx))), hσ x hx⟩⟩

/-! ## Cover half of Theorem 3.6 -/

/-- **Theorem 3.6**, cover half. A choiceless weak extender model has the
`δ`-cover property. This is immediate from Definition 3.5 (1). -/
theorem hasCover_of_choicelessWeakExtender [IsZFC V] {N : V → Prop} {δ : V}
    (hW : IsChoicelessWeakExtender N δ) : HasCover N δ := by
  intro σ hσ hs
  have hN := hW.inner
  have hδ := hW.supercompact
  have hω := hδ.2.1
  by_cases h0 : ∃ y, y ∈ σ
  · obtain ⟨Y, _, hσY⟩ := hN.exists_superset hσ
    let α := succ (rk Y)
    have hα : IsOrd α := (isOrd_rk Y).succ
    have hσα : ∀ x, x ∈ σ → x ∈ rankN N hN.definable α := fun x hx =>
      (mem_rankN (hN := hN.definable)).2
        ⟨(mem_Vs hα).2 (mem_succ.2 (.inl (rk_mem (hσY x hx)))), hσ x hx⟩
    obtain ⟨U, hU, hPk, -, -⟩ := hW.measure α hα
    have hfine : AEs U δ (rankN N hN.definable α) fun s => ∀ x, x ∈ σ → x ∈ s :=
      hU.ae_ball hs (R := fun x s => x ∈ s) (by prove_def) fun x hx =>
        hU.ae_fine (hσα x hx)
    obtain ⟨τ, hτ, h1, h2⟩ := hU.ae_exists
      (P := fun s => N s ∧ ∀ x, x ∈ σ → x ∈ s)
      (by have := hN.definable; prove_def)
      (hU.ae_and hω hN.definable (by prove_def) hPk hfine)
    exact ⟨τ, h1, h2, (mem_Pk.1 hτ).2⟩
  · refine ⟨∅, IsZFInner.empty hN, fun x hx => (h0 ⟨x, hx⟩).elim, ?_⟩
    exact ⟨∅, isOrd_empty.mem_of_subset_of_mem hδ.1
      (fun z hz => (notMem_empty z hz).elim) hω, .refl _⟩

/-- Covering at cofinally many cardinals below `λ` yields the `λ`-cover property. -/
theorem hasCover_of_cofinal [IsZF V] {N : V → Prop} {μ : V} (hμ : IsOrd μ)
    (h : ∀ α, α ∈ μ → ∃ δ, α ∈ δ ∧ δ ∈ μ ∧ HasCover N δ) : HasCover N μ := by
  intro σ hσ hs
  obtain ⟨α, hα, hσα⟩ := hs
  obtain ⟨δ, hαδ, hδlam, hc⟩ := h α hα
  obtain ⟨τ, hτ, hστ, β, hβ, hτβ⟩ := hc σ hσ ⟨α, hαδ, hσα⟩
  exact ⟨τ, hτ, hστ, β, hμ.trans hβ hδlam, hτβ⟩

/-! ## Singular limits of extendibles -/

theorem IsExtendible.isOrd_self [IsZF V] {κ : V} (hκ : IsExtendible κ) : IsOrd κ :=
  hκ.1.1.1

/-- The least extendible strictly above the ordinal `y`. -/
noncomputable def leastExtAbove [IsZF V] (y : V) : V :=
  lst fun κ => IsExtendible κ ∧ y ∈ κ

theorem leastExtAbove_spec [IsZFC V] (hpc : ClassOfExt V) {y : V} (hy : IsOrd y) :
    IsExtendible (leastExtAbove y) ∧ y ∈ leastExtAbove y := by
  obtain ⟨κ, hyκ, hκ⟩ := hpc y hy
  exact (lst_spec (P := fun κ => IsExtendible κ ∧ y ∈ κ) hκ.1.1.1 ⟨hκ, hyκ⟩
    (by prove_def)).2.1

theorem isOrd_leastExtAbove [IsZF V] (y : V) : IsOrd (leastExtAbove (V := V) y) :=
  isOrd_lst _

theorem dt_leastExtAbove [IsZF V] : DT fun c : Fin 1 → V => leastExtAbove (c 0) := by
  change DT fun c : Fin 1 → V => lst fun κ => IsExtendible κ ∧ c 0 ∈ κ
  prove_def

/-- An increasing `ω`-sequence of extendibles starting above `α`. -/
noncomputable def extSeq [IsZFC V] (α : V) : V → V :=
  natRec (leastExtAbove α) fun _ y => leastExtAbove y

theorem dt_extSeq [IsZFC V] {α : V} : DT fun c : Fin 1 → V => extSeq α (c 0) := by
  change DT fun c : Fin 1 → V =>
    natRec (leastExtAbove α) (fun _ y => leastExtAbove y) (c 0)
  refine DT.natRec (by prove_def) ?_ (.var 0)
  have := dt_leastExtAbove (V := V)
  prove_def

theorem extSeq_empty [IsZFC V] (α : V) : extSeq α ∅ = leastExtAbove α :=
  natRec_empty (H := fun _ y => leastExtAbove y) (by
    have := dt_leastExtAbove (V := V)
    prove_def)

theorem extSeq_succ [IsZFC V] (α : V) {n : V} (hn : n ∈ (omega : V)) :
    extSeq α (succ n) = leastExtAbove (extSeq α n) :=
  natRec_succ (H := fun _ y => leastExtAbove y) (by
    have := dt_leastExtAbove (V := V)
    prove_def) hn

theorem isOrd_extSeq [IsZFC V] (α : V) {n : V} (hn : n ∈ (omega : V)) :
    IsOrd (extSeq α n) := by
  refine omega_induction (P := fun n => IsOrd (extSeq α n)) (by prove_def) ?_ ?_ hn
  · rw [extSeq_empty]; exact isOrd_leastExtAbove α
  · intro n hn _
    rw [extSeq_succ α hn]; exact isOrd_leastExtAbove _

theorem isExtendible_extSeq [IsZFC V] (hpc : ClassOfExt V) {α : V} (hα : IsOrd α)
    {n : V} (hn : n ∈ (omega : V)) : IsExtendible (extSeq α n) := by
  refine omega_induction (P := fun n => IsExtendible (extSeq α n)) (by prove_def) ?_ ?_ hn
  · rw [extSeq_empty]; exact (leastExtAbove_spec hpc hα).1
  · intro n hn _
    rw [extSeq_succ α hn]
    exact (leastExtAbove_spec hpc (isOrd_extSeq α hn)).1

theorem extSeq_lt_succ [IsZFC V] (hpc : ClassOfExt V) {α : V} (_hα : IsOrd α)
    {n : V} (hn : n ∈ (omega : V)) : extSeq α n ∈ extSeq α (succ n) := by
  rw [extSeq_succ α hn]
  exact (leastExtAbove_spec hpc (isOrd_extSeq α hn)).2

theorem alpha_mem_extSeq [IsZFC V] (hpc : ClassOfExt V) {α : V} (hα : IsOrd α) :
    α ∈ extSeq α ∅ := by
  rw [extSeq_empty]; exact (leastExtAbove_spec hpc hα).2

/-- The supremum of the sequence `extSeq α`. -/
noncomputable def singLimOf [IsZFC V] (α : V) : V :=
  sUnion (repl omega (extSeq α))

theorem isOrd_singLimOf [IsZFC V] (α : V) : IsOrd (singLimOf α) :=
  isOrd_sUnion fun y hy => by
    obtain ⟨n, hn, rfl⟩ := (mem_repl (dt_extSeq (α := α))).1 hy
    exact isOrd_extSeq α hn

theorem mem_singLimOf [IsZFC V] {α β : V} :
    β ∈ singLimOf α ↔ ∃ n, n ∈ (omega : V) ∧ β ∈ extSeq α n := by
  rw [singLimOf, mem_sUnion]
  constructor
  · rintro ⟨y, hy, hβ⟩
    obtain ⟨n, hn, rfl⟩ := (mem_repl (dt_extSeq (α := α))).1 hy
    exact ⟨n, hn, hβ⟩
  · rintro ⟨n, hn, hβ⟩
    exact ⟨extSeq α n, mem_repl_of_mem hn (dt_extSeq (α := α)), hβ⟩

theorem extSeq_mem_singLimOf [IsZFC V] (hpc : ClassOfExt V) {α : V} (hα : IsOrd α)
    {n : V} (hn : n ∈ (omega : V)) : extSeq α n ∈ singLimOf α :=
  (mem_singLimOf).2 ⟨succ n, succ_mem_omega hn, extSeq_lt_succ hpc hα hn⟩

/-- Above every ordinal there is a singular limit of extendibles. -/
theorem exists_singLimExt [IsZFC V] (hpc : ClassOfExt V) {α : V} (hα : IsOrd α) :
    ∃ μ : V, α ∈ μ ∧ SingLimExt μ := by
  let μ : V := singLimOf α
  have hμ : IsOrd μ := isOrd_singLimOf α
  have hαμ : α ∈ μ :=
    hμ.trans (alpha_mem_extSeq hpc hα) (extSeq_mem_singLimOf hpc hα empty_mem_omega)
  have hcf : IsCofFn (SetModel.lam omega (extSeq α)) omega μ := by
    refine ⟨(isFn_lam _).isFunc fun n hn => ?_, fun β hβ => ?_⟩
    · rw [app_lam hn (dt_extSeq (α := α))]; exact extSeq_mem_singLimOf hpc hα hn
    · obtain ⟨n, hn, hβn⟩ := (mem_singLimOf).1 hβ
      refine ⟨n, hn, ?_⟩
      rw [app_lam hn (dt_extSeq (α := α))]
      exact (isOrd_extSeq α hn).1 β hβn
  have hcofω : cof μ ⊆ omega :=
    lst_subset (P := fun ν => ∃ f, IsCofFn f ν μ) isOrd_omega
      ⟨SetModel.lam omega (extSeq α), hcf⟩ (by prove_def)
  have hωμ : omega ⊆ μ := fun z hz =>
    hμ.trans
      ((isOrd_extSeq α empty_mem_omega).trans hz
        (isExtendible_extSeq hpc hα empty_mem_omega).2.1)
      (extSeq_mem_singLimOf hpc hα empty_mem_omega)
  have hcard : IsCard μ := by
    refine ⟨hμ, fun γ hγ hle => ?_⟩
    obtain ⟨n, hn, hγn⟩ := (mem_singLimOf).1 hγ
    have hκn : IsExtendible (extSeq α n) := isExtendible_extSeq hpc hα hn
    have hcardn : IsCard (extSeq α n) := hκn.1.isCard
    have hsub : extSeq α n ⊆ μ := hμ.1 _ (extSeq_mem_singLimOf hpc hα hn)
    have hinj : extSeq α n ≼ᶜ γ := (leC_of_subset hsub).trans hle
    exact hcardn.2 γ hγn hinj
  have hsing : IsSing μ := by
    refine ⟨hcard, hωμ, fun hreg => ?_⟩
    have hμω : μ ⊆ omega := by
      rw [← cof_eq_of_isReg hreg]; exact hcofω
    have hωext : omega ∈ extSeq α ∅ :=
      (isExtendible_extSeq hpc hα empty_mem_omega).2.1
    have hωμ' : omega ∈ μ :=
      hμ.trans hωext (extSeq_mem_singLimOf hpc hα empty_mem_omega)
    exact mem_irrefl (omega : V) (hμω (omega : V) hωμ')
  refine ⟨μ, hαμ, hsing, fun β hβ => ?_⟩
  obtain ⟨n, hn, hβn⟩ := (mem_singLimOf).1 hβ
  refine ⟨extSeq α (succ n), ?_, extSeq_mem_singLimOf hpc hα (succ_mem_omega hn),
    isExtendible_extSeq hpc hα (succ_mem_omega hn)⟩
  exact (isOrd_extSeq α (succ_mem_omega hn)).trans hβn (extSeq_lt_succ hpc hα hn)

/-! ## Non-injection from a measurable cardinal -/

/-- In ZF, a measurable cardinal does not inject into the power set of a
smaller ordinal. -/
theorem no_inj_power_of_measurable [IsZF V] {κ θ : V}
    (hκ : IsMeasurable κ) (hθ : θ ∈ κ) : ¬ ∃ f, IsInj f κ (power θ) := by
  rintro ⟨f, hf, hinj⟩
  obtain ⟨hreg, hωκ, U, hU, hnp, hcompl⟩ := hκ
  have hκO : IsOrd κ := hreg.1.1
  classical
  let A : V → V := fun α => sep κ fun ξ => α ∈ app f ξ
  have hA : ∀ α ξ, ξ ∈ A α ↔ ξ ∈ κ ∧ α ∈ app f ξ := fun α ξ => mem_sep
  let X : V := sep θ fun α => A α ∈ U
  have hX : ∀ α, α ∈ X ↔ α ∈ θ ∧ A α ∈ U := fun α => mem_sep
  let D : V → V := fun α => if A α ∈ U then A α else κ \ A α
  have hD : ∀ α, α ∈ θ → D α ∈ U := fun α _ => by
    by_cases h : A α ∈ U
    · simp [D, h]
    · simp [D, h]
      exact (hU.ultra (A α) fun ξ hξ => ((hA α ξ).1 hξ).1).resolve_left h
  have hinter : interIn κ (repl θ D) ∈ U := by
    have hθO : IsOrd θ := hκO.mem hθ
    refine hcompl _ (fun z hz => ?_) ⟨θ, hθ, repl_leC_of_leC_ord hθO (.refl _)⟩
    · obtain ⟨α, hα, rfl⟩ := (mem_repl (by prove_def)).1 hz
      exact hD α hα
  have hsame : ∀ ξ, ξ ∈ interIn κ (repl θ D) → app f ξ = X := fun ξ hξ => by
    obtain ⟨hξκ, hξD⟩ := mem_interIn.1 hξ
    refine SetModel.ext fun α => ⟨fun hα => ?_, fun hα => ?_⟩
    · have hαθ : α ∈ θ := mem_power.1 (hf.app_mem hξκ) α hα
      have hξA : ξ ∈ A α := (hA α ξ).2 ⟨hξκ, hα⟩
      have hmemD : ξ ∈ D α := hξD _ (mem_repl_of_mem hαθ (by prove_def))
      by_cases hUα : A α ∈ U
      · exact (hX α).2 ⟨hαθ, hUα⟩
      · simp [D, hUα] at hmemD
        exact (hmemD.2 hξA).elim
    · obtain ⟨hαθ, hUα⟩ := (hX α).1 hα
      have hmemD : ξ ∈ D α := hξD _ (mem_repl_of_mem hαθ (by prove_def))
      simp [D, hUα] at hmemD
      exact ((hA α ξ).1 hmemD).2
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ ∈ interIn κ (repl θ D) := by
    by_contra h
    push Not at h
    exact hU.empty_notMem ((eq_empty_iff).2 h ▸ hinter)
  have hsing : upair ξ ξ ∉ U := hnp ξ (mem_interIn.1 hξ).1
  have hcomplξ : κ \ upair ξ ξ ∈ U :=
    (hU.ultra (upair ξ ξ) fun z hz => by
      rw [mem_upair, or_self] at hz; exact hz ▸ (mem_interIn.1 hξ).1).resolve_left hsing
  have hboth : interIn κ (repl θ D) ∩ (κ \ upair ξ ξ) ∈ U :=
    hU.inter _ _ hinter hcomplξ
  obtain ⟨η, hη⟩ : ∃ η, η ∈ interIn κ (repl θ D) ∩ (κ \ upair ξ ξ) := by
    by_contra h
    push Not at h
    exact hU.empty_notMem ((eq_empty_iff).2 h ▸ hboth)
  have hne : η ≠ ξ := fun he =>
    (mem_sdiff.1 (mem_inter.1 hη).2).2 (by rw [he, mem_upair]; exact .inl rfl)
  exact hne (hinj η ξ (mem_interIn.1 (mem_inter.1 hη).1).1 (mem_interIn.1 hξ).1
    ((hsame η (mem_inter.1 hη).1).trans (hsame ξ hξ).symm))

end ImOdLc.Berkeley
