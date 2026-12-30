module

public import Woodin2019.Section1.ExtendersStrong
public import Woodin2019.Section1.ExtendersExtendible
public import Woodin2019.Section1.ExtendersWellFounded
public import Woodin2019.Section1.InnerModelsHereditary
public import Woodin2019.Section4.ProjectiveDefs
public import Woodin2019.Section6.ImageModel

/-!
# Strong cardinals and embeddings of levels of the universe (Section 4)

The property `IsStrongC` of `κ` is stated with elementary embeddings `i : V_θ → N` in transitive sets,
where `|θ| > κ`. It is equivalent to Definition 1.36.

* `IsCritEmb i κ θ N`: such an embedding, with the critical point `κ` and `V_κ ⊆ N`.
* `IsCritEmb.map_eq_self`, `IsCritEmb.Vs_leC`: the embedding is the identity on `V_κ`, and
  `|V_κ| ≤ κ`.
* `IsCritEmb.isWFExt`: the embedding preserves the well-founded relations on `V_κ`, so the ultrapower
  of the universe by its extender is well-founded.
* `isStrongC_iff_isStrong`: the equivalence.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ : V}

/-! ### Elementary embeddings of `V_θ` with critical point `κ`, for `|θ| > κ` -/

/-- `i : V_θ → N` is an elementary embedding in a transitive set with the critical point `κ > ω`,
where `|θ| > κ`, and `V_κ ⊆ N`. -/
structure IsCritEmb (i κ θ N : V) : Prop where
  ord : IsOrd κ
  omega_mem : omega ∈ κ
  ordθ : IsOrd θ
  size : ¬ θ ≼ᶜ κ
  trans : IsTrans N
  emb : SetEmb i (Vs θ) N
  crit : IsCrit i κ
  sub : Vs κ ⊆ N

namespace IsCritEmb

variable {θ N i : V} (h : IsCritEmb i κ θ N)

include h

theorem isLim_cardSucc : IsLim (cardSucc κ) := (isReg_cardSucc (h.ord.1 _ h.omega_mem)).1.1

theorem mem_cardSucc : κ ∈ cardSucc κ := mem_cardSucc_self h.ord (h.ord.1 _ h.omega_mem)

theorem transθ : IsTrans (Vs θ) := isTrans_Vs h.ordθ

theorem Vs_cardSucc_subset : Vs (cardSucc κ) ⊆ Vs θ := by
  have h1 := cardSucc_spec (leC_of_subset (h.ord.1 _ h.omega_mem))
  refine Vs_mono h1.1.isOrd h.ordθ ?_
  rcases h1.1.isOrd.mem_or_subset h.ordθ with h2 | h2
  · exact h.ordθ.1 _ h2
  · rcases (h.ordθ.subset_iff h1.1.isOrd).1 h2 with h3 | h3
    · exact absurd ((h1.2 _).1 h3).2 h.size
    · exact h3 ▸ Subset.refl _

theorem mem_Vs_cardSucc : κ ∈ Vs (cardSucc κ) :=
    (ord_mem_Vs_iff h.isLim_cardSucc.1 h.ord).2 h.mem_cardSucc

theorem Vs_mem_Vs_cardSucc : Vs κ ∈ Vs (cardSucc κ) := Vs_mem_Vs_of_mem h.mem_cardSucc

/-- A subset of the product of two elements of `V_{κ⁺}` belongs to `V_θ`. -/
theorem mem_of_subset_prod {f x y : V} (hf : f ⊆ prod x y) (hx : x ∈ Vs (cardSucc κ))
    (hy : y ∈ Vs (cardSucc κ)) : f ∈ Vs θ :=
  h.Vs_cardSucc_subset _ (isTrans_mem_Vs h.isLim_cardSucc hf (prod_mem_Vs h.isLim_cardSucc hx hy))

theorem mem : κ ∈ Vs θ := h.Vs_cardSucc_subset _ h.mem_Vs_cardSucc

theorem Vs_mem : Vs κ ∈ Vs θ := h.Vs_cardSucc_subset _ h.Vs_mem_Vs_cardSucc

theorem isLim : IsLim κ := by
  refine ⟨h.ord, ⟨_, h.omega_mem⟩, fun α hα => ?_⟩
  rcases (h.ord.mem hα).succ.trichotomy h.ord with h2 | h2 | h2
  · exact h2
  · have h3 := h.emb.succ h.transθ h.trans (h.transθ _ h.mem _ hα) (h2 ▸ h.mem)
    rw [h2, h.crit.1 α hα, h2] at h3
    have h4 := h.crit.2
    rw [h3] at h4
    exact absurd h4 (mem_irrefl κ)
  · rcases mem_succ.1 h2 with h3 | h3
    · exact absurd (h.ord.trans h3 hα) (mem_irrefl κ)
    · exact absurd (h3 ▸ hα) (mem_irrefl _)

theorem isOrd_map : IsOrd (app i κ) := h.emb.isOrd h.transθ h.trans h.mem h.ord

/-- The function `α ↦ V_α` on `κ` is an element of `V_θ`. -/
theorem lam_Vs_mem : lam κ Vs ∈ Vs θ :=
  h.mem_of_subset_prod ((isFn_lam κ).isFunc (y := Vs κ) fun α hα => by
    rw [app_lam hα]; exact Vs_mem_Vs_of_mem hα).1 h.mem_Vs_cardSucc h.Vs_mem_Vs_cardSucc

/-- If `α < i(κ)` and `V_α ⊆ N`, then `V_α ∈ i(V_κ)`, and `V_α` is the value of `i(⟨V_ξ : ξ < κ⟩)`
at `α`. -/
theorem app_map_Vs {α : V} (hα : α ∈ app i κ) (hαN : Vs α ⊆ N) :
    app (app i (lam κ Vs)) α = Vs α ∧ Vs α ∈ app i (Vs κ) := by
  have h3 := h.lam_Vs_mem
  have hO := h.isOrd_map
  have h4 := (h.emb.all_d0_iff h.transθ h.trans (P := fun _ c x => ∀ α, α ∈ c 0 →
      (x ∈ app (c 1) α ↔ ∃ β, β ∈ α ∧ ∀ z, z ∈ x → z ∈ app (c 1) β))
      (by simp only [Fin.init]; prove_d0) ![κ, lam κ Vs] fun k => by
        fin_cases k <;> [exact h.mem; exact h3]).2 fun x _ α (hα : α ∈ κ) => by
    change x ∈ app (lam κ Vs) α ↔ ∃ β, β ∈ α ∧ x ⊆ app (lam κ Vs) β
    rw [app_lam hα, mem_Vs']
    exact exists_congr fun β => and_congr_right fun hβ => by rw [app_lam (h.ord.trans hβ hα)]
  have h5 := (h.emb.d0_iff h.transθ h.trans
      (P := fun _ c => ∀ α, α ∈ c 0 → ∃ v, v ∈ c 2 ∧ v = app (c 1) α)
      (by prove_d0) ![κ, lam κ Vs, Vs κ] fun k => by
        fin_cases k <;> [exact h.mem; exact h3; exact h.Vs_mem]).2 fun α (hα : α ∈ κ) =>
    ⟨_, Vs_mem_Vs_of_mem hα, (app_lam hα).symm⟩
  have h6 : ∀ α, α ∈ app i κ → app (app i (lam κ Vs)) α ∈ app i (Vs κ) := fun α hα => by
    obtain ⟨v, hv, h7⟩ := h5 α hα
    exact h7 ▸ hv
  have key : ∀ α, α ∈ app i κ → Vs α ⊆ N → app (app i (lam κ Vs)) α = Vs α := fun α => by
    refine mem_induction (P := fun α => α ∈ app i κ → Vs α ⊆ N → app (app i (lam κ Vs)) α = Vs α)
      (by prove_def) (fun α ih hα hαN => SetModel.ext fun x => ?_) α
    have hsub : ∀ β, β ∈ α → app (app i (lam κ Vs)) β = Vs β := fun β hβ =>
      ih β hβ (hO.trans hβ hα) (Subset.trans (isTrans_Vs (hO.mem hα) _ (Vs_mem_Vs_of_mem hβ)) hαN)
    have h7 : x ∈ N → (x ∈ app (app i (lam κ Vs)) α ↔ x ∈ Vs α) := fun hx => by
      rw [mem_Vs']
      exact (h4 x hx α hα).trans (exists_congr fun β => and_congr_right fun hβ => by
        change x ⊆ app (app i (lam κ Vs)) β ↔ _
        rw [hsub β hβ])
    exact ⟨fun hx => (h7 (h.trans _ (h.trans _ (h.emb.func.app_mem h.Vs_mem) _ (h6 α hα)) _ hx)).1 hx,
      fun hx => (h7 (hαN x hx)).2 hx⟩
  exact ⟨key α hα hαN, key α hα hαN ▸ h6 α hα⟩

theorem map_Vs {α : V} (hα : α ∈ κ) : app i (Vs α) = Vs α := by
  have h3 := h.emb.app h.transθ h.trans h.lam_Vs_mem (h.transθ _ h.mem _ hα)
    (by rw [app_lam hα]; exact h.transθ _ h.Vs_mem _ (Vs_mem_Vs_of_mem hα))
  rw [app_lam hα, h.crit.1 α hα] at h3
  rw [h3]
  exact (h.app_map_Vs (h.isOrd_map.trans hα h.crit.2)
    (Subset.trans (isTrans_Vs h.ord _ (Vs_mem_Vs_of_mem hα)) h.sub)).1

/-- The embedding is the identity on `V_κ`. -/
theorem map_eq_self {x : V} (hx : x ∈ Vs κ) : app i x = x := by
  have hT := h.transθ
  have hθ := fun x (hx : x ∈ Vs κ) => hT _ h.Vs_mem x hx
  have key : ∀ α, α ∈ κ → ∀ x, x ∈ Vs α → app i x = x := fun α => by
    refine mem_induction (P := fun α => α ∈ κ → ∀ x, x ∈ Vs α → app i x = x) (by prove_def)
      (fun α ih hα x hx => ?_) α
    obtain ⟨β, hβ, hxβ⟩ := mem_Vs'.1 hx
    have hβκ := h.ord.trans hβ hα
    have hx' : x ∈ Vs κ := isTrans_Vs h.ord _ (Vs_mem_Vs_of_mem hα) _ hx
    have h1 : ∀ z, z ∈ Vs β → (z ∈ app i x ↔ z ∈ x) := fun z hz => by
      have h2 := h.emb.mem_iff_mem hT h.trans
        (hθ _ (isTrans_Vs h.ord _ (Vs_mem_Vs_of_mem hβκ) _ hz)) (hθ _ hx')
      rwa [ih β hβ hβκ z hz] at h2
    refine SetModel.ext fun z => ⟨fun hz => (h1 z ?_).1 hz, fun hz => (h1 z (hxβ z hz)).2 hz⟩
    have h2 := h.emb.subset hT h.trans (hθ _ hx') (hθ _ (Vs_mem_Vs_of_mem hβκ)) hxβ z hz
    rwa [h.map_Vs hβκ] at h2
  obtain ⟨β, hβ, hxβ⟩ := mem_Vs'.1 hx
  exact key _ (h.isLim.2.2 β hβ) x (mem_Vs'.2 ⟨β, mem_succ.2 (.inr rfl), hxβ⟩)

/-- For `α < κ` there is no injection of `κ` in `V_α`: the image of such an injection `g` under `i`
would have the same value at `κ` and at an ordinal `ξ < κ`. -/
theorem not_leC_Vs {α : V} (hα : α ∈ κ) : ¬ κ ≼ᶜ Vs α := by
  rintro ⟨g, hg, hinj⟩
  have hακ := Vs_mem_Vs_of_mem hα
  have hgθ : g ∈ Vs θ := h.mem_of_subset_prod hg.1 h.mem_Vs_cardSucc
    (isTrans_Vs h.isLim_cardSucc.1 _ h.Vs_mem_Vs_cardSucc _ hακ)
  have hαθ := h.transθ _ h.Vs_mem _ hακ
  have h1 := (h.emb.d0_iff h.transθ h.trans (P := fun _ c => ∀ ξ, ξ ∈ c 0 →
      ∃ u, u ∈ c 2 ∧ u = app (c 1) ξ)
    (by prove_d0) ![κ, g, Vs α] fun k => by
      fin_cases k <;> [exact h.mem; exact hgθ; exact hαθ]).2 fun ξ (hξ : ξ ∈ κ) =>
        ⟨_, hg.app_mem hξ, rfl⟩
  have h2 := (h.emb.d0_iff h.transθ h.trans (P := fun _ c => ∀ ξ, ξ ∈ c 0 → ∀ η, η ∈ c 0 →
      ∀ u, u ∈ c 2 → u = app (c 1) ξ → u = app (c 1) η → ξ = η)
    (by prove_d0) ![κ, g, Vs α] fun k => by
      fin_cases k <;> [exact h.mem; exact hgθ; exact hαθ]).2
        fun ξ (hξ : ξ ∈ κ) η (hη : η ∈ κ) u _ e e' =>
        hinj ξ η hξ hη (e.symm.trans e')
  change ∀ ξ, ξ ∈ app i κ → ∃ u, u ∈ app i (Vs α) ∧ u = app (app i g) ξ at h1
  change ∀ ξ, ξ ∈ app i κ → ∀ η, η ∈ app i κ → ∀ u, u ∈ app i (Vs α) → u = app (app i g) ξ →
    u = app (app i g) η → ξ = η at h2
  obtain ⟨x, hx, hxg⟩ := h1 κ h.crit.2
  have hxκ : x ∈ Vs κ := isTrans_Vs h.ord _ hακ _ (h.map_Vs hα ▸ hx)
  have hxθ := h.transθ _ h.Vs_mem _ hxκ
  have h3 := (h.emb.d0_iff h.transθ h.trans (P := fun _ c => ∃ ξ, ξ ∈ c 0 ∧ c 2 = app (c 1) ξ)
    (by prove_d0) ![κ, g, x] fun k => by
      fin_cases k <;> [exact h.mem; exact hgθ; exact hxθ]).1
    ⟨κ, h.crit.2, (h.map_eq_self hxκ).trans hxg⟩
  obtain ⟨ξ, hξ, h4⟩ := h3
  change ξ ∈ κ at hξ
  change x = app g ξ at h4
  have h5 := h.emb.app h.transθ h.trans hgθ (h.transθ _ h.mem _ hξ) (h4 ▸ hxθ)
  rw [← h4, h.map_eq_self hxκ, h.crit.1 ξ hξ] at h5
  have h6 := h2 κ h.crit.2 ξ (h.isOrd_map.trans hξ h.crit.2) x hx hxg h5
  exact mem_irrefl κ (by rwa [← h6] at hξ)

theorem isCard : IsCard κ := ⟨h.ord, fun _ hα h1 => h.not_leC_Vs hα
  (h1.trans (leC_of_subset (ord_subset_Vs (h.ord.mem hα))))⟩

theorem Vs_leC : Vs κ ≼ᶜ κ := by
  have h1 : bigU κ Vs ≼ᶜ κ := bigU_leC_card (leC_of_subset (h.ord.1 _ h.omega_mem)) (.refl κ)
    (by prove_def) fun α hα => (leC_total _ _).resolve_left (h.not_leC_Vs hα)
  refine (leC_of_subset fun x hx => ?_).trans h1
  obtain ⟨β, hβ, hxβ⟩ := mem_Vs'.1 hx
  exact (mem_bigU).2 ⟨_, h.isLim.2.2 β hβ, mem_Vs'.2 ⟨β, mem_succ.2 (.inr rfl), hxβ⟩⟩

/-- A well-founded relation on `V_κ` has a rank function in `V_θ`, since `|V_κ| = κ < |θ|`. -/
theorem exists_rank {R : V} (hR : IsWFOn R (Vs κ)) : ∃ σ, σ ∈ Vs θ ∧
    ∀ x, x ∈ Vs κ → ∀ y, y ∈ Vs κ → opair y x ∈ R → app σ y ∈ app σ x := by
  obtain ⟨c, hc⟩ := exists_collapse (S := Vs κ) (R := fun y x => opair y x ∈ R) (by prove_def) hR
  let A := repl (Vs κ) fun x => rk (app c x)
  have hA : ∀ x, x ∈ Vs κ → rk (app c x) ∈ A := fun x hx => (mem_repl).2 ⟨x, hx, rfl⟩
  have hAO : ∀ a, a ∈ A → IsOrd a := fun a ha => by
    obtain ⟨x, -, rfl⟩ := (mem_repl).1 ha
    exact isOrd_rk _
  have hAκ : col A A ≼ᶜ κ := by
    refine (leC_of_subset fun z hz => ?_).trans
      ((repl_leC A (F := col A)).trans ((repl_leC (Vs κ)).trans h.Vs_leC))
    obtain ⟨y, hy, -, rfl⟩ := mem_col.1 hz
    exact (mem_repl).2 ⟨y, hy, rfl⟩
  have hO : IsOrd (col A A) := isOrd_otp hAO
  have h1 : col A A ∈ cardSucc κ :=
    ((cardSucc_spec (leC_of_subset (h.ord.1 _ h.omega_mem))).2 _).2 ⟨hO, hAκ⟩
  refine ⟨lam (Vs κ) fun x => col A (rk (app c x)), h.mem_of_subset_prod
    ((isFn_lam _).isFunc (y := col A A) fun x hx => ?_).1 h.Vs_mem_Vs_cardSucc
    ((ord_mem_Vs_iff h.isLim_cardSucc.1 hO).2 h1), fun x hx y hy hyx => ?_⟩
  · rw [app_lam hx]
    exact col_mem_col (hA x hx) (hA x hx)
  · rw [app_lam hx, app_lam hy]
    exact col_mem_col (rk_mem ((hc x hx _).2 ⟨y, hy, hyx, rfl⟩)) (hA y hy)

/-- The embedding preserves the well-founded relations on `V_κ`, since it preserves their rank
functions. -/
theorem isWFExt : IsWFExt i κ (Vs θ) N where
  lim := h.isLim
  omega_mem := h.omega_mem
  transT := h.transθ
  transN := h.trans
  sub_mem X hX := h.Vs_cardSucc_subset _ (isTrans_mem_Vs h.isLim_cardSucc hX h.Vs_mem_Vs_cardSucc)
  emb := h.emb
  wf R hR hwf B hB hne := by
    obtain ⟨σ, hσ, h1⟩ := h.exists_rank hwf
    have h2 := (h.emb.d0_iff h.transθ h.trans (P := fun _ c => ∀ x, x ∈ c 0 → ∀ y, y ∈ c 0 →
        opair y x ∈ c 1 → app (c 2) y ∈ app (c 2) x) (by prove_d0) ![Vs κ, R, σ] fun k => by
      fin_cases k
      exacts [h.Vs_mem, h.Vs_cardSucc_subset _ (isTrans_mem_Vs h.isLim_cardSucc hR
        h.Vs_mem_Vs_cardSucc), hσ]).2 h1
    change ∀ x, x ∈ app i (Vs κ) → ∀ y, y ∈ app i (Vs κ) → opair y x ∈ app i R →
      app (app i σ) y ∈ app (app i σ) x at h2
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨z, hz, h3⟩ := IsZ.foundation (repl B (app (app i σ))) ⟨_, (mem_repl).2 ⟨x₀, hx₀, rfl⟩⟩
    obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hz
    exact ⟨x, hx, fun y hy h4 => h3 _ (h2 x (hB x hx) y (hB y hy) h4) ((mem_repl).2 ⟨y, hy, rfl⟩)⟩

end IsCritEmb

/-- A strong cardinal `κ` in the sense of Definition 1.36 satisfies `IsStrongC`. For an ordinal `l`
let `j : V → M` be an elementary embedding with critical point `κ`, `l < j(κ)` and `V_l ⊆ M`. The
restriction of `j` to `V_θ`, for `θ = κ⁺`, is an elementary embedding in the transitive set `j(V_θ) =
V_{j(θ)} ∩ M`, and `V_l ⊆ j(V_θ)`. -/
theorem lc_isStrongC_of_isStrong (h : IsStrong κ) : IsStrongC κ := by
  obtain ⟨hκ, h⟩ := text1_4_strong.1 h
  have key : ∀ l, IsOrd l → ∃ (j : V → V) (M : V → Prop), IsEmbedding j M ∧ IsCritP j κ ∧ l ∈ j κ ∧
      ∀ x, x ∈ Vs l → M x := fun l hl => by
    obtain ⟨a, ha, h1, h2⟩ : ∃ a, IsOrd a ∧ l ⊆ a ∧ succ κ ⊆ a := by
      rcases hl.mem_or_subset hκ.1.succ with h1 | h1
      · exact ⟨_, hκ.1.succ, hκ.1.succ.1 l h1, Subset.refl _⟩
      · exact ⟨l, hl, Subset.refl _, h1⟩
    obtain ⟨j, M, hj, hc, h3, h4⟩ := h a ha (h2 _ (mem_succ.2 (.inr rfl)))
    exact ⟨j, M, hj, hc, hl.mem_of_subset_of_mem (hj.isOrd_iff.2 hκ.1) h1 h3,
      fun x hx => h4 x (Vs_mono hl ha h1 x hx)⟩
  have hω : omega ∈ κ := by
    obtain ⟨j, M, hj, hc, -⟩ := key ∅ isOrd_empty
    exact (text1_4_crit_measurable hj hc).2.1
  refine ⟨hκ.1, hω, fun l hl => ?_⟩
  obtain ⟨j, M, hj, hc, h1, h2⟩ := key l hl
  have hωκ : omega ⊆ κ := hκ.1.1 _ hω
  have hθ := cardSucc_spec (leC_of_subset hωκ)
  have hθO : IsOrd (cardSucc κ) := hθ.1.isOrd
  have hκθ := mem_cardSucc_self hκ.1 hωκ
  have hjd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := hj.dt
  have hordV : ∀ {α : V}, α ∈ cardSucc κ → α ∈ Vs (cardSucc κ) := fun hα =>
    (ord_mem_Vs_iff hθO (hθO.mem hα)).2 hα
  have hjθ : IsOrd (j (cardSucc κ)) := hj.isOrd_iff.2 hθO
  refine ⟨cardSucc κ, j (Vs (cardSucc κ)), lam (Vs (cardSucc κ)) j, hθO,
    fun h3 => mem_irrefl _ ((hθ.2 _).2 ⟨hθO, h3⟩), fun x hx y hy => ?_, hj.isElemEmb_lam _,
    ⟨fun α hα => ?_, ?_⟩, ?_, fun x hx => (hj.mem_map_Vs hθO).2 ⟨h2 x hx, ?_⟩⟩
  · obtain ⟨h3, h4⟩ := (hj.mem_map_Vs hθO).1 hx
    exact (hj.mem_map_Vs hθO).2 ⟨hj.trans _ _ h3 hy, isTrans_Vs hjθ x h4 y hy⟩
  · rw [app_lam (hordV (hθO.trans hα hκθ)) (hjd (.var 0))]
    exact hc.2.1 α hα
  · rw [app_lam (hordV hκθ) (hjd (.var 0))]
    exact hj.lc_crit_mem hc
  · rw [app_lam (hordV hκθ) (hjd (.var 0))]
    exact h1
  · exact Vs_mono hl hjθ (hjθ.1 l (hjθ.trans h1 (hj.mem_iff.2 hκθ))) x hx

/-- A cardinal that satisfies `IsStrongC` is strong in the sense of Definition 1.36. Let `i : V_θ → N`
be an elementary embedding with critical point `κ`, `l < i(κ)` and `V_l ⊆ N`. The ultrapower of the
universe by the extender `{X ⊆ V_κ | a ∈ i(X)}`, for `a ∈ i(V_κ)`, is well-founded because `|θ| > κ`.
The set `N` need not contain the countable sequences of its elements, so the proof uses rank functions
of relations on `V_κ` in place of descending sequences. -/
theorem lc_isStrong_of_isStrongC (h : IsStrongC κ) : IsStrong κ := by
  obtain ⟨hκ, hω, h⟩ := h
  have key : ∀ l, IsOrd l → κ ⊆ l → ∃ θ N i, IsCritEmb i κ θ N ∧ l ∈ app i κ ∧ Vs l ⊆ N :=
    fun l hl hκl => by
      obtain ⟨θ, N, i, hθ, hs, hN, hi, hc, h1, h2⟩ := h l hl
      exact ⟨θ, N, i, ⟨hκ, hω, hθ, hs, hN, hi.setEmb, hc, Subset.trans (Vs_mono hκ hl hκl) h2⟩, h1, h2⟩
  refine text1_4_strong.2 ⟨?_, fun l hl hκl => ?_⟩
  · obtain ⟨θ, N, i, h1, -⟩ := key κ hκ (Subset.refl κ)
    exact h1.isCard
  · obtain ⟨θ, N, i, h1, h2, h3⟩ := key l hl (hl.1 κ hκl)
    obtain ⟨j, M, hj, hj1, hj2, hj3, -⟩ := h1.isWFExt.exists_isEmbedding
    have hκV : κ ⊆ Vs κ := ord_subset_Vs hκ
    have h4 : l ∈ j κ :=
        (hj2 κ hκV l (h1.emb.subset h1.transθ h1.trans h1.mem h1.Vs_mem hκV l h2)).2 h2
    refine ⟨j, M, hj, ⟨hκ, fun α hα => (hj1 α (hκV α hα)).trans (h1.crit.1 α hα), fun h5 => ?_⟩, h4,
      fun x hx => hj3 x (h1.isWFExt.trans_map _ (h1.app_map_Vs h2 h3).2 x hx)⟩
    rw [h5] at h4
    exact mem_irrefl κ (hκ.trans hκl h4)

/-- `IsStrongC` is equivalent to Definition 1.36. -/
theorem isStrongC_iff_isStrong : IsStrongC κ ↔ IsStrong κ :=
  ⟨lc_isStrong_of_isStrongC, lc_isStrongC_of_isStrong⟩

end Woodin2019
