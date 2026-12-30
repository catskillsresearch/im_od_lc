module

public import Woodin2019.Section6.ImageModel
public import Woodin2019.Section1.ExtendersBasic
public import Woodin2019.Section1.Extenders

/-!
# Extenders closed under sequences

* `IsClosedExt E η δ` (Definition 6.64): the extender `E` of length `η` is `δ`-closed, that is, the
  ultrapower `M_E` contains all functions from `δ` to `η`. `IsUltExt.isClosedExt_iff` says this for a
  given ultrapower embedding `j_E : V → M_E`.
* `IsUltExt.isClosedSeq`: if `δ ≤ κ_E` and `E` is `δ`-closed, then `M_E` is closed under `δ`-sequences.
* `IsUltExt.extend`: the ultrapower embedding by an extender of length `η` is the ultrapower embedding by
  the extender of length `γ` that it defines, for all `γ ≥ η`.
* `text6_64_closed`: that extender is `δ`-closed.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

variable {V : Type u} [L.Structure V] [IsZFC V] {N M : V → Prop} {j : V → V} {E η δ κ γ : V}

/-- **Definition 6.64** (`def:6.64`). Let `E` be an extender of length `η = LTH(E)`, let `δ` be a cardinal and
let `M_E ≅ Ult₀(V, E)`. The extender `E` is **`δ`-closed** if `η^δ ⊆ M_E`: every function from `δ` to `η`
belongs to `M_E`. The ultrapower is determined by `E` and `η`. -/
def IsClosedExt (E η δ : V) : Prop :=
  ∃ (j : V → V) (M : V → Prop), IsUltExt (fun _ => True) E η j M ∧ ∀ f, IsFunc f δ η → M f

/-- The extender `E` with the ultrapower `M_E` is `δ`-closed exactly if `M_E` contains all functions from
`δ` to `LTH(E)`. -/
theorem IsUltExt.isClosedExt_iff (hU : IsUltExt (fun _ => True) E η j M) :
    IsClosedExt E η δ ↔ ∀ f, IsFunc f δ η → M f := by
  refine ⟨fun ⟨i, K, hK, h⟩ f hf => ?_, fun h => ⟨j, M, hU, h⟩⟩
  exact ((hK.unique isInnerModel_true hU).1 f).1 (h f hf)

/-- An elementary embedding of the universe given by an extender, as an embedding of `V`. -/
theorem IsUltExt.isEmbedding (hU : IsUltExt (fun _ => True) E η j M) : IsEmbedding j M :=
  hU.emb.isEmbedding (hU.isInnerModel isInnerModel_true)

/-- An inner model contains every finite sequence of its elements. -/
theorem isClosedSeq_of_mem_omega (hM : IsInnerModel M) (hδ : δ ∈ (omega : V)) : IsClosedSeq M δ :=
  fun f hf h => by
    obtain ⟨y, hy, h1⟩ := hM.exists_superset (x := ran f) fun z hz => by
      obtain ⟨α, hα, rfl⟩ := hf.mem_ran_iff.1 hz
      exact h α hα
    refine hM.trans _ _ (hM.s1T_mem (f := fun A (c : Fin 1 → A) => FinSeq (c 0)) (by prove_s1) ![y]
      fun i => by fin_cases i; exact hy) (mem_FinSeq.2 ⟨δ, hδ, hf.isFunc fun α hα => ?_⟩)
    exact h1 _ (hf.mem_ran_iff.2 ⟨α, hα, rfl⟩)

/-- Let `M` be an inner model that contains all functions from the infinite cardinal `δ` to `η` and to
`δ`. Then `M` contains all sequences of length `δ` of finite subsets of `η`. -/
theorem fins_seq_mem (hM : IsInnerModel M) (hδ : IsCard δ) (hω : omega ≼ᶜ δ)
    (h1 : ∀ f, IsFunc f δ η → M f) (h2 : ∀ f, IsFunc f δ δ → M f) {S : V}
    (hS : IsFn S δ) (hS' : ∀ α, α ∈ δ → app S α ∈ fins η) : M S := by
  have hδM := hM.ord _ hδ.1
  -- the pairs `(α, x)` with `x ∈ S(α)`, enumerated in length `δ`
  let T : V := bigU δ fun α => prod (upair α α) (app S α)
  have hT : ∀ {α x}, opair α x ∈ T ↔ α ∈ δ ∧ x ∈ app S α := fun {α x} => by
    refine (mem_bigU (by prove_def)).trans ⟨fun ⟨β, hβ, h⟩ => ?_, fun ⟨h, h'⟩ => ⟨α, h, ?_⟩⟩
    · obtain ⟨h3, h4⟩ := opair_mem_prod.1 h
      obtain rfl : α = β := by simpa using h3
      exact ⟨hβ, h4⟩
    · exact opair_mem_prod.2 ⟨by simp, h'⟩
  have hTp : ∀ z, z ∈ T → ∃ α x, z = opair α x := fun z hz => by
    obtain ⟨β, -, h⟩ := (mem_bigU (by prove_def)).1 hz
    obtain ⟨a, b, -, -, rfl⟩ := mem_prod.1 h
    exact ⟨a, b, rfl⟩
  have hTδ : T ≼ᶜ δ := bigU_leC_card hω (.refl _) (by prove_def) fun α hα => by
    refine LeC.trans (leC_of (F := psnd) (y := app S α) (fun z hz => ?_) fun z w hz hw h => ?_)
      ((fins_leC_omega (hS' α hα)).trans hω)
    · obtain ⟨a, b, -, hb, rfl⟩ := mem_prod.1 hz
      rwa [psnd_opair]
    · obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 hz
      obtain ⟨a', b', ha', -, rfl⟩ := mem_prod.1 hw
      rw [psnd_opair, psnd_opair] at h
      rw [h, show a = α by simpa using ha, show a' = α by simpa using ha']
  by_cases h0 : ∃ z, z ∈ T
  · obtain ⟨e, he, he'⟩ := exists_surj hTδ h0
    have hval : ∀ ξ, ξ ∈ δ → ∃ α x, app e ξ = opair α x ∧ α ∈ δ ∧ x ∈ app S α := fun ξ hξ => by
      have h3 := he.app_mem hξ
      obtain ⟨α, x, h4⟩ := hTp _ h3
      exact ⟨α, x, h4, hT.1 (h4 ▸ h3)⟩
    have ha : M (lam δ fun ξ => pfst (app e ξ)) := h2 _ ((isFn_lam _).isFunc fun ξ hξ => by
      obtain ⟨α, x, h4, h5, -⟩ := hval ξ hξ
      rwa [app_lam hξ, h4, pfst_opair])
    have hb : M (lam δ fun ξ => psnd (app e ξ)) := h1 _ ((isFn_lam _).isFunc fun ξ hξ => by
      obtain ⟨α, x, h4, h5, h6⟩ := hval ξ hξ
      rw [app_lam hξ, h4, psnd_opair]
      exact fins_subset (hS' α h5) x h6)
    have h3 : S = lam δ fun α => repl (sep δ fun ξ => app (lam δ fun ξ => pfst (app e ξ)) ξ = α)
        (app (lam δ fun ξ => psnd (app e ξ))) := hS.ext (isFn_lam _) fun α hα => by
      rw [app_lam hα]
      refine SetModel.ext fun x => ?_
      rw [mem_repl]
      constructor
      · intro hx
        obtain ⟨ξ, hξ, h4⟩ := he' _ (hT.2 ⟨hα, hx⟩)
        refine ⟨ξ, (mem_sep).2 ⟨hξ, ?_⟩, ?_⟩
        · rw [app_lam hξ, h4, pfst_opair]
        · rw [app_lam hξ, h4, psnd_opair]
      · rintro ⟨ξ, hξ, rfl⟩
        obtain ⟨hξ, h4⟩ := (mem_sep).1 hξ
        obtain ⟨β, x, h5, -, h6⟩ := hval ξ hξ
        rw [app_lam hξ, h5, pfst_opair] at h4
        rw [app_lam hξ, h5, psnd_opair]
        exact h4 ▸ h6
    rw [h3]
    exact hM.s1T_mem₄ (F := fun _ d a b _ => lam d fun α => repl (sep d fun ξ => app a ξ = α) (app b))
      (by prove_s1) hδM ha hb hb
  · have h3 : S = lam δ fun _ => ∅ := hS.ext (isFn_lam _) fun α hα => by
      rw [app_lam hα]
      exact eq_empty_iff.2 fun x hx => h0 ⟨_, hT.2 ⟨hα, hx⟩⟩
    rw [h3]
    exact hM.s1T_mem₄ (F := fun _ d _ _ _ => lam d fun _ => ∅) (by prove_s1) hδM hδM hδM hδM

/-- Running text after Definition 6.64 (`txt:6.64-closed`): let `E` be an extender with critical point `κ`,
and let `δ ≤ κ` be a cardinal. If `E` is `δ`-closed, then `(M_E)^δ ⊆ M_E`. -/
theorem IsUltExt.isClosedSeq (hU : IsUltExt (fun _ => True) E η j M) (hκ : IsCritP j κ)
    (hδ : IsCard δ) (hδκ : δ ⊆ κ) (hE : IsClosedExt E η δ) : IsClosedSeq M δ := by
  have hM := hU.isInnerModel isInnerModel_true
  have hj := hU.isEmbedding
  have hfix : ∀ α, α ∈ δ → j α = α := fun α hα => hκ.2.1 α (hδκ α hα)
  by_cases hω : δ ∈ (omega : V)
  · exact isClosedSeq_of_mem_omega hM hω
  have hωδ : omega ≼ᶜ δ := leC_of_subset ((hδ.1.mem_or_subset isOrd_omega).resolve_left hω)
  have hjd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := hj.dt
  intro f hf h
  obtain ⟨P, -, hP⟩ := exists_fn (R := fun α p => psnd p ∈ fins η ∧ app f α = app (j (pfst p)) (psnd p)) δ
    (fun α hα => by
      obtain ⟨g, s, -, -, hs, h1⟩ := hU.exists_rep _ (h α hα)
      exact ⟨opair g s, by rwa [psnd_opair], by rw [psnd_opair, pfst_opair]; exact h1⟩)
    (DP.and (by prove_def) (DP.eq (by prove_def) (DT.app (hjd (by prove_def)) (by prove_def))))
  have hG : ∀ α, α ∈ δ → app (j (lam δ fun α => pfst (app P α))) α = j (pfst (app P α)) := fun α hα => by
    have h1 := hj.map_app (lam δ fun α => pfst (app P α)) α
    rwa [app_lam hα, hfix α hα, eq_comm] at h1
  have hS : M (lam δ fun α => psnd (app P α)) := by
    refine fins_seq_mem hM hδ hωδ (hU.isClosedExt_iff.1 hE) (fun g hg => ?_) (isFn_lam _) fun α hα => by
      rw [app_lam hα]; exact (hP α hα).1
    -- a function from `δ` to `δ` is `j(g) ∩ (δ × δ)`
    have h1 : g = j g ∩ prod δ δ := SetModel.ext fun z => by
      rw [mem_inter]
      have h2 : ∀ {a b}, a ∈ δ → b ∈ δ → j (opair a b) = opair a b := fun {a b} ha hb => by
        rw [show j (opair a b) = opair (j a) (j b) from hj.map_s1T (f := fun _ c => opair (c 0) (c 1))
          (by prove_s1) ![a, b], hfix a ha, hfix b hb]
      constructor
      · intro hz
        have hz' := hg.1 z hz
        obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz'
        exact ⟨h2 ha hb ▸ hj.mem_iff.2 hz, hz'⟩
      · rintro ⟨hz, hz'⟩
        obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz'
        rw [← h2 ha hb] at hz
        exact hj.mem_iff.1 hz
    rw [h1]
    exact hM.inter (hj.mem _) (hM.prod (hM.ord _ hδ.1) (hM.ord _ hδ.1))
  have h1 : f = lam δ fun α => app (app (j (lam δ fun α => pfst (app P α))) α)
      (app (lam δ fun α => psnd (app P α)) α) := hf.ext (isFn_lam _) fun α hα => by
    rw [app_lam hα, hG α hα, app_lam hα]
    exact (hP α hα).2
  rw [h1]
  exact hM.s1T_mem₄ (F := fun _ d a b _ => lam d fun α => app (app a α) (app b α)) (by prove_s1)
    (hM.ord _ hδ.1) (hj.mem _) hS hS

/-- Let `j : N → M` be the ultrapower embedding by an extender of length `η`, and let `γ ≥ η`. Then `j` is
also the ultrapower embedding by the `N`-extender of length `γ` that it defines. -/
theorem IsUltExt.extend (hN : IsInnerModel N) (hU : IsUltExt N E η j M) (hγ : IsOrd γ) (hηγ : η ⊆ γ) :
    IsUltExt N (derExt N j γ) γ j M := by
  have hM := hU.isInnerModel hN
  refine ⟨hU.emb, hU.def_M, hU.trans, hγ, ⟨γ, hγ, hU.emb.subset_map hN hM hγ⟩, rfl, fun y hy => ?_⟩
  obtain ⟨f, s, hf, -, hs, rfl⟩ := hU.exists_rep y hy
  obtain ⟨g, t, h1, h2, h3, h4⟩ := (lc_seedHull_iff hU.emb hN hM hγ).2 ⟨f, s, hf, fins_mono hηγ s hs, rfl⟩
  exact ⟨g, t, h1, h2, h3, h4⟩

/-- Running text after Definition 6.64 (`txt:6.64-closed`): let `E` be a `δ`-closed extender with critical point
at least `δ`, and let `E*` be the extender of length `γ` given by the ultrapower embedding `j_E`, where
`γ ≥ LTH(E)`. Then `E*` is `δ`-closed.

The notes do not state the condition `γ ≥ LTH(E)`, which holds in Theorem 6.66. Without it the remark can
fail, already for `δ = ω`. Suppose that `E` has infinitely many generators, that is, ordinals `ξ < LTH(E)`
that are not of the form `j_E(f)(s)` with `s ∈ [ξ]^{<ω}`, and let `γ` be the supremum of the first `ω`
generators. If the sequence `⟨ξ_n : n < ω⟩` of these generators belonged to the ultrapower by `E*`, then it
would be `j_{E*}(f)(s)` for a finite set `s ⊆ ξ_n`, for some `n`, and so `ξ_n` would not be a generator. -/
theorem text6_64_closed (hU : IsUltExt (fun _ => True) E η j M) (hκ : IsCritP j κ) (hδ : IsCard δ)
    (hδκ : δ ⊆ κ) (hE : IsClosedExt E η δ) (hγ : IsOrd γ) (hηγ : η ⊆ γ) :
    IsClosedExt (derExt (fun _ => True) j γ) γ δ :=
  (hU.extend isInnerModel_true hγ hηγ).isClosedExt_iff.2 fun f hf => hU.isClosedSeq hκ hδ hδκ hE f hf.isFn
    fun _ hα => (hU.isInnerModel isInnerModel_true).ord _ (hγ.mem (hf.app_mem hα))

end Woodin2019
