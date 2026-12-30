module

public import SetModel.UniversallyBaire.MartinSolovay
public import SetModel.UniversallyBaire.Agreement
public import Woodin2019.Section6.CorrectnessRelations
public import Woodin2019.Section6.CorrectnessCond

/-!
# The Martin–Solovay tree on ordinals of a countable system of measures

Let `k : V → U` be an end embedding, let `σ ∈ U` be an `ω`-sequence of measures of `V` on `V_κ`, and let `E ∈ U` be
a relation between numbers and finite sequences of numbers. The pair `(σ, E)` codes the set of the reals `x`
with `Coded σ E x`. Let `R ∈ V` give the relations on ordinals of `CrRel`.

* `crRho R σ`: the `ω`-sequence of the relations `R((σ(a), σ(b)), n)`.
* `cr_not_coded`: a real in the projection of the tree given by `E` and `crRho R σ` is not in the coded set.
* `cr_mem_of_mem_proj₂`: in every outer model, the projection of the tree contains the projection of the second tree
  of `SetModel.Generic.isUB_of_measures`, whose nodes are functions of `V`. A function `f` is replaced by the
  ordinal `[f]_{σ(a)}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u v

/-- The `ω`-sequence of the values of `R` at the triples `((σ(a), σ(b)), n)`. -/
noncomputable def crRho {U : Type v} [L.Structure U] [IsZF U] (R σ : U) : U := lam omega fun m =>
  app R (opair (opair (app σ (prl (prl m))) (app σ (prr (prl m)))) (prr m))

theorem crRho_app {U : Type v} [L.Structure U] [IsZF U] (R σ : U) {a b n : U} (ha : a ∈ (omega : U))
    (hb : b ∈ (omega : U)) (hn : n ∈ (omega : U)) :
    app (crRho R σ) (pr (pr a b) n) = app R (opair (opair (app σ a) (app σ b)) n) := by
  have h := pr_mem ha hb
  rw [crRho, app_lam (pr_mem h hn), prl_pr h hn, prr_pr h hn, prl_pr ha hb, prr_pr ha hb]

variable {V : Type u} {U : Type u} [L.Structure V] [L.Structure U] [IsZFC V] [IsZFC U] {k : EndEmb V U}
  {κ μ θ Cl R : V}

/-- There is no infinite descending sequence of sets. -/
theorem cr_no_descent {f : U → U} (hf : DT fun c : Fin 1 → U => f (c 0)) {m : U} (hm : m ∈ (omega : U))
    (h : ∀ n, n ∈ (omega : U) → m ⊆ n → f (succ n) ∈ f n) : False := by
  have hf' : ∀ {n : ℕ} {g : (Fin n → U) → U}, DT g → DT fun c => f (g c) := fun hg =>
    hf.subst (t := fun _ => _) fun _ => hg
  obtain ⟨y, hy, h1⟩ := exists_disjoint (x := repl (sep omega fun n => m ⊆ n) f)
    (nonempty_iff.2 ⟨f m, (mem_repl).2 ⟨m, (mem_sep).2 ⟨hm, Subset.refl _⟩, rfl⟩⟩)
  obtain ⟨n, hn, rfl⟩ := (mem_repl).1 hy
  obtain ⟨hn, hmn⟩ := (mem_sep).1 hn
  exact h1 _ (h n hn hmn) ((mem_repl).2 ⟨_, (mem_sep).2 ⟨succ_mem_omega hn, fun z hz =>
    mem_succ.2 (.inl (hmn z hz))⟩, rfl⟩)

/-- **The tree is disjoint from the coded set.** Let `x` be in the projection of the tree on ordinals, and suppose
that `(σ, E)` codes `x` by `e`. The sequence `⟨σ(e(n))⟩` is countably complete, so for large `n` the measure
`σ(e(n + 1))` projects to `σ(e(n))`. The branch gives ordinals `β_n = [f_n]` with `f_{n+1}(u) ∈ f_n(u ↾ n)` for
`σ(e(n + 1))`-almost all `u`, and a thread through these sets gives an infinite descending sequence. -/
theorem cr_not_coded (hκ : IsLim κ) (hω : omega ∈ κ) (hr : CrRel κ μ θ Cl R) {σ E ν x Y : U}
    (hσ : IsFunc σ omega (k (cms κ (Vs κ))))
    (hν : ∀ s, s ∈ fins (prod (omega : U) omega) → ∃ j, j ∈ (omega : U) ∧ app ν j = s)
    (hx : x ∈ proj (iniTree Y (CrCond E ν (crRho (k R) σ))) Y) : ¬ Coded σ E x := by
  rintro ⟨e, he, hcc, heE⟩
  obtain ⟨b, -, hb⟩ := cr_exists_step hν hx he heE
  let h : U := lam omega fun n => app σ (app e n)
  have hh : ∀ n, n ∈ (omega : U) → app h n = app σ (app e n) := fun n hn => app_lam hn
  -- the measures of the sequence
  have hD : ∀ n, n ∈ (omega : U) → ∃ D, D ∈ cms κ (Vs κ) ∧ app h n = k D := fun n hn => by
    obtain ⟨D, hD, h1⟩ := k.mem_map.1 (hσ.app_mem (he.app_mem hn))
    exact ⟨D, hD, (hh n hn).trans h1⟩
  have hi : ∀ n, n ∈ (omega : U) → ∀ Z W, Z ∈ app h n → W ∈ app h n → Z ∩ W ∈ app h n :=
    fun n hn Z W hZ hW => by
      obtain ⟨D, hD, h1⟩ := hD n hn
      rw [h1] at hZ hW ⊢
      obtain ⟨Z, hZ₀, rfl⟩ := k.mem_map.1 hZ
      obtain ⟨W, hW₀, rfl⟩ := k.mem_map.1 hW
      rw [← k.map_inter, k.mem_iff]; exact (mem_cms.1 hD).inter_mem hκ hω hZ₀ hW₀
  have hne : ∀ n, n ∈ (omega : U) → ∃ Z, Z ∈ app h n := fun n hn => by
    obtain ⟨D, hD, h1⟩ := hD n hn
    exact ⟨_, h1 ▸ k.mem_iff.2 ((mem_cms.1 hD).cr_univ_mem hκ hω)⟩
  obtain ⟨m, hm, h1⟩ := hcc.cr_eventually hi hne
  -- the relations of the branch
  have h2 : ∀ n, n ∈ (omega : U) → m ⊆ n → ∃ D D' n₀, D ∈ cms κ (Vs κ) ∧ D' ∈ cms κ (Vs κ) ∧
      n₀ ∈ (omega : V) ∧ app h n = k D ∧ app h (succ n) = k D' ∧ n = k n₀ ∧
        (∃ f, IsFunc f (Vs κ) μ ∧ app b n = k (app Cl (opair D f))) ∧
          ∀ f f', IsFunc f (Vs κ) μ → IsFunc f' (Vs κ) μ → app b n = k (app Cl (opair D f)) →
            app b (succ n) = k (app Cl (opair D' f')) →
              sep (Vs κ) (fun u => app f' u ∈ app f (rst u n₀)) ∈ D' := fun n hn hmn => by
    have hn' := succ_mem_omega hn
    obtain ⟨D, hD₁, h3⟩ := hD n hn
    obtain ⟨D', hD₂, h4⟩ := hD _ hn'
    obtain ⟨n₀, hn₀, rfl⟩ := k.exists_omega hn
    have h5 := hb _ hn
    rw [crRho_app _ _ (he.app_mem hn) (he.app_mem hn') hn, ← hh _ hn, ← hh _ hn', h3, h4, ← k.map_opair,
      ← k.map_opair, ← k.map_app] at h5
    have h6 : CrProj κ D D' n₀ := by
      by_contra h6
      obtain ⟨Z, W, hZ, hW, h7⟩ := cr_not_proj hκ hω (mem_cms.1 hD₁) (mem_cms.1 hD₂) h6
      obtain ⟨u, hu, h8, h9⟩ := h1 _ hn hmn (k Z) (k W) (h3 ▸ k.mem_iff.2 hZ) (h4 ▸ k.mem_iff.2 hW)
      obtain ⟨u, hu', rfl⟩ := k.mem_map.1 hu
      rw [← k.map_succ, k.isFn_iff] at h8
      rw [← k.map_rst, k.mem_iff] at h9
      exact h7 u hu' h8 h9
    obtain ⟨-, h7, h8⟩ := (hr.spec D D' n₀ hD₁ hD₂ hn₀).resolve_right fun h => h.1 h6
    obtain ⟨w, hw, h9⟩ := k.mem_map.1 h5
    obtain ⟨β, γ, rfl⟩ : ∃ β γ, w = opair β γ :=
      ⟨pfst w, psnd w, k.eq_iff.1 (by
        rw [k.map_opair, k.map_pfst, k.map_psnd, ← h9, pfst_opair, psnd_opair])⟩
    rw [k.map_opair] at h9
    obtain ⟨h9, h10⟩ := opair_inj.1 h9
    obtain ⟨⟨f, hf, rfl⟩, -⟩ := h7 _ _ hw
    refine ⟨D, D', n₀, hD₁, hD₂, hn₀, h3, h4, rfl, ⟨f, hf, h9⟩, fun f₁ f₂ hf₁ hf₂ h11 h12 => ?_⟩
    rw [h11, h12, ← k.map_opair, k.mem_iff] at h5
    exact (h8 f₁ f₂ hf₁ hf₂).1 h5
  -- functions that represent the ordinals of the branch
  obtain ⟨φ, -, hφ⟩ := exists_fn (R := fun n f => m ⊆ n → f ∈ k (funcs (Vs κ) μ) ∧
      app b n = app (k Cl) (opair (app h n) f)) omega fun n hn => by
    by_cases hmn : m ⊆ n
    · obtain ⟨D, D', n₀, hD₁, hD₂, hn₀, h3, h4, rfl, ⟨f, hf, h9⟩, -⟩ := h2 n hn hmn
      exact ⟨k f, fun _ => ⟨k.mem_iff.2 (mem_funcs.2 hf), by rw [h9, h3, k.map_app, k.map_opair]⟩⟩
    · exact ⟨∅, fun h => absurd h hmn⟩
  let P : U → U → Prop := fun n u => ∀ i, i ∈ (omega : U) → n = succ i → m ⊆ i →
    app (app φ (succ i)) u ∈ app (app φ i) (rst u i)
  obtain ⟨t, -, m', hm', h3⟩ := hcc (lam omega fun n => sep (k (Vs κ)) (P n)) fun n hn => by
    rw [app_lam (F := fun n => sep (k (Vs κ)) (P n)) hn (by simp only [P]; prove_def)]
    by_cases h4 : ∃ i, i ∈ (omega : U) ∧ n = succ i ∧ m ⊆ i
    · obtain ⟨i, hi', rfl, hmi⟩ := h4
      obtain ⟨D, D', n₀, hD₁, hD₂, hn₀, h5, h6, rfl, -, h8⟩ := h2 i hi' hmi
      obtain ⟨h9, h10⟩ := hφ _ hi' hmi
      obtain ⟨h11, h12⟩ := hφ _ hn (Subset.trans hmi fun z hz => mem_succ.2 (.inl hz))
      obtain ⟨f, hf, h13⟩ := k.mem_map.1 h9
      obtain ⟨f', hf', h14⟩ := k.mem_map.1 h11
      rw [h5, h13, ← k.map_opair, ← k.map_app] at h10
      rw [h6, h14, ← k.map_opair, ← k.map_app] at h12
      have h15 := h8 f f' (mem_funcs.1 hf) (mem_funcs.1 hf') h10 h12
      have h16 : app h (succ (k n₀)) = k D' := h6
      change _ ∈ app h _
      rw [h16]
      have h17 : sep (k (Vs κ)) (P (succ (k n₀))) =
          k (sep (Vs κ) fun u => app f' u ∈ app f (rst u n₀)) := (k.eq_of fun z => ⟨fun hz => ?_, ?_⟩).symm
      · rw [h17]; exact k.mem_iff.2 h15
      · obtain ⟨hz, h18⟩ := (mem_sep).1 hz
        obtain ⟨u, hu, rfl⟩ := k.mem_map.1 hz
        have h19 := h18 _ hi' rfl hmi
        rw [h13, h14, ← k.map_rst, ← k.map_app, ← k.map_app, k.mem_iff] at h19
        exact ⟨u, (mem_sep).2 ⟨hu, h19⟩, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨hu, h18⟩ := (mem_sep).1 hu
        refine (mem_sep).2 ⟨k.mem_iff.2 hu, fun i _ h19 _ => ?_⟩
        obtain rfl := succ_inj h19
        rw [h13, h14, ← k.map_rst, ← k.map_app, ← k.map_app, k.mem_iff]; exact h18
    · have h5 : sep (k (Vs κ)) (P n) = k (Vs κ) := SetModel.ext fun u =>
        ⟨fun hu => ((mem_sep).1 hu).1, fun hu => (mem_sep).2 ⟨hu, fun i hi' h5 hmi => (h4 ⟨i, hi', h5, hmi⟩).elim⟩⟩
      obtain ⟨D, hD', h6⟩ := hD n hn
      rw [h5]; change _ ∈ app h n
      rw [h6]; exact k.mem_iff.2 ((mem_cms.1 hD').cr_univ_mem hκ hω)
  -- a thread gives a descending sequence
  have hmm := isOrd_omega.union_mem hm hm'
  refine cr_no_descent (f := fun n => app (app φ n) (rst t n)) (by prove_def) hmm fun n hn h4 => ?_
  have h5 := h3 _ (succ_mem_omega hn) fun z hz => mem_succ.2 (.inl (h4 z (mem_union.2 (.inr hz))))
  rw [app_lam (F := fun n => sep (k (Vs κ)) (P n)) (succ_mem_omega hn) (by simp only [P]; prove_def)] at h5
  have h6 := ((mem_sep).1 h5).2 n hn rfl fun z hz => h4 z (mem_union.2 (.inl hz))
  rwa [rst_rst fun z hz => mem_succ.2 (.inl hz)] at h6

/-- **The tree on ordinals and the tree of functions.** In every outer model the projection of the tree on ordinals
contains the projection of the second tree of `SetModel.Generic.isUB_of_measures`: replace the function `f` with the
index `s` by the ordinal `[f]_{σ(a)}`, where `a` is the last element of `s`. -/
theorem cr_mem_of_mem_proj₂ {X : Type v} [L.Structure X] [IsZF X] (j : EndEmb U X) (hκ : IsLim κ)
    (hω : omega ∈ κ) (hr : CrRel κ (succ μ) θ Cl R) {σ E ν π α : U} {x : X}
    (hσ : IsFunc σ omega (k (cms κ (Vs κ))))
    (hx : x ∈ proj (j (iniTree α (Cond₂ π E ν (k (decR κ (funcs (Vs κ) (succ μ)))) σ))) (j α)) :
    x ∈ proj (j (iniTree (k θ) (CrCond E ν (crRho (k R) σ)))) (j (k θ)) := by
  obtain ⟨hxf, y, hy, hyT⟩ := mem_proj.1 hx
  -- the ordinals
  let Γ : U → U → U := fun l a =>
    app (k Cl) (opair (app σ (app (app ν l) (sUnion (dom (app ν l))))) (app π a))
  let Γ' : X → X → X := fun l a =>
    app (j (k Cl)) (opair (app (j σ) (app (app (j ν) l) (sUnion (dom (app (j ν) l))))) (app (j π) a))
  have hΓ : ∀ l a, j (Γ l a) = Γ' (j l) (j a) := fun l a => by
    simp only [Γ, Γ', j.map_app, j.map_opair, j.map_sUnion, j.map_dom]
  have hΓθ : ∀ l a, Γ l a ∈ k θ := fun l a => by
    have h1 : ∀ z, app (k Cl) z ∈ k θ := fun z => by
      by_cases hz : z ∈ dom (k Cl)
      · rw [← k.map_dom] at hz
        obtain ⟨w, -, rfl⟩ := k.mem_map.1 hz
        rw [← k.map_app, k.mem_iff]; exact hr.cl_mem w
      · rw [app_eq_empty hz, ← k.map_empty, k.mem_iff]
        exact (isOrd_empty.mem_or_subset hr.isOrd).resolve_right fun h => notMem_empty _ (h _ (hr.cl_mem ∅))
    exact h1 _
  let y' : X := lam omega fun l => Γ' l (app y l)
  have hy'a : ∀ l, l ∈ (omega : X) → app y' l = Γ' l (app y l) := fun l hl => app_lam hl
  have hy' : IsFunc y' omega (j (k θ)) := (isFn_lam _).isFunc fun n hn => by
    rw [show app y' n = _ from hy'a n hn]
    obtain ⟨n, -, rfl⟩ := j.exists_omega hn
    obtain ⟨a, -, ha⟩ := j.mem_map.1 (hy.app_mem hn)
    rw [ha, ← hΓ, j.mem_iff]; exact hΓθ _ _
  refine j.mem_proj_iniTree (by prove_def) hxf hy' fun l s t hl hs ht hsx hty j₁ j₂ n hj₁ hj₂ hn
    h1 h2 h3 => ?_
  have hsl : succ l ∈ (omega : U) := succ_mem_omega hl
  -- the stage of the branch of the other tree
  obtain ⟨t₀, ht₀, h4⟩ := j.exists_fin_func hsl (hy.rst (mem_omega_subset (j.mem_omega_iff.2 hsl)))
  have h5 := hyT _ (j.mem_omega_iff.2 hsl)
  rw [← hsx, h4, ← j.map_opair, j.mem_iff] at h5
  obtain ⟨m, -, s', t', hs', -, h6, h7⟩ := (mem_iniTree (by prove_def)).1 h5
  obtain ⟨rfl, rfl⟩ := opair_inj.1 h6
  obtain rfl := hs.dom_eq.symm.trans hs'.dom_eq
  have h8 := h7 l (mem_succ.2 (.inr rfl)) j₁ j₂ n hj₁ hj₂ hn h1 h2
  rw [hs.rst_self, ht₀.rst_self] at h8
  have h8 := h8 h3
  have h9 : ∀ m, m ∈ succ l → app t m = Γ m (app t₀ m) := fun m hm => j.eq_iff.1 (by
    have hm' := j.mem_iff.2 hm
    have hls := mem_omega_subset (j.mem_omega_iff.2 hsl)
    rw [hΓ, j.map_app, j.map_app, hty, ← h4, hy'.app_rst hls hm', hy.app_rst hls hm', hy'a _ (hls _ hm')])
  have hnω := mem_omega_subset hl n hn
  have hd₂ : sUnion (dom (app ν j₂)) = succ n := by
    rw [h1.dom_eq]; exact sUnion_succ (isOrd_of_mem_omega (succ_mem_omega hnω)).1
  have h10 : IsFunc (app ν j₁) (succ n) omega := by
    rw [h2]; exact h1.rst fun z hz => mem_succ.2 (.inl hz)
  have hd₁ : sUnion (dom (app ν j₁)) = n := by
    rw [h10.dom_eq]; exact sUnion_succ (isOrd_of_mem_omega hnω).1
  have h11 : app (app ν j₁) n = app (app ν j₂) n := by
    rw [h2, h1.app_rst (fun z hz => mem_succ.2 (.inl hz)) (mem_succ.2 (.inr rfl))]
  have ha := h10.app_mem (mem_succ.2 (.inr rfl))
  have hb := h1.app_mem (mem_succ.2 (.inr rfl))
  rw [h11] at ha
  rw [h9 _ hj₁, h9 _ hj₂, crRho_app _ _ ha hb hnω]
  simp only [Γ]
  rw [hd₁, hd₂, h11]
  obtain ⟨D, hD, h12⟩ := k.mem_map.1 (hσ.app_mem ha)
  obtain ⟨D', hD', h13⟩ := k.mem_map.1 (hσ.app_mem hb)
  obtain ⟨n₀, hn₀, rfl⟩ := k.exists_omega hnω
  rw [h13] at h8
  obtain ⟨w, hw, h14⟩ := k.mem_map.1 h8
  have h15 : app π (app t₀ j₁) = k (pfst (pfst w)) := by
    rw [k.map_pfst, k.map_pfst, ← h14, pfst_opair, pfst_opair]
  have h16 : app π (app t₀ j₂) = k (psnd (pfst w)) := by
    rw [k.map_psnd, k.map_pfst, ← h14, pfst_opair, psnd_opair]
  rw [h15, h16] at h14 ⊢
  rw [← k.map_opair, ← k.map_opair, ← k.map_opair, k.eq_iff] at h14
  rw [← h14] at hw
  obtain ⟨⟨⟨hf, hf'⟩, -, -⟩, h17⟩ := mem_decR.1 hw
  rw [h12, h13, ← k.map_opair, ← k.map_opair, ← k.map_opair, ← k.map_opair, ← k.map_app, ← k.map_app,
    ← k.map_app, ← k.map_opair, k.mem_iff]
  rcases hr.spec D D' n₀ hD hD' hn₀ with ⟨h18, -, h19⟩ | ⟨-, h18⟩
  · refine (h19 _ _ (mem_funcs.1 hf) (mem_funcs.1 hf')).2 ((mem_cms.1 hD').up _ _
      ((mem_cms.1 hD').inter_mem hκ hω h17 h18.2) (fun u hu => ?_) fun u hu => ((mem_sep).1 hu).1)
    obtain ⟨hu, hu'⟩ := mem_inter.1 hu
    exact (mem_sep).2 ⟨((mem_sep).1 hu).1, ((mem_sep).1 hu).2 ((mem_sep).1 hu').2⟩
  · rw [h18]; exact opair_mem_prod.2 ⟨hr.cl_mem _, hr.cl_mem _⟩

end Woodin2019
