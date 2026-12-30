module

public import SetModel.UniversallyBaire.SystemTrees
public import Woodin2019.Section6.CorrectnessFactor

/-!
# The relations of the factor maps on ordinals

Let `N` be an inner model with the `δ`-cover and the `δ`-approximation property, and let `κ > δ` be a limit
ordinal. For measures `D` and `D'` on `V_κ` in the sense of `SetModel.IsCM` and a natural number `n`, the measure
`D'` projects to `D` if `D` consists of the sets `Z` with `u ↾ n ∈ Z` for `D'`-almost all `u`.

* `CrProj κ D D' n`: `D'` concentrates on functions with domain `n + 1` and projects to `D`.
* `CrRel`: relations on ordinals that code the relations `f'(u) ∈ f(u ↾ n)` for `D'`-almost all `u`.
* `cr_exists_relations`: the relations `f'(u) ∈ f(u ↾ n)` for `D'`-almost all `u`, between functions `f, f'` from
  `V_κ` to an ordinal, are given by relations on ordinals that belong to `N`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-- The measure `D'` on `V_κ` concentrates on the functions with domain `n + 1`, and its projection by `u ↦ u ↾ n`
is the measure `D`. -/
def CrProj [IsZF V] (κ D D' n : V) : Prop :=
  (∀ Z, Z ⊆ Vs κ → (Z ∈ D ↔ sep (Vs κ) (fun u => rst u n ∈ Z) ∈ D')) ∧
    sep (Vs κ) (fun u => IsFn u (succ n)) ∈ D'

@[defn] protected theorem DP.crProj [IsZF V] {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DP fun c => CrProj (f c) (g c) (h c) (k c) := by unfold CrProj; prove_def

/-- The value of `Cl` at `(D, f)` is an ordinal less than `θ`, for a measure `D` on `V_κ` and a function
`f : V_κ → μ`. If `D'` projects to `D`, then the value of `R` at `((D, D'), n)` is a relation `r` between the values
`Cl(D, f)` and `Cl(D', f')`, which holds exactly if `f'(u) ∈ f(u ↾ n)` for `D'`-almost all `u`. Otherwise it is the
relation `θ × θ`. -/
structure CrRel [IsZF V] (κ μ θ Cl R : V) : Prop where
  isOrd : IsOrd θ
  cl_mem : ∀ z, app Cl z ∈ θ
  spec : ∀ D D' n, D ∈ cms κ (Vs κ) → D' ∈ cms κ (Vs κ) → n ∈ (omega : V) →
    (CrProj κ D D' n ∧ (∀ β γ, opair β γ ∈ app R (opair (opair D D') n) →
        (∃ f, IsFunc f (Vs κ) μ ∧ β = app Cl (opair D f)) ∧ ∃ f, IsFunc f (Vs κ) μ ∧ γ = app Cl (opair D' f)) ∧
      ∀ f f', IsFunc f (Vs κ) μ → IsFunc f' (Vs κ) μ →
        (opair (app Cl (opair D f)) (app Cl (opair D' f')) ∈ app R (opair (opair D D') n) ↔
          sep (Vs κ) (fun u => app f' u ∈ app f (rst u n)) ∈ D')) ∨
    (¬ CrProj κ D D' n ∧ app R (opair (opair D D') n) = prod θ θ)

variable [IsZFC V] {κ D D' μ : V}

/-- If `D'` does not project to `D`, then there are sets `Z ∈ D` and `W ∈ D'` such that `u ↾ n ∉ Z` for all functions
`u ∈ W` with domain `n + 1`. -/
theorem cr_not_proj (hκ : IsLim κ) (hω : omega ∈ κ) (hD : IsCM κ (Vs κ) D) (hD' : IsCM κ (Vs κ) D') {n : V}
    (h : ¬ CrProj κ D D' n) : ∃ Z W, Z ∈ D ∧ W ∈ D' ∧ ∀ u, u ∈ W → IsFn u (succ n) → rst u n ∉ Z := by
  have hU := hD.cr_isUF hκ hω
  have hU' := hD'.cr_isUF hκ hω
  by_cases h1 : sep (Vs κ) (fun u => IsFn u (succ n)) ∈ D'
  swap
  · refine ⟨Vs κ, _, hD.cr_univ_mem hκ hω, (hU'.ultra _ fun u hu => ((mem_sep).1 hu).1).resolve_left h1,
      fun u hu hf => ((mem_sdiff.1 hu).2 ((mem_sep).2 ⟨(mem_sdiff.1 hu).1, hf⟩)).elim⟩
  have h2 : ¬ ∀ Z, Z ⊆ Vs κ → (Z ∈ D ↔ sep (Vs κ) (fun u => rst u n ∈ Z) ∈ D') := fun h2 => h ⟨h2, h1⟩
  push Not at h2
  obtain ⟨Z, hZ, h2⟩ := h2
  have hs : sep (Vs κ) (fun u => rst u n ∈ Z) ⊆ Vs κ := fun u hu => ((mem_sep).1 hu).1
  rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · refine ⟨Z, _, h2, (hU'.ultra _ hs).resolve_left h3, fun u hu _ huZ => ?_⟩
    exact (mem_sdiff.1 hu).2 ((mem_sep).2 ⟨(mem_sdiff.1 hu).1, huZ⟩)
  · refine ⟨_, _, (hU.ultra _ hZ).resolve_left h2, h3, fun u hu _ huZ => ?_⟩
    exact (mem_sdiff.1 huZ).2 ((mem_sep).1 hu).2

/-- An element of `j_D(μ)` is represented by a function with values in `μ`. -/
theorem cr_exists_rep {S : V} (hU : IsCompleteUltrafilter D S) (hμ : ∅ ∈ μ) {β : V} (hβ : β ∈ jUlt D S μ) :
    ∃ f, IsFunc f S μ ∧ β = cl D S f := by
  classical
  obtain ⟨g, hg, h1, rfl⟩ := (mem_cl hU (isFn_constFn S μ)).1 hβ
  let F : V → V := fun s => if app g s ∈ μ then app g s else ∅
  have hF : DT fun c : Fin 1 → V => F (c 0) := by
    change DT fun c : Fin 1 → V => if app g (c 0) ∈ μ then app g (c 0) else ∅
    prove_def
  have h2 : ∀ s, s ∈ S → app (lam S F) s = F s := fun s hs => app_lam hs hF
  refine ⟨lam S F, (isFn_lam S hF).isFunc fun s hs => ?_, EqU.cl_eq hU hg (isFn_lam S hF) ?_⟩
  · rw [h2 s hs]
    simp only [F]
    split_ifs with h <;> assumption
  · refine hU.ae_mono h1 fun s hs h3 => ?_
    rw [app_constFn hs] at h3
    rw [h2 s hs]; exact (ite_eq_left h3).symm

theorem cr_rst_mem_Vs (hκ : IsLim κ) (n : V) {u : V} (hu : u ∈ Vs κ) : rst u n ∈ Vs κ :=
  isTrans_mem_Vs hκ rst_subset hu

variable {N : V → Prop} {δ : V}

/-- **The relations of the factor maps** between the ultrapowers by the measures on `V_κ` belong to `N`. The value of
`Cl` at `(D, f)` is the ordinal `[f]_D`. -/
theorem cr_exists_relations (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ)
    (ha : HasApprox N δ) (hκ : IsLim κ) (hδκ : δ ∈ κ) (hμ : IsOrd μ) (hμ0 : ∅ ∈ μ) :
    ∃ θ Cl R : V, CrRel κ μ θ Cl R ∧ ∀ D D' n, D ∈ cms κ (Vs κ) → D' ∈ cms κ (Vs κ) → n ∈ (omega : V) →
      N (app R (opair (opair D D') n)) := by
  classical
  have hωκ : omega ∈ κ := hκ.1.trans hω hδκ
  have hωδ : omega ⊆ δ := hδ.1.1.1 _ hω
  have hω' := (isReg_cardSucc hωδ).2
  let S : V := cms κ (Vs κ)
  have hS : ∀ {D}, D ∈ S → IsUF D (Vs κ) ∧ IsCompl D (Vs κ) (cardSucc δ) := fun hD =>
    ⟨(mem_cms.1 hD).cr_isUF hκ hωκ, (mem_cms.1 hD).cr_isCompl hκ hωκ hδκ hωδ⟩
  have hSc : ∀ {D}, D ∈ S → IsCompleteUltrafilter D (Vs κ) := fun hD =>
    (hS hD).1.isCompleteUltrafilter (hS hD).2 hω'
  -- the function `(D, f) ↦ [f]_D`
  obtain ⟨Cl, hCl, hCl'⟩ := exists_fn (R := fun z y => IsClass (pfst z) (Vs κ) (psnd z) y)
    (prod S (funcs (Vs κ) μ)) fun z hz => by
      obtain ⟨D, f, hD, hf, rfl⟩ := mem_prod.1 hz
      rw [pfst_opair, psnd_opair]
      exact ⟨_, isClass_cl (hSc hD) (mem_funcs.1 hf).isFn⟩
  have h1 : ∀ {D f}, D ∈ S → IsFunc f (Vs κ) μ → app Cl (opair D f) = cl D (Vs κ) f := fun {D f} hD hf => by
    have h2 := hCl' (opair D f) (opair_mem_prod.2 ⟨hD, mem_funcs.2 hf⟩)
    rw [pfst_opair, psnd_opair] at h2
    exact IsClass.unique (hSc hD) h2 (isClass_cl (hSc hD) hf.isFn)
  have hO : ∀ {z}, z ∈ ran Cl → IsOrd z := fun hz => by
    obtain ⟨w, hw⟩ := mem_ran.1 hz
    obtain ⟨w', hw', h2⟩ := hCl.mem_iff.1 hw
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
    obtain ⟨D, f, hD, hf, rfl⟩ := mem_prod.1 hw'
    rw [h1 hD (mem_funcs.1 hf)]
    refine IsOrd.mem ((isEmbedding_jUlt (hSc hD)).isOrd_iff.2 hμ) ((cl_mem_jUlt_iff (hSc hD)
      (mem_funcs.1 hf).isFn).2 ((hSc hD).ae_of_forall fun s hs => (mem_funcs.1 hf).app_mem hs))
  let θ : V := succ (sUnion (ran Cl))
  have hθ : IsOrd θ := (isOrd_sUnion fun z hz => hO hz).succ
  have hθ0 : ∅ ∈ θ := (isOrd_empty.mem_or_subset hθ).resolve_right fun h =>
    notMem_empty _ (h _ (mem_succ.2 (.inr rfl)))
  have hClθ : ∀ z, app Cl z ∈ θ := fun z => by
    by_cases hz : z ∈ prod S (funcs (Vs κ) μ)
    · have h2 : app Cl z ∈ ran Cl := hCl.mem_ran_iff.2 ⟨z, hz, rfl⟩
      exact ((hO h2).mem_succ_iff (isOrd_sUnion fun z hz => hO hz)).2 (subset_sUnion h2)
    · rw [app_eq_empty (hCl.dom_eq ▸ hz)]; exact hθ0
  obtain ⟨R, -, hR⟩ := exists_fn (R := fun z r => N r ∧
      ((CrProj κ (pfst (pfst z)) (psnd (pfst z)) (psnd z) ∧ (∀ β γ, opair β γ ∈ r →
          (∃ f, IsFunc f (Vs κ) μ ∧ β = app Cl (opair (pfst (pfst z)) f)) ∧
            ∃ f, IsFunc f (Vs κ) μ ∧ γ = app Cl (opair (psnd (pfst z)) f)) ∧
          ∀ f f', IsFunc f (Vs κ) μ → IsFunc f' (Vs κ) μ →
            (opair (app Cl (opair (pfst (pfst z)) f)) (app Cl (opair (psnd (pfst z)) f')) ∈ r ↔
              sep (Vs κ) (fun u => app f' u ∈ app f (rst u (psnd z))) ∈ psnd (pfst z))) ∨
        (¬ CrProj κ (pfst (pfst z)) (psnd (pfst z)) (psnd z) ∧ r = prod θ θ)))
    (prod (prod S S) omega) (fun z hz => by
      obtain ⟨p, n, hp, hn, rfl⟩ := mem_prod.1 hz
      obtain ⟨D, D', hD, hD', rfl⟩ := mem_prod.1 hp
      simp only [pfst_opair, psnd_opair]
      by_cases h : CrProj κ D D' n
      · obtain ⟨r, hr, h2, h3⟩ := cr_exists_factor_rel hN hδ hω hc ha (hS hD).1 (hS hD).2 (hS hD').1 (hS hD').2
          (p := fun u => rst u n) (by prove_def) (fun u hu => cr_rst_mem_Vs hκ n hu) h.1 hμ
        refine ⟨r, hr, .inl ⟨h, fun β γ hβγ => ?_, fun f f' hf hf' => ?_⟩⟩
        · obtain ⟨h4, h5⟩ := opair_mem_prod.1 (h2 _ hβγ)
          obtain ⟨f, hf, rfl⟩ := cr_exists_rep (hSc hD) hμ0 h4
          obtain ⟨f', hf', rfl⟩ := cr_exists_rep (hSc hD') hμ0 h5
          exact ⟨⟨f, hf, (h1 hD hf).symm⟩, f', hf', (h1 hD' hf').symm⟩
        · rw [h1 hD hf, h1 hD' hf']; exact h3 f f' hf hf'
      · exact ⟨prod θ θ, hN.s1T_mem₄ (F := fun _ a b _ _ => prod a b) (by prove_s1) (hN.ord _ hθ)
          (hN.ord _ hθ) (hN.ord _ hθ) (hN.ord _ hθ), .inr ⟨h, rfl⟩⟩)
    ((hN.dp (.var _)).and (by prove_def))
  have h2 : ∀ D D' n, D ∈ cms κ (Vs κ) → D' ∈ cms κ (Vs κ) → n ∈ (omega : V) → _ := fun D D' n hD hD' hn =>
    hR (opair (opair D D') n) (opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨hD, hD'⟩, hn⟩)
  simp only [pfst_opair, psnd_opair] at h2
  exact ⟨θ, Cl, R, ⟨hθ, hClθ, fun D D' n hD hD' hn => (h2 D D' n hD hD' hn).2⟩,
    fun D D' n hD hD' hn => (h2 D D' n hD hD' hn).1⟩

end Woodin2019
