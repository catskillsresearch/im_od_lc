module

public import Woodin2019.Section1.ExtendersBasic

/-!
# The ultrapower by an extender as the collapse of a hull (Section 1.4)

Let `j : N → M` be an elementary embedding between inner models, let `η` be an ordinal and let `E` be the
`N`-extender of length `η` defined by `j`. The class `X_E = {j(f)(s) | f : [η̄]^{<ω} → N, f ∈ N, s ∈ [η]^{<ω}}`
is `seedHull N j η`.

* `extUltCls N j η`, `extUltEmb N j η`: the transitive collapse `M_E` of `X_E` and the induced embedding
  `j_E : N → M_E`.
* `text1_4_hull`: `X_E ≺ M`.
* `text1_4_collapse`: the inverse `π_E : M_E → M` of the collapse is an elementary embedding with
  `j = π_E ∘ j_E`, and this determines `j_E`.
* `text1_4_collapse_crit`: if `X_E ≠ M`, then `CRT(π_E) ≥ η` is the least ordinal that is not in `X_E`.
* `text1_4_ultrapower`: `E` is the extender of length `η` given by `j_E`, and `M_E` is the ultrapower of `N`
  by `E`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The class `M_E`: the transitive collapse of `X_E`. -/
def extUltCls (N : V → Prop) (j : V → V) (η y : V) : Prop :=
  ∃ x, seedHull N j η x ∧ y = clsCol (seedHull N j η) x

/-- The embedding `j_E : N → M_E` that `j` induces: `j_E(x)` is the collapse of `j(x)`. -/
noncomputable def extUltEmb (N : V → Prop) (j : V → V) (η x : V) : V := clsCol (seedHull N j η) (j x)

end Defs

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ} {N M : V → Prop} {j π : V → V} {η : V}
  (h : IsClassEmb j N M) (hN : IsInnerModel N) (hM : IsInnerModel M)

include h hN hM

/-- Running text of Section 1.4 (`txt:1.4-hull`): the class `X_E` is an elementary submodel of `M`. A
formula with parameters in `X_E` holds in `X_E` if and only if it holds in `M`, by the criterion of Tarski
and Vaught. -/
theorem text1_4_hull (hη : IsOrd η) : (∀ x, seedHull N j η x → M x) ∧
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (c : Fin n → V), (∀ i, seedHull N j η (c i)) →
      (RC (seedHull N j η) φ c ↔ RC M φ c) := by
  refine ⟨fun x hx => lc_seedHull_sub h hN hM hη hx, fun {n} φ => ?_⟩
  induction φ with
  | falsum => exact fun _ _ => Iff.rfl
  | equal s t => exact fun _ _ => Iff.rfl
  | rel r ts => exact fun _ _ => Iff.rfl
  | imp φ ψ ih₁ ih₂ => exact fun c hc => imp_congr (ih₁ c hc) (ih₂ c hc)
  | @all n φ ih =>
    intro c hc
    have hc' : ∀ x, seedHull N j η x → ∀ i, seedHull N j η ((Fin.snoc c x : Fin (n + 1) → V) i) :=
      fun x hx i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rwa [Fin.snoc_last]
        · rw [Fin.snoc_castSucc]; exact hc i
    change (∀ x, _ → RC _ φ (Fin.snoc c x)) ↔ ∀ x, M x → RC M φ (Fin.snoc c x)
    constructor
    · intro h1
      by_contra h2
      push Not at h2
      obtain ⟨x, hx, h3⟩ := lc_tarskiVaught h hN hM hη φ.not hc h2
      exact h3 ((ih _ (hc' x hx)).1 (h1 x hx))
    · exact fun h1 x hx => (ih _ (hc' x hx)).2 (h1 x (lc_seedHull_sub h hN hM hη hx))

/-- Running text of Section 1.4 (`txt:1.4-ultrapower`): the class `M_E` is an inner model, the induced
map `j_E : N → M_E` is an elementary embedding, `E` is the extender of length `η` given by `j_E`, and `M_E`
is the ultrapower of `N` by `E`. -/
theorem text1_4_ultrapower (hη : IsOrd η) : IsInnerModel (extUltCls N j η) ∧
    IsClassEmb (extUltEmb N j η) N (extUltCls N j η) ∧ derExt N (extUltEmb N j η) η = derExt N j η ∧
      IsUltExt N (derExt N j η) η (extUltEmb N j η) (extUltCls N j η) := by
  have hU := lc_exists_ult h hN hM hη
  exact ⟨hU.isInnerModel hN, hU.emb, hU.eq.symm, hU⟩

/-- Running text of Section 1.4 (`txt:1.4-collapse`): the inverse `π_E : M_E → M` of the transitive collapse
of `X_E` is an elementary embedding with `j = π_E ∘ j_E`, and `j_E` is the only map with this property. -/
theorem text1_4_collapse (hη : IsOrd η) : ∃ π : V → V,
    (∀ x, seedHull N j η x → π (clsCol (seedHull N j η) x) = x) ∧ IsClassEmb π (extUltCls N j η) M ∧
      (∀ x, N x → j x = π (extUltEmb N j η x)) ∧
        ∀ i : V → V, (∀ x, N x → extUltCls N j η (i x) ∧ j x = π (i x)) → ∀ x, N x → i x = extUltEmb N j η x := by
  have hX := lc_dp_seedHull h hN (η := η)
  have he := lc_seedHull_ext h hN hM hη
  have hX' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => seedHull N j η (f c) :=
    fun hf => DP.comp₁ hX hf
  obtain ⟨π, hπ, h1⟩ := lc_exists_dt
    (R := fun y u => seedHull N j η u ∧ y = clsCol (seedHull N j η) u)
    ((hX' (.var 1)).and (.eq (.var 0) (DT.lc_clsCol hX (.var 1)))) fun y u v hu hv =>
      (lc_clsCol_iso hX he hu.1 hv.1).1.1 (hu.2.symm.trans hv.2)
  have h2 : ∀ x, seedHull N j η x → π (clsCol (seedHull N j η) x) = x := fun x hx => h1 _ _ ⟨hx, rfl⟩
  have h3 : ∀ x, N x → j x = π (extUltEmb N j η x) := fun x hx => (h2 _ (lc_seedHull_map h hN hM hη hx)).symm
  refine ⟨π, h2, ⟨hπ, ?_, fun φ c hc => ?_⟩, h3, fun i hi x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (h2 x hx).symm ▸ lc_seedHull_sub h hN hM hη hx
  · choose x hx hcx using hc
    obtain rfl : c = fun i => clsCol (seedHull N j η) (x i) := funext hcx
    rw [show (fun i => π (clsCol (seedHull N j η) (x i))) = x from funext fun i => h2 _ (hx i)]
    exact (lc_rC_clsCol h hN hM hη φ hx).symm
  · obtain ⟨⟨y, hy, h4⟩, h5⟩ := hi x hx
    rw [h4, h2 y hy] at h5
    rw [h4, ← h5]
    rfl

/-- Running text of Section 1.4 (`txt:1.4-collapse-crit`): if `X_E ≠ M`, then the critical point of `π_E`
exists, it is at least `η`, and it is the least ordinal that does not belong to `X_E`. If `π_E` is the
identity, then `M_E` and `M` have the same sets of each rank, and so `X_E = M`. -/
theorem text1_4_collapse_crit (hη : IsOrd η) (hπ : IsClassEmb π (extUltCls N j η) M)
    (h1 : ∀ x, seedHull N j η x → π (clsCol (seedHull N j η) x) = x)
    (hne : ∃ x, M x ∧ ¬ seedHull N j η x) :
    ∃ γ, IsCritP π γ ∧ η ⊆ γ ∧ ¬ seedHull N j η γ ∧ ∀ α, α ∈ γ → seedHull N j η α := by
  obtain ⟨hE, -⟩ := text1_4_ultrapower h hN hM hη
  have hX := lc_dp_seedHull h hN (η := η)
  -- the fixed points of `π_E` are in `X_E`
  have h2 : ∀ y, extUltCls N j η y → π y = y → seedHull N j η y := by
    rintro _ ⟨x, hx, rfl⟩ h3
    rw [h1 x hx] at h3
    exact h3 ▸ hx
  obtain ⟨γ, hγ⟩ := text1_4_moved hπ hE hM (by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx, h3⟩ := hne
    have hα := (isOrd_rk x).succ
    have h4 := ld_emb_Vs hE hM hπ hα
    rw [hcon _ (hE.Vs_mem hα), hcon _ (hE.ord _ hα)] at h4
    have h5 : x ∈ sep (Vs (succ (rk x))) M := (mem_sep hM.definable).2
      ⟨(mem_Vs hα).2 (mem_succ.2 (.inr rfl)), hx⟩
    have h6 := ((mem_sep hE.definable).1 (h4 ▸ h5)).2
    exact h3 (h2 x h6 (hcon x h6)))
  have h3 : ∀ α, α ∈ γ → seedHull N j η α := fun α hα =>
    h2 α (hE.ord _ (hγ.1.mem hα)) (hγ.2.1 α hα)
  refine ⟨γ, hγ, (hγ.1.mem_or_subset hη).resolve_left fun h4 => hγ.2.2 ?_, fun h4 => ?_, h3⟩
  · have h5 := h1 γ (lc_subset_seedHull h hN hM hη h4)
    rwa [lc_clsCol_eq_self hX hη.1 (fun z hz => lc_subset_seedHull h hN hM hη hz) h4] at h5
  · have h5 := h1 γ h4
    have hy : extUltCls N j η (clsCol (seedHull N j η) γ) := ⟨γ, h4, rfl⟩
    set y := clsCol (seedHull N j η) γ
    have hO : IsOrd y := (hπ.isOrd_iff hE hM hy).1 (h5.symm ▸ hγ.1)
    rcases hO.trichotomy hγ.1 with h6 | h6 | h6
    · exact mem_irrefl y (by rwa [← (hγ.2.1 y h6).symm.trans h5] at h6)
    · exact hγ.2.2 (h6 ▸ h5)
    · have h7 := (hπ.mem_iff hE hM (hE.ord _ hγ.1) hy).2 h6
      rw [h5] at h7
      exact mem_irrefl _ (hπ.subset_map hE hM hγ.1 _ h7)

end Woodin2019
