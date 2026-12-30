module

public import Woodin2019.Section1.LargeCardinalsSupercompact
public import SetModel.Embeddings.SetEmbeddings
public import SetModel.Embeddings.SetEmbeddings
public import SetModel.SetTheory.DerivedMeasures

/-!
# Elementary embeddings of rank-initial segments and extendible cardinals (Section 1.3)

* `lemma1_25`, `text1_3_crt`: an elementary embedding `π : V_α → V_β` that fixes the ordinals below
  `α` is the identity, so a nontrivial one has a critical point.
* `lc_map_Vs`, `lc_isNormalMeasure_der`: an elementary embedding `π : V_{Λ+1} → V_{π(Λ)+1}` with
  critical point `κ`, and the normal fine ultrafilter `{A ⊆ P_κ(l) | π[l] ∈ π(A)}`.
* `definition1_26`: extendible cardinals.
* `lemma1_27`: an extendible cardinal is supercompact and a limit of supercompact cardinals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V]

/-! ### Elementary embeddings that fix the ordinals -/

section Fix

variable [IsZF V] {π α β : V} (hα : IsOrd α) (hβ : IsOrd β) (h : SetEmb π (Vs α) (Vs β))

include hα hβ h

theorem lc_subset_of_fix (hfix : ∀ η, η ∈ α → app π η = η) : α ⊆ β := fun η hη => by
  have h1 := h.func.app_mem ((ord_mem_Vs_iff hα (hα.mem hη)).2 hη)
  rw [hfix η hη] at h1
  exact (ord_mem_Vs_iff hβ (hα.mem hη)).1 h1

/-- An elementary embedding of `V_α` in `V_β` that fixes the ordinals below `α` fixes the sets `V_γ`
for `γ < α`. -/
theorem lc_app_Vs_eq (hfix : ∀ η, η ∈ α → app π η = η) {γ : V} (hγ : γ ∈ α) :
    app π (Vs γ) = Vs γ := by
  have hM := isTrans_Vs hα
  have hN := isTrans_Vs hβ
  have hsub : Vs α ⊆ Vs β := Vs_mono hα hβ (lc_subset_of_fix hα hβ h hfix)
  refine (IsOrd.induction (P := fun γ => γ ∈ α → app π (Vs γ) = Vs γ) (fun γ hγO ih hγ => ?_)
    (hα.mem hγ)) hγ
  have hVγ := Vs_mem_Vs_of_mem hγ
  rcases hγO.cases with rfl | ⟨δ, hδ, rfl⟩ | hl
  · have h0 : Vs (∅ : V) = ∅ := eq_empty_iff.2 fun z hz => by
      obtain ⟨β, hβ, -⟩ := mem_Vs'.1 hz; exact notMem_empty _ hβ
    rw [h0] at hVγ ⊢
    exact h.empty hM hN hVγ
  · have hδs : δ ∈ succ δ := mem_succ.2 (.inr rfl)
    have hδα := hα.trans hδs hγ
    have hVδ := Vs_mem_Vs_of_mem hδα
    have h1 := (h.all_d0_iff hM hN (P := fun _ c x => x ∈ c 0 ↔ ∀ z, z ∈ x → z ∈ c 1)
      (by simp only [Fin.init]; prove_d0) ![Vs (succ δ), Vs δ] fun i => by
        fin_cases i <;> [exact hVγ; exact hVδ]).2 fun x _ => by
          change x ∈ Vs (succ δ) ↔ x ⊆ Vs δ
          rw [Vs_succ hδ, mem_power]
    refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · have h2 := (h1 x (hN _ (h.func.app_mem hVγ) x hx)).1 hx
      change ∀ z, z ∈ x → z ∈ app π (Vs δ) at h2
      rw [ih δ hδs hδα] at h2
      rw [Vs_succ hδ]; exact mem_power.2 h2
    · refine (h1 x (hsub _ (hM _ hVγ x hx))).2 ?_
      change ∀ z, z ∈ x → z ∈ app π (Vs δ)
      rw [ih δ hδs hδα]
      rw [Vs_succ hδ] at hx
      exact mem_power.1 hx
  · have h1 : RankClosed (app π (Vs γ)) (app π γ) :=
      (h.d0_iff hM hN D0.rankClosed ![Vs γ, γ] fun i => by
        fin_cases i <;> [exact hVγ; exact (ord_mem_Vs_iff hα hγO).2 hγ]).2 (rankClosed_Vs hl)
    rw [hfix γ hγ] at h1
    refine Subset.antisymm (h1.subset hγO) fun x hx => ?_
    obtain ⟨δ, hδ, hxδ⟩ := mem_Vs'.1 hx
    have hδ' := hl.2.2 δ hδ
    have h2 : Vs (succ δ) ∈ app π (Vs γ) := by
      rw [← ih _ hδ' (hα.trans hδ' hγ)]
      exact (h.mem_iff_mem hM hN (Vs_mem_Vs_of_mem (hα.trans hδ' hγ)) hVγ).2 (Vs_mem_Vs hl hδ')
    refine h.isTrans hM hN hVγ (isTrans_Vs hγO) _ h2 x ?_
    rw [Vs_succ (hγO.mem hδ)]; exact mem_power.2 hxδ

/-- An elementary embedding of `V_α` in `V_β` that fixes the ordinals below `α` is the identity, by
induction on the rank. -/
theorem lc_app_eq_of_fix (hfix : ∀ η, η ∈ α → app π η = η) {x : V} (hx : x ∈ Vs α) :
    app π x = x := by
  have hM := isTrans_Vs hα
  have hN := isTrans_Vs hβ
  have key : ∀ γ, IsOrd γ → γ ∈ α → ∀ x, x ∈ Vs α → x ⊆ Vs γ → app π x = x := fun γ hγ => by
    refine IsOrd.induction (P := fun γ => γ ∈ α → ∀ x, x ∈ Vs α → x ⊆ Vs γ → app π x = x)
      (fun γ hγO ih hγ x hx hxγ => ?_) hγ
    have hVγ := Vs_mem_Vs_of_mem hγ
    have h1 : ∀ z, z ∈ Vs γ → app π z = z := fun z hz => by
      obtain ⟨δ, hδ, hzδ⟩ := mem_Vs'.1 hz
      exact ih δ hδ (hα.trans hδ hγ) z (hM _ hVγ z hz) hzδ
    have h2 : app π x ⊆ Vs γ := by
      rw [← lc_app_Vs_eq hα hβ h hfix hγ]; exact h.subset hM hN hx hVγ hxγ
    refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · have hzγ := h2 z hz
      rw [← h1 z hzγ] at hz
      exact (h.mem_iff_mem hM hN (hM _ hVγ z hzγ) hx).1 hz
    · rw [← h1 z (hxγ z hz)]
      exact (h.mem_iff_mem hM hN (hM _ hx z hz) hx).2 hz
  obtain ⟨γ, hγ, hxγ⟩ := mem_Vs'.1 hx
  exact key γ (hα.mem hγ) hγ x hx hxγ

end Fix

/-- **Lemma 1.25** (`lem:1.25`). Let `π : V_α → V_β` be an elementary embedding. Then `π(x) = x` for
all `x ∈ V_α` if and only if `π(η) = η` for all `η < α`. If `π` fixes the ordinals, then it fixes the
sets `V_γ` for `γ < α`, and by induction on the rank it fixes every set. -/
theorem lemma1_25 [IsZF V] {π α β : V} (hα : IsOrd α) (hβ : IsOrd β)
    (h : IsElemEmb π (Vs α) (Vs β)) :
    (∀ x, x ∈ Vs α → app π x = x) ↔ ∀ η, η ∈ α → app π η = η := by
  exact ⟨fun h1 η hη => h1 η ((ord_mem_Vs_iff hα (hα.mem hη)).2 hη),
    fun h1 x hx => lc_app_eq_of_fix hα hβ h.setEmb h1 hx⟩

/-- **The critical point of `π : V_α → V_β`** (`txt:1.3-crt`). A nontrivial elementary embedding
`π : V_α → V_β` has a critical point: there is a least `η < α` with `π(η) ≠ η`. For this `η`,
`η < π(η)`. -/
theorem text1_3_crt [IsZF V] {π α β : V} (hα : IsOrd α) (hβ : IsOrd β)
    (h : IsElemEmb π (Vs α) (Vs β)) (hne : ∃ x, x ∈ Vs α ∧ app π x ≠ x) :
    ∃ η, η ∈ α ∧ app π η ≠ η ∧ (∀ ξ, ξ ∈ η → app π ξ = ξ) ∧ IsCrit π η := by
  have hM := isTrans_Vs hα
  have hN := isTrans_Vs hβ
  have h0 := h.setEmb
  have h1 : ∃ η, η ∈ α ∧ app π η ≠ η := by
    by_contra h1
    push Not at h1
    obtain ⟨x, hx, hne⟩ := hne
    exact hne ((lemma1_25 hα hβ h).2 h1 x hx)
  obtain ⟨η, hη, hηπ, hmin⟩ := exists_minimal (x := α) (P := fun η => app π η ≠ η) h1
  have hηO := hα.mem hη
  have hηV := (ord_mem_Vs_iff hα hηO).2 hη
  have h2 : ∀ ξ, ξ ∈ η → app π ξ = ξ := fun ξ hξ => by
    by_contra h2; exact hmin ξ hξ (hα.trans hξ hη) h2
  refine ⟨η, hη, hηπ, h2, h2, ?_⟩
  have hπO := h0.isOrd hM hN hηV hηO
  rcases hηO.trichotomy hπO with h3 | h3 | h3
  · exact h3
  · exact (hηπ h3.symm).elim
  · exact (hηπ (h0.inj hM hN (hM _ hηV _ h3) hηV (h2 _ h3))).elim

/-! ### Embeddings with domain `V_{Λ+1}` -/

section Next

variable [IsZF V] {π Λ : V} (hΛ : IsLim Λ) (h : SetEmb π (Vs (succ Λ)) (Vs (succ (app π Λ))))

include hΛ h

theorem lc_isLim_map : IsLim (app π Λ) := by
  have hM := isTrans_Vs hΛ.1.succ
  have h1 : Λ ∈ Vs (succ Λ) := (ord_mem_Vs_iff hΛ.1.succ hΛ.1).2 (mem_succ.2 (.inr rfl))
  -- the codomain is transitive, for any set `π(Λ)`
  have hN : IsTrans (Vs (succ (app π Λ))) := isTrans_Vs_of_any _
  exact h.isLim hM hN h1 hΛ

/-- An elementary embedding `π : V_{Λ+1} → V_{π(Λ)+1}` sends `V_Λ` to `V_{π(Λ)}`. -/
theorem lc_map_Vs : app π (Vs Λ) = Vs (app π Λ) := by
  have hL := lc_isLim_map hΛ h
  have hM := isTrans_Vs hΛ.1.succ
  have hN := isTrans_Vs hL.1.succ
  have hv : Vs Λ ∈ Vs (succ Λ) := Vs_mem_Vs_of_mem (mem_succ.2 (.inr rfl))
  have h1 := (h.all_d0_iff hM hN (P := fun _ c x => ∀ z, z ∈ x → z ∈ c 0)
    (by simp only [Fin.init]; prove_d0) ![Vs Λ] fun i => by fin_cases i; exact hv).2
      fun x hx => by
        rw [Vs_succ hΛ.1] at hx
        exact mem_power.1 hx
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · have h2 := h.func.app_mem hv
    rw [Vs_succ hL.1] at h2
    exact mem_power.1 h2 z hz
  · exact h1 (Vs (app π Λ)) (Vs_mem_Vs_of_mem (mem_succ.2 (.inr rfl))) z hz

/-- Let `π : V_{Λ+1} → V_{π(Λ)+1}` be an elementary embedding that fixes the ordinals below `κ`, and
let `l < Λ` be an ordinal with `l < π(κ)`. Then `{A ⊆ P_κ(l) | π[l] ∈ π(A)}` is a `κ`-complete,
normal, fine ultrafilter on `P_κ(l)`. -/
theorem lc_isNormalMeasure_der {κ l : V} (hκO : IsOrd κ) (hκ : κ ∈ Λ) (hl : l ∈ Λ)
    (hfix : ∀ α, α ∈ κ → app π α = α) (hlκ : l ∈ app π κ) :
    IsNormalMeasure (der π (Pk κ l) (repl l (app π))) κ l := by
  have hL := lc_isLim_map hΛ h
  have hM := isTrans_Vs hΛ.1.succ
  have hN := isTrans_Vs hL.1.succ
  have hv : Vs Λ ∈ Vs (succ Λ) := Vs_mem_Vs_of_mem (mem_succ.2 (.inr rfl))
  have hsub : ∀ {x}, x ∈ Vs Λ → x ∈ Vs (succ Λ) := fun {x} hx => hM _ hv x hx
  have hordV : ∀ {α}, α ∈ Λ → α ∈ Vs Λ := fun hα => ord_mem_Vs hΛ hα
  have hlV := hordV hl
  have hκV := hordV hκ
  have hmem : ∀ {x y}, x ∈ Vs Λ → y ∈ Vs (succ Λ) → (app π x ∈ app π y ↔ x ∈ y) :=
    fun hx hy => h.mem_iff_mem hM hN (hsub hx) hy
  have hπV : ∀ {x}, x ∈ Vs Λ → app π x ∈ Vs (app π Λ) := fun {x} hx => by
    rw [← lc_map_Vs hΛ h]
    exact (hmem hx hv).2 hx
  have hPV : Pk κ l ∈ Vs Λ :=
    mem_Vs_of_subset (fun s hs => mem_power.2 (mem_Pk.1 hs).1) (power_mem_Vs hΛ hlV)
  have hs : ∀ z, z ∈ repl l (app π) ↔ ∃ ξ, ξ ∈ l ∧ z = app π ξ := fun z => mem_repl
  have hsl : repl l (app π) ⊆ app π l := fun z hz => by
    obtain ⟨ξ, hξ, rfl⟩ := (hs z).1 hz
    exact (hmem (hordV (hΛ.1.trans hξ hl)) (hsub hlV)).2 hξ
  have hAV : ∀ {A}, A ⊆ Pk κ l → A ∈ Vs (succ Λ) := fun hA => hsub (mem_Vs_of_subset hA hPV)
  have hfV : ∀ {f a b}, a ∈ Vs Λ → b ∈ Vs Λ → IsFunc f a b → f ∈ Vs (succ Λ) := fun ha hb hf =>
    hsub (mem_Vs_of_subset hf.1 (prod_mem_Vs hΛ ha hb))
  -- `π[l]` is an element of `π(P_κ(l))`
  have hsP : repl l (app π) ∈ app π (Pk κ l) := by
    refine (h.d0_iff hM hN D0.containsSmall ![Vs Λ, Pk κ l, l, κ] fun i => by
      fin_cases i <;> [exact hv; exact hsub hPV; exact hsub hlV; exact hsub hκV]).2
        (fun s _ α hα f _ h2 h3 => mem_Pk.2 ⟨h2, α, hα, leC_of_surj_ord (hκO.mem hα)
          (F := fun ξ => app f ξ) fun y hy => let ⟨ξ, hξ, h⟩ := h3 y hy; ⟨ξ, hξ, h.symm⟩⟩)
      _ ?_ l hlκ (lam l (app π)) ?_ hsl fun y hy => ?_
    · change _ ∈ app π (Vs Λ)
      rw [lc_map_Vs hΛ h]
      exact mem_Vs_of_subset hsl (hπV hlV)
    · change _ ∈ app π (Vs Λ)
      rw [lc_map_Vs hΛ h]
      have hl' : l ∈ app π Λ := hL.1.trans hlκ ((h.mem_iff_mem hM hN (hsub hκV)
        ((ord_mem_Vs_iff hΛ.1.succ hΛ.1).2 (mem_succ.2 (.inr rfl)))).2 hκ)
      exact mem_Vs_of_subset ((isFn_lam _).isFunc fun ξ hξ => by
        rw [app_lam hξ]
        exact hsl _ ((hs _).2 ⟨ξ, hξ, rfl⟩)).1
          (prod_mem_Vs hL (ord_mem_Vs hL hl') (hπV hlV))
    · obtain ⟨ξ, hξ, rfl⟩ := (hs y).1 hy
      exact ⟨ξ, hξ, (app_lam hξ).symm⟩
  generalize repl l (app π) = s at hs hsl hsP
  have hU : ∀ A, A ∈ der π (Pk κ l) s ↔ A ⊆ Pk κ l ∧ s ∈ app π A := fun A => mem_der
  refine ⟨fun A hA => ((hU A).1 hA).1, fun h0 => ?_,
    fun A B hA hAB hB => (hU B).2 ⟨hB, h.subset hM hN (hAV ((hU A).1 hA).1) (hAV hB) hAB _
      ((hU A).1 hA).2⟩, fun A hA => ?_, fun α f hα hf => ?_, fun x hx => ?_, fun f hf h1 => ?_⟩
  · have h1 := ((hU ∅).1 h0).2
    rw [h.empty hM hN (hAV ((hU ∅).1 h0).1)] at h1
    exact notMem_empty _ h1
  · have hA' : Pk κ l \ A ⊆ Pk κ l := fun z hz => (mem_sdiff.1 hz).1
    exact ((h.d0_iff hM hN (P := fun A c => ∀ x : A, x ∈ c 0 → x ∈ c 1 ∨ x ∈ c 2) (by prove_d0)
      ![Pk κ l, A, Pk κ l \ A] fun i => by
        fin_cases i <;> [exact hsub hPV; exact hAV hA; exact hAV hA']).2
      (fun x hx => (em (x ∈ A)).imp id fun h => mem_sdiff.2 ⟨hx, h⟩) s hsP).imp
        (fun h => (hU A).2 ⟨hA, h⟩) fun h => (hU _).2 ⟨hA', h⟩
  · have hm : ∀ t, t ∈ sep (Pk κ l) (fun s => ∀ ξ, ξ ∈ α → s ∈ app f ξ) ↔
        t ∈ Pk κ l ∧ ∀ ξ, ξ ∈ α → t ∈ app f ξ := fun t => mem_sep
    have hB : sep (Pk κ l) (fun s => ∀ ξ, ξ ∈ α → s ∈ app f ξ) ⊆ Pk κ l :=
      fun t ht => ((hm t).1 ht).1
    have hαV := hordV (hΛ.1.trans hα hκ)
    have hf' : f ∈ Vs (succ Λ) := hfV hαV (power_mem_Vs hΛ hPV)
      (hf.isFn.isFunc fun ξ hξ => mem_power.2 ((hU _).1 (hf.app_mem hξ)).1)
    refine (hU _).2 ⟨hB, (h.d0_iff hM hN (P := fun A c => ∀ x : A, x ∈ c 0 →
      (∀ k : A, k ∈ c 3 → x ∈ app (c 1) k) → x ∈ c 2) (by prove_d0)
      ![Pk κ l, f, sep (Pk κ l) fun s => ∀ ξ, ξ ∈ α → s ∈ app f ξ, α] fun i => by
        fin_cases i <;> [exact hsub hPV; exact hf'; exact hAV hB; exact hsub hαV]).2
          (fun x hx h => (hm x).2 ⟨hx, h⟩) s hsP fun ξ hξ => ?_⟩
    change ξ ∈ app π α at hξ
    change s ∈ app (app π f) ξ
    rw [hfix α hα] at hξ
    have h1 := (hU _).1 (hf.app_mem hξ)
    have h2 := h1.2
    rwa [h.app hM hN hf' (hsub (hordV (hΛ.1.trans (hκO.trans hξ hα) hκ))) (hAV h1.1),
      hfix ξ (hκO.trans hξ hα)] at h2
  · have hm : ∀ t, t ∈ sep (Pk κ l) (fun s => x ∈ s) ↔ t ∈ Pk κ l ∧ x ∈ t := fun t => mem_sep
    have hB : sep (Pk κ l) (fun s => x ∈ s) ⊆ Pk κ l := fun t ht => ((hm t).1 ht).1
    exact (hU _).2 ⟨hB, (h.d0_iff hM hN (P := fun A c => ∀ y : A, y ∈ c 0 → c 1 ∈ y → y ∈ c 2)
      (by prove_d0) ![Pk κ l, x, sep (Pk κ l) fun s => x ∈ s] fun i => by
        fin_cases i <;> [exact hsub hPV; exact hsub (hordV (hΛ.1.trans hx hl));
          exact hAV hB]).2 (fun y hy h => (hm y).2 ⟨hy, h⟩) s hsP ((hs _).2 ⟨x, hx, rfl⟩)⟩
  · have hf' := hfV hPV hlV hf
    have hm1 : ∀ t, t ∈ sep (Pk κ l) (fun s => app f s ∈ s) ↔ t ∈ Pk κ l ∧ app f t ∈ t :=
      fun t => mem_sep
    have hP : D0 fun A (c : Fin 2 → A) => ∀ σ, σ ∈ c 0 → app (c 1) σ ∈ σ :=
      (D0.ball ⟨_, fun _ _ => rfl⟩ (.bex (P := fun A (c : Fin 3 → A) y => y = app (c 1) (c 2))
        (f := fun A (c : Fin 3 → A) => c 2) ⟨_, fun _ _ => rfl⟩ (by prove_d0)) :
          D0 fun A (c : Fin 2 → A) => ∀ σ, σ ∈ c 0 → ∃ y, y ∈ σ ∧ y = app (c 1) σ).congr
          fun A c => by simp
    have h2 := (h.d0_iff hM hN hP ![sep (Pk κ l) fun s => app f s ∈ s, f] fun i => by
      fin_cases i <;> [exact hAV ((hU _).1 h1).1; exact hf']).2 (fun t ht => ((hm1 t).1 ht).2) s
        ((hU _).1 h1).2
    obtain ⟨x, hx, h3⟩ := (hs _).1 h2
    have hm2 : ∀ t, t ∈ sep (Pk κ l) (fun s => app f s = x) ↔ t ∈ Pk κ l ∧ app f t = x :=
      fun t => mem_sep
    have hB : sep (Pk κ l) (fun s => app f s = x) ⊆ Pk κ l := fun t ht => ((hm2 t).1 ht).1
    exact ⟨x, (hU _).2 ⟨hB, (h.d0_iff hM hN (P := fun A c => ∀ y : A, y ∈ c 0 →
      c 1 = app (c 2) y → y ∈ c 3) (by prove_d0) ![Pk κ l, x, f, sep (Pk κ l) fun s => app f s = x]
      fun i => by
        fin_cases i <;> [exact hsub hPV; exact hsub (hordV (hΛ.1.trans hx hl)); exact hf';
          exact hAV hB]).2 (fun y hy h => (hm2 y).2 ⟨hy, h.symm⟩) s hsP h3.symm⟩⟩

end Next

/-- **Definition 1.26** (`def:1.26`). The uncountable regular cardinal `κ` is **extendible** if and
only if for all `λ > κ` there is an elementary embedding `π : V_{λ+1} → V_{π(λ)+1}` with critical
point `κ` and `π(κ) > λ`. -/
theorem definition1_26 [IsZF V] {κ : V} : IsExtendible κ ↔ IsReg κ ∧ omega ∈ κ ∧
    ∀ lam, IsOrd lam → κ ∈ lam →
      ∃ π, IsElemEmb π (Vs (succ lam)) (Vs (succ (app π lam))) ∧ IsCrit π κ ∧ lam ∈ app π κ :=
  Iff.rfl

/-! ### Extendible cardinals -/

/-- `P = P_δ(l)` and `U` is a normal fine ultrafilter on `P`, as far as the set `v` tells: the
quantifiers over functions and over subsets are bounded by `v`. -/
def NMat [IsZF V] (v P U δ l : V) : Prop :=
  ((∀ s, s ∈ P → (∀ x, x ∈ s → x ∈ l) ∧ ∃ α, α ∈ δ ∧ ∃ f, f ∈ v ∧ IsInj f s α) ∧
    ∀ s, s ∈ v → (∀ x, x ∈ s → x ∈ l) → ∀ α, α ∈ δ → ∀ f, f ∈ v → IsInj f s α → s ∈ P) ∧
  (∀ A, A ∈ U → ∀ s, s ∈ A → s ∈ P) ∧
  (∀ A, A ∈ U → ∃ s, s ∈ A) ∧
  (∀ A, A ∈ U → ∀ B, B ∈ v → (∀ s, s ∈ A → s ∈ B) → (∀ s, s ∈ B → s ∈ P) → B ∈ U) ∧
  (∀ A, A ∈ v → (∀ s, s ∈ A → s ∈ P) → A ∈ U ∨ ∃ B, B ∈ U ∧ ∀ s, s ∈ B → s ∉ A) ∧
  (∀ α, α ∈ δ → ∀ f, f ∈ v → IsFunc f α U → ∃ B, B ∈ U ∧ ∀ s, s ∈ B → ∀ ξ, ξ ∈ α → s ∈ app f ξ) ∧
  (∀ x, x ∈ l → ∃ B, B ∈ U ∧ ∀ s, s ∈ B → x ∈ s) ∧
  ∀ f, f ∈ v → IsFunc f P l → ∀ B, B ∈ U → (∀ s, s ∈ B → ∃ y, y ∈ s ∧ y = app f s) →
    ∃ x, x ∈ l ∧ ∃ C, C ∈ U ∧ ∀ s, s ∈ C → x = app f s

theorem D0.nMat : D0 fun (A : ZModel.{u}) (c : Fin 5 → A) =>
    NMat (c 0) (c 1) (c 2) (c 3) (c 4) := by
  have v : ∀ {m : ℕ} (i : Fin m), Vr fun (A : ZModel.{u}) (c : Fin m → A) => c i :=
    fun i => ⟨i, fun _ _ => rfl⟩
  have hinj : ∀ {m : ℕ} (i j k : Fin m), D0 fun (A : ZModel.{u}) (c : Fin m → A) =>
      IsInj (c i) (c j) (c k) := fun i j k => by
    refine (D0.and (.isFunc (v i) (v j) (v k)) (.ball (v j) (.ball (v j.castSucc) (.ball
      (v k.castSucc.castSucc) (.imp (.and ?_ ?_) (.eq (v (Fin.last _).castSucc.castSucc)
        (v (Fin.last _).castSucc)))))) : D0 fun (A : ZModel.{u}) (c : Fin _ → A) =>
          IsFunc (c i) (c j) (c k) ∧ ∀ x, x ∈ c j → ∀ y, y ∈ c j → ∀ z, z ∈ c k →
            z = app (c i) x ∧ z = app (c i) y → x = y).congr fun A c => ?_
    · exact ((by prove_d0 : D0 fun (A : ZModel.{u}) (c : Fin 3 → A) => c 0 = app (c 1) (c 2)).rename
        ![Fin.last _, i.castSucc.castSucc.castSucc, (Fin.last _).castSucc.castSucc]).congr
          fun _ _ => Iff.rfl
    · exact ((by prove_d0 : D0 fun (A : ZModel.{u}) (c : Fin 3 → A) => c 0 = app (c 1) (c 2)).rename
        ![Fin.last _, i.castSucc.castSucc.castSucc, (Fin.last _).castSucc]).congr
          fun _ _ => Iff.rfl
    · refine and_congr_right fun hf => ⟨fun h x hx y hy z _ h' => h x y hx hy (h'.1.symm.trans h'.2),
        fun h x y hx hy h' => h x hx y hy _ (hf.app_mem hx) ⟨rfl, h'⟩⟩
  have hne : D0 fun (A : ZModel.{u}) (c : Fin 6 → A) => ∃ s, s ∈ c 5 :=
    (.bex (v 5) (.mem (v 6) (v 5)) : D0 fun (A : ZModel.{u}) (c : Fin 6 → A) =>
      ∃ s, s ∈ c 5 ∧ s ∈ c 5).congr fun _ _ => by simp
  refine .and (.and ?_ ?_) (.and (by prove_d0) (.and (.ball (v 2) hne) (.and (by prove_d0)
    (.and (by prove_d0) (.and ?_ (.and (by prove_d0) ?_))))))
  · exact .ball (v 1) (.and (by prove_d0) (.bex (v 3) (.bex (v 0) (hinj 7 5 6))))
  · exact .ball (v 0) (.imp (by prove_d0) (.ball (v 3) (.ball (v 0) (.imp (hinj 7 5 6)
      (.mem (v 5) (v 1))))))
  · exact .ball (v 3) (.ball (v 0) (.imp (.isFunc (v 6) (v 5) (v 2)) (by prove_d0)))
  · exact .ball (v 0) (.imp (.isFunc (v 5) (v 1) (v 4)) (by prove_d0))

/-- For a limit ordinal `Λ`, the set `V_Λ` tells which ultrafilters are normal and fine. -/
theorem nMat_iff [IsZF V] {Λ P U δ l : V} (hΛ : IsLim Λ) (hδ : δ ∈ Λ) (hl : l ∈ Λ) :
    P ∈ Vs Λ ∧ U ∈ Vs Λ ∧ NMat (Vs Λ) P U δ l ↔ P = Pk δ l ∧ IsNormalMeasure U δ l := by
  have hordV : ∀ {α}, α ∈ Λ → α ∈ Vs Λ := fun hα => ord_mem_Vs hΛ hα
  have hlV := hordV hl
  have hT := isTrans_Vs hΛ.1
  have hPV : Pk δ l ∈ Vs Λ :=
    mem_Vs_of_subset (fun s hs => mem_power.2 (mem_Pk.1 hs).1) (power_mem_Vs hΛ hlV)
  have hfV : ∀ {f a b}, a ∈ Vs Λ → b ∈ Vs Λ → IsFunc f a b → f ∈ Vs Λ := fun ha hb hf =>
    mem_Vs_of_subset hf.1 (prod_mem_Vs hΛ ha hb)
  have hPk : ∀ {s}, s ∈ Vs Λ → (SizeLt s δ ↔ ∃ α, α ∈ δ ∧ ∃ f, f ∈ Vs Λ ∧ IsInj f s α) :=
    fun {s} hs => exists_congr fun α => and_congr_right fun hα =>
      ⟨fun ⟨f, hf⟩ => ⟨f, hfV hs (hordV (hΛ.1.trans hα hδ)) hf.1, hf⟩, fun ⟨f, _, hf⟩ => ⟨f, hf⟩⟩
  constructor
  · rintro ⟨hP, hU, ⟨h1, h1'⟩, h2, h3, h4, h5, h6, h7, h8⟩
    have hP' : P = Pk δ l := SetModel.ext fun s => by
      rw [mem_Pk]
      constructor
      · intro hs
        exact ⟨(h1 s hs).1, (hPk (hT _ hP s hs)).2 (h1 s hs).2⟩
      · rintro ⟨hs, hs'⟩
        have hsV := mem_Vs_of_subset hs hlV
        obtain ⟨α, hα, f, hf, h⟩ := (hPk hsV).1 hs'
        exact h1' s hsV hs α hα f hf h
    subst hP'
    refine ⟨rfl, h2, fun h => ?_, fun A B hA hAB hB => h4 A hA B (mem_Vs_of_subset hB hPV) hAB hB,
      fun A hA => ?_, fun α f hα hf => ?_, fun x hx => ?_, fun f hf h => ?_⟩
    · obtain ⟨s, hs⟩ := h3 ∅ h
      exact notMem_empty s hs
    · refine (h5 A (mem_Vs_of_subset hA hPV) hA).imp id fun ⟨B, hB, h⟩ => ?_
      have hs : Pk δ l \ A ⊆ Pk δ l := fun s hs => (mem_sdiff.1 hs).1
      exact h4 B hB _ (mem_Vs_of_subset hs hPV) (fun s hs => mem_sdiff.2 ⟨h2 B hB s hs, h s hs⟩) hs
    · obtain ⟨B, hB, h⟩ := h6 α hα f (hfV (hordV (hΛ.1.trans hα hδ)) hU hf) hf
      have hs : sep (Pk δ l) (fun s => ∀ ξ, ξ ∈ α → s ∈ app f ξ) ⊆ Pk δ l :=
        fun s hs => ((mem_sep).1 hs).1
      exact h4 B hB _ (mem_Vs_of_subset hs hPV) (fun s hs => (mem_sep).2 ⟨h2 B hB s hs, h s hs⟩) hs
    · obtain ⟨B, hB, h⟩ := h7 x hx
      have hs : sep (Pk δ l) (fun s => x ∈ s) ⊆ Pk δ l := fun s hs => ((mem_sep).1 hs).1
      exact h4 B hB _ (mem_Vs_of_subset hs hPV) (fun s hs => (mem_sep).2 ⟨h2 B hB s hs, h s hs⟩) hs
    · obtain ⟨x, -, C, hC, h'⟩ := h8 f (hfV hPV hlV hf) hf _ h fun s hs =>
        ⟨_, ((mem_sep (P := fun s => app f s ∈ s)).1 hs).2, rfl⟩
      have hs : sep (Pk δ l) (fun s => app f s = x) ⊆ Pk δ l := fun s hs => ((mem_sep).1 hs).1
      exact ⟨x, h4 C hC _ (mem_Vs_of_subset hs hPV)
        (fun s hs => (mem_sep).2 ⟨h2 C hC s hs, (h' s hs).symm⟩) hs⟩
  · rintro ⟨rfl, hU⟩
    have hU' : U ∈ Vs Λ :=
      mem_Vs_of_subset (fun A hA => mem_power.2 (hU.subset A hA)) (power_mem_Vs hΛ hPV)
    have hne : ∀ A, A ∈ U → ∃ s, s ∈ A := fun A hA => by
      by_contra h
      push Not at h
      exact hU.empty_notMem (eq_empty_iff.2 h ▸ hA)
    refine ⟨hPV, hU', ⟨fun s hs => ⟨(mem_Pk.1 hs).1, (hPk (hT _ hPV s hs)).1 (mem_Pk.1 hs).2⟩,
      fun s hs h α hα f hf h' => mem_Pk.2 ⟨h, α, hα, f, h'⟩⟩, hU.subset, hne,
      fun A hA B _ => hU.mono A B hA, fun A _ hA => (hU.ultra A hA).imp id fun h =>
        ⟨_, h, fun s hs => (mem_sdiff.1 hs).2⟩, fun α hα f _ hf => ⟨_, hU.complete α f hα hf,
        fun s hs => ((mem_sep).1 hs).2⟩, fun x hx => ⟨_, hU.fine x hx, fun s hs => ((mem_sep).1 hs).2⟩,
      fun f _ hf B hB h => ?_⟩
    have hm : ∀ s, s ∈ sep (Pk δ l) (fun s => app f s ∈ s) ↔ s ∈ Pk δ l ∧ app f s ∈ s :=
      fun s => mem_sep
    obtain ⟨x, hx⟩ := hU.normal f hf (hU.mono B _ hB (fun s hs => (hm s).2 ⟨hU.subset B hB s hs, by
      obtain ⟨y, hy, h'⟩ := h s hs
      exact h' ▸ hy⟩) fun s hs => ((hm s).1 hs).1)
    have hm' : ∀ s, s ∈ sep (Pk δ l) (fun s => app f s = x) ↔ s ∈ Pk δ l ∧ app f s = x :=
      fun s => mem_sep
    obtain ⟨s, hs⟩ := hne _ hx
    obtain ⟨h1, h2⟩ := (hm' s).1 hs
    exact ⟨x, h2 ▸ hf.app_mem h1, _, hx, fun s hs => ((hm' s).1 hs).2.symm⟩

/-- **Lemma 1.27** (`lem:1.27`). An extendible cardinal is a supercompact cardinal and a limit of
supercompact cardinals.

The notes do not give a proof; this is the standard argument. For `λ ≥ κ` an elementary embedding
`π : V_{Λ+1} → V_{π(Λ)+1}` with critical point `κ` and `λ < Λ < π(κ)` gives the normal fine
ultrafilter `{A ⊆ P_κ(λ) | π[λ] ∈ π(A)}`. For the second part, suppose that no `δ` with `α < δ < κ`
is supercompact, and let `Λ` be a limit ordinal such that `V_Λ` shows this for all of them. Then
`V_{π(Λ)}` shows it for all `δ` with `α < δ < π(κ)`, and so for `δ = κ`. -/
theorem lemma1_27 [IsZFC V] {κ : V} (hκ : IsExtendible κ) :
    IsSupercompact κ ∧ ∀ α, α ∈ κ → ∃ δ, δ ∈ κ ∧ α ∈ δ ∧ IsSupercompact δ := by
  obtain ⟨hreg, hω, hext⟩ := hκ
  have hκO := hreg.1.1
  -- a limit ordinal above two given ordinals
  have hlim : ∀ a b : V, IsOrd a → IsOrd b → ∃ Λ, IsLim Λ ∧ a ∈ Λ ∧ b ∈ Λ := fun a b ha hb => by
    have hab : IsOrd (sUnion (upair a b)) := isOrd_sUnion fun x hx => by
      rcases mem_upair.1 hx with rfl | rfl <;> assumption
    obtain ⟨Λ, hΛ, h1⟩ := exists_isReg_mem _ hab
    have h2 : ∀ x, x ∈ upair a b → x ⊆ sUnion (upair a b) := fun x hx z hz =>
      (mem_sUnion).2 ⟨x, hx, hz⟩
    exact ⟨Λ, hΛ.1, ha.mem_of_subset_of_mem hΛ.1.1 (h2 a (mem_upair.2 (.inl rfl))) h1,
      hb.mem_of_subset_of_mem hΛ.1.1 (h2 b (mem_upair.2 (.inr rfl))) h1⟩
  have hsc : IsSupercompact κ := by
    refine ⟨hκO, hω, fun l hl hκl => ?_⟩
    obtain ⟨Λ, hΛ, hlΛ, hκΛ⟩ := hlim l κ hl hκO
    obtain ⟨π, hπ, ⟨hfix, -⟩, hΛκ⟩ := hext Λ hΛ.1 hκΛ
    have hπκ : IsOrd (app π κ) := hπ.setEmb.isOrd (isTrans_Vs hΛ.1.succ)
      (isTrans_Vs_of_any _) ((ord_mem_Vs_iff hΛ.1.succ hκO).2 (mem_succ.2 (.inl hκΛ))) hκO
    exact ⟨_, lc_isNormalMeasure_der hΛ hπ.setEmb hκO hκΛ hlΛ hfix (hπκ.trans hlΛ hΛκ)⟩
  refine ⟨hsc, fun α hα => ?_⟩
  by_contra hne
  push Not at hne
  -- the failures of supercompactness below `κ`
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun δ l => IsOrd l ∧ (α ∈ δ → omega ∈ δ → δ ⊆ l ∧
    ¬ ∃ U, IsNormalMeasure U δ l)) κ fun δ hδ => by
      by_cases h : α ∈ δ ∧ omega ∈ δ
      · have h1 := hne δ hδ h.1
        unfold IsSupercompact at h1
        push Not at h1
        obtain ⟨l, h2, h3, h4⟩ := h1 (hκO.mem hδ) h.2
        exact ⟨l, h2, fun _ _ => ⟨h3, fun ⟨U, hU⟩ => h4 U hU⟩⟩
      · exact ⟨∅, isOrd_empty, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  have hgO : IsOrd (sUnion (repl κ (app g))) := isOrd_sUnion fun x hx => by
    obtain ⟨δ, hδ, rfl⟩ := (mem_repl).1 hx
    exact (hg δ hδ).1
  obtain ⟨Λ, hΛ, hgΛ, hκΛ⟩ := hlim _ κ hgO hκO
  have hgδ : ∀ δ, δ ∈ κ → app g δ ∈ Λ := fun δ hδ =>
    (hg δ hδ).1.mem_of_subset_of_mem hΛ.1 (fun z hz => (mem_sUnion).2
      ⟨_, (mem_repl).2 ⟨δ, hδ, rfl⟩, hz⟩) hgΛ
  obtain ⟨π, hπ, ⟨hfix, hκπ⟩, hΛκ⟩ := hext Λ hΛ.1 hκΛ
  have h := hπ.setEmb
  have hL := lc_isLim_map hΛ h
  have hM := isTrans_Vs hΛ.1.succ
  have hN := isTrans_Vs hL.1.succ
  have hv : Vs Λ ∈ Vs (succ Λ) := Vs_mem_Vs_of_mem (mem_succ.2 (.inr rfl))
  have hord : ∀ {β}, β ∈ succ Λ → β ∈ Vs (succ Λ) := fun {β} hβ =>
    (ord_mem_Vs_iff hΛ.1.succ (hΛ.1.succ.mem hβ)).2 hβ
  have hκΛ' : κ ∈ succ Λ := mem_succ.2 (.inl hκΛ)
  have hD : D0 fun (A : ZModel.{u}) (c : Fin 5 → A) => ∀ δ, δ ∈ c 0 → c 1 ∈ δ → c 2 ∈ δ →
      ∃ l, l ∈ c 3 ∧ (∀ x, x ∈ δ → x ∈ l) ∧ ∀ P, P ∈ c 4 → ∀ U, U ∈ c 4 → ¬ NMat (c 4) P U δ l := by
    have v : ∀ {m : ℕ} (i : Fin m), Vr fun (A : ZModel.{u}) (c : Fin m → A) => c i :=
      fun i => ⟨i, fun _ _ => rfl⟩
    refine .ball (v 0) (.imp (by prove_d0) (.imp (by prove_d0) (.bex (v 3) (.and (by prove_d0)
      (.ball (v 4) (.ball (v 4) (.not ?_)))))))
    exact (D0.nMat.rename ![4, 7, 8, 5, 6]).congr fun _ _ => Iff.rfl
  have h1 := (h.d0_iff hM hN hD ![κ, α, omega, Λ, Vs Λ] fun i => by
    fin_cases i <;> [exact hord hκΛ'; exact hord (hΛ.1.succ.trans hα hκΛ');
      exact hord (hΛ.1.succ.trans hω hκΛ'); exact hord (mem_succ.2 (.inr rfl)); exact hv]).2
        fun δ hδ hαδ hωδ => by
          obtain ⟨h1, h2⟩ := (hg δ hδ).2 hαδ hωδ
          refine ⟨app g δ, hgδ δ hδ, h1, fun P hP U hU h3 => h2 ⟨U, ?_⟩⟩
          exact ((nMat_iff hΛ (hΛ.1.trans hδ hκΛ) (hgδ δ hδ)).1 ⟨hP, hU, h3⟩).2
  -- take `δ = κ`
  have h2 := h1 κ hκπ
  change app π α ∈ κ → app π omega ∈ κ → ∃ l, l ∈ app π Λ ∧ (∀ x, x ∈ κ → x ∈ l) ∧
    ∀ P, P ∈ app π (Vs Λ) → ∀ U, U ∈ app π (Vs Λ) → ¬ NMat (app π (Vs Λ)) P U κ l at h2
  rw [hfix α hα, hfix omega hω, lc_map_Vs hΛ h] at h2
  obtain ⟨l, hl, hκl, h3⟩ := h2 hα hω
  obtain ⟨U, hU⟩ := hsc.2.2 l (hL.1.mem hl) hκl
  have hκL : κ ∈ app π Λ := hκO.mem_of_subset_of_mem hL.1 hκl hl
  obtain ⟨h4, h5, h6⟩ := (nMat_iff hL hκL hl).2 ⟨rfl, hU⟩
  exact h3 _ h4 U h5 h6

end Woodin2019
