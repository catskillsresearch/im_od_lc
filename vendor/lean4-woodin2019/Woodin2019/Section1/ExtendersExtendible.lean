module

public import Woodin2019.Section1.ExtendersOfSets
public import Woodin2019.Section6.ImageModel
public import Woodin2019.Section1.LargeCardinalsExtendible
public import Woodin2019.Basic.StrongLimits

/-!
# Extendible cardinals and embeddings of the universe (Section 1.4)

* `lemma1_35`: an uncountable regular cardinal `κ` is extendible if and only if for every `λ > κ` there
  is an elementary embedding `j : V → M` with critical point `κ`, `j(κ) > λ` and `V_{j(λ)+1} ⊆ M`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ : V}

/-- The image of `V_α` under an elementary embedding `j : V → M` is `V_{j(α)} ∩ M`. -/
theorem _root_.SetModel.IsEmbedding.mem_map_Vs {j : V → V} {M : V → Prop} (hj : IsEmbedding j M)
    {α x : V} (hα : IsOrd α) : x ∈ j (Vs α) ↔ M x ∧ x ∈ Vs (j α) := by
  have := hj.isZFC
  have h1 := hj.ut_eq (f := fun _ c => Vs (c 0)) (by prove_up) ![α]
  have hO : IsOrd (⟨j α, hj.mem α⟩ : classSub M) := (classEmb hj.trans).isOrd_iff.1 (hj.isOrd_iff.2 hα)
  have key : ∀ h : M x, x ∈ j (Vs α) ↔ x ∈ Vs (j α) := fun h => by
    have h2 : (⟨x, h⟩ : classSub M) ∈ Vs (⟨j α, hj.mem α⟩ : classSub M) ↔ x ∈ Vs (j α) :=
      ((classEmb hj.trans).mem_Vs_iff hO).symm
    rw [← h2, ← coe_mem_coe (x := ⟨x, h⟩)]
    exact iff_of_eq (congrArg (x ∈ ·) (congrArg Subtype.val h1.symm))
  exact ⟨fun h => ⟨hj.trans _ _ (hj.mem _) h, (key (hj.trans _ _ (hj.mem _) h)).1 h⟩,
    fun h => (key h.1).2 h.2⟩

/-- **Lemma 1.35** (`lem:1.35`). Let `κ` be an uncountable regular cardinal. The following are
equivalent:

1. `κ` is an extendible cardinal;
2. for each `λ > κ` there are a transitive class `M` and an elementary embedding `j : V → M` with
   critical point `κ`, `j(κ) > λ` and `V_{j(λ)+1} ⊆ M`.

As the notes say, the proof uses ultrapowers of the universe by extenders: the extender of an embedding
`π : V_{γ+1} → V_{π(γ)+1}`, for a limit ordinal `γ > λ`, gives the embedding `j`. -/
theorem lemma1_35 (hκ : IsReg κ) (hω : omega ∈ κ) : IsExtendible κ ↔
    ∀ lam, IsOrd lam → κ ∈ lam → ∃ (j : V → V) (M : V → Prop), IsEmbedding j M ∧ IsCritP j κ ∧
      lam ∈ j κ ∧ ∀ x, x ∈ Vs (succ (j lam)) → M x := by
  constructor
  · rintro ⟨-, -, h⟩ lam hlam hκl
    obtain ⟨γ, hγ, hlγ, -, -⟩ := exists_isStrongLimit hlam hκ
    have hγL := hγ.1.isLim hγ.2.1
    have hκγ := hγL.1.trans hκl hlγ
    obtain ⟨π, hπ, hcrit, h1⟩ := h γ hγL.1 hκγ
    have hL := lc_isLim_map hγL hπ.setEmb
    obtain ⟨j, M, hj, h2, h3, -⟩ := exists_isEmbedding_of_setEmb hγL hL (hγL.1.trans hω hκγ) hπ.setEmb
    have hV : ∀ {α}, α ∈ γ → j α = app π α := fun hα => h2 _ (ord_mem_Vs hγL hα)
    refine ⟨j, M, hj, ⟨hκ.1.1, fun α hα => (hV (hγL.1.trans hα hκγ)).trans (hcrit.1 α hα), fun h4 => ?_⟩,
      ?_, fun x hx => h3 x ?_⟩
    · have h5 := hcrit.2
      rw [← hV hκγ, h4] at h5
      exact mem_irrefl _ h5
    · have h5 : IsOrd (j κ) := hj.isOrd_iff.2 hκ.1.1
      rw [hV hκγ] at h5 ⊢
      exact h5.trans hlγ h1
    · have h4 : app π lam ∈ app π γ := (hπ.setEmb.mem_iff_mem (isTrans_Vs hγL.1.succ)
        (isTrans_Vs hL.1.succ) (Vs_mono hγL.1 hγL.1.succ (fun z hz => mem_succ.2 (.inl hz)) _
          (ord_mem_Vs hγL hlγ)) ((ord_mem_Vs_iff hγL.1.succ hγL.1).2 (mem_succ.2 (.inr rfl)))).2 hlγ
      rw [hV hlγ] at hx
      exact Vs_mono (hL.1.mem h4).succ hL.1 (hL.1.1 _ (hL.2.2 _ h4)) _ hx
  · intro h
    refine ⟨hκ, hω, fun l hl hκl => ?_⟩
    obtain ⟨j, M, hj, hcrit, h1, h2⟩ := h l hl hκl
    have hjd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := hj.dt
    have hlV : l ∈ Vs (succ l) := (ord_mem_Vs_iff hl.succ hl).2 (mem_succ.2 (.inr rfl))
    have hκV : κ ∈ Vs (succ l) := (ord_mem_Vs_iff hl.succ hκ.1.1).2 (mem_succ.2 (.inl hκl))
    have h3 : j (Vs (succ l)) = Vs (succ (j l)) := by
      refine SetModel.ext fun x => ⟨fun hx => hj.map_succ l ▸ ((hj.mem_map_Vs hl.succ).1 hx).2, fun hx => ?_⟩
      exact (hj.mem_map_Vs hl.succ).2 ⟨h2 x hx, hj.map_succ l ▸ hx⟩
    refine ⟨lam (Vs (succ l)) j, ?_, ⟨fun α hα => ?_, ?_⟩, ?_⟩
    · rw [app_lam hlV (hjd (.var 0)), ← h3]
      exact hj.isElemEmb_lam _
    · rw [app_lam ((ord_mem_Vs_iff hl.succ (hκ.1.1.mem hα)).2 (mem_succ.2 (.inl (hl.trans hα hκl))))
        (hjd (.var 0))]
      exact hcrit.2.1 α hα
    · rw [app_lam hκV (hjd (.var 0))]
      exact (hj.isOrd_iff.2 hκ.1.1 : IsOrd (j κ)).trans hκl h1
    · rw [app_lam hκV (hjd (.var 0))]
      exact h1

end Woodin2019
