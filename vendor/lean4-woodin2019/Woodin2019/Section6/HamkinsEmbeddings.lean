module

public import Woodin2019.Section6.ClassTransfer
public import Woodin2019.Section6.Universality
public import Woodin2019.Section1.LargeCardinalsUltrapower
public import SetModel.Suslin.TraceList

/-!
# Embeddings of the universe and inner models with cover and approximation

Lemmas for Theorem 6.22 of the notes (Hamkins), and a proof of it that does not use ultrapowers.

* `IsEmbedding.map_eq_of_sizeLt`, `IsEmbedding.map_eq_of_mem_Hc`: an embedding with critical point
  greater than `δ` fixes every element of `H(δ⁺)`.
* `theorem6_22_direct`: if `j : V → M` is such an embedding and `M` is closed under sequences of length `δ`,
  then `j(N) ⊆ N`, and `N` contains the restrictions of `j` to the sets `N ∩ V_α`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {N M : V → Prop} {j : V → V} {δ κ : V}

/-- An embedding with critical point `κ` fixes every set of size less than `κ` whose elements it
fixes. -/
theorem _root_.SetModel.IsEmbedding.map_eq_of_sizeLt (hj : IsEmbedding j M) (hκ : IsCritP j κ)
    {x : V} (hx : SizeLt x κ) (h : ∀ y, y ∈ x → j y = y) : j x = x := by
  refine SetModel.ext fun y => (hj.lc_mem_map hκ.1 hκ.2.1 hx).trans ⟨?_, fun hy => ⟨y, hy, (h y hy).symm⟩⟩
  rintro ⟨z, hz, rfl⟩
  exact (h z hz).symm ▸ hz

/-- An embedding with critical point greater than `δ` fixes every element of `H(δ⁺)`. -/
theorem _root_.SetModel.IsEmbedding.map_eq_of_mem_Hc (hj : IsEmbedding j M)
    (hω : omega ⊆ δ) (hκ : IsCritP j κ) (hδκ : δ ∈ κ) {x : V} (hx : x ∈ Hc (cardSucc δ)) :
    j x = x := by
  have h1 := cardSucc_spec (leC_of_subset hω)
  obtain ⟨T, hT, hs, hxT⟩ := (mem_Hc h1.1.1.isCard).1 hx
  have hjd : DP fun c : Fin 1 → V => c 0 ∈ T → j (c 0) = c 0 :=
    (by prove_def : DP fun c : Fin 1 → V => c 0 ∈ T).imp (DP.eq (hj.dt (.var 0)) (.var 0))
  refine mem_induction (P := fun x => x ∈ T → j x = x) hjd (fun x ih hx => ?_) x hxT
  obtain ⟨α, hα, h2⟩ := hs
  refine hj.map_eq_of_sizeLt hκ ⟨δ, hδκ, ?_⟩ fun y hy => ih y hy (hT x hx y hy)
  exact ((leC_of_subset (hT x hx)).trans h2).trans ((h1.2 α).1 hα).2

theorem _root_.SetModel.IsEmbedding.map_upair (hj : IsEmbedding j M) (x y : V) :
    j (upair x y) = upair (j x) (j y) := by
  have := hj.isZFC
  have h := hj.ut_eq (f := fun _ c => upair (c 0) (c 1)) (by prove_up) ![x, y]
  exact (congrArg (classEmb hj.trans) h).symm.trans ((classEmb hj.trans).map_upair _ _)

/-- Let `g ∈ N` be a bijection from the ordinal `θ` to `x`. If `j(g)` and the `N`-extender of length
`η ≥ j(θ)` given by `j` belong to `N`, then so does the restriction of `j` to `x`. -/
theorem lam_mem_of_enum (hj : IsEmbedding j M) (hN : IsInnerModel N) {η θ g x : V} (hη : IsOrd η)
    (hEη : N (derExt N j η)) (hθ : IsOrd θ) (hθη : j θ ⊆ η) (hg : N g) (hb : IsBij g θ x)
    (hjg : N (j g)) : N (lam x j) := by
  have hc := isClassEmb_imCls hj hN
  have hjN := isInnerModel_imCls hj hN
  have hjd : DT fun c : Fin 1 → V => j (c 0) := hj.def_j
  obtain ⟨hl, hl1, hl2⟩ := lenBase_spec hc hN hjN hη
  have hjg' : IsFn (j g) (j θ) := hj.isFn_iff.2 hb.1.1.isFn
  -- `j(ξ)` is the ordinal `β < η` with `{{ξ}} ∈ E({β})`
  have h1 : ∀ ξ, ξ ∈ θ → ∀ β, β ∈ j θ → (upair (upair ξ ξ) (upair ξ ξ) ∈
      app (derExt N j η) (upair β β) ↔ β = j ξ) := fun ξ hξ β hβ => by
    rw [app_derExt hc hN (singleton_mem_fins (hθη β hβ)), hj.map_upair, hj.map_upair]
    constructor
    · rintro ⟨-, -, h⟩
      have h2 : upair β β = upair (j ξ) (j ξ) := (mem_upair.1 h).elim id id
      exact (mem_upair.1 (h2 ▸ mem_upair.2 (.inl rfl) : β ∈ upair (j ξ) (j ξ))).elim id id
    · rintro rfl
      have hξl : ξ ∈ lenBase j η := hj.mem_iff.1 (hl1 _ (hθη _ hβ))
      have hξN := hN.ord _ (hθ.mem hξ)
      refine ⟨fun y hy => ?_, hN.upair (hN.upair hξN hξN) (hN.upair hξN hξN),
        mem_upair.2 (.inl rfl)⟩
      rcases mem_upair.1 hy with rfl | rfl <;> exact singleton_mem_fins hξl
  have h2 : lam x j = sep (prod (ran g) (ran (j g))) fun z => ∃ ξ, ξ ∈ dom g ∧ ∃ β, β ∈ dom (j g) ∧
      upair (upair ξ ξ) (upair ξ ξ) ∈ app (derExt N j η) (upair β β) ∧
        z = opair (app g ξ) (app (j g) β) := by
    refine SetModel.ext fun z => ?_
    rw [mem_lam hjd, mem_sep, hb.1.1.isFn.dom_eq, hjg'.dom_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨ξ, hξ, rfl⟩ := hb.2 y hy
      have hξ' := hj.mem_iff.2 hξ
      refine ⟨opair_mem_prod.2 ⟨(hb.1.1.isFn.mem_ran_iff).2 ⟨ξ, hξ, rfl⟩, ?_⟩, ξ, hξ, j ξ, hξ', (h1 ξ hξ _ hξ').2 rfl, ?_⟩
      · rw [hj.map_app]; exact hjg'.mem_ran_iff.2 ⟨_, hξ', rfl⟩
      · rw [hj.map_app]
    · rintro ⟨-, ξ, hξ, β, hβ, h, rfl⟩
      rw [(h1 ξ hξ β hβ).1 h]
      exact ⟨_, hb.1.1.app_mem hξ, by rw [hj.map_app]⟩
  rw [h2]
  exact hN.s1T_mem₄ (F := fun _ a b c _ => sep (prod (ran a) (ran b)) fun z => ∃ ξ, ξ ∈ dom a ∧
    ∃ β, β ∈ dom b ∧ upair (upair ξ ξ) (upair ξ ξ) ∈ app c (upair β β) ∧
      z = opair (app a ξ) (app b β)) (by prove_s1) hg hjg hEη hN.empty

/-- If `j(N) ⊆ N` and the `N`-extenders of `j` belong to `N`, then so do the restrictions of `j` to
the elements of `N`. -/
theorem lam_mem_of_derExt_mem (hj : IsEmbedding j M) (hN : IsInnerModel N)
    (hs : ∀ x, imCls j N x → N x) (hκ : IsOrd κ)
    (hE : ∀ η, IsOrd η → κ ∈ η → N (derExt N j η)) {x : V} (hx : N x) : N (lam x j) := by
  obtain ⟨θ, g, hθ, hg, hb, -⟩ := hN.exists_enum hx
  have hjθ : IsOrd (j θ) := hj.isOrd_iff.2 hθ
  obtain ⟨η, hη, hκη, hθη⟩ : ∃ η, IsOrd η ∧ κ ∈ η ∧ j θ ⊆ η := by
    rcases hκ.mem_or_subset hjθ with h | h
    · exact ⟨j θ, hjθ, h, fun _ => id⟩
    · exact ⟨succ κ, hκ.succ, mem_succ.2 (.inr rfl), fun x hx => mem_succ.2 (.inl (h x hx))⟩
  exact lam_mem_of_enum hj hN hη (hE η hη hκη) hθ hθη hg hb
    (hs _ ((isClassEmb_imCls hj hN).mem g hg))

/-- **Another proof of Theorem 6.22.** Lemma 6.12 is applied to `j` and `M` themselves, for which the
closure under sequences of length `δ` is a hypothesis, so that no ultrapower is needed for `j(N) ⊆ N`. The
Universality Theorem then gives the extenders. The proof of the notes is that of `theorem6_22`. -/
theorem theorem6_22_direct (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ)
    (ha : HasApprox N δ) (hj : IsEmbedding j M) (hκ : IsCritP j κ) (hδκ : δ ∈ κ)
    (hcl : IsClosedSeq M δ) :
    (∀ x, imCls j N x → N x) ∧ ∀ α, IsOrd α → N (lam (sep (Vs α) N) j) := by
  have hjδ : j δ = δ := hκ.2.1 δ hδκ
  have hM : IsInnerModel M := ⟨hj.def_M, hj.trans, fun α hα => hj.ord_mem hα, hj.isZFC⟩
  have hδω : omega ⊆ δ := hδ.1.1.1 _ hω
  have h1 : ∀ x, imCls j N x → N x := by
    refine lemma6_12 hN hδ hω hc ha hM hcl (isInnerModel_imCls hj hN) (fun x hx => imCls_subset hj hx)
      (hjδ ▸ hasCoverIn_imCls hj hN hc) (hjδ ▸ hasApproxIn_imCls hj hN ha) fun x hx h => ?_
    have h2 := hj.map_eq_of_mem_Hc hδω hκ hδκ hx
    obtain ⟨α, -, h3⟩ := h
    rw [← h2, hj.mem_iff] at h3
    exact ((mem_sep hN.definable).1 h3).2
  refine ⟨h1, fun α hα => lam_mem_of_derExt_mem hj hN h1 hκ.1 (fun η hη hκη => ?_) (hN.Vs_mem hα)⟩
  exact (derExt_mem_iff (isClassEmb_imCls hj hN) hN (isInnerModel_imCls hj hN) hδ ha hη hκ.2.1
    (hκ.1.1 δ hδκ) hκη).1 fun A hA _ =>
      hN.inter (h1 _ ((isClassEmb_imCls hj hN).mem A hA)) (FinSeq_mem hN (hN.ord _ hη))

end Woodin2019
