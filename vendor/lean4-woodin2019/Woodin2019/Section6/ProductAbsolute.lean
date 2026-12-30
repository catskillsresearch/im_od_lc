module

public import Woodin2019.Section6.ProductSequence
public import Woodin2019.Section6.ProductCardinals
public import SetModel.Embeddings.SetEmbeddings

/-!
# Cardinals in a distributive extension

Let `G` be a generic filter on a distributive forcing notion.

* `Generic.isCard_chk`, `Generic.map_cardSucc`: the cardinal `λ` and its successor `λ⁺` are the same in
  `V[G]`, if the forcing notion is distributive for `λ`.
* `CofSeq.chk`: a sequence of cardinals as in `CofSeq` keeps its properties.
* `cofSeq_bthS`: the sequence `λ_α` has these properties.
* `Generic.map_addP`: the forcing notion for adding a generic subset of `μ` is the same in `V[G]`.
* `sizeLt_addP_bthM`: the forcing notion for adding a generic subset of `λ_α⁺` has size less than `λ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

section Transfer

variable {ℙ : ForcingNotion V} (G : Generic ℙ) {κ l μ x y : V}

theorem _root_.SetModel.Generic.leC_chk (h : x ≼ᶜ y) : G.chkEmb x ≼ᶜ G.chkEmb y :=
  let ⟨f, hf⟩ := h; ⟨G.chkEmb f, G.chkEmb.isInj_iff.2 hf⟩

/-- A forcing notion that is distributive for `y` adds no injection of a set to `y`: the inverse of an
injection is a function on `y`. -/
theorem _root_.SetModel.Generic.leC_of_chk (hc : IsDistr ℙ.P ℙ.R y) (h : G.chkEmb x ≼ᶜ G.chkEmb y) :
    x ≼ᶜ y := by
  by_cases h0 : ∃ a, a ∈ x
  · obtain ⟨a, ha⟩ := h0
    obtain ⟨f, hf, h1⟩ := exists_surj h ⟨_, G.chkEmb.mem_iff.2 ha⟩
    obtain ⟨f₀, hf₀, rfl⟩ := G.exists_eq_chk_of_distr hc hf
    obtain ⟨i, hi, h2⟩ := exists_fn x (R := fun b a => a ∈ y ∧ app f₀ a = b) (fun b hb => by
      obtain ⟨a, ha, h2⟩ := h1 _ (G.chkEmb.mem_iff.2 hb)
      obtain ⟨a, ha', rfl⟩ := G.chkEmb.mem_map.1 ha
      exact ⟨a, ha', G.chkEmb.inj ((G.chkEmb.map_app f₀ a).trans h2)⟩) (by prove_def)
    exact ⟨i, hi.isFunc fun b hb => (h2 b hb).1, fun b c hb hc h3 => by
      rw [← (h2 b hb).2, ← (h2 c hc).2, h3]⟩
  · exact leC_of_subset fun a ha => absurd ⟨a, ha⟩ h0

theorem _root_.SetModel.Generic.isCard_chk (hx : IsCard x) (hc : ∀ γ, γ ∈ x → IsDistr ℙ.P ℙ.R γ) :
    IsCard (G.chkEmb x) := by
  refine ⟨G.chkEmb.isOrd_iff.2 hx.1, fun γ hγ h => ?_⟩
  obtain ⟨γ, hγ', rfl⟩ := G.chkEmb.mem_map.1 hγ
  exact hx.2 γ hγ' (G.leC_of_chk (hc γ hγ') h)

/-- **The claim (4.4)** in the proof of Lemma 6.57: `(λ⁺)^V = (λ⁺)^{V[G]}`. -/
theorem _root_.SetModel.Generic.map_cardSucc (hx : omega ⊆ x) (hc : IsDistr ℙ.P ℙ.R x) :
    G.chkEmb (cardSucc x) = cardSucc (G.chkEmb x) := by
  have h1 := cardSucc_spec (leC_of_subset hx)
  have h2 := cardSucc_spec (x := G.chkEmb x) (leC_of_subset (by
    rw [← G.chkEmb.map_omega]; exact G.chkEmb.subset_iff.2 hx))
  refine ext fun z => ?_
  rw [h2.2, G.chkEmb.mem_map]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨h3, h4⟩ := (h1.2 γ).1 hγ
    exact ⟨G.chkEmb.isOrd_iff.2 h3, G.leC_chk h4⟩
  · rintro ⟨h3, h4⟩
    obtain ⟨γ, rfl⟩ := G.isGenExt.exists_eq_of_isOrd ℙ.isPoset G.isGen h3
    exact ⟨γ, (h1.2 γ).2 ⟨G.chkEmb.isOrd_iff.1 h3, G.leC_of_chk hc h4⟩, rfl⟩

/-- A distributive extension has the same functions on `x` with values in `y`. -/
theorem _root_.SetModel.Generic.map_funcs (hc : IsDistr ℙ.P ℙ.R x) :
    G.chkEmb (funcs x y) = funcs (G.chkEmb x) (G.chkEmb y) := ext fun f => by
  rw [G.chkEmb.mem_map, mem_funcs]
  constructor
  · rintro ⟨f, hf, rfl⟩; exact G.chkEmb.isFunc_iff.2 (mem_funcs.1 hf)
  · intro hf
    obtain ⟨f₀, hf₀, rfl⟩ := G.exists_eq_chk_of_distr hc hf
    exact ⟨f₀, mem_funcs.2 hf₀, rfl⟩

/-- The forcing notion for adding a generic subset of `μ` is the same in a distributive extension. -/
theorem _root_.SetModel.Generic.map_addP (hc : ∀ ν, ν ∈ μ → IsDistr ℙ.P ℙ.R ν) :
    G.chkEmb (addP μ) = addP (G.chkEmb μ) := by
  refine G.chkEmb.map_bigU (fun ν hν => ?_) (by prove_def) (by prove_def)
  rw [G.map_funcs (hc ν hν), G.chkEmb.map_succ, G.chkEmb.map_succ, G.chkEmb.map_empty]

theorem CofSeq.chk (h : CofSeq κ l μ) (hκc : IsDistr ℙ.P ℙ.R κ)
    (hc : ∀ γ, γ ∈ μ → IsDistr ℙ.P ℙ.R γ) :
    CofSeq (G.chkEmb κ) (G.chkEmb l) (G.chkEmb μ) where
  isFn := G.chkEmb.isFn_iff.2 h.isFn
  isCard := fun α hα => by
    obtain ⟨α, hα', rfl⟩ := G.chkEmb.mem_map.1 hα
    rw [← G.chkEmb.map_app]
    exact G.isCard_chk (h.isCard α hα') fun γ hγ => hc γ ((h.mem_iff γ).2 ⟨α, hα', hγ⟩)
  omega_subset := fun α hα => by
    obtain ⟨α, hα', rfl⟩ := G.chkEmb.mem_map.1 hα
    rw [← G.chkEmb.map_app, ← G.chkEmb.map_omega]
    exact G.chkEmb.subset_iff.2 (h.omega_subset α hα')
  mem := fun α β hβ hα => by
    obtain ⟨β, hβ', rfl⟩ := G.chkEmb.mem_map.1 hβ
    obtain ⟨α, hα', rfl⟩ := G.chkEmb.mem_map.1 hα
    rw [← G.chkEmb.map_app, ← G.chkEmb.map_app]
    exact G.chkEmb.mem_iff.2 (h.mem α β hβ' hα')
  cont := fun α hα hl x hx => by
    obtain ⟨α, hα', rfl⟩ := G.chkEmb.mem_map.1 hα
    rw [← G.chkEmb.map_app] at hx
    obtain ⟨x, hx', rfl⟩ := G.chkEmb.mem_map.1 hx
    obtain ⟨β, hβ, h1⟩ := h.cont α hα' (G.chkEmb.isLim_iff.1 hl) x hx'
    exact ⟨_, G.chkEmb.mem_iff.2 hβ, by rw [← G.chkEmb.map_app]; exact G.chkEmb.mem_iff.2 h1⟩
  mem_iff := fun x => by
    constructor
    · intro hx
      obtain ⟨x, hx', rfl⟩ := G.chkEmb.mem_map.1 hx
      obtain ⟨α, hα, h1⟩ := (h.mem_iff x).1 hx'
      exact ⟨_, G.chkEmb.mem_iff.2 hα, by rw [← G.chkEmb.map_app]; exact G.chkEmb.mem_iff.2 h1⟩
    · rintro ⟨α, hα, hx⟩
      obtain ⟨α, hα', rfl⟩ := G.chkEmb.mem_map.1 hα
      rw [← G.chkEmb.map_app] at hx
      obtain ⟨x, hx', rfl⟩ := G.chkEmb.mem_map.1 hx
      exact G.chkEmb.mem_iff.2 ((h.mem_iff x).2 ⟨α, hα', hx'⟩)
  funcs_leC := fun α hα => by
    obtain ⟨α, hα', rfl⟩ := G.chkEmb.mem_map.1 hα
    rw [← G.chkEmb.map_app, ← G.chkEmb.map_succ, ← G.chkEmb.map_app, ← G.map_funcs hκc]
    exact G.leC_chk (h.funcs_leC α hα')

end Transfer

section Sequence

variable {η κ : V}

/-- An element of `V_l` has size less than `l`, if `|V_l| = l`. -/
theorem _root_.SetModel.IsBeth.sizeLt_of_mem {l a : V} (h : IsBeth l) (ha : a ∈ Vs l) : SizeLt a l := by
  by_contra h1
  exact h.2.2 a ha (not_not.1 fun h2 => h1 (h.isCard.sizeLt_iff.2 h2))

theorem cofSeq_bthS (hη : IsOrd η) (hκη : κ ∈ η) (hκ : IsLim κ) :
    CofSeq κ (lam κ (bthS η)) (bthL η κ) where
  isFn := isFn_lam _
  isCard := fun α hα => by rw [app_lam hα]; exact (bthS_spec hη α).1.1.isCard
  omega_subset := fun α hα => by
    rw [app_lam hα]
    have h := (bthS_spec hη α).1.1
    exact h.1.1.1 _ h.2.1
  mem := fun α β hβ hα => by
    rw [app_lam hβ, app_lam (hκ.1.trans hα hβ)]; exact (bthS_spec hη β).1.2.2 α hα
  cont := fun α hα hl x hx => by
    rw [app_lam hα, bthS_lim hη hl] at hx
    obtain ⟨β, hβ, h⟩ := mem_bthL.1 hx
    exact ⟨β, hβ, by rwa [app_lam (hκ.1.trans hβ hα)]⟩
  mem_iff := fun x => mem_bthL.trans (exists_congr fun α => and_congr_right fun hα => by
    rw [app_lam hα])
  funcs_leC := fun α hα => by
    rw [app_lam hα, app_lam (hκ.2.2 α hα)]
    obtain ⟨h1, h2, h3⟩ := (bthS_spec hη (succ α)).1
    obtain ⟨γ, hγ, h4⟩ := h1.sizeLt_of_mem (mem_Vs_of_subset (fun f hf => mem_power.2 (mem_funcs.1 hf).1)
      (power_mem_Vs h1.1 (prod_mem_Vs h1.1 (ord_mem_Vs h1.1 (h1.1.1.trans hκη h2))
        (ord_mem_Vs h1.1 (h3 α (mem_succ.2 (.inr rfl)))))))
    exact h4.trans (leC_of_subset (h1.1.1.1 γ hγ))

/-- The forcing notion for adding a generic subset of `λ_α⁺` has size less than `λ`. -/
theorem sizeLt_addP_bthM (hη : IsOrd η) (hκ : IsLim κ) {α : V} (hα : α ∈ κ) :
    SizeLt (addP (app (bthM η κ) α)) (bthL η κ) := by
  obtain ⟨β, hβ⟩ := hκ.2.1
  have h := isBeth_bthL hη (isOrd_empty.mem_of_subset_of_mem hκ.1
    (fun x hx => absurd hx (notMem_empty x)) hβ)
  have h1 : cardSucc (bthS η α) ∈ bthL η κ := by
    have h2 := cardSucc_bthS_subset hη (mem_succ.2 (.inr rfl) : α ∈ succ α)
    exact (cardSucc_spec (omega_leC_bthS hη α)).1.isOrd.mem_of_subset_of_mem h.1.1 h2
      (bthS_mem_bthL hη hκ (hκ.2.2 α hα))
  rw [app_bthM hα]
  refine h.sizeLt_of_mem (mem_Vs_of_subset (y := power (prod (cardSucc (bthS η α)) (succ (succ ∅))))
    (fun s hs => ?_) (power_mem_Vs h.1 (prod_mem_Vs h.1 (ord_mem_Vs h.1 h1) (ord_mem_Vs h.1
      (h.1.2.2 _ (h.1.2.2 _ (h.1.1.trans empty_mem_omega h.2.1)))))))
  obtain ⟨ν, hν, h2⟩ := mem_addP.1 hs
  refine mem_power.2 fun p hp => ?_
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (h2.1 p hp)
  exact opair_mem_prod.2 ⟨(cardSucc_spec (omega_leC_bthS hη α)).1.isOrd.trans ha hν, hb⟩

end Sequence

end Woodin2019
