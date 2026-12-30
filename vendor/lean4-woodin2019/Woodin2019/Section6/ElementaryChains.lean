module

public import Woodin2019.Basic.OrdinalPairing
public import Woodin2019.Basic.StrongLimits
public import Woodin2019.Section6.CoverChains

/-!
# Lemma 6.12, by a chain of elementary substructures

* `isChainClass_of_coverIn`: the inner model `N₀` of the lemma has the closure properties that the proof
  uses, and its covers are elementary substructures of `N₀ ∩ H(λ)`.
* `lemma6_12`: Lemma 6.12. The chain of elementary substructures of `(H(λ), N ∩ H(λ), N₀ ∩ H(λ))` and the
  claim (1.1) of the notes are in `Woodin2019.Section6.CoverChains`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop} {δ : V}

/-- The inner model `N₀` of Lemma 6.12 has the closure properties that the proof uses. Its covers are
those of the clause (2.3): elementary substructures of `N₀ ∩ H(λ)` that belong to `N₀`. -/
theorem isChainClass_of_coverIn {M N₀ : V → Prop} (hM : IsInnerModel M) (hcl : IsClosedSeq M δ)
    (hN₀ : IsInnerModel N₀) (hsub : ∀ x, N₀ x → M x) (hδ : IsReg δ) (hω : omega ∈ δ)
    (hc : HasCoverIn M N₀ δ) (ha : HasApproxIn M N₀ δ) {l : V} (hl : IsCard l) : IsChainClass N₀ δ l where
  definable := hN₀.definable
  trans := hN₀.trans
  inter := fun _ _ h1 h2 => hN₀.inter h1 h2
  collapse := fun _ _ h1 h2 => hN₀.col_mem h1 (hN₀.trans _ _ h1 h2)
  cover := fun _ hx hxδ =>
    exists_elementary_cover hN₀ hδ hω (hasCover_of_hasCoverIn hM hcl hsub hδ hc) hl hx hxδ
  chain := fun _ hT h hmono => bigU_mem_of_approxIn hM hcl hN₀ hsub hδ hω ha hT (fun ξ hξ => (h ξ hξ).1) hmono

/-- **Lemma 6.12** (`lem:6.12`). Let `δ` be an uncountable regular cardinal and let `N` be an inner
model with the `δ`-cover and the `δ`-approximation property. Let `M` be an inner model that is closed
under sequences of length `δ`, and let `N₀ ⊆ M` be an inner model that has the `δ`-cover and the
`δ`-approximation property in `M`. If `H(δ⁺) ∩ N₀ ⊆ H(δ⁺) ∩ N`, then `N₀ ⊆ N`.

The proof is that of the notes. An element of `N₀` is coded by a set of ordinals of `N₀`, so that it
suffices to prove the claim (1.1): every `X ∈ N₀` that is a subset of an ordinal `α` belongs to `N`. Let `λ > δ`
be a strong limit cardinal with `α < λ`. The claim follows from a chain of elementary substructures of
`(H(λ), N ∩ H(λ), N₀ ∩ H(λ))`, with covers that are elementary substructures of `N ∩ H(λ)` and of
`N₀ ∩ H(λ)` (`IsCoverChain`, `IsChainClass.mem_of_initial_segments`). -/
theorem lemma6_12 (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ)
    (ha : HasApprox N δ) {M N₀ : V → Prop} (hM : IsInnerModel M) (hcl : IsClosedSeq M δ)
    (hN₀ : IsInnerModel N₀) (hsub : ∀ x, N₀ x → M x) (hc₀ : HasCoverIn M N₀ δ)
    (ha₀ : HasApproxIn M N₀ δ) (h : ∀ x, x ∈ Hc (cardSucc δ) → N₀ x → N x) : ∀ x, N₀ x → N x := by
  have hδs := cardSucc_spec (leC_of_subset (hδ.1.1.1 _ hω))
  have hωs : omega ∈ cardSucc δ := hδs.1.isOrd.trans hω (mem_cardSucc_self hδ.1.1 (hδ.1.1.1 _ hω))
  -- the claim (1.1)
  have key : ∀ α X, IsOrd α → X ⊆ α → N₀ X → N X := fun α X hα hXα hX => by
    obtain ⟨l, hl, h1, -⟩ := exists_isStrongLimit (hα.union hδ.1.1) hδ
    have hαl : α ∈ l := hα.mem_of_subset_of_mem hl.1.1 (fun z hz => mem_union.2 (.inl hz)) h1
    have hδl : δ ∈ l := hδ.1.1.mem_of_subset_of_mem hl.1.1 (fun z hz => mem_union.2 (.inr hz)) h1
    exact (isChainClass_of_coverIn hM hcl hN₀ hsub hδ hω hc₀ ha₀ hl.1).mem_of_subset hN hδ hω hc ha
      hl.1 hδl (fun β hβ x hx hNx => h x (mem_Hc_of_subset_ord hδs.1.1.isCard hωs hβ hx) hNx) hαl
      (hN₀.ord _ hα) hX hXα
  -- the elements of `N₀` are coded by sets of ordinals
  intro x hx
  obtain ⟨θ, E, e, hθ, hE, -, hEθ, he, ⟨α, hα, rfl⟩, -⟩ := hN₀.exists_code hx
  have hW := isWellOn_pair hθ
  refine hN.coll_mem (hN.ord _ hθ) (mem_of_repl_pairOrd hN hθ hEθ (key (ran (pairOrd θ)) _
    hW.isOrd_ran_wrk (fun z hz => ?_) (repl_pairOrd_mem hN₀ hθ hE))) he hα
  obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hz
  exact hW.mem_ran_wrk.2 ⟨w, hEθ w hw, rfl⟩

end Woodin2019
