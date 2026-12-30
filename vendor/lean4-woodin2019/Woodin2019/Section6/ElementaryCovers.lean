module

public import Woodin2019.Basic.Hereditary
public import Woodin2019.Basic.InnerModels
public import Woodin2019.Basic.InternalHulls
public import Woodin2019.Section6.CoverClasses
public import SetModel.Suslin.TreeTypes

/-!
# Covers that are elementary substructures

Let `N` be an inner model with the `δ`-cover property and let `λ` be a cardinal. The proof of Lemma 6.12
covers the small subsets of `N ∩ H(λ)` by elementary substructures of `N ∩ H(λ)` that belong to `N`.

* `Hc_inter_mem`: the set `N ∩ H(λ)` belongs to `N`.
* `exists_elementary_cover`: the elementary covers.
* `hasCover_of_hasCoverIn`: the inner model `N₀` of Lemma 6.12 has the `δ`-cover property in the universe.
* `mem_Hc_of_subset_ord`, `twoPred_subset_Hc`: elements and subsets of `H(λ)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop} {δ l : V}

/-! ### The set `H(λ)` -/

/-- The subsets of the ordinals `β < λ` belong to `H(λ)`. -/
theorem mem_Hc_of_subset_ord (hl : IsCard l) (hω : omega ∈ l) {β x : V} (hβ : β ∈ l) (hx : x ⊆ β) :
    x ∈ Hc l := by
  refine (mem_Hc hl).2 ⟨β ∪ upair x x, fun a ha b hb => ?_, sizeLt_union hl hω ⟨β, hβ, .refl β⟩
    ⟨omega, hω, singleton_leC_omega x⟩, mem_union.2 (.inr (mem_upair.2 (.inl rfl)))⟩
  rcases mem_union.1 ha with ha | ha
  · exact mem_union.2 (.inl ((hl.1.mem hβ).trans hb ha))
  · rw [mem_upair, or_self] at ha
    exact mem_union.2 (.inl (hx b (ha ▸ hb)))

/-- For an uncountable cardinal `λ`, the set `H(λ)` is closed under pairs. -/
theorem upair_mem_Hc_of_isCard (hl : IsCard l) (hω : omega ∈ l) {x y : V} (hx : x ∈ Hc l)
    (hy : y ∈ Hc l) : upair x y ∈ Hc l := by
  obtain ⟨A, h1, h2, h3⟩ := (mem_Hc hl).1 hx
  obtain ⟨B, h4, h5, h6⟩ := (mem_Hc hl).1 hy
  refine (mem_Hc hl).2 ⟨(A ∪ B) ∪ upair (upair x y) (upair x y), fun a ha b hb => ?_,
    sizeLt_union hl hω (sizeLt_union hl hω h2 h5) ⟨omega, hω, singleton_leC_omega _⟩,
    mem_union.2 (.inr (mem_upair.2 (.inl rfl)))⟩
  refine mem_union.2 (.inl (mem_union.2 ?_))
  rcases mem_union.1 ha with ha | ha
  · exact (mem_union.1 ha).imp (fun ha => h1 a ha b hb) fun ha => h4 a ha b hb
  · rw [mem_upair, or_self] at ha
    subst ha
    rcases mem_upair.1 hb with rfl | rfl
    exacts [.inl h3, .inr h6]

/-- The predicate that codes two subsets of `H(λ)` is a subset of `H(λ)`. -/
theorem twoPred_subset_Hc (hl : IsCard l) (hω : omega ∈ l) {P Q : V} (hP : P ⊆ Hc l) (hQ : Q ⊆ Hc l) :
    twoPred P Q ⊆ Hc l := by
  have h0 : (∅ : V) ∈ Hc l := mem_Hc_of_subset_ord hl hω hω fun z hz => (notMem_empty _ hz).elim
  have h1 : succ (∅ : V) ∈ Hc l := mem_Hc_of_subset_ord hl hω hω fun z hz =>
    isOrd_omega.trans hz (succ_mem_omega empty_mem_omega)
  have hp : ∀ {x y}, x ∈ Hc l → y ∈ Hc l → opair x y ∈ Hc l := fun hx hy =>
    upair_mem_Hc_of_isCard hl hω (upair_mem_Hc_of_isCard hl hω hx hx)
      (upair_mem_Hc_of_isCard hl hω hx hy)
  intro w hw
  rcases mem_union.1 hw with hw | hw
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hw
    rcases mem_succ.1 ha with ha | rfl
    · exact (notMem_empty _ ha).elim
    · exact hp h0 (hP b hb)
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hw
    rw [mem_upair, or_self] at ha
    exact ha ▸ hp h1 (hQ b hb)

/-! ### The set `N ∩ H(λ)` and its elementary substructures in `N` -/

/-- The set `H(λ)` in the sense of the inner model `N` is `N ∩ H(λ)`, for every cardinal `λ`. -/
theorem coe_Hc_classSub (hN : IsInnerModel N) (hl : IsCard l) : haveI := hN.zfc
    ((Hc (⟨l, hN.ord _ hl.1⟩ : classSub N) : classSub N) : V) = sep (Hc l) N := by
  have := hN.zfc
  have hl' : IsCard (⟨l, hN.ord _ hl.1⟩ : classSub N) := (isCardIn_iff hN.trans _).1 hl.isCardIn
  refine SetModel.ext fun x => ?_
  rw [mem_sep hN.definable, mem_Hc hl]
  constructor
  · intro hx
    have hxN := hN.trans _ _ (Subtype.property _) hx
    obtain ⟨T, h1, h2, h3⟩ := (mem_Hc hl').1 ((coe_mem_coe (x := ⟨x, hxN⟩)).1 hx)
    exact ⟨⟨T, hN.emb.isTrans_iff.2 h1, ((sizeLtIn_iff hN.trans _ _).2 h2).sizeLt, coe_mem_coe.2 h3⟩, hxN⟩
  · rintro ⟨⟨T, h1, h2, h3⟩, hxN⟩
    have h4 := hN.tc_mem (hN.upair hxN hxN)
    refine (coe_mem_coe (x := ⟨x, hxN⟩)).2 ((mem_Hc hl').2 ⟨⟨_, h4⟩, ?_, ?_, ?_⟩)
    · exact hN.emb.isTrans_iff.1 (isTrans_tc _)
    · refine (sizeLtIn_iff hN.trans _ _).1 ((hN.sizeLtIn_iff_sizeLt h4 hl).2 (SmallCard.subset
        (tc_subset h1 fun z hz => ?_) h2))
      rw [mem_upair, or_self] at hz
      exact hz ▸ h3
    · exact coe_mem_coe.1 (subset_tc _ _ (mem_upair.2 (.inl rfl)))

/-- The set `N ∩ H(λ)` belongs to the inner model `N`. -/
theorem Hc_inter_mem (hN : IsInnerModel N) (hl : IsCard l) : N (sep (Hc l) N) := by
  have := hN.zfc
  exact coe_Hc_classSub hN hl ▸ Subtype.property _

theorem isTrans_Hc_inter (hN : IsInnerModel N) (hl : IsCard l) : IsTrans (sep (Hc l) N) :=
  fun x hx y hy => by
    obtain ⟨h1, h2⟩ := (mem_sep hN.definable).1 hx
    exact (mem_sep hN.definable).2 ⟨isTrans_Hc hl x h1 y hy, hN.trans _ _ h2 hy⟩

/-- **Elementary covers.** Let `N` be an inner model with the `δ`-cover property. A subset `x` of
`N ∩ H(λ)` of size less than `δ` is contained in an elementary substructure of `N ∩ H(λ)` of size less
than `δ` that belongs to `N`: this is the Löwenheim-Skolem theorem in `N` for a cover of `x`. -/
theorem exists_elementary_cover (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ)
    (hc : HasCover N δ) (hl : IsCard l) {x : V} (hx : x ⊆ sep (Hc l) N) (hxδ : SizeLt x δ) :
    ∃ τ, x ⊆ τ ∧ N τ ∧ SizeLt τ δ ∧ IsElemSub τ (sep (Hc l) N) := by
  have := hN.zfc
  have hH := Hc_inter_mem hN hl
  obtain ⟨σ, h1, h2, h3⟩ := hc x (fun y hy => ((mem_sep hN.definable).1 (hx y hy)).2) hxδ
  let H : classSub N := ⟨_, hH⟩
  let d : classSub N := ⟨δ, hN.ord _ hδ.1.1⟩
  let s : classSub N := ⟨_, hN.inter h1 hH⟩
  have hd : IsReg d := (isRegIn_iff hN.trans d).1 ⟨hδ.1, fun α hα f _ hf => hδ.2 α hα f hf⟩
  have hωd : omega ∈ d := by
    rw [← hN.emb.mem_iff, hN.emb.map_omega]
    exact hω
  obtain ⟨Y, h4, h5, h6⟩ := exists_isElemSub (M := H) (S := s) (hd.smallCard hωd)
    (hN.emb.subset_iff.1 fun y hy => (mem_inter.1 hy).2)
    ((sizeLtIn_iff hN.trans s d).1 ((hN.sizeLtIn_iff_sizeLt s.property hδ.isCard).2
      (SmallCard.subset (fun y hy => (mem_inter.1 hy).1) h3)))
  exact ⟨Y, fun y hy => hN.emb.subset_iff.2 h4 y (mem_inter.2 ⟨h2 y hy, hx y hy⟩), Y.property,
    ((sizeLtIn_iff hN.trans Y d).2 h5).sizeLt, isElemSub_map hN.emb h6⟩

/-- The first claim in the proof of Lemma 6.12: if `N₀ ⊆ M` has the `δ`-cover property in the inner model
`M`, and `M` is closed under sequences of length `δ`, then `N₀` has the `δ`-cover property in the
universe. -/
theorem hasCover_of_hasCoverIn {M N₀ : V → Prop} (hM : IsInnerModel M) (hcl : IsClosedSeq M δ)
    (hsub : ∀ x, N₀ x → M x) (hδ : IsReg δ) (hc : HasCoverIn M N₀ δ) : HasCover N₀ δ := by
  intro σ hσ hs
  have h1 : M σ := hcl.mem_of_leC hM (fun x hx => hsub x (hσ x hx)) <| by
    obtain ⟨α, hα, h⟩ := hs
    exact h.trans (leC_of_subset (hδ.1.1.1 _ hα))
  obtain ⟨τ, h2, h3, h4⟩ := hc σ h1 hσ ((hM.sizeLtIn_iff_sizeLt h1 hδ.isCard).2 hs)
  exact ⟨τ, h2, h3, h4.sizeLt⟩

end Woodin2019
