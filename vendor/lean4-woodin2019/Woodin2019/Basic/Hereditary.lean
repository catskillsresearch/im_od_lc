module

public import Woodin2019.Basic.Cardinals

/-!
# The sets `H(γ)`

* `mem_Hc`: for a cardinal `γ`, the set `H(γ)` is the union of the transitive sets of size less than
  `γ`.
* `isTrans_Hc`: `H(γ)` is transitive.
* `mem_Hc_of_subset`: for an uncountable regular cardinal `μ`, a subset of `H(μ)` of size less than `μ`
  belongs to `H(μ)`.
* `opair_mem_Hc`, `rel_mem_Hc`: `H(μ)` contains the pairs of its elements, and the relations on its
  elements.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- The rank of a transitive set of size less than the cardinal `γ` is less than `γ`. -/
theorem rk_mem_of_sizeLt {γ M : V} (hγ : IsCard γ) (hM : IsTrans M) (h : SizeLt M γ) : rk M ∈ γ := by
  obtain ⟨μ, hμ, i, hi, hinj⟩ := h
  refine ((isOrd_rk M).mem_or_subset hγ.1).resolve_right fun h1 => hγ.2 μ hμ ?_
  -- every ordinal below the rank of `M` is the rank of an element of `M`
  have key : ∀ x, x ∈ M → ∀ α, α ∈ rk x → ∃ y, y ∈ M ∧ rk y = α := by
    refine mem_induction (P := fun x => x ∈ M → ∀ α, α ∈ rk x → ∃ y, y ∈ M ∧ rk y = α)
      (by prove_def) fun x ih hx α hα => ?_
    obtain ⟨y, hy, h2⟩ := mem_rk.1 hα
    have hyM := hM x hx y hy
    rcases mem_succ.1 h2 with h2 | h2
    · exact ih y hy hyM α h2
    · exact ⟨y, hyM, h2.symm⟩
  have key' : ∀ α, α ∈ γ → ∃ y, y ∈ M ∧ rk y = α := fun α hα => by
    obtain ⟨y, hy, h2⟩ := mem_rk.1 (h1 _ hα)
    rcases mem_succ.1 h2 with h2 | h2
    · exact key y hy α h2
    · exact ⟨y, hy, h2.symm⟩
  have hO := hγ.1.mem hμ
  let G : V → V := fun α => lst fun ξ => ∃ y, y ∈ M ∧ rk y = α ∧ app i y = ξ
  have hG : ∀ α, α ∈ γ → ∃ y, y ∈ M ∧ rk y = α ∧ app i y = G α := fun α hα => by
    obtain ⟨y, hy, h2⟩ := key' α hα
    exact (lst_spec (P := fun ξ => ∃ y, y ∈ M ∧ rk y = α ∧ app i y = ξ)
      (hO.mem (hi.app_mem hy)) ⟨y, hy, h2, rfl⟩).2.1
  refine leC_of (F := G) (fun α hα => ?_) fun α β hα hβ h2 => ?_
  · obtain ⟨y, hy, -, h2⟩ := hG α hα
    exact h2 ▸ hi.app_mem hy
  · obtain ⟨y, hy, h3, h4⟩ := hG α hα
    obtain ⟨z, hz, h5, h6⟩ := hG β hβ
    rw [← h3, ← h5, hinj y z hy hz (h4.trans (h2.trans h6.symm))]

/-- For a cardinal `γ`, the set `H(γ)` is the union of the transitive sets of size less than `γ`. -/
theorem mem_Hc {γ x : V} (hγ : IsCard γ) : x ∈ Hc γ ↔ ∃ M, IsTrans M ∧ SizeLt M γ ∧ x ∈ M := by
  refine (mem_sep).trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨M, h1, h2, h3⟩ := h
  exact (mem_Vs hγ.1).2 (hγ.1.trans (rk_mem h3) (rk_mem_of_sizeLt hγ h1 h2))

theorem isTrans_Hc {γ : V} (hγ : IsCard γ) : IsTrans (Hc γ) := fun x hx y hy => by
  obtain ⟨M, h1, h2, h3⟩ := (mem_Hc hγ).1 hx
  exact (mem_Hc hγ).2 ⟨M, h1, h2, h1 x h3 y hy⟩

theorem sizeLt_of_mem_Hc {γ x : V} (hγ : IsCard γ) (hx : x ∈ Hc γ) : SizeLt x γ := by
  obtain ⟨M, h1, h2, h3⟩ := (mem_Hc hγ).1 hx
  exact .mono (leC_of_subset fun y hy => h1 x h3 y hy) h2

theorem Hc_mono {γ μ : V} (hγ : IsCard γ) (hμ : IsCard μ) (h : γ ⊆ μ) : Hc γ ⊆ Hc μ := fun x hx => by
  obtain ⟨M, h1, ⟨α, hα, h2⟩, h3⟩ := (mem_Hc hγ).1 hx
  exact (mem_Hc hμ).2 ⟨M, h1, ⟨α, h _ hα, h2⟩, h3⟩

end ZF

variable [IsZFC V]

/-- For an uncountable regular cardinal `μ`, a subset of `H(μ)` of size less than `μ` belongs to
`H(μ)`. -/
theorem mem_Hc_of_subset {μ x : V} (hμ : IsReg μ) (hω : omega ∈ μ) (h : x ⊆ Hc μ) (hs : SizeLt x μ) :
    x ∈ Hc μ := by
  obtain ⟨f, hf, hf'⟩ := exists_fn (R := fun y M => IsTrans M ∧ SizeLt M μ ∧ y ∈ M) x
    fun y hy => (mem_Hc hμ.isCard).1 (h y hy)
  refine (mem_Hc hμ.isCard).2 ⟨upair x x ∪ (x ∪ bigU x (app f)), fun a ha b hb => ?_, ?_, ?_⟩
  · refine mem_union.2 (.inr ?_)
    rcases mem_union.1 ha with ha | ha
    · rcases mem_upair.1 ha with rfl | rfl <;> exact mem_union.2 (.inl hb)
    · refine mem_union.2 (.inr ((mem_bigU).2 ?_))
      rcases mem_union.1 ha with ha | ha
      · exact ⟨a, ha, (hf' a ha).1 a (hf' a ha).2.2 b hb⟩
      · obtain ⟨y, hy, ha⟩ := (mem_bigU).1 ha
        exact ⟨y, hy, (hf' y hy).1 a ha b hb⟩
  · refine sizeLt_union hμ.isCard hω ?_ (sizeLt_union hμ.isCard hω hs
      ((hμ.smallCard hω).bigU hs (by prove_def) fun y hy => (hf' y hy).2.1))
    exact (hμ.smallCard hω).singleton x
  · exact mem_union.2 (.inl (mem_upair.2 (.inl rfl)))

theorem ord_mem_Hc {μ α : V} (hμ : IsCard μ) (hω : omega ⊆ μ) (h : α ∈ μ) : α ∈ Hc μ := by
  have hL := hμ.isLim hω
  exact (mem_Hc hμ).2 ⟨succ α, (hμ.1.mem h).succ.1, ⟨succ α, hL.2.2 _ h, .refl _⟩, mem_succ.2 (.inr rfl)⟩

theorem upair_mem_Hc {μ a b : V} (hμ : IsReg μ) (hω : omega ∈ μ) (ha : a ∈ Hc μ) (hb : b ∈ Hc μ) :
    upair a b ∈ Hc μ := by
  have hS := hμ.smallCard hω
  refine mem_Hc_of_subset hμ hω (fun z hz => ?_) (SmallCard.subset (fun z hz => ?_)
    (hS.union (hS.singleton a) (hS.singleton b)))
  · rcases mem_upair.1 hz with rfl | rfl <;> assumption
  · rcases mem_upair.1 hz with rfl | rfl
    · exact mem_union.2 (.inl (mem_upair.2 (.inl rfl)))
    · exact mem_union.2 (.inr (mem_upair.2 (.inl rfl)))

theorem opair_mem_Hc {μ a b : V} (hμ : IsReg μ) (hω : omega ∈ μ) (ha : a ∈ Hc μ) (hb : b ∈ Hc μ) :
    opair a b ∈ Hc μ :=
  upair_mem_Hc hμ hω (upair_mem_Hc hμ hω ha ha) (upair_mem_Hc hμ hω ha hb)

/-- For an uncountable regular cardinal `μ`, the relations between two elements of `H(μ)` belong to
`H(μ)`. -/
theorem rel_mem_Hc {μ x y r : V} (hμ : IsReg μ) (hω : omega ∈ μ) (hx : x ∈ Hc μ) (hy : y ∈ Hc μ)
    (h : r ⊆ prod x y) : r ∈ Hc μ := by
  refine mem_Hc_of_subset hμ hω (fun w hw => ?_) (SmallCard.subset h ((hμ.smallCard hω).prod
    (sizeLt_of_mem_Hc hμ.isCard hx) (sizeLt_of_mem_Hc hμ.isCard hy)))
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (h w hw)
  exact opair_mem_Hc hμ hω (isTrans_Hc hμ.isCard x hx a ha) (isTrans_Hc hμ.isCard y hy b hb)

end Woodin2019
