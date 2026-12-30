module

public import Woodin2019.Defs
public import SetModel.SetTheory.Bijections

/-!
# Cofinality and unions of small sets

* `cof_subset`, `exists_isCofFn`, `not_isCofFn`: the cofinality `cof α` is the least length of a
  cofinal function to `α`.
* `bounded_of_sizeLt_cof`: a family of size less than `cof α` of elements of a limit ordinal `α` is
  bounded in `α`.
* `isReg_cof`: the cofinality of a limit ordinal is a regular cardinal.
* `cof_eq_of_isReg`, `cof_leC_of_unbounded`: the cofinality of a regular cardinal, and an upper bound.
* `crd x`: the cardinality of `x`.
* `bigU_leC_card`, `sizeLt_bigU`: unions of few sets of size at most, and of size less than, an infinite
  cardinal.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

@[defn] protected theorem DP.isCofFn {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsCofFn (f c) (g c) (h c) := by unfold IsCofFn; prove_def

@[defn] protected theorem DT.cof {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cof (f c) := by
  unfold cof; prove_def

@[defn] protected theorem DP.isStrongLimit {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsStrongLimit (f c) := by unfold IsStrongLimit; prove_def

@[defn] protected theorem DT.Hc {f : (Fin n → V) → V} (hf : DT f) : DT fun c => Hc (f c) := by
  unfold Hc; prove_def

theorem isCofFn_id {α : V} : IsCofFn (lam α fun ξ => ξ) α α :=
  ⟨(isFn_lam α).isFunc fun ξ hξ => by rwa [app_lam hξ], fun β hβ => ⟨β, hβ, by
    rw [app_lam hβ]; exact Subset.refl _⟩⟩

theorem cof_spec {α : V} (hα : IsOrd α) : IsOrd (cof α) ∧ (∃ f, IsCofFn f (cof α) α) ∧
    ∀ μ, μ ∈ cof α → ¬ ∃ f, IsCofFn f μ α :=
  lst_spec (P := fun μ => ∃ f, IsCofFn f μ α) hα ⟨_, isCofFn_id⟩

theorem isOrd_cof (α : V) : IsOrd (cof α) := isOrd_lst _

theorem cof_subset {α : V} (hα : IsOrd α) : cof α ⊆ α :=
  lst_subset (P := fun μ => ∃ f, IsCofFn f μ α) hα ⟨_, isCofFn_id⟩

theorem exists_isCofFn {α : V} (hα : IsOrd α) : ∃ f, IsCofFn f (cof α) α := (cof_spec hα).2.1

theorem not_isCofFn {α μ f : V} (hα : IsOrd α) (hμ : μ ∈ cof α) : ¬ IsCofFn f μ α :=
  fun h => (cof_spec hα).2.2 μ hμ ⟨f, h⟩

/-- A family of size less than `cof α` of elements of a limit ordinal `α` is bounded in `α`. -/
theorem bounded_of_sizeLt_cof {α a : V} (hα : IsLim α) (ha : SizeLt a (cof α)) {F : V → V}
    (hF : DT fun c : Fin 1 → V => F (c 0)) (h : ∀ x, x ∈ a → F x ∈ α) :
    ∃ β, β ∈ α ∧ ∀ x, x ∈ a → F x ∈ β := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨μ, hμ, i, hi, hinj⟩ := ha
  obtain ⟨b, hb⟩ := hα.2.1
  let R : V → V → Prop := fun ξ β => (∃ x, x ∈ a ∧ app i x = ξ ∧ β = F x) ∨
    ((¬ ∃ x, x ∈ a ∧ app i x = ξ) ∧ β = b)
  obtain ⟨g, hg, hg'⟩ := exists_fn_of_unique (R := R) μ (fun ξ _ => by
    by_cases hx : ∃ x, x ∈ a ∧ app i x = ξ
    · obtain ⟨x, h1, h2⟩ := hx; exact ⟨F x, .inl ⟨x, h1, h2, rfl⟩⟩
    · exact ⟨b, .inr ⟨hx, rfl⟩⟩) (by
    rintro ξ - y z (⟨x, h1, h2, rfl⟩ | ⟨h1, rfl⟩) (⟨x', h3, h4, rfl⟩ | ⟨h3, rfl⟩)
    · rw [hinj x x' h1 h3 (h2.trans h4.symm)]
    · exact (h3 ⟨x, h1, h2⟩).elim
    · exact (h1 ⟨x', h3, h4⟩).elim
    · rfl)
  have hgf : IsFunc g μ α := hg.isFunc fun ξ hξ => by
    rcases hg' ξ hξ with ⟨x, h1, -, h2⟩ | ⟨-, h2⟩
    · rw [h2]; exact h x h1
    · rw [h2]; exact hb
  have h1 := not_isCofFn (f := g) hα.1 hμ
  by_contra hcon
  refine h1 ⟨hgf, fun β hβ => ?_⟩
  by_contra h2
  push Not at h2
  refine hcon ⟨β, hβ, fun x hx => ?_⟩
  have h3 := h2 _ (hi.app_mem hx)
  rcases hg' _ (hi.app_mem hx) with ⟨y, h4, h5, h6⟩ | ⟨h4, -⟩
  · obtain rfl := hinj y x h4 hx h5
    rw [h6] at h3
    exact ((hα.1.mem (h _ hx)).mem_or_subset (hα.1.mem hβ)).resolve_right h3
  · exact (h4 ⟨x, hx, rfl⟩).elim

/-- The cofinality of a limit ordinal is a limit ordinal. -/
theorem isLim_cof {α : V} (hα : IsLim α) : IsLim (cof α) := by
  obtain ⟨hO, ⟨f, hf, hcf⟩, hmin⟩ := cof_spec hα.1
  obtain ⟨b, hb⟩ := hα.2.1
  obtain ⟨ξ₀, hξ₀, -⟩ := hcf b hb
  refine ⟨hO, ⟨ξ₀, hξ₀⟩, fun ν hν => ?_⟩
  rcases (hO.mem hν).succ.trichotomy hO with h | h | h
  · exact h
  · exfalso
    obtain ⟨β, hβ, h1⟩ := bounded_of_sizeLt_cof hα (a := ν) ⟨ν, hν, .refl _⟩ (F := app f)
      (by prove_def) fun ξ hξ => hf.app_mem (hO.trans hξ hν)
    have h2 := hα.2.2 _ (hf.app_mem hν)
    obtain ⟨ξ, hξ, h3⟩ := hcf _ (hα.1.union_mem hβ h2)
    rw [← h] at hξ
    rcases mem_succ.1 hξ with hξ | rfl
    · exact mem_irrefl _ (h3 _ (mem_union.2 (.inl (h1 ξ hξ))))
    · exact mem_irrefl _ (h3 _ (mem_union.2 (.inr (mem_succ.2 (.inr rfl)))))
  · rcases mem_succ.1 h with h | h
    · exact (mem_asymm h hν).elim
    · exact (mem_irrefl _ (h ▸ hν)).elim

/-- The cofinality of a limit ordinal is a regular cardinal. -/
theorem isReg_cof {α : V} (hα : IsLim α) : IsReg (cof α) := by
  have hL := isLim_cof hα
  obtain ⟨hO, ⟨f, hf, hcf⟩, hmin⟩ := cof_spec hα.1
  refine ⟨hL, fun ν hν g hg => ?_⟩
  by_contra hcon
  obtain ⟨h, hh, hh'⟩ := exists_fn_ord (R := fun ξ β => β ∈ α ∧ ∀ η, η ∈ succ (app g ξ) → app f η ∈ β)
    ν fun ξ hξ => by
      have h1 := hL.2.2 _ (hg.app_mem hξ)
      obtain ⟨β, hβ, h2⟩ := bounded_of_sizeLt_cof hα (a := succ (app g ξ)) ⟨_, h1, .refl _⟩
        (F := app f) (by prove_def) fun η hη => hf.app_mem (hO.trans hη h1)
      exact ⟨β, hα.1.mem hβ, hβ, h2⟩
  refine not_isCofFn (f := h) hα.1 hν ⟨hh.isFunc fun ξ hξ => (hh' ξ hξ).2.1.1, fun β hβ => ?_⟩
  obtain ⟨η, hη, h1⟩ := hcf β hβ
  by_contra h2
  push Not at h2
  refine hcon ⟨η, hη, fun ξ hξ => ?_⟩
  refine ((hO.mem (hg.app_mem hξ)).mem_or_subset (hO.mem hη)).resolve_right fun h3 => ?_
  have h4 := (hh' ξ hξ).2.1.2 η (((hO.mem hη).mem_succ_iff (hO.mem (hg.app_mem hξ))).2 h3)
  exact h2 ξ hξ (Subset.trans h1 ((hh' ξ hξ).1.1 _ h4))

/-- An infinite regular cardinal is its own cofinality. -/
theorem cof_eq_of_isReg {κ : V} (hκ : IsReg κ) : cof κ = κ := by
  obtain ⟨hO, ⟨f, hf, hcf⟩, hmin⟩ := cof_spec hκ.1.1
  refine ((hO.subset_iff hκ.1.1).1 (cof_subset hκ.1.1)).resolve_left fun h => ?_
  obtain ⟨β, hβ, h1⟩ := hκ.2 _ h f hf
  obtain ⟨ξ, hξ, h2⟩ := hcf β hβ
  exact mem_irrefl _ (h2 _ (h1 ξ hξ))

end ZF

section ZFC

variable [IsZFC V]

/-- The cofinality of a limit ordinal `α` is at most the size of an unbounded subset. -/
theorem cof_leC_of_unbounded {α a : V} (hα : IsLim α) (ha : a ⊆ α)
    (h : ∀ β, β ∈ α → ∃ γ, γ ∈ a ∧ β ⊆ γ) : cof α ≼ᶜ a := by
  refine ((leC_total (cof α) a)).elim id fun h1 => ?_
  by_contra h2
  obtain ⟨β, hβ, h3⟩ := bounded_of_sizeLt_cof hα (((isReg_cof hα).isCard.sizeLt_iff).2 h2)
    (F := fun x => x) (by prove_def) ha
  obtain ⟨γ, hγ, h4⟩ := h β hβ
  exact mem_irrefl _ (h4 _ (h3 γ hγ))

/-- The cardinality `|x|`: the least ordinal in which `x` injects. -/
noncomputable def crd (x : V) : V := lst fun μ => x ≼ᶜ μ

@[defn] protected theorem DT.crd {f : (Fin n → V) → V} (hf : DT f) : DT fun c => crd (f c) := by
  unfold crd; prove_def

/-- The cardinality of `x` is a cardinal, and it has the size of `x`. -/
theorem crd_spec (x : V) : IsCard (crd x) ∧ x ≼ᶜ crd x ∧ crd x ≼ᶜ x := by
  obtain ⟨κ, hκ, h1, h2⟩ := exists_card x
  obtain ⟨h3, h4, h5⟩ := lst_spec (P := fun μ => x ≼ᶜ μ) hκ.1 h1
  have h6 : crd x = κ := by
    change IsOrd (crd x) at h3
    change x ≼ᶜ crd x at h4
    rcases h3.trichotomy hκ.1 with h7 | h7 | h7
    · exact absurd (h2.trans h4) (hκ.2 _ h7)
    · exact h7
    · exact absurd h1 (h5 κ h7)
  rw [h6]; exact ⟨hκ, h1, h2⟩

theorem isCard_crd (x : V) : IsCard (crd x) := (crd_spec x).1

theorem leC_crd (x : V) : x ≼ᶜ crd x := (crd_spec x).2.1

theorem crd_leC (x : V) : crd x ≼ᶜ x := (crd_spec x).2.2

/-- Cardinals of the same size are equal. -/
theorem eq_of_leC_of_leC {κ μ : V} (hκ : IsCard κ) (hμ : IsCard μ) (h : κ ≼ᶜ μ) (h' : μ ≼ᶜ κ) :
    κ = μ := by
  rcases hκ.1.trichotomy hμ.1 with h1 | h1 | h1
  · exact absurd h' (hμ.2 _ h1)
  · exact h1
  · exact absurd h (hκ.2 _ h1)

theorem crd_eq {x κ : V} (hκ : IsCard κ) (h : x ≼ᶜ κ) (h' : κ ≼ᶜ x) : crd x = κ :=
  eq_of_leC_of_leC (isCard_crd x) hκ ((crd_leC x).trans h) (h'.trans (leC_crd x))

/-- For a cardinal `κ`, the size of `x` is less than `κ` exactly if `|x| < κ`. -/
theorem crd_mem_iff {x κ : V} (hκ : IsCard κ) : crd x ∈ κ ↔ SizeLt x κ :=
  ⟨fun h => ⟨_, h, leC_crd x⟩, fun h => ((isCard_crd x).1.mem_or_subset hκ.1).resolve_right
    fun h1 => hκ.sizeLt_iff.1 h ((leC_of_subset h1).trans (crd_leC x))⟩

/-- A union of at most `κ` sets of size at most `κ` has size at most `κ`, for an infinite `κ`. -/
theorem bigU_leC_card {κ a : V} (hκ : omega ≼ᶜ κ) (ha : a ≼ᶜ κ) {F : V → V}
    (hF : DT fun c : Fin 1 → V => F (c 0)) (h : ∀ x, x ∈ a → F x ≼ᶜ κ) : bigU a F ≼ᶜ κ :=
  ((bigU_leC hF h).trans (prod_leC ha (.refl κ))).trans (square_leC hκ)

/-- The successor of an ordinal of size less than an infinite cardinal `κ` is less than `κ`. -/
theorem succ_mem_of_isCard {κ α : V} (hκ : IsCard κ) (hω : omega ⊆ κ) (h : α ∈ κ) : succ α ∈ κ :=
  (hκ.isLim hω).2.2 α h

/-- A union of fewer than `cof κ` sets of size less than `κ` has size less than `κ`, for an uncountable
cardinal `κ`. -/
theorem sizeLt_bigU {κ a : V} (hκ : IsCard κ) (hω : omega ∈ κ) (ha : SizeLt a (cof κ)) {F : V → V}
    (hF : DT fun c : Fin 1 → V => F (c 0)) (h : ∀ x, x ∈ a → SizeLt (F x) κ) :
    SizeLt (bigU a F) κ := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  have hL := hκ.isLim (hκ.1.1 _ hω)
  obtain ⟨g, hg, hg'⟩ := exists_fn (R := fun x β => β ∈ κ ∧ F x ≼ᶜ β) a h
  obtain ⟨β, hβ, hb⟩ := bounded_of_sizeLt_cof hL ha (F := app g) (by prove_def) fun x hx => (hg' x hx).1
  obtain ⟨μ, hμ, h1⟩ := ha
  have hμκ : μ ∈ κ := cof_subset hκ.1 _ hμ
  -- a bound `γ < κ` for the number and for the sizes of the sets
  have hγ := hκ.1.union_mem hβ hμκ
  have hle : ∀ x, x ∈ a → F x ≼ᶜ β ∪ μ := fun x hx => (hg' x hx).2.trans (leC_of_subset fun z hz =>
    mem_union.2 (.inl ((hκ.1.mem hβ).1 _ (hb x hx) z hz)))
  have haγ : a ≼ᶜ β ∪ μ := h1.trans (leC_of_subset fun z hz => mem_union.2 (.inr hz))
  by_cases hfin : omega ≼ᶜ β ∪ μ
  · exact ⟨_, hγ, bigU_leC_card hfin haγ hF hle⟩
  · have h2 : β ∪ μ ≼ᶜ (omega : V) := (leC_total _ _).resolve_left hfin
    exact ⟨_, hω, ((bigU_leC hF hle).trans (prod_leC (haγ.trans h2) h2)).trans omega_prod_leC⟩

/-- The union of two sets of size at most an infinite `κ` has size at most `κ`. -/
theorem union_leC_card {κ a b : V} (hκ : omega ≼ᶜ κ) (ha : a ≼ᶜ κ) (hb : b ≼ᶜ κ) : a ∪ b ≼ᶜ κ := by
  have h0 : (succ ∅ : V) ≠ ∅ := succ_ne_empty ∅
  have hF : ∀ x : V, (x = a → sep (succ ∅ : V) (fun _ => x ≠ a) = ∅) ∧
      (x ≠ a → sep (succ ∅ : V) (fun _ => x ≠ a) = succ ∅) := fun x =>
    ⟨fun h => eq_empty_iff.2 fun z hz => ((mem_sep).1 hz).2 h,
      fun h => SetModel.ext fun z => by rw [mem_sep]; exact ⟨fun h => h.1, fun hz => ⟨hz, h⟩⟩⟩
  have h1 : upair a b ≼ᶜ κ := by
    refine LeC.trans (leC_of (F := fun x => sep (succ ∅ : V) fun _ => x ≠ a) (fun x _ => ?_)
      fun x y hx hy h => ?_) hκ
    · by_cases h : x = a
      · rw [(hF x).1 h]; exact empty_mem_omega
      · rw [(hF x).2 h]; exact succ_mem_omega empty_mem_omega
    · by_cases h2 : x = a <;> by_cases h3 : y = a
      · rw [h2, h3]
      · rw [(hF x).1 h2, (hF y).2 h3] at h; exact absurd h.symm h0
      · rw [(hF x).2 h2, (hF y).1 h3] at h; exact absurd h h0
      · rw [((mem_upair).1 hx).resolve_left h2, ((mem_upair).1 hy).resolve_left h3]
  refine LeC.trans (leC_of_subset fun z hz => ?_) (bigU_leC_card hκ h1 (F := fun x => x) (.var 0) ?_)
  · rcases mem_union.1 hz with hz | hz
    · exact (mem_bigU).2 ⟨a, mem_upair.2 (.inl rfl), hz⟩
    · exact (mem_bigU).2 ⟨b, mem_upair.2 (.inr rfl), hz⟩
  · intro x hx
    rcases mem_upair.1 hx with rfl | rfl
    · exact ha
    · exact hb

/-- The union of two sets of size less than an uncountable cardinal `κ` has size less than `κ`. -/
theorem sizeLt_union {κ a b : V} (hκ : IsCard κ) (hω : omega ∈ κ) (ha : SizeLt a κ)
    (hb : SizeLt b κ) : SizeLt (a ∪ b) κ := by
  obtain ⟨α, hα, h1⟩ := ha
  obtain ⟨β, hβ, h2⟩ := hb
  refine ⟨_, hκ.1.union_mem (hκ.1.union_mem hα hβ) hω, union_leC_card ?_ ?_ ?_⟩
  · exact leC_of_subset fun z hz => mem_union.2 (.inr hz)
  · exact h1.trans (leC_of_subset fun z hz => mem_union.2 (.inl (mem_union.2 (.inl hz))))
  · exact h2.trans (leC_of_subset fun z hz => mem_union.2 (.inl (mem_union.2 (.inr hz))))

/-- A set of size less than `ω` is finite. -/
theorem mem_fins_of_sizeLt {s : V} (hs : SizeLt s omega) : s ∈ fins s := by
  obtain ⟨k, hk, g, ⟨hg, -⟩, h⟩ := exists_isBij isCard_omega hs
  have h1 : ran g = s := SetModel.ext fun w => by
    rw [mem_ran]
    constructor
    · rintro ⟨i, hi⟩; exact (opair_mem_prod.1 (hg.1 _ hi)).2
    · intro hw; obtain ⟨i, hi, rfl⟩ := h w hw; exact ⟨i, hg.opair_app_mem hi⟩
  have h2 := ran_mem_fins hk hg
  rwa [h1] at h2

end ZFC

/-- A nonempty set that injects into `y` is the image of `y`. -/
theorem exists_surj [IsZFC V] {x y : V} (h : x ≼ᶜ y) (hne : ∃ a, a ∈ x) :
    ∃ f, IsFunc f y x ∧ ∀ b, b ∈ x → ∃ a, a ∈ y ∧ app f a = b := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨i, hi, hinj⟩ := h
  obtain ⟨f, hf, hf'⟩ := exists_fn
    (R := fun ξ a => a ∈ x ∧ ((∃ y, y ∈ x ∧ app i y = ξ) → app i a = ξ)) y fun ξ _ => by
      by_cases h1 : ∃ y, y ∈ x ∧ app i y = ξ
      · obtain ⟨y, hy, h1⟩ := h1
        exact ⟨y, hy, fun _ => h1⟩
      · exact ⟨x₀, hx₀, fun h2 => (h1 h2).elim⟩
  refine ⟨f, hf.isFunc fun a ha => (hf' a ha).1, fun b hb => ?_⟩
  have h4 := hf' _ (hi.app_mem hb)
  exact ⟨app i b, hi.app_mem hb, hinj _ _ h4.1 hb (h4.2 ⟨b, hb, rfl⟩)⟩

end Woodin2019
