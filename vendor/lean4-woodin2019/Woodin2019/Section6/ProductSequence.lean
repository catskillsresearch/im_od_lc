module

public import Woodin2019.Section6.ProductForcing
public import Woodin2019.Section1.InnerModelsHereditary
public import SetModel.SetTheory.BethFixed

/-!
# A closed sequence of fixed points of the beth function

`IsBeth l` says that `l` is a limit ordinal above `ω` with `|V_l| = l`.

* `isBeth_sUnion`: the supremum of a set of such cardinals is one.
* `bthS η`: the increasing continuous enumeration of the cardinals `l > η` with `|V_l| = l`.
* `bthL η κ`: the supremum `λ` of the first `κ` of them. `bthM η κ`: the function `α ↦ λ_α⁺` on `κ`.
* `isDistr_bth`: the reduced product of the forcing notions for adding a generic subset of `λ_α⁺`,
  `α < κ`, is `(γ, ∞)`-distributive for all `γ < λ`, and `(λ, ∞)`-distributive.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

theorem _root_.SetModel.IsBeth.isCard [IsZF V] {l : V} (h : IsBeth l) : IsCard l :=
  ⟨h.1.1, fun α hα => h.2.2 α (ord_mem_Vs h.1 hα)⟩

theorem isBeth_sUnion [IsZF V] {E : V} (h : ∀ l, l ∈ E → IsBeth l) (h0 : ∃ l, l ∈ E) :
    IsBeth (sUnion E) := by
  have hO : IsOrd (sUnion E) := isOrd_sUnion fun l hl => (h l hl).1.1
  have hsub : ∀ l, l ∈ E → l ⊆ sUnion E := fun l hl x hx => mem_sUnion.2 ⟨l, hl, hx⟩
  obtain ⟨l₀, hl₀⟩ := h0
  refine ⟨⟨hO, ⟨_, hsub l₀ hl₀ _ (h l₀ hl₀).2.1⟩, fun α hα => ?_⟩, hsub l₀ hl₀ _ (h l₀ hl₀).2.1,
    fun a ha h1 => ?_⟩
  · obtain ⟨l, hl, h1⟩ := mem_sUnion.1 hα
    exact hsub l hl _ ((h l hl).1.2.2 α h1)
  · obtain ⟨β, hβ, h2⟩ := mem_Vs'.1 ha
    obtain ⟨l, hl, h3⟩ := mem_sUnion.1 hβ
    exact (h l hl).2.2 a (mem_Vs'.2 ⟨β, h3, h2⟩) ((leC_of_subset (hsub l hl)).trans h1)

section ZF

variable [IsZF V]

/-- The increasing continuous enumeration of the cardinals `l > η` with `|V_l| = l`. -/
noncomputable def bthS (η ξ : V) : V :=
  recV (fun ξ h => lst fun l => IsBeth l ∧ η ∈ l ∧ ∀ ζ, ζ ∈ ξ → app h ζ ∈ l) ξ

@[defn] protected theorem DT.bthS {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => bthS (f c) (g c) := by unfold bthS; prove_def

theorem bthS_eq (η ξ : V) :
    bthS η ξ = lst fun l => IsBeth l ∧ η ∈ l ∧ ∀ ζ, ζ ∈ ξ → bthS η ζ ∈ l := by
  have h := recV_eq (H := fun ξ h => lst fun l => IsBeth l ∧ η ∈ l ∧ ∀ ζ, ζ ∈ ξ → app h ζ ∈ l) ξ
    (by prove_def)
  refine h.trans (congrArg lst (funext fun l => propext (and_congr_right fun _ =>
    and_congr_right fun _ => forall₂_congr fun ζ hζ => ?_)))
  rw [app_lam hζ (by prove_def)]; rfl

/-- `λ_ξ` is the least cardinal `l > η` with `|V_l| = l` that is greater than `λ_ζ` for `ζ < ξ`. -/
theorem bthS_spec {η : V} (hη : IsOrd η) (ξ : V) :
    (IsBeth (bthS η ξ) ∧ η ∈ bthS η ξ ∧ ∀ ζ, ζ ∈ ξ → bthS η ζ ∈ bthS η ξ) ∧
      ∀ l, IsBeth l → η ∈ l → (∀ ζ, ζ ∈ ξ → bthS η ζ ∈ l) → bthS η ξ ⊆ l := by
  have hO : ∀ ζ, IsOrd (bthS η ζ) := fun ζ => bthS_eq η ζ ▸ isOrd_lst _
  have hO' : IsOrd (η ∪ sUnion (repl ξ (bthS η))) := hη.union (isOrd_sUnion fun α hα => by
    obtain ⟨ζ, -, rfl⟩ := (mem_repl (by prove_def)).1 hα
    exact hO ζ)
  obtain ⟨l, hl, h1, -⟩ := exists_isBeth hO' (G := fun α => α) (by prove_def) fun α h => h
  have h2 := lst_spec (P := fun l => IsBeth l ∧ η ∈ l ∧ ∀ ζ, ζ ∈ ξ → bthS η ζ ∈ l) hl.1.1
    ⟨hl, hη.mem_of_subset_of_mem hl.1.1 (fun x hx => mem_union.2 (.inl hx)) h1, fun ζ hζ =>
      (hO ζ).mem_of_subset_of_mem hl.1.1 (fun x hx => mem_union.2 (.inr (mem_sUnion.2
        ⟨_, mem_repl_of_mem hζ (by prove_def), hx⟩))) h1⟩ (by prove_def)
  rw [← bthS_eq] at h2
  refine ⟨h2.2.1, fun l hl h3 h4 => ?_⟩
  rw [bthS_eq]
  exact lst_subset hl.1.1 ⟨hl, h3, h4⟩ (by prove_def)

/-- The supremum `λ` of the cardinals `λ_α`, for `α < κ`. -/
noncomputable def bthL (η κ : V) : V := sUnion (repl κ (bthS η))

@[defn] protected theorem DT.bthL {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => bthL (f c) (g c) := by unfold bthL; prove_def

/-- The function `α ↦ λ_α⁺` on `κ`. -/
noncomputable def bthM (η κ : V) : V := lam κ fun α => cardSucc (bthS η α)

@[defn] protected theorem DT.bthM {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => bthM (f c) (g c) := by unfold bthM; prove_def

theorem mem_bthL {η κ x : V} : x ∈ bthL η κ ↔ ∃ α, α ∈ κ ∧ x ∈ bthS η α := by
  rw [bthL, mem_sUnion]
  constructor
  · rintro ⟨l, hl, h⟩
    obtain ⟨α, hα, rfl⟩ := (mem_repl (by prove_def)).1 hl
    exact ⟨α, hα, h⟩
  · rintro ⟨α, hα, h⟩; exact ⟨_, mem_repl_of_mem hα (by prove_def), h⟩

/-- The cardinal `λ` satisfies `|V_λ| = λ`. -/
theorem isBeth_bthL {η κ : V} (hη : IsOrd η) (h0 : ∅ ∈ κ) : IsBeth (bthL η κ) :=
  isBeth_sUnion (fun l hl => by
    obtain ⟨α, -, rfl⟩ := (mem_repl (by prove_def)).1 hl
    exact (bthS_spec hη α).1.1) ⟨_, mem_repl_of_mem h0 (by prove_def)⟩

/-- The sequence `λ_α` is continuous. -/
theorem bthS_lim {η α : V} (hη : IsOrd η) (hα : IsLim α) : bthS η α = bthL η α := by
  obtain ⟨⟨-, -, h1⟩, h2⟩ := bthS_spec hη α
  obtain ⟨β, hβ⟩ := hα.2.1
  have h0 : ∅ ∈ α := isOrd_empty.mem_of_subset_of_mem hα.1 (fun x hx => absurd hx (notMem_empty x)) hβ
  refine ext fun x => ⟨(h2 _ (isBeth_bthL hη h0)
    (mem_bthL.2 ⟨∅, h0, (bthS_spec hη ∅).1.2.1⟩) fun ζ hζ => mem_bthL.2
      ⟨succ ζ, hα.2.2 ζ hζ, (bthS_spec hη _).1.2.2 ζ (mem_succ.2 (.inr rfl))⟩) x,
    fun hx => ?_⟩
  obtain ⟨ζ, hζ, h3⟩ := mem_bthL.1 hx
  exact (bthS_spec hη α).1.1.1.1.trans h3 (h1 ζ hζ)

end ZF

variable [IsZFC V] {η κ : V}

theorem app_bthM {α : V} (hα : α ∈ κ) : app (bthM η κ) α = cardSucc (bthS η α) := app_lam hα

section

variable (hη : IsOrd η)

include hη

theorem omega_leC_bthS (α : V) : omega ≼ᶜ bthS η α :=
  let h := (bthS_spec hη α).1.1
  leC_of_subset fun _ hx => h.1.1.trans hx h.2.1

theorem smallCard_bthM {α : V} (hα : α ∈ κ) : SmallCard (app (bthM η κ) α) :=
  app_bthM hα ▸ (cardSucc_spec (omega_leC_bthS hη α)).1

theorem cardSucc_bthS_subset {α β : V} (h : α ∈ β) : cardSucc (bthS η α) ⊆ bthS η β := by
  have h1 := (bthS_spec hη β).1
  refine (h1.1.1.1.mem_or_subset (cardSucc_spec (omega_leC_bthS hη α)).1.isOrd).resolve_left
    fun h2 => ?_
  exact h1.1.isCard.2 _ (h1.2.2 α h) (((cardSucc_spec (omega_leC_bthS hη α)).2 _).1 h2).2

theorem bthS_subset (hκ : IsOrd κ) {α β : V} (hα : α ∈ κ) (h : α ⊆ β) (hβ : β ∈ κ) :
    bthS η α ⊆ bthS η β := by
  rcases (hκ.mem hα).trichotomy (hκ.mem hβ) with h1 | rfl | h1
  · exact (bthS_spec hη β).1.1.1.1.1 _ ((bthS_spec hη β).1.2.2 α h1)
  · exact fun _ h => h
  · exact (mem_irrefl _ (h _ h1)).elim

theorem bthM_mono (hκ : IsOrd κ) {α β : V} (hα : α ∈ κ) (h : α ⊆ β) (hβ : β ∈ κ) :
    app (bthM η κ) α ⊆ app (bthM η κ) β := by
  rcases (hκ.mem hα).trichotomy (hκ.mem hβ) with h1 | rfl | h1
  · rw [app_bthM hα, app_bthM hβ]
    have h2 := (bthS_spec hη β).1.1
    have h3 := mem_cardSucc_self h2.1.1 (h2.1.1.1 _ h2.2.1)
    exact fun x hx => (cardSucc_spec (omega_leC_bthS hη β)).1.isOrd.trans
      (cardSucc_bthS_subset hη h1 x hx) h3
  · exact fun _ h => h
  · exact (mem_irrefl _ (h _ h1)).elim

theorem bthS_mem_bthL (hκ : IsLim κ) {α : V} (hα : α ∈ κ) : bthS η α ∈ bthL η κ :=
  mem_bthL.2 ⟨succ α, hκ.2.2 α hα, (bthS_spec hη _).1.2.2 α (mem_succ.2 (.inr rfl))⟩

/-- The set `λ_α⁺ × 2` has size less than `λ`. -/
theorem sizeLt_bthM (hκ : IsLim κ) {α : V} (hα : α ∈ κ) :
    SizeLt (prod (app (bthM η κ) α) (succ (succ ∅))) (bthL η κ) := by
  have hα' := hκ.2.2 α hα
  obtain ⟨h1, h2⟩ := cardSucc_spec (omega_leC_bthS hη (succ α))
  have h3 := (bthS_spec hη (succ α)).1.1
  have h4 := mem_cardSucc_self h3.1.1 (h3.1.1.1 _ h3.2.1)
  obtain ⟨γ, hγ, h5⟩ := h1.prod (x := app (bthM η κ) α) (y := succ (succ ∅))
    ⟨_, h4, leC_of_subset (app_bthM hα ▸ cardSucc_bthS_subset hη (mem_succ.2 (.inr rfl)))⟩
    ⟨_, h1.succ_mem (h1.succ_mem (h1.isOrd.trans empty_mem_omega h1.2.1)), .refl _⟩
  exact ⟨_, bthS_mem_bthL hη hκ hα', h5.trans ((h2 γ).1 hγ).2⟩

/-- **The claims (2.1) and (1.1)** in the proof of Lemma 6.57: the reduced product of the forcing
notions for adding a generic subset of `λ_α⁺` is distributive for families of size less than `λ`, and
for families of size `λ`. -/
theorem isDistr_bth {U : V} (hκ : IsReg κ) (hκη : κ ∈ η) (hU : IsCompleteUltrafilter U κ)
    (hu : IsUniform U κ) :
    (∀ I, SizeLt I (bthL η κ) → IsDistr (prodP κ (bthM η κ)) (prodR U κ (bthM η κ)) I) ∧
      IsDistr (prodP κ (bthM η κ)) (prodR U κ (bthM η κ)) (bthL η κ) := by
  have h1 : ∀ I, SizeLt I (bthL η κ) →
      IsDistr (prodP κ (bthM η κ)) (prodR U κ (bthM η κ)) I := fun I ⟨γ, hγ, hI⟩ => by
    obtain ⟨α, hα, h2⟩ := mem_bthL.1 hγ
    refine isDistr_prod hU hu hα hκ.1.1 (fun β hβ => smallCard_bthM hη hβ)
      (fun β hβ h => bthM_mono hη hκ.1.1 hα h hβ) ⟨γ, ?_, hI⟩
    rw [app_bthM hα]
    have h3 := (bthS_spec hη α).1.1
    exact (cardSucc_spec (omega_leC_bthS hη α)).1.isOrd.trans h2
      (mem_cardSucc_self h3.1.1 (h3.1.1.1 _ h3.2.1))
  refine ⟨h1, ?_⟩
  obtain ⟨β, hβ⟩ := hκ.1.2.1
  have h2 : bthL η κ = bigU κ (bthS η) := ext fun x => mem_bthL.trans (mem_bigU (by prove_def)).symm
  rw [h2]
  refine (h1 κ ⟨κ, mem_bthL.2 ⟨β, hβ, ?_⟩, .refl _⟩).bigU (by prove_def) fun α hα =>
    h1 _ ⟨_, bthS_mem_bthL hη hκ.1 hα, .refl _⟩
  exact (bthS_spec hη β).1.1.1.1.trans hκη (bthS_spec hη β).1.2.1

end

end Woodin2019
