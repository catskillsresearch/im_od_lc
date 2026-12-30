module

public import Woodin2019.Defs
public import SetModel.SetTheory.Bijections

/-!
# Inner models

Closure of an inner model `N` under the elementary operations on sets, the powersets and ranks of
`N`, and the comparison of sizes in `N` with sizes in `V`.

* `inter`, `union`, `sdiff`, `sUnion`, `upair`, `opair`, `prod`, `dom`, `ran`, `app`, `fins`:
  closure under operations.
* `sep_mem`: separation in `N` for a predicate that is definable over `(N, ∈)` with parameters.
* `power_mem`, `Vs_mem`: the sets `P(x) ∩ N` and `V_α ∩ N` belong to `N`.
* `exists_superset`: a set of elements of `N` is a subset of an element of `N`.
* `sizeLtIn_iff_sizeLt`: for `x ∈ N` and a cardinal `κ` of `V`, the set `x` has size less than `κ` in
  `N` exactly if it has size less than `κ` in `V`.
* `exists_enum`: every `x ∈ N` is the image of a cardinal of `N` under an injective function of `N`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019.IsInnerModel

universe u

variable {V : Type u} [L.Structure V] {N : V → Prop} (hN : IsInnerModel N) {n : ℕ}

section ZF

variable [IsZF V]

/-- The inclusion of the inner model. -/
def emb : EndEmb (classSub N) V := classEmb hN.trans

omit [IsZF V] in
@[simp] theorem emb_apply (x : classSub N) : hN.emb x = x := rfl

include hN

omit [IsZF V] in
theorem dp {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) : DP fun c => N (f c) :=
  DP.comp₁ hN.definable hf

theorem empty : N ∅ := hN.ord _ isOrd_empty

theorem omega : N SetModel.omega := hN.ord _ isOrd_omega

theorem inter {x y : V} (hx : N x) (hy : N y) : N (x ∩ y) := by
  have := hN.zfc
  exact (hN.emb.map_inter ⟨x, hx⟩ ⟨y, hy⟩) ▸ Subtype.property _

theorem union {x y : V} (hx : N x) (hy : N y) : N (x ∪ y) := by
  have := hN.zfc
  exact (hN.emb.map_union ⟨x, hx⟩ ⟨y, hy⟩) ▸ Subtype.property _

theorem sdiff {x y : V} (hx : N x) (hy : N y) : N (x \ y) := by
  have := hN.zfc
  exact (hN.emb.map_sdiff ⟨x, hx⟩ ⟨y, hy⟩) ▸ Subtype.property _

theorem sUnion {x : V} (hx : N x) : N (SetModel.sUnion x) := by
  have := hN.zfc
  exact (hN.emb.map_sUnion ⟨x, hx⟩) ▸ Subtype.property _

theorem upair {x y : V} (hx : N x) (hy : N y) : N (SetModel.upair x y) := by
  have := hN.zfc
  exact (hN.emb.map_upair ⟨x, hx⟩ ⟨y, hy⟩) ▸ Subtype.property _

theorem opair {x y : V} (hx : N x) (hy : N y) : N (SetModel.opair x y) := by
  have := hN.zfc
  exact (hN.emb.map_opair ⟨x, hx⟩ ⟨y, hy⟩) ▸ Subtype.property _

theorem of_opair {x y : V} (h : N (SetModel.opair x y)) : N x ∧ N y := by
  have h1 : N (SetModel.upair x y) := hN.trans _ _ h (mem_upair.2 (.inr rfl))
  exact ⟨hN.trans _ _ h1 (mem_upair.2 (.inl rfl)), hN.trans _ _ h1 (mem_upair.2 (.inr rfl))⟩

theorem prod {x y : V} (hx : N x) (hy : N y) : N (SetModel.prod x y) := by
  have := hN.zfc
  exact (hN.emb.map_prod ⟨x, hx⟩ ⟨y, hy⟩) ▸ Subtype.property _

theorem dom {x : V} (hx : N x) : N (SetModel.dom x) := by
  have := hN.zfc
  exact (hN.emb.map_dom ⟨x, hx⟩) ▸ Subtype.property _

theorem ran {x : V} (hx : N x) : N (SetModel.ran x) := by
  have := hN.zfc
  exact (hN.emb.map_ran ⟨x, hx⟩) ▸ Subtype.property _

theorem app {x y : V} (hx : N x) (hy : N y) : N (SetModel.app x y) := by
  have := hN.zfc
  exact (hN.emb.map_app ⟨x, hx⟩ ⟨y, hy⟩) ▸ Subtype.property _

theorem fins {x : V} (hx : N x) : N (SetModel.fins x) := by
  have := hN.zfc
  exact (hN.emb.map_fins ⟨x, hx⟩) ▸ Subtype.property _

/-- Separation in `N`: the subset of `x ∈ N` that a predicate defines belongs to `N`, if the predicate
is definable over `(N, ∈)` with parameters. -/
theorem sep_mem {x : V} (hx : N x) {P : V → Prop}
    (hP : DP fun c : Fin 1 → classSub N => P (c 0 : classSub N))
    (hP' : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : N (sep x P) := by
  have := hN.zfc
  exact (hN.emb.map_sep (x := ⟨x, hx⟩) (P := fun w => P w) (P' := P) (fun w _ => Iff.rfl) hP hP') ▸
    Subtype.property _

/-- The set `P(x) ∩ N` belongs to `N`. -/
theorem power_mem {x : V} (hx : N x) : N (sep (power x) N) := by
  have := hN.zfc
  rw [← hN.emb.eq_of (x := power ⟨x, hx⟩) (y := sep (power x) N) fun u => ?_]
  · exact Subtype.property _
  · rw [mem_sep hN.definable, SetModel.mem_power]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨u, h2⟩, SetModel.mem_power.2 (hN.emb.subset_iff.1 h1), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hN.emb.subset_iff.2 (SetModel.mem_power.1 hw), w.property⟩

/-- The set `V_α ∩ N` belongs to `N`. -/
theorem Vs_mem {α : V} (hα : IsOrd α) : N (sep (Vs α) N) := by
  have := hN.zfc
  let a : classSub N := ⟨α, hN.ord _ hα⟩
  have ha : IsOrd a := hN.emb.isOrd_iff.1 hα
  rw [← hN.emb.eq_of (x := Vs a) (y := sep (Vs α) N) fun u => ?_]
  · exact Subtype.property _
  · rw [mem_sep hN.definable]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨u, h2⟩, (hN.emb.mem_Vs_iff (x := ⟨u, h2⟩) ha).1 h1, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(hN.emb.mem_Vs_iff ha).2 hw, w.property⟩

/-- A set of elements of `N` is a subset of an element of `N`. -/
theorem exists_superset {x : V} (hx : ∀ y, y ∈ x → N y) : ∃ y, N y ∧ x ⊆ y :=
  ⟨_, hN.Vs_mem (isOrd_rk x), fun z hz =>
    (mem_sep hN.definable).2 ⟨(mem_Vs (isOrd_rk x)).2 (rk_mem hz), hx z hz⟩⟩

omit hN in
theorem _root_.SetModel.SizeLtIn.sizeLt {x κ : V} (h : SizeLtIn N x κ) :
    SizeLt x κ :=
  let ⟨α, hα, f, _, hf⟩ := h; ⟨α, hα, f, hf⟩

end ZF

variable [IsZFC V]

include hN

/-- Every `x ∈ N` has the size of a cardinal of `N`, by functions of `N`. -/
theorem exists_card {x : V} (hx : N x) :
    ∃ κ, IsCardIn N κ ∧ (∃ f, N f ∧ IsInj f x κ) ∧ ∃ f, N f ∧ IsInj f κ x := by
  have := hN.zfc
  obtain ⟨κ, hκ, ⟨f, hf⟩, g, hg⟩ := SetModel.exists_card (⟨x, hx⟩ : classSub N)
  have h1 := (hN.emb.isInj_iff (f := f) (x := ⟨x, hx⟩) (y := κ)).2 hf
  have h2 := (hN.emb.isInj_iff (f := g) (x := κ) (y := ⟨x, hx⟩)).2 hg
  exact ⟨(κ : V), (isCardIn_iff hN.trans κ).2 hκ, ⟨(f : V), f.property, h1⟩, (g : V), g.property, h2⟩

/-- For `x ∈ N` and a cardinal `κ` of `V`, the set `x` has size less than `κ` in `N` exactly if it has
size less than `κ`. -/
theorem sizeLtIn_iff_sizeLt {x κ : V} (hx : N x) (hκ : IsCard κ) :
    SizeLtIn N x κ ↔ SizeLt x κ := by
  refine ⟨fun h => h.sizeLt, fun h => ?_⟩
  obtain ⟨μ, hμ, ⟨f, hf, hf'⟩, g, -, hg'⟩ := hN.exists_card hx
  refine ⟨μ, ?_, f, hf, hf'⟩
  refine (hμ.1.mem_or_subset hκ.1).resolve_right fun h1 => ?_
  exact (hκ.sizeLt_iff.1 h) ((leC_of_subset h1).trans ⟨g, hg'⟩)

/-- Every `x ∈ N` is enumerated in `N` without repetition by an ordinal `ζ`, and `ζ < κ` for every
cardinal `κ` of `V` that is greater than the size of `x`. -/
theorem exists_enum {x : V} (hx : N x) : ∃ ζ g, IsOrd ζ ∧ N g ∧ IsBij g ζ x ∧
    ∀ κ, IsCard κ → SizeLt x κ → ζ ∈ κ := by
  have := hN.zfc
  obtain ⟨ζ, g, hζ, hg, hr, hi⟩ := exists_ordinal_enum (⟨x, hx⟩ : classSub N)
  have hζ' : IsOrd (ζ : V) := hN.emb.isOrd_iff.2 hζ
  have hf : IsFn (g : V) (ζ : V) := hN.emb.isFn_iff.2 hg
  have hr' : SetModel.ran (g : V) = x := (hN.emb.map_ran g).symm.trans (congrArg hN.emb hr)
  have hinj : ∀ i, i ∈ (ζ : V) → ∀ j, j ∈ (ζ : V) →
      SetModel.app (g : V) i = SetModel.app (g : V) j → i = j := by
    refine (hN.emb.forall_mem (x := ζ)).2 fun i hi' => (hN.emb.forall_mem (x := ζ)).2 fun j hj h => ?_
    refine congrArg _ (hi i j hi' hj (hN.emb.inj ?_))
    exact (hN.emb.map_app g i).trans (h.trans (hN.emb.map_app g j).symm)
  have hfx : IsFunc (g : V) (ζ : V) x := hr' ▸ hf
  refine ⟨ζ, g, hζ', g.property, ⟨⟨hfx, fun a b ha hb => hinj a ha b hb⟩, fun w hw => ?_⟩, fun κ hκ h => ?_⟩
  · obtain ⟨i, h1⟩ := mem_ran.1 (hr'.symm ▸ hw)
    have h2 := (opair_mem_prod.1 (hfx.1 _ h1)).1
    exact ⟨i, h2, ((hfx.opair_mem_iff h2).1 h1).symm⟩
  · refine (hζ'.mem_or_subset hκ.1).resolve_right fun h1 => ?_
    obtain ⟨α, hα, h2⟩ := h
    exact hκ.2 α hα (((leC_of_subset h1).trans ⟨g, hfx, fun a b ha hb => hinj a ha b hb⟩).trans h2)

/-- For `x ∈ N` and a cardinal `κ` of `V`, the set of the elements of `x` of size less than `κ` belongs
to `N`. -/
theorem sep_sizeLt_mem {x κ : V} (hx : N x) (hκ : IsCard κ) : N (sep x fun z => SizeLt z κ) := by
  have := hN.zfc
  have hκN := hN.ord _ hκ.1
  have h := hN.emb.map_sep (x := ⟨x, hx⟩) (P := fun w => SizeLt w ⟨κ, hκN⟩)
    (P' := fun z => SizeLt z κ) (fun w _ => (hN.sizeLtIn_iff_sizeLt w.property hκ).symm.trans
      (sizeLtIn_iff hN.trans w ⟨κ, hκN⟩)) (by prove_def) (by prove_def)
  exact h ▸ Subtype.property _

omit hN in
/-- A cardinal of `V` is a cardinal of `N`. -/
theorem _root_.SetModel.IsCard.isCardIn {κ : V} (hκ : IsCard κ) : IsCardIn N κ :=
  ⟨hκ.1, fun α hα ⟨f, _, hf⟩ => hκ.2 α hα ⟨f, hf⟩⟩

/-- If `l` is regular in `N` and `τ ∈ N` is an unbounded subset of `l`, then `l` injects into `τ`. -/
theorem leC_of_unbounded {l τ : V} (hl : IsRegIn N l) (hτ : N τ) (hsub : τ ⊆ l)
    (h : ∀ β, β ∈ l → ∃ γ, γ ∈ τ ∧ β ⊆ γ) : l ≼ᶜ τ := by
  obtain ⟨ζ, g, hζ, hg, ⟨⟨h1, h2⟩, h3⟩, -⟩ := hN.exists_enum hτ
  refine (hζ.mem_or_subset hl.1.1).elim (fun h4 => ?_) fun h4 =>
    (leC_of_subset h4).trans ⟨g, h1, h2⟩
  obtain ⟨β, hβ, h5⟩ := hl.2 ζ h4 g hg (h1.isFn.isFunc fun ξ hξ => hsub _ (h1.app_mem hξ))
  obtain ⟨γ, hγ, h6⟩ := h β hβ
  obtain ⟨ξ, hξ, rfl⟩ := h3 γ hγ
  exact (mem_irrefl _ (h6 _ (h5 ξ hξ))).elim

/-- The successor `(γ⁺)^N` of an infinite cardinal `γ` of `V` is regular in `N`, and
`γ < (γ⁺)^N ≤ γ⁺`. -/
theorem cardSuccIn_spec {γ : V} (hγ : IsCard γ) (hω : SetModel.omega ⊆ γ) :
    IsRegIn N (cardSuccIn N γ) ∧ γ ∈ cardSuccIn N γ ∧ cardSuccIn N γ ⊆ cardSucc γ := by
  have := hN.zfc
  let c : classSub N := ⟨γ, hN.ord _ hγ.1⟩
  have hc : IsCard c := (isCardIn_iff hN.trans c).1 (hγ.isCardIn (N := N))
  have hωc : SetModel.omega ⊆ c := by
    have h : hN.emb SetModel.omega ⊆ hN.emb c := by rw [EndEmb.map_omega]; exact hω
    exact hN.emb.subset_iff.1 h
  have h1 := cardSucc_spec (leC_of_subset hωc)
  have he : cardSuccIn N γ = ((cardSucc c : classSub N) : V) := cardSuccIn_coe hN.trans c
  rw [he]
  generalize cardSucc c = μ at h1
  have h2 : IsRegIn N (μ : V) := (isRegIn_iff hN.trans μ).2 h1.1.1
  have h3 : c ∈ μ := (h1.2 c).2 ⟨hc.1, .refl c⟩
  have h4 : γ ∈ (μ : V) := coe_mem_coe.2 h3
  have h5 : ∀ α : V, α ∈ (μ : V) → α ∈ cardSucc γ := by
    refine (hN.emb.forall_mem (x := μ)).2 fun α hα => ?_
    obtain ⟨h2, f, hf⟩ := (h1.2 α).1 hα
    have h6 : IsOrd (α : V) := hN.emb.isOrd_iff.2 h2
    have h7 : IsInj (f : V) (α : V) γ := (hN.emb.isInj_iff (f := f) (x := α) (y := c)).2 hf
    exact ((cardSucc_spec (leC_of_subset hω)).2 _).2 ⟨h6, f, h7⟩
  exact ⟨h2, h4, h5⟩

end Woodin2019.IsInnerModel
