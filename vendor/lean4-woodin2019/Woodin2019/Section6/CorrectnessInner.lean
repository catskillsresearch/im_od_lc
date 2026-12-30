module

public import SetModel.UniversallyBaire.HomogeneousTrees
public import SetModel.SetTheory.EndEmbeddingFactor
public import Woodin2019.Section6.CorrectnessCover
public import Woodin2019.Section6.CorrectnessLevy
public import Woodin2019.Section6.WeakExtenderCover

/-!
# Inner models of generic extensions and of their submodels

Let `e : A → C` be an embedding of a model of ZFC as a transitive class of a model of ZFC that contains the
ordinals.

* `CrGround e`: the class `e[A]` has the `κ`-cover and the `κ`-approximation property for all regular cardinals
  `κ` of `C` that are large enough. This holds for the ground model of a generic extension (`crGround_chk`), for
  an inner model with the `δ`-cover and the `δ`-approximation property (`crGround_inner`), and for compositions
  (`CrGround.comp`).
* `CrGround.isInnerModel_of_comp`: if `g ∘ f` has this property, then `f[A]` is an inner model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {A B C : Type u} [L.Structure A] [L.Structure B] [L.Structure C] [IsZFC A] [IsZFC B] [IsZFC C]

/-- The class `e[A]` contains the ordinals of `C`, and it has the `κ`-cover and the `κ`-approximation property for
all regular cardinals `κ` of `C` above some ordinal. -/
def CrGround (e : EndEmb A C) : Prop := (∀ a : C, IsOrd a → ∃ b, a = e b) ∧
  ∃ κ₀ : C, IsOrd κ₀ ∧ ∀ κ : A, κ₀ ∈ e κ → IsReg (e κ) →
    HasCover (crRange e) (e κ) ∧ HasApprox (crRange e) (e κ)

omit [IsZFC A] [IsZFC B] in
/-- A regular cardinal is regular in every transitive submodel. -/
theorem cr_isReg_of_map [IsZF A] [IsZF B] {f : EndEmb A B} {κ : A} (h : IsReg (f κ)) : IsReg κ := by
  refine ⟨f.isLim_iff.1 h.1, fun α hα g hg => ?_⟩
  obtain ⟨β, hβ, h1⟩ := h.2 (f α) (f.mem_iff.2 hα) (f g) (f.isFunc_iff.2 hg)
  obtain ⟨β, hβ', rfl⟩ := f.mem_map.1 hβ
  exact ⟨β, hβ', fun ξ hξ => f.mem_iff.1 (by rw [f.map_app]; exact h1 _ (f.mem_iff.2 hξ))⟩

omit [IsZFC A] in
/-- There are arbitrarily large regular cardinals. -/
theorem cr_exists_isReg [IsZF A] {e : EndEmb A C} (hO : ∀ a : C, IsOrd a → ∃ b, a = e b) {μ : C} (hμ : IsOrd μ) :
    ∃ κ : A, μ ∈ e κ ∧ omega ∈ e κ ∧ SmallCard (e κ) := by
  obtain ⟨χ, hχ, h1, -⟩ := exists_smallCard_above μ ∅
  obtain ⟨κ, rfl⟩ := hO χ hχ.isOrd
  refine ⟨κ, ?_, hχ.2.1, hχ⟩
  obtain ⟨α, hα, h2⟩ := h1
  exact (hμ.mem_or_subset hχ.isOrd).resolve_right fun h3 =>
    hχ.1.isCard.2 α hα ((leC_of_subset h3).trans h2)

theorem CrGround.comp {f : EndEmb A B} {g : EndEmb B C} (hf : CrGround f) (hg : CrGround g) :
    CrGround (g.comp f) := by
  obtain ⟨hfO, κ₁, hκ₁, hf⟩ := hf
  obtain ⟨hgO, κ₂, hκ₂, hg⟩ := hg
  have hO : ∀ a : C, IsOrd a → ∃ b, a = g.comp f b := fun a ha => by
    obtain ⟨b, rfl⟩ := hgO a ha
    obtain ⟨c, rfl⟩ := hfO b (g.isOrd_iff.1 ha)
    exact ⟨c, rfl⟩
  have hκ₁' := g.isOrd_iff.2 hκ₁
  refine ⟨hO, g κ₁ ∪ κ₂, hκ₁'.union hκ₂, fun κ hκ hr => ?_⟩
  have hκO := hr.1.1
  have h1 : κ₁ ∈ f κ := g.mem_iff.1
    (hκ₁'.mem_of_subset_of_mem hκO (fun z hz => mem_union.2 (.inl hz)) hκ)
  have h2 : κ₂ ∈ g (f κ) := hκ₂.mem_of_subset_of_mem hκO (fun z hz => mem_union.2 (.inr hz)) hκ
  obtain ⟨h3, h4⟩ := hf κ h1 (cr_isReg_of_map (f := g) hr)
  obtain ⟨h5, h6⟩ := hg (f κ) h2 hr
  exact ⟨hasCover_comp hO hr.isCard h3 h5, hasApprox_comp hO hr.isCard h3 h4 h6⟩

/-- If `g ∘ f` has the cover and approximation properties, then `f[A]` is an inner model. -/
theorem CrGround.isInnerModel_of_comp {f : EndEmb A B} {g : EndEmb B C} (h : CrGround (g.comp f)) :
    IsInnerModel (crRange f) := by
  obtain ⟨hO, κ₀, hκ₀, h⟩ := h
  obtain ⟨κ, h1, h2, h3⟩ := cr_exists_isReg hO hκ₀
  obtain ⟨h4, h5⟩ := h κ h1 h3.1
  have hr : IsReg (g (f κ)) := h3.1
  refine isInnerModel_crRange (cr_ord_of_comp hO).1 (cr_isReg_of_map (f := g) hr)
    (g.mem_iff.1 (by rw [g.map_omega]; exact h2)) (hasCover_of_comp hr.isCard h4)
    (hasApprox_of_comp h5 fun x hx => cr_sizeLt_of_map hr.isCard hx)

theorem CrGround.isInnerModel {e : EndEmb A C} (h : CrGround e) : IsInnerModel (crRange e) :=
  CrGround.isInnerModel_of_comp (g := EndEmb.id C) h

/-- The ground model of a generic extension. -/
theorem crGround_chk [Countable A] {ℙ : ForcingNotion A} (G : Generic ℙ) : CrGround G.chkEmb := by
  refine ⟨fun a ha => let ⟨b, hb⟩ := G.exists_eq_chk_of_isOrd ha; ⟨b, hb.symm⟩, ?_⟩
  obtain ⟨χ, hχ, h1, -⟩ := exists_smallCard_above ℙ.P ∅
  refine ⟨G.chkEmb χ, G.chkEmb.isOrd_iff.2 hχ.isOrd, fun κ hκ hr => ?_⟩
  have hκ' := cr_isReg_of_map (f := G.chkEmb) hr
  have h2 : χ ∈ κ := G.chkEmb.mem_iff.1 hκ
  have h3 : SizeLt ℙ.P κ := by
    obtain ⟨α, hα, h4⟩ := h1; exact ⟨α, hκ'.1.1.trans hα h2, h4⟩
  have h4 := hκ'.smallCard (hκ'.1.1.trans hχ.2.1 h2)
  exact ⟨hasCover_chk G h4 h3, hasApprox_chk G h3⟩

/-- An inner model with the `δ`-cover and the `δ`-approximation property. -/
theorem crGround_inner {N : A → Prop} (hN : IsInnerModel N) [IsZFC (classSub N)] {δ : A} (hδ : IsReg δ)
    (hω : omega ∈ δ) (ha : HasApprox N δ) (hc : HasCover N δ) : CrGround hN.emb := by
  have h1 : crRange hN.emb = N := funext fun x => propext
    ⟨fun ⟨v, hv⟩ => hv ▸ v.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  refine ⟨fun a ha => ⟨⟨a, hN.ord a ha⟩, rfl⟩, δ, hδ.1.1, fun κ hκ hr => ?_⟩
  rw [h1]
  exact ⟨lemma6_7_3 hN hδ hω ha hc hr (hr.1.1.1 _ hκ), lemma6_7_1 ha hr hκ⟩

end Woodin2019
