module

public import ImOdLc.MacIverCondensation
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.ZFC.Cardinal
public import TopologyByExample.Forcing.Constructible.GCH

/-!
# Bridge to MacIver's theorem that `V = L` implies GCH

MacIver's theorem `gchIn_of_satisfies_axL` is stated for a transitive model of `axL`. The class of
all sets is such a model, and `V = L` identifies that class with the constructible universe, which
satisfies `axL`. Translating the internal GCH of the universe into Mathlib cardinals gives the
class-level statement: if every set is constructible, then `2 ^ κ = κ⁺` for every infinite
cardinal `κ`.
-/

@[expose] public section

universe u

open Cardinal Order
open TopologyByExample.Forcing hiding Satisfies finSeqs mem_finSeqs mem_omega_iff

namespace ImOdLc

/-! ## Cardinal arithmetic in the universe -/

/-- The power set computed in the universe is the ambient power set. -/
theorem powersetIn_univ (x : ZFSet.{u}) :
    TransitiveModel.powersetIn (Set.univ : Set ZFSet.{u}) x = ZFSet.powerset x := by
  ext y
  rw [TransitiveModel.mem_powersetIn (Set.mem_univ x), ZFSet.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨Set.mem_univ y, h⟩⟩

/-- An injection coded by a set gives an inequality of cardinals. -/
theorem card_le_of_isInjection {a b f : ZFSet.{u}} (hf : IsInjection a b f) :
    a.card ≤ b.card := by
  classical
  have hfun := hf.1.2
  let g : a → b := fun x =>
    ⟨Classical.choose (hfun x.val x.property).exists,
      (ZFSet.pair_mem_prod.mp (hf.1.1 (Classical.choose_spec (hfun x.val x.property).exists))).2⟩
  have hg : Function.Injective g := by
    intro x₁ x₂ h
    have h₁ := Classical.choose_spec (hfun x₁.val x₁.property).exists
    have h₂ := Classical.choose_spec (hfun x₂.val x₂.property).exists
    have hv : Classical.choose (hfun x₁.val x₁.property).exists =
        Classical.choose (hfun x₂.val x₂.property).exists := congrArg Subtype.val h
    rw [hv] at h₁
    exact Subtype.ext
      (hf.2 _ x₁.property _ x₂.property _ (ZFSet.pair_mem_prod.mp (hf.1.1 h₂)).2 h₁ h₂)
  have := Cardinal.mk_le_of_injective hg
  rwa [ZFSet.cardinalMk_coe_sort, ZFSet.cardinalMk_coe_sort, Cardinal.lift_le] at this

/-- An inequality of cardinals gives an injection coded by a set. -/
theorem isInjection_of_card_le {a b : ZFSet.{u}} (h : a.card ≤ b.card) :
    ∃ f, IsInjection a b f := by
  classical
  have h' : #a ≤ #b := by
    rw [ZFSet.cardinalMk_coe_sort, ZFSet.cardinalMk_coe_sort, Cardinal.lift_le]
    exact h
  obtain ⟨e⟩ := h'
  refine ⟨ZFSet.range (fun x : a => ZFSet.pair x.val (e x).val), ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro p hp
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hp
    exact ZFSet.pair_mem_prod.mpr ⟨x.property, (e x).property⟩
  · intro z hz
    refine ⟨(e ⟨z, hz⟩).val, ZFSet.mem_range.mpr ⟨⟨z, hz⟩, rfl⟩, ?_⟩
    intro w hw
    obtain ⟨x, hx⟩ := ZFSet.mem_range.mp hw
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp hx
    subst h1
    rw [← h2]
  · intro x₁ _ x₂ _ y _ h₁ h₂
    obtain ⟨z₁, hz₁⟩ := ZFSet.mem_range.mp h₁
    obtain ⟨z₂, hz₂⟩ := ZFSet.mem_range.mp h₂
    obtain ⟨e₁, f₁⟩ := ZFSet.pair_inj.mp hz₁
    obtain ⟨e₂, f₂⟩ := ZFSet.pair_inj.mp hz₂
    have : z₁ = z₂ := e.injective (Subtype.ext (f₁.trans f₂.symm))
    rw [← e₁, ← e₂, this]

/-- In the universe, `a` injects into `b` if and only if `card a ≤ card b`. -/
theorem hasInjectionIn_univ_iff {a b : ZFSet.{u}} :
    HasInjectionIn (Set.univ : Set ZFSet.{u}) a b ↔ a.card ≤ b.card :=
  ⟨fun ⟨_, _, hf⟩ => card_le_of_isInjection hf,
    fun h => let ⟨f, hf⟩ := isInjection_of_card_le h; ⟨f, Set.mem_univ f, hf⟩⟩

/-- The initial ordinal of a Mathlib cardinal is a cardinal of the universe. -/
theorem isCardinalIn_univ_ord (κ : Cardinal.{u}) :
    IsCardinalIn (Set.univ : Set ZFSet.{u}) κ.ord.toZFSet := by
  refine ⟨ZFSet.isOrdinal_toZFSet _, ?_⟩
  intro α hα hinj
  obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hα
  have hle : κ.ord.toZFSet.card ≤ o.toZFSet.card := hasInjectionIn_univ_iff.mp hinj
  rw [Ordinal.card_toZFSet, Ordinal.card_toZFSet, Cardinal.card_ord] at hle
  exact (not_le_of_gt (Cardinal.lt_ord.mp ho)) hle

/-- If `ℵ₀ ≤ κ`, then `ω` is a subset of the initial ordinal of `κ`. -/
theorem omega_subset_ord_of_aleph0_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ZFSet.omega.{u} ⊆ κ.ord.toZFSet := by
  rw [← omega0_toZFSet_eq_omega]
  refine Ordinal.toZFSet_subset_toZFSet_iff.mpr ?_
  rwa [← Cardinal.ord_aleph0, Cardinal.ord_le_ord]

/-- The cardinal successor computed in the universe is the initial ordinal of `succ (card a)`. -/
theorem cardSuccIn_univ (a : ZFSet.{u}) :
    cardSuccIn (Set.univ : Set ZFSet.{u}) a = (succ a.card).ord.toZFSet := by
  symm
  refine eq_cardSuccIn_of_char (Set.mem_univ a) (ZFSet.isOrdinal_toZFSet _) ?_ ?_
  · rw [hasInjectionIn_univ_iff, Ordinal.card_toZFSet, Cardinal.card_ord, not_le]
    exact lt_succ _
  · intro α hα
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hα
    rw [hasInjectionIn_univ_iff, Ordinal.card_toZFSet]
    exact Order.lt_succ_iff.mp (Cardinal.lt_ord.mp ho)

/-! ## `V = L` and the constructible class -/

/-- Membership in this repository's constructible class agrees with MacIver's. -/
theorem mem_L_iff_mem_constructibleClass {x : ZFSet.{u}} :
    x ∈ L ↔ x ∈ constructibleClass.{u} := by
  constructor
  · rintro ⟨α, hx⟩
    exact ⟨α, (Lstage_eq_lStage α) ▸ hx⟩
  · rintro ⟨α, hx⟩
    exact ⟨α, (Lstage_eq_lStage α).symm ▸ hx⟩

/-- If every set is constructible, the constructible class is the universe. -/
theorem constructibleClass_eq_univ_of_VEqualsL (h : VEqualsL.{u}) :
    constructibleClass.{u} = Set.univ :=
  Set.eq_univ_of_forall fun x => mem_L_iff_mem_constructibleClass.mp (h x)

/-- If every set is constructible, the universe satisfies the axiom of constructibility. -/
theorem satisfies_axL_univ_of_VEqualsL (h : VEqualsL.{u}) :
    TopologyByExample.Forcing.Satisfies (Set.univ : Set ZFSet.{u}) axL.{u} := by
  rw [← constructibleClass_eq_univ_of_VEqualsL h]
  exact satisfies_axL_constructibleClass

/-- If every set is constructible, the universe satisfies MacIver's internal GCH. -/
theorem gchIn_univ_of_VEqualsL (h : VEqualsL.{u}) :
    GCHIn (Set.univ : Set ZFSet.{u}) :=
  gchIn_of_satisfies_axL (satisfies_axL_univ_of_VEqualsL h)

/-! ## Class-level GCH -/

/-- The generalized continuum hypothesis: `2 ^ κ = κ⁺` for every infinite cardinal `κ`. -/
def GCH : Prop :=
  ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → 2 ^ κ = succ κ

/-- Internal GCH of the universe is the Mathlib statement of GCH. -/
theorem gch_of_gchIn_univ (hG : GCHIn (Set.univ : Set ZFSet.{u})) : GCH.{u} := by
  intro κ hκ
  let κs : ZFSet.{u} := κ.ord.toZFSet
  have hinj := hG κs (Set.mem_univ _) (isCardinalIn_univ_ord κ)
    (omega_subset_ord_of_aleph0_le hκ)
  have hle : (TransitiveModel.powersetIn (Set.univ : Set ZFSet.{u}) κs).card ≤
      (cardSuccIn (Set.univ : Set ZFSet.{u}) κs).card :=
    hasInjectionIn_univ_iff.mp hinj
  have hcard : κs.card = κ := by
    simp [κs, Ordinal.card_toZFSet, Cardinal.card_ord]
  rw [powersetIn_univ, ZFSet.card_powerset, hcard, cardSuccIn_univ, hcard, Ordinal.card_toZFSet,
    Cardinal.card_ord] at hle
  exact hle.antisymm (succ_le_of_lt (cantor κ))

/-- **`V = L` implies GCH.** If every set is constructible, then `2 ^ κ = κ⁺` for every infinite
cardinal `κ`. -/
theorem gch_of_VEqualsL (h : VEqualsL.{u}) : GCH.{u} :=
  gch_of_gchIn_univ (gchIn_univ_of_VEqualsL h)

/-- Under GCH there is no cardinal strictly between `κ` and `2 ^ κ`. -/
theorem not_exists_cardinal_between_of_GCH (hG : GCH.{u}) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ¬ ∃ μ : Cardinal.{u}, κ < μ ∧ μ < 2 ^ κ := by
  rintro ⟨μ, hκμ, hμ⟩
  have hEq := hG κ hκ
  rw [hEq] at hμ
  exact (not_le_of_gt hμ) (succ_le_of_lt hκμ)

/-- If every set is constructible, there is no cardinal strictly between `κ` and `2 ^ κ`. -/
theorem not_exists_cardinal_between_of_VEqualsL (h : VEqualsL.{u}) {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) : ¬ ∃ μ : Cardinal.{u}, κ < μ ∧ μ < 2 ^ κ :=
  not_exists_cardinal_between_of_GCH (gch_of_VEqualsL h) hκ

/-! ## Continuum hypothesis -/

/-- If every set is constructible, the continuum hypothesis holds: `2 ^ ℵ₀ = ℵ₁`. -/
theorem continuum_eq_aleph_one_of_VEqualsL (h : VEqualsL.{u}) :
    (𝔠 : Cardinal.{u}) = ℵ₁ := by
  have := gch_of_VEqualsL h (ℵ₀ : Cardinal.{u}) le_rfl
  rwa [two_power_aleph0, succ_aleph0] at this

end ImOdLc
