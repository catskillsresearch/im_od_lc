module

public import Woodin2019.Section6.CorrectnessSystems
public import Woodin2019.Section6.CorrectnessCollapseModel
public import Woodin2019.Section6.CorrectnessTransfer

/-!
# The universally Baire sets of `V[G]` are universally Baire in `N(ℝ_G)` and in `N(ℝ_G)[H]`

This is (4.1) of the proof of Theorem 6.67. The trees of `cr_exists_isCompl` are given by `ω`-sequences of elements of
`N`, so they belong to every submodel that contains `N` and the `ω`-sequences of its elements.

* `CrClosed.exists_code`: the sequences belong to the submodel.
* `cr_isUB_of_closed`: the universally Baire sets of `V[G]` are universally Baire in the submodel.
* `cr_isCompl_up`: trees that complement each other keep this property in an extension without new reals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Closed

variable {M U : Type u} [L.Structure M] [L.Structure U] [IsZF M] [IsZFC U] {i : EndEmb M U}

/-- A submodel that contains the `ω`-sequences of its elements contains the subsets of its countable sets. -/
theorem CrClosed.exists_subset (hi : CrClosed i) {C : M} {E : U} (hC : i C ≼ᶜ omega) (hE : E ⊆ i C) :
    ∃ E', E = i E' := by
  by_cases h0 : ∃ d, d ∈ E
  swap
  · exact ⟨∅, by rw [i.map_empty]; exact SetModel.ext fun z => ⟨fun hz => (h0 ⟨z, hz⟩).elim, fun hz =>
      (notMem_empty z hz).elim⟩⟩
  obtain ⟨d, hd⟩ := h0
  obtain ⟨F, hF, h1, h2⟩ := exists_enum_omega d ((leC_of_subset hE).trans hC)
  have h3 : ∀ n, n ∈ (omega : U) → app F n ∈ E := fun n hn => (h1 n hn).elim id fun h => h ▸ hd
  obtain ⟨F', rfl⟩ := hi F hF fun n hn => by
    obtain ⟨y, -, hy⟩ := i.mem_map.1 (hE _ (h3 n hn)); exact ⟨y, hy⟩
  refine ⟨ran F', SetModel.ext fun z => ?_⟩
  rw [i.map_ran, hF.mem_ran_iff]
  constructor
  · intro hz
    obtain ⟨n, hn, h4⟩ := h2 z hz
    exact ⟨n, hn, h4⟩
  · rintro ⟨n, hn, rfl⟩; exact h3 n hn

variable {V : Type u} [L.Structure V] [IsZFC V] {k : EndEmb V U} {N : V → Prop} {E ν ρ : U}

/-- The set of the pairs of a number and a finite sequence of pairs of numbers is countable. -/
theorem cr_countable_fins (U : Type u) [L.Structure U] [IsZFC U] :
    prod (omega : U) (fins (prod omega omega)) ≼ᶜ omega := by
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := U)
  have hs := hω₁.smallCard
  have hω' : SizeLt (omega : U) ω₁ := SmallCard.of_countable hs (.refl _)
  exact hω₁.sizeLt_iff.1 (SmallCard.prod hs hω' (fins_sizeLt hs (SmallCard.prod hs hω' hω')))

omit [IsZFC V] in
/-- The submodel contains the sequences that give the trees. -/
theorem CrClosed.exists_code (hi : CrClosed i) (hiN : ∀ r, N r → ∃ y, k r = i y) (h : CrCode k N E ν ρ) :
    ∃ E' ν' ρ', E = i E' ∧ ν = i ν' ∧ ρ = i ρ' := by
  have h1 : i (prod omega (fins (prod omega omega))) = prod omega (fins (prod omega omega)) := by
    rw [i.map_prod, i.map_fins, i.map_prod, i.map_omega]
  have h2 : i (fins (prod omega omega)) = fins (prod omega omega) := by
    rw [i.map_fins, i.map_prod, i.map_omega]
  obtain ⟨E', hE'⟩ := hi.exists_subset (C := prod omega (fins (prod omega omega)))
    (by rw [h1]; exact cr_countable_fins U) (by rw [h1]; exact h.sub)
  obtain ⟨ν', hν'⟩ := hi ν h.enum.isFn fun n hn => by
    obtain ⟨y, -, hy⟩ := i.mem_map.1 (h2 ▸ h.enum.app_mem hn); exact ⟨y, hy⟩
  obtain ⟨ρ', hρ'⟩ := hi ρ h.isFn fun n hn => by
    obtain ⟨r, hr, h3⟩ := h.mem n hn
    obtain ⟨y, hy⟩ := hiN r hr
    exact ⟨y, h3.trans hy⟩
  exact ⟨E', ν', ρ', hE', hν', hρ'⟩

end Closed

section Forcing

variable {X : Type u} [L.Structure X] [IsZFC X] [Countable X] {ℙ₀ : ForcingNotion X} (H : Generic ℙ₀)

/-- Let `V[H]` have the reals of `V`, and let `ℙ` be the iteration of `ℙ₀` with a forcing notion `𝕊` of `V[H]`. Trees
that complement each other in the extensions of `V` by `ℙ` complement each other in the extensions of `V[H]` by `𝕊`. -/
theorem cr_isCompl_up (hH : ∀ x : H.Ext, IsFunc x omega omega → ∃ y, x = H.chkEmb y) {𝕊 : ForcingNotion H.Ext}
    {ℙ : ForcingNotion X} (hℙ : ∀ L : Generic 𝕊, ∃ (K : Generic ℙ) (e : EndEmb L.Ext K.Ext),
      ∀ x, e (L.chkEmb (H.chkEmb x)) = K.chkEmb x) {A T S α : X} (h : SetModel.IsCompl ℙ A T S α) :
    SetModel.IsCompl 𝕊 (H.chkEmb A) (H.chkEmb T) (H.chkEmb S) (H.chkEmb α) := by
  have hA : A ⊆ Rl X := fun x hx => mem_Rl.2 (mem_proj.1 (h.proj₀ ▸ hx)).1
  refine IsCompl.of_forall (fun x hx => ?_) (H.chkEmb.isOrd_iff.2 h.isOrd) (H.chkEmb.isTreeOn h.tree₀)
    (H.chkEmb.isTreeOn h.tree₁) (fun x hx => ?_) (fun x hx hxA => ?_) fun L x hx => ?_
  · obtain ⟨y, hy, rfl⟩ := H.chkEmb.mem_map.1 hx
    exact H.chkEmb.mem_Rl_iff.2 (hA y hy)
  · obtain ⟨y, rfl⟩ := hH x (mem_proj.1 hx).1
    rw [H.chkEmb.mem_proj_iff h.tree₀, h.proj₀] at hx
    exact H.chkEmb.mem_iff.2 hx
  · obtain ⟨y, rfl⟩ := hH x (mem_proj.1 hx).1
    rw [H.chkEmb.mem_proj_iff h.tree₁, h.proj₁] at hx
    exact (mem_sdiff.1 hx).2 (H.chkEmb.mem_iff.1 hxA)
  · obtain ⟨K, e, he⟩ := hℙ L
    have h1 : ∀ T, IsTreeOn T α → (e x ∈ proj (K.chkEmb T) (K.chkEmb α) ↔
        x ∈ proj (L.chkEmb (H.chkEmb T)) (L.chkEmb (H.chkEmb α))) := fun T hT => by
      rw [← he, ← he]; exact e.mem_proj_iff (L.chkEmb.isTreeOn (H.chkEmb.isTreeOn hT))
    rw [← h1 T h.tree₀, ← h1 S h.tree₁, h.generic K]
    by_cases h2 : e x ∈ proj (K.chkEmb S) (K.chkEmb α)
    · exact .inr h2
    · exact .inl (mem_sdiff.2 ⟨mem_Rl.2 (e.isReal_iff.2 hx), h2⟩)

end Forcing

section Main

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {N : V → Prop} {δ : V} {ℙ : ForcingNotion V}
  (G : Generic ℙ)

/-- **The universally Baire sets of `V[G]` are universally Baire in a submodel `M`** that contains `N` and the
`ω`-sequences of its elements, and in a submodel `W` of an extension `V[G][H]` without new reals. -/
theorem cr_isUB_of_closed (hW : ManyWoodin V) (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ)
    (hc : HasCover N δ) (ha : HasApprox N δ) {M : Type u} [L.Structure M] [IsZF M] [Countable M]
    {i : EndEmb M G.Ext} (hi : CrClosed i) (hiN : ∀ r, N r → ∃ y, G.chkEmb r = i y) {A : G.Ext} (hA : IsUB A) :
    (∃ B, IsUB B ∧ i B = A) ∧ ∀ {ℙ₀ : ForcingNotion G.Ext} (H : Generic ℙ₀)
      (_ : ∀ x : H.Ext, IsFunc x omega omega → ∃ y, x = H.chkEmb y) {W : Type u} [L.Structure W] [IsZF W]
        [Countable W] (a : EndEmb M W) (b : EndEmb W H.Ext) (_ : ∀ x, b (a x) = H.chkEmb (i x)),
          ∃ B, IsUB B ∧ b B = H.chkEmb A := by
  have key : ∀ 𝕊 : ForcingNotion G.Ext, ∃ T₀ T₁ α : M, SetModel.IsCompl 𝕊 A (i T₀) (i T₁) (i α) := fun 𝕊 => by
    obtain ⟨θ, E, E', ν, ρ, ρ', hθ, h1, h2, h3⟩ := cr_exists_isCompl G hW hN hδ hω hc ha hA 𝕊
    obtain ⟨E₀, ν₀, ρ₀, rfl, rfl, rfl⟩ := hi.exists_code hiN h1
    obtain ⟨E₁, ν₁, ρ₁, rfl, h4, rfl⟩ := hi.exists_code hiN h2
    obtain ⟨θ', h5⟩ := hiN θ (hN.ord θ hθ)
    rw [h5, ← i.map_iniTree_crCond, ← i.map_iniTree_crCond] at h3
    exact ⟨_, _, _, h3⟩
  refine ⟨cr_isUB_of_trees i (fun x hx => hi.real hx) key, fun {ℙ₀} H hH {W _ _ _} a b hab =>
    cr_isUB_of_trees b (fun x hx => ?_) fun 𝕊 => ?_⟩
  · obtain ⟨y, rfl⟩ := hH x hx
    obtain ⟨z, rfl⟩ := hi.real (H.chkEmb.isReal_iff.1 hx)
    exact ⟨a z, (hab z).symm⟩
  · obtain ⟨ℙ', hℙ'⟩ := H.exists_iteration 𝕊
    obtain ⟨T₀, T₁, α, h⟩ := key ℙ'
    refine ⟨a T₀, a T₁, a α, ?_⟩
    rw [hab, hab, hab]
    exact cr_isCompl_up H hH hℙ' h

end Main

end Woodin2019
