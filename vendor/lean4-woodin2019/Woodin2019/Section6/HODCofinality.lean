module

public import Woodin2019.Section3.StronglyMeasurable
public import Woodin2019.Section6.Genericity
public import SetModel.Suslin.CodeParts

/-!
# Cofinalities in HOD

* `lc_statSet_mem`: Solovay's argument for a normal fine ultrafilter `U` on `P_μ(θ)` and a partition
  `⟨S_β | β < η⟩` of `{α < θ | cof(α) = ω}` into stationary sets: for almost all `σ`, the set `σ ∩ η`
  consists of the `β < η` such that `S_β` is stationary in `sup(σ)`.
* `lc_exists_cover_hD`: if the partition belongs to HOD, then every subset of `η` of size less than
  `μ` is covered by a set in HOD of size less than `μ`.
* `lc_not_isOmegaStronglyMeasurable`: if the countable subsets of `κ` are covered by sets in HOD of size
  less than `μ < κ`, then `κ` is not `ω`-strongly measurable in HOD.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V]

section Defs

variable [IsZF V] {n : ℕ}

/-- The set of all `σ ∈ P_μ(θ)` such that `σ ∩ η` is the set of all `β < η` for which `S_β` is
stationary in `sup(σ)`. -/
noncomputable def lcStatSet (S η μ θ : V) : V := sep (Pk μ θ) fun σ =>
  ∀ β, β ∈ η → (β ∈ σ ↔ IsStationary (app S β) (sUnion σ))

@[defnu] protected theorem UT.lcStatSet {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) :
    UT fun A c => lcStatSet (f A c) (g A c) (h A c) (k A c) := by
  unfold Woodin2019.lcStatSet SetModel.Pk; prove_up

/-- `b ∈ HOD` is a cofinal subset of `α` of size less than `μ`. -/
def IsCofHOD (μ α b : V) : Prop :=
  HD ∅ b ∧ b ⊆ α ∧ (∀ β, β ∈ α → ∃ x, x ∈ b ∧ β ∈ x) ∧ SizeLt b μ

@[defn] protected theorem DP.isCofHOD {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => IsCofHOD (f c) (g c) (h c) := by unfold IsCofHOD; prove_def

@[defnu] protected theorem UP.isCofHOD {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) (hh : UT h) : UP fun A c => IsCofHOD (f A c) (g A c) (h A c) := by
  unfold IsCofHOD; prove_up

/-- The element number `ξ` of the first cofinal subset of `α` in HOD of size less than `μ`. -/
noncomputable def lcCofFn (μ ξ α : V) : V :=
  sUnion (sep (pick ∅ (IsCofHOD μ α)) fun x => col (pick ∅ (IsCofHOD μ α)) x = ξ)

@[defn] protected theorem DT.lcCofFn {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => lcCofFn (f c) (g c) (h c) := by unfold Woodin2019.lcCofFn; prove_def

@[defnu] protected theorem UT.lcCofFn {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) (hh : UT h) : UT fun A c => lcCofFn (f A c) (g A c) (h A c) := by
  unfold Woodin2019.lcCofFn; prove_up

end Defs

variable [IsZFC V]

/-- **Solovay's argument.** Let `U` be a normal fine ultrafilter on `P_μ(θ)`, let `θ` be regular and
let `⟨S_β | β < η⟩`, where `η ⊆ θ`, be a partition of `{α < θ | cof(α) = ω}` into stationary sets. Then
for almost all `σ` the set `σ ∩ η` consists of the `β < η` such that `S_β` is stationary in `sup(σ)`.
The proof is that of Theorem 1.42. -/
theorem lc_statSet_mem {μ θ η S U : V} (hω : omega ∈ μ) (hθ : IsReg θ) (hωθ : omega ∈ θ)
    (hU : IsNormalMeasure U μ θ) (hη : η ⊆ θ) (hS : IsStatPart S η θ (cofOmega θ)) :
    lcStatSet S η μ θ ∈ U := by
  have hj := hU.lc_isEmbedding hω
  have hlO := hθ.1.1
  have hs := hθ.smallCard hωθ
  have hlim := hθ.1
  have hsub : lcStatSet S η μ θ ⊆ Pk μ θ := fun σ hσ => ((mem_sep (by prove_def)).1 hσ).1
  rw [hU.lc_mem_iff hω hsub]
  have hM : Ult U (Pk μ θ) (repl θ (jUlt U (Pk μ θ))) := hU.lc_image_mem hω
  have hsl := hU.lc_sizeLtIn hω
  generalize jUlt U (Pk μ θ) = j at hj hM hsl ⊢
  generalize Ult U (Pk μ θ) = M at hj hM hsl
  have := hj.isZFC
  let e := classEmb hj.trans
  let a : classSub M := ⟨repl θ j, hM⟩
  have ham : ∀ z, z ∈ (a : V) ↔ ∃ ξ, ξ ∈ θ ∧ z = j ξ := fun z => mem_repl hj.def_j
  have hsup : ((sUnion a : classSub M) : V) = sUnion (repl θ j) := e.map_sUnion a
  have hηl : ∀ z, z ∈ sUnion (repl θ j) → z ∈ j θ := fun z hz => by
    obtain ⟨ξ, hξ, h⟩ := hj.lc_mem_sup.1 hz
    exact (hj.lc_isOrd_map hlO).trans h (hj.mem_iff.2 hξ)
  have hasub : ∀ x : classSub M, x ∈ a → x ∈ sUnion a := fun x hx => by
    obtain ⟨ξ, hξ, h⟩ := (ham _).1 (coe_mem_coe.2 hx)
    refine coe_mem_coe.1 (hsup ▸ hj.lc_mem_sup.2 ⟨_, hlim.2.2 ξ hξ, ?_⟩)
    rw [h]
    exact hj.mem_iff.2 (mem_succ.2 (.inr rfl))
  have happ : ∀ β : classSub M, ((app (hj.toFun S) β : classSub M) : V) = app (j S) (β : V) :=
    fun β => e.map_app _ _
  have h1 := hj.ut_eq (f := fun _ c => lcStatSet (c 0) (c 1) (c 2) (c 3)) (by prove_up) ![S, η, μ, θ]
  have h2 : a ∈ lcStatSet (hj.toFun S) (hj.toFun η) (hj.toFun μ) (hj.toFun θ) := by
    refine (mem_sep (by prove_def)).2 ⟨mem_Pk.2 ⟨fun z hz => ?_, ?_⟩, fun β hβη =>
      ⟨fun hβ C hC => ?_, fun hall => ?_⟩⟩
    · exact coe_mem_coe.1 (hηl _ (hsup ▸ coe_mem_coe.2 (hasub z hz)))
    · exact (sizeLtIn_iff hj.trans a (hj.toFun μ)).1 hsl
    · obtain ⟨α, hα, h3⟩ := (ham _).1 (coe_mem_coe.2 hβ)
      have hαη : α ∈ η := by
        have h4 := coe_mem_coe.2 hβη
        change (β : V) ∈ j η at h4
        rw [h3] at h4
        exact hj.mem_iff.1 h4
      have h4 := (isClubIn_iff hj.trans C (sUnion a)).2 hC
      rw [hsup] at h4
      obtain ⟨ξ, hξ, h5⟩ := hj.lc_exists_map_mem_club hlO hs (hS.stationary α hαη)
        (hS.subset α hαη) h4
      refine ⟨hj.toFun ξ, coe_mem_coe.1 ?_, coe_mem_coe.1 h5⟩
      rw [happ, h3, ← hj.map_app]
      exact hj.mem_iff.2 hξ
    · -- the closure of `j[θ]`
      let C : classSub M := sep (sUnion a) fun x => x ∈ a ∨
        (∅ ∈ x ∧ ∀ β, β ∈ x → ∃ η, η ∈ a ∧ η ∈ x ∧ β ∈ η)
      have hCm : ∀ x, x ∈ C ↔ x ∈ sUnion a ∧ (x ∈ a ∨
        (∅ ∈ x ∧ ∀ β, β ∈ x → ∃ η, η ∈ a ∧ η ∈ x ∧ β ∈ η)) := fun x => mem_sep
      have hsO : IsOrd (sUnion a : classSub M) := e.isOrd_iff.1 (by
        change IsOrd ((sUnion a : classSub M) : V)
        rw [hsup]
        exact hj.lc_isOrd_sup hlO)
      have hC : IsClubIn C (sUnion a) := by
        refine ⟨fun x hx => ((hCm x).1 hx).1, fun α hα => ?_, fun α hα h0 h => ?_⟩
        · obtain ⟨y, hy, h3⟩ := (mem_sUnion).1 hα
          exact ⟨y, (hCm y).2 ⟨hasub y hy, .inl hy⟩, h3⟩
        · refine (hCm α).2 ⟨hα, .inr ⟨h0, fun β hβ => ?_⟩⟩
          obtain ⟨η, hη, h3, h4⟩ := h β hβ
          rcases ((hCm η).1 hη).2 with h5 | ⟨-, h5⟩
          · exact ⟨η, h5, h3, h4⟩
          · obtain ⟨η', h6, h7, h8⟩ := h5 β h4
            exact ⟨η', h6, (hsO.mem hα).trans h7 h3, h8⟩
      obtain ⟨x, hx, hxC⟩ := hall C hC
      obtain ⟨hxs, hx1⟩ := (hCm x).1 hxC
      have hxs' : (x : V) ∈ sUnion (repl θ j) := hsup ▸ coe_mem_coe.2 hxs
      have hβl : (β : V) ∈ j η := coe_mem_coe.2 hβη
      have hxβ : (x : V) ∈ app (j S) (β : V) := happ β ▸ coe_mem_coe.2 hx
      have hxc : (x : V) ∈ j (cofOmega θ) :=
        (hj.lc_d0_iff (P := fun _ c => ∀ β, β ∈ c 0 → ∀ x, x ∈ c 3 → x ∈ app (c 1) β → x ∈ c 2)
          (by prove_d0) ![η, S, cofOmega θ, θ]).2 (fun β hβ x _ hx => hS.subset β hβ x hx)
          _ hβl _ (hηl _ hxs') hxβ
      -- `x = j(ξ)` for some `ξ < θ` of cofinality `ω`
      obtain ⟨ξ, hξ, h3⟩ : ∃ ξ, ξ ∈ cofOmega θ ∧ (x : V) = j ξ := by
        rcases hx1 with h3 | ⟨-, h3⟩
        · obtain ⟨ξ, hξ, h4⟩ := (ham _).1 (coe_mem_coe.2 h3)
          exact ⟨ξ, hj.mem_iff.1 (h4 ▸ hxc), h4⟩
        · have h4 := hj.ut_eq (f := fun _ c => cofOmega (c 0)) (by prove_up) ![θ]
          have h5 : x ∈ cofOmega (hj.toFun θ) := h4 ▸ coe_mem_coe.1 hxc
          refine hj.lc_exists_eq_map hlO hxs' (lc_mem_cofOmega_of_class hj.trans h5) fun β hβ => ?_
          obtain ⟨η, hη, h6, h7⟩ := h3 ⟨β, hj.trans _ _ x.2 hβ⟩ (coe_mem_coe.1 hβ)
          obtain ⟨ξ, hξ, h8⟩ := (ham _).1 (coe_mem_coe.2 hη)
          exact ⟨ξ, hξ, h8 ▸ coe_mem_coe.2 h6, h8 ▸ coe_mem_coe.2 h7⟩
      obtain ⟨α, hα, h4⟩ := hS.cover ξ hξ
      have hd : ∀ β, β ∈ η → ξ ∈ app S β → β = α := fun β hβ h => by
        by_contra hne
        have h6 := mem_inter.2 ⟨h, h4⟩
        rw [hS.disjoint β α hβ hα hne] at h6
        exact notMem_empty _ h6
      rw [h3] at hxβ
      have h5 : (β : V) = j α :=
        (hj.lc_d0_iff (P := fun _ c => ∀ β, β ∈ c 0 → c 1 ∈ app (c 2) β → β = c 3)
          (by prove_d0) ![η, ξ, S, α]).2 hd _ hβl hxβ
      exact coe_mem_coe.1 ((ham _).2 ⟨α, hη α hα, h5⟩)
  exact coe_mem_coe.2 (h1 ▸ h2)

/-- **Covering by sets in HOD.** Let `U` be a normal fine ultrafilter on `P_μ(θ)`, let `θ` be regular
and let `⟨S_β | β < η⟩ ∈ HOD`, where `η < θ`, be a partition of `{α < θ | cof(α) = ω}` into stationary
sets. Then every `A ⊆ η` of size less than `μ` is a subset of some `σ ∈ HOD` with `σ ⊆ η` and
`|σ| < μ`: almost all `σ ∈ P_μ(θ)` contain `A`, and `σ ∩ η` is the set of all `β < η` such that `S_β`
is stationary in `sup(σ)`. -/
theorem lc_exists_cover_hD {μ θ η S U : V} (hω : omega ∈ μ) (hθ : IsReg θ) (hωθ : omega ∈ θ)
    (hU : IsNormalMeasure U μ θ) (hη : η ∈ θ) (hSH : HD ∅ S)
    (hS : IsStatPart S η θ (cofOmega θ)) {A : V} (hA : A ⊆ η) (hAμ : SizeLt A μ) :
    ∃ σ, HD ∅ σ ∧ σ ⊆ η ∧ A ⊆ σ ∧ SizeLt σ μ := by
  have hηθ := hθ.1.1.1 η hη
  have h1 := lc_statSet_mem hω hθ hωθ hU hηθ hS
  have hUF := hU.lc_isUF hω
  -- almost all `σ` contain `A`
  have h2 : interIn (Pk μ θ) (repl A fun x => sep (Pk μ θ) fun σ => x ∈ σ) ∈ U :=
    hU.lc_isCompl hω _ (fun B hB => by
      obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hB
      exact hU.fine x (hηθ x (hA x hx))) (hAμ.mono (repl_leC A))
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∈ lcStatSet S η μ θ ∩
      interIn (Pk μ θ) (repl A fun x => sep (Pk μ θ) fun σ => x ∈ σ) := by
    by_contra h3
    push Not at h3
    exact hUF.empty_notMem (eq_empty_iff.2 h3 ▸ hUF.inter _ _ h1 h2)
  obtain ⟨h3, h4⟩ := mem_inter.1 hσ
  obtain ⟨h5, h6⟩ := (mem_sep (by prove_def)).1 h3
  obtain ⟨h7, h8⟩ := mem_Pk.1 h5
  have hηO := hθ.1.1.mem hη
  have hσO : IsOrd (sUnion σ) := isOrd_sUnion fun x hx => hθ.1.1.mem (h7 x hx)
  have hm : ∀ β, β ∈ sep η (fun β => IsStationary (app S β) (sUnion σ)) ↔
      β ∈ η ∧ IsStationary (app S β) (sUnion σ) := fun β => mem_sep (by prove_def)
  refine ⟨sep η fun β => IsStationary (app S β) (sUnion σ), HD.lc_of_ord hηO
    (fun β hβ => ((hm β).1 hβ).1) (IsOD.op₃ (F := fun _ x y z => sep x fun β =>
      IsStationary (app y β) z) (by prove_up) (.ord hηO) hSH.isOD (.ord hσO)),
    fun β hβ => ((hm β).1 hβ).1, fun x hx => (hm x).2 ⟨hA x hx, (h6 x (hA x hx)).1 ?_⟩,
    h8.mono (leC_of_subset fun β hβ => (h6 β ((hm β).1 hβ).1).2 ((hm β).1 hβ).2)⟩
  exact ((mem_sep).1 ((mem_interIn.1 h4).2 _ ((mem_repl).2 ⟨x, hx, rfl⟩))).2

/-! ### Cofinalities in HOD and strongly measurable cardinals -/

/-- The elements number `ξ < μ` are cofinal in `α`, and they are less than `α`. -/
theorem lcCofFn_spec {μ α : V} (hμ : IsCard μ) (hα : IsOrd α) (h0 : ∅ ∈ α)
    (h : ∃ b, IsCofHOD μ α b) : (∀ ξ, lcCofFn μ ξ α ∈ α) ∧
      ∀ β, β ∈ α → ∃ ξ, ξ ∈ μ ∧ β ∈ lcCofFn μ ξ α := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨-, h2, h3, h4⟩ := (pick_spec (P := (∅ : V)) (𝒜 := IsCofHOD μ α) ⟨b, hb.1.isOD, hb⟩).1
  unfold lcCofFn
  generalize pick ∅ (IsCofHOD μ α) = b at h2 h3 h4
  have hbO : ∀ x, x ∈ b → IsOrd x := fun x hx => hα.mem (h2 x hx)
  have hinj : ∀ {x y}, x ∈ b → y ∈ b → col b x = col b y → x = y := (isExt_of_isOrd hbO).col_inj
  have h5 : ∀ x, x ∈ b → sUnion (sep b fun y => col b y = col b x) = x := fun x hx => by
    have h6 : sep b (fun y => col b y = col b x) = upair x x := SetModel.ext fun y => by
      rw [mem_sep, mem_upair, or_self]
      exact ⟨fun h => hinj h.1 hx h.2, fun h => by rw [h]; exact ⟨hx, rfl⟩⟩
    rw [h6]
    exact SetModel.ext fun z => by simp [mem_sUnion]
  refine ⟨fun ξ => ?_, fun β hβ => ?_⟩
  · by_cases h6 : ∃ x, x ∈ b ∧ col b x = ξ
    · obtain ⟨x, hx, rfl⟩ := h6
      rw [h5 x hx]
      exact h2 x hx
    · have h7 : sUnion (sep b fun y => col b y = ξ) = ∅ := eq_empty_iff.2 fun z hz => by
        obtain ⟨y, hy, -⟩ := (mem_sUnion).1 hz
        exact h6 ⟨y, (mem_sep).1 hy⟩
      rwa [h7]
  · obtain ⟨x, hx, h6⟩ := h3 β hβ
    exact ⟨col b x, hμ.1.trans (col_mem_col hx hx) ((hμ.sizeLt_iff_col hbO).1 h4), by rwa [h5 x hx]⟩

/-- **Cofinalities in HOD.** Let `μ < κ` be cardinals, where `κ` is regular and uncountable, such that
every countable subset of `κ` is covered by a set in HOD of size less than `μ`. Then `κ` is not
`ω`-strongly measurable in HOD.

Otherwise there is an atom `B ⊆ {α < κ | cof(α) = ω}`. Every `α ∈ B` has a cofinal subset `b_α ∈ HOD`
of size less than `μ`. Let `F_ξ(α) < α` be the element number `ξ` of the first such set, for `ξ < μ`.
By Fodor's theorem `F_ξ` is constant on a stationary subset of `B`, and so on `B` up to a nonstationary
set, since `B` is an atom. So all the functions `F_ξ` are constant on a stationary set. But the numbers
`F_ξ(α)`, for `ξ < μ`, determine `α`. -/
theorem lc_not_isOmegaStronglyMeasurable {μ κ : V} (hμ : IsCard μ) (hμκ : μ ∈ κ)
    (h : ∀ A, A ⊆ κ → A ≼ᶜ omega → ∃ σ, HD ∅ σ ∧ A ⊆ σ ∧ SizeLt σ μ) :
    ¬ IsOmegaStronglyMeasurable κ := by
  intro hκm
  have hκ := hκm.1
  have hω := hκm.2.1
  have hO := hκ.1.1
  have hs := hκ.smallCard hω
  obtain ⟨B, hBc, hB⟩ := (remark3_4 hκm).2.1 _ (HD.lc_cofOmega hO) (fun x hx => hx)
    (isStationary_cofOmega hs)
  have hBκ : ∀ α, α ∈ B → α ∈ κ := fun α hα => (mem_cofOmega.1 (hBc α hα)).1
  have h1 : ∀ α, α ∈ B → (∀ ξ, lcCofFn μ ξ α ∈ α) ∧
      ∀ β, β ∈ α → ∃ ξ, ξ ∈ μ ∧ β ∈ lcCofFn μ ξ α := fun α hα => by
    obtain ⟨hακ, h0, a, ha, haα, h2⟩ := mem_cofOmega.1 (hBc α hα)
    have hαO := hO.mem hακ
    obtain ⟨σ, hσ, haσ, h3⟩ := h a (fun x hx => hO.trans (haα x hx) hακ) ha
    refine lcCofFn_spec hμ hαO h0 ⟨σ ∩ α, .of_subset (hσ.isOD.inter (.ord hαO))
      (fun x hx => hσ.mem (mem_inter.1 hx).1), fun x hx => (mem_inter.1 hx).2, fun β hβ => ?_,
      h3.mono (leC_of_subset fun x hx => (mem_inter.1 hx).1)⟩
    obtain ⟨x, hx, h4⟩ := h2 β hβ
    exact ⟨x, mem_inter.2 ⟨haσ x hx, haα x hx⟩, h4⟩
  -- the functions are constant up to a nonstationary set
  have h2 : ∀ ξ, ξ ∈ μ → ∃ β, β ∈ κ ∧ ¬ IsStationary (sep B fun α => lcCofFn μ ξ α ≠ β) κ :=
    fun ξ hξ => by
      obtain ⟨β, hβ, h3⟩ := hB.2.1.fodor hs hs.2.1 (h := fun α => lcCofFn μ ξ α)
        (fun α hα => .inl ((h1 α hα).1 ξ))
      have hA : HD ∅ (sep B fun α => lcCofFn μ ξ α = β) := .of_subset (IsOD.of_UT (f := fun _ c =>
        sep (c 0) fun α => lcCofFn (c 1) (c 2) α = c 3) (by prove_up) (c := ![B, μ, ξ, β])
          fun i => by
            fin_cases i
            exacts [hB.1.isOD, .ord hμ.1, .ord (hμ.1.mem hξ), .ord (hO.mem hβ)])
          fun x hx => hB.1.mem ((mem_sep (by prove_def)).1 hx).1
      refine ⟨β, hβ, fun h4 => ?_⟩
      rcases hB.2.2 _ hA fun x hx => ((mem_sep (by prove_def)).1 hx).1 with h5 | h5
      · exact h5 h3
      · refine h5 (h4.mono fun α hα => ?_)
        obtain ⟨h6, h7⟩ := (mem_sep (by prove_def)).1 hα
        exact mem_sdiff.2 ⟨h6, fun h8 => h7 ((mem_sep (by prove_def)).1 h8).2⟩
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun ξ β => β ∈ κ ∧
    ¬ IsStationary (sep B fun α => lcCofFn μ ξ α ≠ β) κ) μ h2
  have hRm : ∀ α, α ∈ sep B (fun α => ∀ ξ, ξ ∈ μ → lcCofFn μ ξ α = app g ξ) ↔
      α ∈ B ∧ ∀ ξ, ξ ∈ μ → lcCofFn μ ξ α = app g ξ := fun α => mem_sep (by prove_def)
  have hR : IsStationary (sep B fun α => ∀ ξ, ξ ∈ μ → lcCofFn μ ξ α = app g ξ) κ := by
    refine (lc_isStationary_union hs hB.2.1 (C := sep B fun α => ¬ ∀ ξ, ξ ∈ μ →
      lcCofFn μ ξ α = app g ξ) fun α hα => ?_).resolve_right fun h3 => ?_
    · by_cases h3 : ∀ ξ, ξ ∈ μ → lcCofFn μ ξ α = app g ξ
      · exact .inl ((hRm α).2 ⟨hα, h3⟩)
      · exact .inr ((mem_sep (by prove_def)).2 ⟨hα, h3⟩)
    · obtain ⟨ξ, hξ, h4⟩ := h3.lc_split hs ⟨μ, hμκ, .refl μ⟩
        (R := fun ξ α => lcCofFn μ ξ α ≠ app g ξ) fun α hα => by
          have h4 := ((mem_sep (by prove_def)).1 hα).2
          push Not at h4
          exact h4
      refine (hg ξ hξ).2 (h4.mono fun α hα => ?_)
      obtain ⟨h5, h6⟩ := (mem_sep (by prove_def)).1 hα
      exact (mem_sep (by prove_def)).2 ⟨((mem_sep (by prove_def)).1 h5).1, h6⟩
  -- two elements `α < α'` of this set
  obtain ⟨α, hα, hακ, -⟩ := hR.exists_mem hs hω
  obtain ⟨α', hα', -, hαα'⟩ := hR.exists_mem hs hακ
  obtain ⟨h3, h4⟩ := (hRm α).1 hα
  obtain ⟨h5, h6⟩ := (hRm α').1 hα'
  obtain ⟨ξ, hξ, h7⟩ := (h1 α' h5).2 α hαα'
  rw [h6 ξ hξ, ← h4 ξ hξ] at h7
  exact mem_irrefl _ ((hO.mem hακ).trans h7 ((h1 α h3).1 ξ))

end Woodin2019
