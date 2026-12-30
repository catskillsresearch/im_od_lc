module

public import Woodin2019.Section1.StationarySplitting
public import Woodin2019.Section1.LargeCardinalsMeasurable

/-!
# Solovay's theorem on normal fine ultrafilters (Section 1.5)

* `IsCofCont p lam`: `p` preserves the order of the elements of `λ` and is continuous at the ordinals
  of countable cofinality; `IsCofCont.exists_map_mem_club` and `IsCofCont.exists_eq_map` are the
  properties of such a function that the proof of Theorem 1.42 needs.
* `IsEmbedding.lc_exists_map_mem_club`, `IsEmbedding.lc_exists_eq_map`: an elementary embedding
  `j : V → M` and the closed cofinal subsets of `sup j[λ]`.
* `supSet P κ lam`: the set `X` of Theorem 1.42.
* `theorem1_42`, `theorem1_41`: the function `σ ↦ sup(σ)` is one-to-one on a set in every normal fine
  ultrafilter on `P_κ(λ)`, for `λ > κ` regular.
* `text1_5_fine`: the version for fine ultrafilters that are only countably complete.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-- The set of all `σ ∈ P_κ(λ)` such that `σ` is the set of all `β < sup(σ)` with `P_β ∩ C ≠ ∅` for
all closed cofinal subsets `C` of `sup(σ)`. The supremum of a set `σ` of ordinals is `⋃ σ`. -/
noncomputable def supSet [IsZF V] (P κ lam : V) : V := sep (Pk κ lam) fun σ =>
  ∀ β, β ∈ σ ↔ β ∈ sUnion σ ∧ ∀ C, IsClubIn C (sUnion σ) → ∃ x, x ∈ app P β ∧ x ∈ C

@[defn] protected theorem DT.supSet [IsZF V] {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => supSet (f c) (g c) (h c) := by
  unfold Woodin2019.supSet; prove_def

@[defnu] protected theorem UT.supSet {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) (hh : UT h) : UT fun A c => supSet (f A c) (g A c) (h A c) := by
  unfold Woodin2019.supSet SetModel.Pk; prove_up

variable [IsZFC V]

/-! ### The supremum of the image of an ordinal -/

section Image

/-- The class function `p` maps the elements of `λ` to ordinals, preserves their order, and is
continuous at the ordinals of countable cofinality. -/
structure IsCofCont (p : V → V) (lam : V) : Prop where
  def_p : DT fun c : Fin 1 → V => p (c 0)
  ord : ∀ ξ, ξ ∈ lam → IsOrd (p ξ)
  mem_iff : ∀ ξ η, ξ ∈ lam → η ∈ lam → (p ξ ∈ p η ↔ ξ ∈ η)
  cont : ∀ ξ, ξ ∈ cofOmega lam → ∀ γ, γ ∈ p ξ → ∃ x, x ∈ ξ ∧ γ ∈ p x

namespace IsCofCont

variable {p : V → V} {lam : V} (hj : IsCofCont p lam)

include hj

theorem mem_sup {z : V} : z ∈ sUnion (repl lam p) ↔ ∃ ξ, ξ ∈ lam ∧ z ∈ p ξ := by
  rw [mem_sUnion]
  constructor
  · rintro ⟨y, hy, hz⟩
    obtain ⟨ξ, hξ, rfl⟩ := (mem_repl hj.def_p).1 hy
    exact ⟨ξ, hξ, hz⟩
  · rintro ⟨ξ, hξ, hz⟩
    exact ⟨_, (mem_repl hj.def_p).2 ⟨ξ, hξ, rfl⟩, hz⟩

theorem isOrd_sup : IsOrd (sUnion (repl lam p)) :=
  isOrd_sUnion fun y hy => by
    obtain ⟨ξ, hξ, rfl⟩ := (mem_repl hj.def_p).1 hy
    exact hj.ord ξ hξ

/-- Let `λ` be an uncountable regular cardinal, let `S ⊆ λ` be a stationary set of ordinals of
cofinality `ω`, and let `C` be a closed cofinal subset of `sup p[λ]`. Then `p(ξ) ∈ C` for some
`ξ ∈ S`. -/
theorem exists_map_mem_club (hs : SmallCard lam) {S C : V}
    (hS : IsStationary S lam) (hSc : S ⊆ cofOmega lam) (hC : IsClubIn C (sUnion (repl lam p))) :
    ∃ ξ, ξ ∈ S ∧ p ξ ∈ C := by
  have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => p (f c) := fun hf =>
    hj.def_p.subst (t := fun _ => _) fun _ => hf
  have hlim := hs.1.1
  have hl := hlim.1
  -- `g(ξ)` is an ordinal such that `C` has an element between `p(ξ)` and `p(g(ξ))`
  obtain ⟨g, hg, hg'⟩ := exists_fn (R := fun ξ ξ' => ξ' ∈ lam ∧ ∃ c, c ∈ C ∧ p ξ ∈ c ∧ c ∈ p ξ')
    lam fun ξ hξ => by
      obtain ⟨c, hc, h1⟩ := hC.2.1 (p ξ) (hj.mem_sup.2
        ⟨_, hlim.2.2 ξ hξ, (hj.mem_iff _ _ hξ (hlim.2.2 ξ hξ)).2 (mem_succ.2 (.inr rfl))⟩)
      obtain ⟨ξ', h2, h3⟩ := hj.mem_sup.1 (hC.1 c hc)
      exact ⟨ξ', h2, c, hc, h1, h3⟩
  obtain ⟨ξ, hξ, hξl, ⟨x₀, hx₀⟩, h1⟩ := (isStationary_iff hs).1 hS g
    (hg.isFunc fun ξ hξ => (hg' ξ hξ).1)
  have hξO := hl.mem hξl
  refine ⟨ξ, hξ, hC.2.2 _ (hj.mem_sup.2 ⟨_, hlim.2.2 ξ hξl,
    (hj.mem_iff _ _ hξl (hlim.2.2 ξ hξl)).2 (mem_succ.2 (.inr rfl))⟩) ?_ fun β hβ => ?_⟩
  · exact (hj.ord ξ hξl).lc_empty_mem ((hj.mem_iff _ _ (hl.trans hx₀ hξl) hξl).2 hx₀)
  · obtain ⟨x, hx, h2⟩ := hj.cont ξ (hSc ξ hξ) β hβ
    obtain ⟨h5, c, hc, h3, h4⟩ := hg' x (hl.trans hx hξl)
    have hcO : IsOrd c := hj.isOrd_sup.mem (hC.1 c hc)
    exact ⟨c, hc, (hj.ord ξ hξl).trans h4 ((hj.mem_iff _ _ h5 hξl).2 (h1 x hx)), hcO.trans h2 h3⟩

/-- An ordinal of cofinality `ω` in which `p[λ]` is cofinal is `p(ξ)` for some `ξ < λ` of cofinality
`ω`. -/
theorem exists_eq_map (hl : IsOrd lam) {ν x : V}
    (hx : x ∈ sUnion (repl lam p)) (hc : x ∈ cofOmega ν)
    (h : ∀ β, β ∈ x → ∃ ξ, ξ ∈ lam ∧ p ξ ∈ x ∧ β ∈ p ξ) :
    ∃ ξ, ξ ∈ cofOmega lam ∧ x = p ξ := by
  have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => p (f c) := fun hf =>
    hj.def_p.subst (t := fun _ => _) fun _ => hf
  have hxO := hj.isOrd_sup.mem hx
  obtain ⟨-, h0, a, ha, hax, h1⟩ := mem_cofOmega.1 hc
  obtain ⟨ξ₀, hξ₀, h2⟩ := hj.mem_sup.1 hx
  -- the least `ξ` with `x ≤ p(ξ)`
  obtain ⟨hξO, h3, h4⟩ := lst_spec (P := fun ξ => x ⊆ p ξ) (hl.mem hξ₀) ((hj.ord ξ₀ hξ₀).1 x h2)
  generalize lst (fun ξ : V => x ⊆ p ξ) = ξ at hξO h3 h4
  have hξl : ξ ∈ lam := by
    rcases hξO.mem_or_subset hl with h5 | h5
    · exact h5
    · exact (h4 ξ₀ (h5 ξ₀ hξ₀) ((hj.ord ξ₀ hξ₀).1 x h2)).elim
  have h5 : ∀ ζ, ζ ∈ ξ ↔ ζ ∈ lam ∧ p ζ ∈ x := fun ζ => by
    constructor
    · intro hζ
      have hζl := hl.trans hζ hξl
      refine ⟨hζl, ?_⟩
      rcases (hj.ord ζ hζl).mem_or_subset hxO with h6 | h6
      · exact h6
      · exact (h4 ζ hζ h6).elim
    · rintro ⟨hζl, h6⟩
      exact (hj.mem_iff _ _ hζl hξl).1 (h3 _ h6)
  -- `ξ` has a countable cofinal subset
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun y ζ => ζ ∈ lam ∧ p ζ ∈ x ∧ y ∈ p ζ) a
    fun y hy => h y (hax y hy)
  have h6 : ξ ∈ cofOmega lam := by
    refine mem_cofOmega.2 ⟨hξl, ?_, repl a (app g), (repl_leC _).trans ha, fun z hz => ?_,
      fun β hβ => ?_⟩
    · obtain ⟨ζ, h6, h7, -⟩ := h ∅ h0
      exact hξO.lc_empty_mem ((h5 ζ).2 ⟨h6, h7⟩)
    · obtain ⟨y, hy, rfl⟩ := (mem_repl).1 hz
      exact (h5 _).2 ⟨(hg y hy).1, (hg y hy).2.1⟩
    · obtain ⟨h7, h8⟩ := (h5 β).1 hβ
      obtain ⟨y, hy, h6⟩ := h1 _ h8
      refine ⟨_, (mem_repl).2 ⟨y, hy, rfl⟩, (hj.mem_iff _ _ h7 (hg y hy).1).1 ?_⟩
      exact (hj.ord _ (hg y hy).1).trans h6 (hg y hy).2.2
  refine ⟨ξ, h6, SetModel.ext fun z => ⟨fun hz => h3 z hz, fun hz => ?_⟩⟩
  obtain ⟨ζ, hζ, h7⟩ := hj.cont ξ h6 z hz
  exact hxO.trans h7 ((h5 ζ).1 hζ).2

end IsCofCont

variable {j : V → V} {M : V → Prop} (hj : IsEmbedding j M)

include hj

/-- `j` is continuous at the ordinals of countable cofinality. -/
theorem _root_.SetModel.IsEmbedding.lc_exists_mem_map {lam ξ γ : V} (hξ : ξ ∈ cofOmega lam)
    (hγ : γ ∈ j ξ) : ∃ x, x ∈ ξ ∧ γ ∈ j x := by
  obtain ⟨-, -, a, ha, haξ, h1⟩ := mem_cofOmega.1 hξ
  obtain ⟨y, hy, h2⟩ := (hj.lc_d0_iff (P := fun _ c => ∀ β, β ∈ c 0 → ∃ η, η ∈ c 1 ∧ β ∈ η)
    (by prove_d0) ![ξ, a]).2 h1 γ hγ
  obtain ⟨x, hx, rfl⟩ := (hj.mem_map_of_countable ha).1 hy
  exact ⟨x, haξ x hx, h2⟩

variable {lam : V}

theorem _root_.SetModel.IsEmbedding.lc_mem_sup {z : V} :
    z ∈ sUnion (repl lam j) ↔ ∃ ξ, ξ ∈ lam ∧ z ∈ j ξ := by
  rw [mem_sUnion]
  constructor
  · rintro ⟨y, hy, hz⟩
    obtain ⟨ξ, hξ, rfl⟩ := (mem_repl hj.def_j).1 hy
    exact ⟨ξ, hξ, hz⟩
  · rintro ⟨ξ, hξ, hz⟩
    exact ⟨_, (mem_repl hj.def_j).2 ⟨ξ, hξ, rfl⟩, hz⟩

variable (hl : IsOrd lam)

include hl

theorem _root_.SetModel.IsEmbedding.lc_isCofCont : IsCofCont j lam where
  def_p := hj.def_j
  ord _ hξ := hj.lc_isOrd_map (hl.mem hξ)
  mem_iff _ _ _ _ := hj.mem_iff
  cont _ hξ _ hγ := hj.lc_exists_mem_map hξ hγ

theorem _root_.SetModel.IsEmbedding.lc_isOrd_sup : IsOrd (sUnion (repl lam j)) :=
  (hj.lc_isCofCont hl).isOrd_sup

/-- Let `λ` be an uncountable regular cardinal, let `S ⊆ λ` be a stationary set of ordinals of
cofinality `ω`, and let `C` be a closed cofinal subset of `sup j[λ]`. Then `j(ξ) ∈ C` for some
`ξ ∈ S`. -/
theorem _root_.SetModel.IsEmbedding.lc_exists_map_mem_club (hs : SmallCard lam) {S C : V}
    (hS : IsStationary S lam) (hSc : S ⊆ cofOmega lam) (hC : IsClubIn C (sUnion (repl lam j))) :
    ∃ ξ, ξ ∈ S ∧ j ξ ∈ C := (hj.lc_isCofCont hl).exists_map_mem_club hs hS hSc hC

/-- An ordinal of cofinality `ω` in which `j[λ]` is cofinal is `j(ξ)` for some `ξ < λ` of cofinality
`ω`. -/
theorem _root_.SetModel.IsEmbedding.lc_exists_eq_map {ν x : V}
    (hx : x ∈ sUnion (repl lam j)) (hc : x ∈ cofOmega ν)
    (h : ∀ β, β ∈ x → ∃ ξ, ξ ∈ lam ∧ j ξ ∈ x ∧ β ∈ j ξ) :
    ∃ ξ, ξ ∈ cofOmega lam ∧ x = j ξ := (hj.lc_isCofCont hl).exists_eq_map hl hx hc h

end Image

/-- Cofinality `ω` in a transitive class implies cofinality `ω`. -/
theorem lc_mem_cofOmega_of_class {M : V → Prop} (hM : ∀ x y, M x → y ∈ x → M y)
    [IsZFC (classSub M)] {ν x : classSub M} (h : x ∈ cofOmega ν) : (x : V) ∈ cofOmega (ν : V) := by
  let e := classEmb hM
  obtain ⟨h1, h0, a, ⟨f, hf⟩, h2, h3⟩ := mem_cofOmega.1 h
  refine mem_cofOmega.2 ⟨coe_mem_coe.2 h1, ?_, (a : V), ⟨(f : V), ?_⟩, ?_, ?_⟩
  · have h4 := e.mem_iff.2 h0
    rwa [e.map_empty] at h4
  · have h4 := e.isInj_iff.2 hf
    rwa [e.map_omega] at h4
  · exact e.subset_iff.2 h2
  · refine (e.forall_mem (P := fun β => ∃ η, η ∈ (a : V) ∧ β ∈ η)).2 fun β hβ => ?_
    obtain ⟨η, hη, h4⟩ := h3 β hβ
    exact ⟨(η : V), coe_mem_coe.2 hη, coe_mem_coe.2 h4⟩

/-- **Theorem 1.42** (Solovay, `thm:1.42`). Let `κ < λ` be uncountable regular cardinals, let `U` be
a `κ`-complete normal fine ultrafilter on `P_κ(λ)`, and let `⟨S_α | α < λ⟩` be a partition of
`{η < λ | cof(η) = ω}` into `λ` many stationary sets. Let `X` be the set of all `σ ∈ P_κ(λ)` such
that `σ` is the set of all `β < sup(σ)` with `S_β ∩ C ≠ ∅` for all closed cofinal subsets `C` of
`sup(σ)`. Then:

1. for all `σ, τ ∈ X`, if `sup(σ) = sup(τ)` then `σ = τ`;
2. `X ∈ U`.

As in the proof of Theorem 6.33, let `j : V → M` be the ultrapower embedding and `η = sup j[λ]`. The
second part says that `j[λ]` is the set of all `β < η` such that `j(S)_β` meets every closed cofinal
subset `C ∈ M` of `η`. For `β = j(α)` this holds since `j(ξ) ∈ C` for some `ξ ∈ S_α`. Conversely, let
`C ∈ M` be the closure of `j[λ]` in `η`: its elements of cofinality `ω` are of the form `j(ξ)`, and
`ξ ∈ S_α` for some `α`, so that `β = j(α)`. -/
theorem theorem1_42 {κ lam U P : V} (_hκ : IsReg κ) (hω : omega ∈ κ) (hl : IsReg lam)
    (hκl : κ ∈ lam) (hU : IsUF U (Pk κ lam)) (hc : IsCompl U (Pk κ lam) κ)
    (hn : IsNormal U κ lam) (hf : IsFine U κ lam)
    (hP : IsStatPartition P lam (sep lam fun η => cof η = omega)) :
    (∀ σ τ, σ ∈ supSet P κ lam → τ ∈ supSet P κ lam → sUnion σ = sUnion τ → σ = τ) ∧
      supSet P κ lam ∈ U := by
  constructor
  · intro σ τ hσ hτ h
    have h1 := ((mem_sep (by prove_def)).1 hσ).2
    have h2 := ((mem_sep (by prove_def)).1 hτ).2
    exact SetModel.ext fun β => by rw [h1 β, h2 β, h]
  have hNM := (isNormalMeasure_iff_isUF hω).2 ⟨hU, hc, hn, hf⟩
  have hj := hNM.lc_isEmbedding hω
  have hlO := hl.1.1
  have hωl : omega ∈ lam := hlO.trans hω hκl
  have hs := hl.smallCard hωl
  have hlim := hl.1
  have hsub : supSet P κ lam ⊆ Pk κ lam := fun σ hσ => ((mem_sep (by prove_def)).1 hσ).1
  rw [hNM.lc_mem_iff hω hsub]
  have hM : Ult U (Pk κ lam) (repl lam (jUlt U (Pk κ lam))) := hNM.lc_image_mem hω
  have hsl := hNM.lc_sizeLtIn hω
  generalize jUlt U (Pk κ lam) = j at hj hM hsl ⊢
  generalize Ult U (Pk κ lam) = M at hj hM hsl
  have := hj.isZFC
  let e := classEmb hj.trans
  let a : classSub M := ⟨repl lam j, hM⟩
  have ham : ∀ z, z ∈ (a : V) ↔ ∃ ξ, ξ ∈ lam ∧ z = j ξ := fun z => mem_repl hj.def_j
  have hsup : ((sUnion a : classSub M) : V) = sUnion (repl lam j) := e.map_sUnion a
  have hηl : ∀ z, z ∈ sUnion (repl lam j) → z ∈ j lam := fun z hz => by
    obtain ⟨ξ, hξ, h⟩ := hj.lc_mem_sup.1 hz
    exact (hj.lc_isOrd_map hlO).trans h (hj.mem_iff.2 hξ)
  have hasub : ∀ x : classSub M, x ∈ a → x ∈ sUnion a := fun x hx => by
    obtain ⟨ξ, hξ, h⟩ := (ham _).1 (coe_mem_coe.2 hx)
    refine coe_mem_coe.1 (hsup ▸ hj.lc_mem_sup.2 ⟨_, hlim.2.2 ξ hξ, ?_⟩)
    rw [h]
    exact hj.mem_iff.2 (mem_succ.2 (.inr rfl))
  have happ : ∀ β : classSub M, ((app (hj.toFun P) β : classSub M) : V) = app (j P) (β : V) :=
    fun β => e.map_app _ _
  rw [← cofOmega_eq hlO] at hP
  have h1 := hj.ut_eq (f := fun _ c => supSet (c 0) (c 1) (c 2)) (by prove_up) ![P, κ, lam]
  have h2 : a ∈ supSet (hj.toFun P) (hj.toFun κ) (hj.toFun lam) := by
    refine (mem_sep (by prove_def)).2 ⟨mem_Pk.2 ⟨fun z hz => ?_, ?_⟩, fun β => ⟨fun hβ => ?_, ?_⟩⟩
    · exact coe_mem_coe.1 (hηl _ (hsup ▸ coe_mem_coe.2 (hasub z hz)))
    · exact (sizeLtIn_iff hj.trans a (hj.toFun κ)).1 hsl
    · refine ⟨hasub β hβ, fun C hC => ?_⟩
      obtain ⟨α, hα, h3⟩ := (ham _).1 (coe_mem_coe.2 hβ)
      have h4 := (isClubIn_iff hj.trans C (sUnion a)).2 hC
      rw [hsup] at h4
      obtain ⟨ξ, hξ, h5⟩ := hj.lc_exists_map_mem_club hlO hs (hP.stationary α hα) (hP.subset α hα) h4
      refine ⟨hj.toFun ξ, coe_mem_coe.1 ?_, coe_mem_coe.1 h5⟩
      rw [happ, h3, ← hj.map_app]
      exact hj.mem_iff.2 hξ
    · rintro ⟨hβ, hall⟩
      -- the closure of `j[λ]`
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
      have hxs' : (x : V) ∈ sUnion (repl lam j) := hsup ▸ coe_mem_coe.2 hxs
      have hβl : (β : V) ∈ j lam := hηl _ (hsup ▸ coe_mem_coe.2 hβ)
      have hxβ : (x : V) ∈ app (j P) (β : V) := happ β ▸ coe_mem_coe.2 hx
      have hxc : (x : V) ∈ j (cofOmega lam) :=
        (hj.lc_d0_iff (P := fun _ c => ∀ β, β ∈ c 0 → ∀ x, x ∈ c 0 → x ∈ app (c 1) β → x ∈ c 2)
          (by prove_d0) ![lam, P, cofOmega lam]).2 (fun β hβ x _ hx => hP.subset β hβ x hx)
          _ hβl _ (hηl _ hxs') hxβ
      -- `x = j(ξ)` for some `ξ < λ` of cofinality `ω`
      obtain ⟨ξ, hξ, h3⟩ : ∃ ξ, ξ ∈ cofOmega lam ∧ (x : V) = j ξ := by
        rcases hx1 with h3 | ⟨-, h3⟩
        · obtain ⟨ξ, hξ, h4⟩ := (ham _).1 (coe_mem_coe.2 h3)
          exact ⟨ξ, hj.mem_iff.1 (h4 ▸ hxc), h4⟩
        · have h4 := hj.ut_eq (f := fun _ c => cofOmega (c 0)) (by prove_up) ![lam]
          have h5 : x ∈ cofOmega (hj.toFun lam) := h4 ▸ coe_mem_coe.1 hxc
          refine hj.lc_exists_eq_map hlO hxs' (lc_mem_cofOmega_of_class hj.trans h5) fun β hβ => ?_
          obtain ⟨η, hη, h6, h7⟩ := h3 ⟨β, hj.trans _ _ x.2 hβ⟩ (coe_mem_coe.1 hβ)
          obtain ⟨ξ, hξ, h8⟩ := (ham _).1 (coe_mem_coe.2 hη)
          exact ⟨ξ, hξ, h8 ▸ coe_mem_coe.2 h6, h8 ▸ coe_mem_coe.2 h7⟩
      obtain ⟨α, hα, h4⟩ := hP.cover ξ hξ
      have hd : ∀ β, β ∈ lam → ξ ∈ app P β → β = α := fun β hβ h => by
        by_contra hne
        have h6 := mem_inter.2 ⟨h, h4⟩
        rw [hP.disjoint β α hβ hα hne] at h6
        exact notMem_empty _ h6
      rw [h3] at hxβ
      have h5 : (β : V) = j α :=
        (hj.lc_d0_iff (P := fun _ c => ∀ β, β ∈ c 0 → c 1 ∈ app (c 2) β → β = c 3)
          (by prove_d0) ![lam, ξ, P, α]).2 hd _ hβl hxβ
      exact coe_mem_coe.1 ((ham _).2 ⟨α, hα, h5⟩)
  exact coe_mem_coe.2 (h1 ▸ h2)

/-- **Theorem 1.41** (Solovay, `thm:1.41`). Let `κ < λ` be uncountable regular cardinals, and let `U`
be a `κ`-complete normal fine ultrafilter on `P_κ(λ)`. Then there is `X ∈ U` such that the function
`F(σ) = sup(σ)` is one-to-one on `X`. This follows from Theorem 1.42 and the Solovay Splitting Theorem
for the stationary set `{η < λ | cof(η) = ω}`. -/
theorem theorem1_41 {κ lam U : V} (hκ : IsReg κ) (hω : omega ∈ κ) (hl : IsReg lam)
    (hκl : κ ∈ lam) (hU : IsUF U (Pk κ lam)) (hc : IsCompl U (Pk κ lam) κ)
    (hn : IsNormal U κ lam) (hf : IsFine U κ lam) :
    ∃ X, X ∈ U ∧ ∀ σ τ, σ ∈ X → τ ∈ X → sUnion σ = sUnion τ → σ = τ := by
  have hωl : omega ∈ lam := hl.1.1.trans hω hκl
  obtain ⟨P, hP⟩ := theorem1_40 hl hωl (fun η hη => ((mem_sep).1 hη).1)
    (remark1_39 hl hωl isReg_omega hωl)
  obtain ⟨h1, h2⟩ := theorem1_42 hκ hω hl hκl hU hc hn hf hP
  exact ⟨_, h2, h1⟩

/-- **Fine ultrafilters** (`txt:1.5-fine`). The notes say, without a statement, that Theorem 1.41 has
a version for ultrafilters on `P_κ(λ)` that are only fine and countably complete. This is the version
for images: a fine `δ`-complete ultrafilter `U` on `P_κ(λ)`, where `δ` is uncountable, has an image
`W` under a function `F : P_κ(λ) → P_κ(λ)` that is again fine and `δ`-complete and contains the set
`X` of Theorem 1.42. So the function `sup` is one-to-one on a set in `W`.

Let `j : V → M` be the ultrapower embedding and `η = sup j[λ]`. The function `F` represents the set
`b` of all `β < η` such that `j(S)_β` is stationary in `η` in the sense of `M`. As in the proof of
Theorem 1.42, `j[λ] ⊆ b`. The set `[id]` contains `j[λ]`, so `η` has cofinality less than `j(κ)` in
`M`, and `b` has size less than `j(κ)` in `M`, since the sets `j(S)_β` are disjoint. -/
theorem text1_5_fine {κ lam δ U P : V} (hω : omega ∈ κ) (hl : IsReg lam) (hκl : κ ∈ lam)
    (hδ : omega ∈ δ) (hU : IsUF U (Pk κ lam)) (hc : IsCompl U (Pk κ lam) δ) (hf : IsFine U κ lam)
    (hP : IsStatPartition P lam (sep lam fun η => cof η = omega)) :
    ∃ F W, IsFunc F (Pk κ lam) (Pk κ lam) ∧
      (∀ A, A ∈ W ↔ A ⊆ Pk κ lam ∧ sep (Pk κ lam) (fun σ => app F σ ∈ A) ∈ U) ∧
      IsUF W (Pk κ lam) ∧ IsCompl W (Pk κ lam) δ ∧ IsFine W κ lam ∧ supSet P κ lam ∈ W ∧
      ∀ σ τ, σ ∈ supSet P κ lam → τ ∈ supSet P κ lam → sUnion σ = sUnion τ → σ = τ := by
  have hCU := hU.isCompleteUltrafilter hc hδ
  have hlO := hl.1.1
  have hωl : omega ∈ lam := hlO.trans hω hκl
  have hs := hl.smallCard hωl
  have hj := isEmbedding_jUlt hCU
  have := hj.isZFC
  have hid : IsFn (SetModel.lam (Pk κ lam) fun σ => σ) (Pk κ lam) := isFn_lam _
  let e := classEmb hj.trans
  let N := classSub (Ult U (Pk κ lam))
  let η := sUnion (repl lam (jUlt U (Pk κ lam)))
  have hηO : IsOrd η := hj.lc_isOrd_sup hlO
  have hηl : η ⊆ jUlt U (Pk κ lam) lam := fun z hz => by
    obtain ⟨ξ, hξ, h⟩ := hj.lc_mem_sup.1 hz
    exact (hj.lc_isOrd_map hlO).trans h (hj.mem_iff.2 hξ)
  have hjη : ∀ α, α ∈ lam → jUlt U (Pk κ lam) α ∈ η := fun α hα =>
    hj.lc_mem_sup.2 ⟨_, hl.1.2.2 α hα, hj.mem_iff.2 (mem_succ.2 (.inr rfl))⟩
  let E : N := ⟨η, hj.ord_mem hηO⟩
  let a : N := ⟨_, lc_ult_id⟩
  have hja : ∀ α, α ∈ lam → jUlt U (Pk κ lam) α ∈ (a : V) := fun α hα =>
    (jUlt_mem_cl_iff hCU hid).2 (hCU.ae_mono (hf α hα) fun σ hσ h => by rwa [app_lam hσ])
  have hPkj := hj.ut_eq (f := fun _ c => Pk (c 0) (c 1)) (by unfold SetModel.Pk; prove_up) ![κ, lam]
  have haP : a ∈ Pk (hj.toFun κ) (hj.toFun lam) :=
    hPkj ▸ coe_mem_coe.1 ((lc_mem_iff_id_mem hCU (Subset.refl _)).1 hCU.self_mem)
  have hEm : ∀ z : N, z ∈ E ↔ (z : V) ∈ η := fun z => coe_mem_coe.symm
  -- the ordinal `η` has uncountable cofinality in `M`
  have hEc : UncountableCof E := by
    refine ⟨e.isOrd_iff.1 hηO, e.mem_iff.1 ?_, fun s hsE hsω => ?_⟩
    · rw [e.map_empty]
      exact hηO.lc_empty_mem (hjη _ hωl)
    · obtain ⟨i, hi⟩ := hsω
      have hsω' : (s : V) ≼ᶜ omega := ⟨(i : V), by
        have h1 := e.isInj_iff.2 hi
        rwa [e.map_omega] at h1⟩
      have hsη : ∀ z, z ∈ (s : V) → z ∈ η := fun z hz =>
        (hEm ⟨z, hj.trans _ _ s.2 hz⟩).1 (hsE _ (coe_mem_coe.1 hz))
      have hd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => jUlt U (Pk κ lam) (f c) := hj.dt
      obtain ⟨g, -, hg⟩ := exists_fn (R := fun z ξ => ξ ∈ lam ∧ z ∈ jUlt U (Pk κ lam) ξ) (s : V)
        fun z hz => hj.lc_mem_sup.1 (hsη z hz)
      obtain ⟨β, hβ, h1⟩ := hs.bounded ⟨omega, hωl, hsω'⟩ (F := app g) (by prove_def)
        fun z hz => (hg z hz).1
      refine ⟨hj.toFun β, (hEm _).2 (hjη β hβ), fun z hz => coe_mem_coe.1 ?_⟩
      have hz' := coe_mem_coe.2 hz
      exact (hj.lc_isOrd_map (hlO.mem hβ)).trans (hg _ hz').2 (hj.mem_iff.2 (h1 _ hz'))
  -- the set `b` of the `β < η` such that `j(S)_β` is stationary in `η`
  let b : N := sep E fun β => ∀ C, IsClubIn C E → ∃ x, x ∈ app (hj.toFun P) β ∧ x ∈ C
  have hbm : ∀ β, β ∈ b ↔ β ∈ E ∧ ∀ C, IsClubIn C E → ∃ x, x ∈ app (hj.toFun P) β ∧ x ∈ C :=
    fun β => mem_sep
  rw [← cofOmega_eq hlO] at hP
  have hjb : ∀ α, α ∈ lam → hj.toFun α ∈ b := fun α hα => by
    refine (hbm _).2 ⟨(hEm _).2 (hjη α hα), fun C hC => ?_⟩
    obtain ⟨ξ, hξ, h1⟩ := hj.lc_exists_map_mem_club hlO hs (hP.stationary α hα) (hP.subset α hα)
      ((isClubIn_iff hj.trans C E).2 hC)
    refine ⟨hj.toFun ξ, coe_mem_coe.1 ?_, coe_mem_coe.1 h1⟩
    rw [show ((app (hj.toFun P) (hj.toFun α) : N) : V) = _ from e.map_app _ _]
    exact (hj.map_app P α) ▸ hj.mem_iff.2 hξ
  have hbE : sUnion b = E := SetModel.ext fun z => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨β, hβ, hz⟩
      exact hEc.1.trans hz ((hbm β).1 hβ).1
    · intro hz
      obtain ⟨ξ, hξ, h1⟩ := hj.lc_mem_sup.1 ((hEm z).1 hz)
      exact ⟨hj.toFun ξ, hjb ξ hξ, coe_mem_coe.1 h1⟩
  have hbP : b ∈ Pk (hj.toFun κ) (hj.toFun lam) := by
    refine mem_Pk.2 ⟨fun z hz => coe_mem_coe.1 (hηl _ ((hEm z).1 ((hbm z).1 hz).1)), ?_⟩
    have hdis := (hj.up_iff (P := fun _ c => ∀ β, β ∈ c 0 → ∀ β', β' ∈ c 0 → ∀ x, x ∈ app (c 1) β →
      x ∈ app (c 1) β' → β = β') (by prove_up) ![lam, P]).2 fun β hβ β' hβ' x hx hx' => by
        by_contra hne
        have h1 : x ∈ app P β ∩ app P β' := mem_inter.2 ⟨hx, hx'⟩
        rw [hP.disjoint β β' hβ hβ' hne] at h1
        exact notMem_empty _ h1
    have hbl : ∀ β, β ∈ b → β ∈ hj.toFun lam := fun β hβ =>
      coe_mem_coe.1 (hηl _ ((hEm β).1 ((hbm β).1 hβ).1))
    refine .mono (hEc.leC_of_stationary (a := a ∩ E) (S := app (hj.toFun P))
      (fun z hz => (mem_inter.1 hz).2) (fun z hz => ?_) (fun β hβ => ((hbm β).1 hβ).2)
      (fun β hβ β' hβ' x hx hx' => hdis β (hbl β hβ) β' (hbl β' hβ') x hx hx') (by prove_def))
      (SmallCard.subset (fun z hz => (mem_inter.1 hz).1) (mem_Pk.1 haP).2)
    obtain ⟨ξ, hξ, h1⟩ := hj.lc_mem_sup.1 ((hEm z).1 hz)
    exact ⟨hj.toFun ξ, mem_inter.2 ⟨coe_mem_coe.1 (hja ξ hξ), (hEm _).2 (hjη ξ hξ)⟩,
      coe_mem_coe.1 h1⟩
  have hbX : (b : V) ∈ jUlt U (Pk κ lam) (supSet P κ lam) := by
    have h1 := hj.ut_eq (f := fun _ c => supSet (c 0) (c 1) (c 2)) (by prove_up) ![P, κ, lam]
    have h2 : b ∈ supSet (hj.toFun P) (hj.toFun κ) (hj.toFun lam) :=
      (mem_sep (by prove_def)).2 ⟨hbP, fun β => by rw [hbE]; exact hbm β⟩
    exact coe_mem_coe.2 (h1 ▸ h2)
  have hbS : (b : V) ∈ jUlt U (Pk κ lam) (Pk κ lam) := coe_mem_coe.2 (hPkj ▸ hbP)
  -- a function that represents `b`
  obtain ⟨F₀, hF₀, hF₀b⟩ := b.2
  obtain ⟨F, hF, hFb⟩ := lc_exists_isFunc hCU hF₀ ((cl_mem_jUlt_iff hCU hF₀).1 (hF₀b ▸ hbS))
  have hW : ∀ A, A ∈ derUF (jUlt U (Pk κ lam)) (Pk κ lam) b ↔
      A ⊆ Pk κ lam ∧ sep (Pk κ lam) (fun σ => app F σ ∈ A) ∈ U := fun A => by
    rw [hj.mem_derUF, hF₀b, hFb, cl_mem_jUlt_iff hCU hF.isFn]
    rfl
  have hsub : supSet P κ lam ⊆ Pk κ lam := fun σ hσ => ((mem_sep (by prove_def)).1 hσ).1
  refine ⟨F, _, hF, hW, hj.isUF_derUF hbS, fun Z hZ hZs => ?_, fun α hα => ?_,
    hj.mem_derUF.2 ⟨hsub, hbX⟩, fun σ τ hσ hτ h => ?_⟩
  · refine (hW _).2 ⟨fun σ hσ => (mem_interIn.1 hσ).1, ?_⟩
    refine hCU.ae_mono (lc_ae_ball hc hU hZs (R := fun A σ => app F σ ∈ A) (by prove_def)
      fun A hA => ((hW A).1 (hZ A hA)).2) fun σ hσ h => mem_interIn.2 ⟨hF.app_mem hσ, h⟩
  · have hm : ∀ σ, σ ∈ sep (Pk κ lam) (fun σ => α ∈ σ) ↔ σ ∈ Pk κ lam ∧ α ∈ σ := fun σ => mem_sep
    refine hj.mem_derUF.2 ⟨fun σ hσ => ((hm σ).1 hσ).1, ?_⟩
    exact (hj.lc_d0_iff (P := fun _ c => ∀ σ, σ ∈ c 0 → c 1 ∈ σ → σ ∈ c 2) (by prove_d0)
      ![Pk κ lam, α, sep (Pk κ lam) fun σ => α ∈ σ]).2 (fun σ hσ h => (hm σ).2 ⟨hσ, h⟩) _ hbS
        (coe_mem_coe.2 (hjb α hα))
  · have h1 := ((mem_sep (by prove_def)).1 hσ).2
    have h2 := ((mem_sep (by prove_def)).1 hτ).2
    exact SetModel.ext fun β => by rw [h1 β, h2 β, h]

end Woodin2019
