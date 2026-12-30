module

public import Woodin2019.Section1.DeterminacyPlus
public import Woodin2019.Section2.UniversallyBaire

/-!
# Interpretations of universally Baire sets (Section 4)

An extension of a model `V` is given by an end embedding `E : V → W`, that is, up to isomorphism, by a
transitive class `V` of the model `W`. The generic extension `V[G]` is `G.Ext`, with the embedding
`G.chkEmb` of `V`. For generic extensions `V[G] ⊆ V[H]` of `V` the embedding `E : V[G] → V[H]` satisfies
`E (G.chkEmb x) = H.chkEmb x` for all `x ∈ V`.

* `IsInterp E A B`: the set `B` of reals of `W` is the interpretation of `A` given by some trees of `V`.
* `remark4_1`: a universally Baire set has exactly one interpretation in `V[G]`, and it is universally
  Baire in `V[G]`.
* `interp E A`: the interpretation of `A`, which is `A_G` for `E = G.chkEmb`.
* `LGam V` (Definition 4.2): the class `L(Γ^∞, ℝ)`.
* `ThtL A`: the ordinal `Θ^{L(A, ℝ)}`. `ThtG V`, `LTh V` (Definition 4.6): the ordinal `Θ_G` and the set
  `L_{Θ_G}(Γ^∞_G, ℝ_G)`, computed in `V`, which has the role of `V[G]`.
* `IsFmlEmb Φ π M N`: the function `π : M → N` preserves the truth of the formulas of the class `Φ`.
* `IsPiGH E π` (Definition 4.6): `π` is the embedding `π_GH`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-! ### The interpretation of a universally Baire set -/

section Interp

variable {W : Type u} [L.Structure W]

/-- The set `B` is the interpretation of `A ⊆ ω^ω` in the extension `W` of `V` that is given by some
trees `S`, `T` of `V` on `ω × λ` with

1. `A = p[S]` and `ω^ω \ A = p[T]`;
2. `(p[S])^W = (ω^ω)^W \ (p[T])^W`.

The interpretation is `B = (p[S])^W`. The notes print `A \ ω^ω = p[T]` in the first clause and
`(ω^ω)^{V[G]} \ (p[S])^{V[G]}` in the second one. -/
def IsInterp [IsZF V] [IsZF W] (E : EndEmb V W) (A : V) (B : W) : Prop :=
  ∃ lam S T, IsOrd lam ∧ IsTreeOn S lam ∧ IsTreeOn T lam ∧ A = proj S lam ∧ Rl V \ A = proj T lam ∧
    proj (E S) (E lam) = Rl W \ proj (E T) (E lam) ∧ B = proj (E S) (E lam)

/-- Trees whose projections complement each other in an extension do so in every smaller extension. -/
theorem ubCompl_down {U : Type u} [L.Structure U] [IsZFC V] [IsZFC W] [IsZF U] (E : EndEmb V W)
    (F : EndEmb W U) {S T lam : V} (hS : IsTreeOn S lam) (hT : IsTreeOn T lam)
    (h : proj (F (E S)) (F (E lam)) = Rl U \ proj (F (E T)) (F (E lam))) :
    proj (E S) (E lam) = Rl W \ proj (E T) (E lam) := by
  refine ext fun x => ?_
  have h1 := F.mem_proj_iff (x := x) (E.isTreeOn hS)
  have h2 := F.mem_proj_iff (x := x) (E.isTreeOn hT)
  rw [← h1, h, mem_sdiff, mem_sdiff, h2, mem_Rl, mem_Rl, F.isReal_iff]

/-- The projections of trees with disjoint projections stay disjoint in every extension. -/
theorem ubDisj_up [IsZFC V] [IsZF W] (E : EndEmb V W) {S T Y Z : V} (hS : IsTreeOn S Y)
    (hT : IsTreeOn T Z) (h : ∀ x, x ∈ proj S Y → x ∉ proj T Z) {x : W}
    (hx : x ∈ proj (E S) (E Y)) : x ∉ proj (E T) (E Z) := fun hx' => by
  obtain ⟨y, hy, hy'⟩ := (E.disjoint_proj hS hT).1 ⟨x, hx, hx'⟩
  exact h y hy hy'

/-- The interpretation does not depend on the trees. -/
theorem IsInterp.unique [IsZFC V] [IsZF W] {E : EndEmb V W} {A : V} {B B' : W} (h : IsInterp E A B)
    (h' : IsInterp E A B') : B = B' := by
  have key : ∀ {B B' : W}, IsInterp E A B → IsInterp E A B' → B ⊆ B' := by
    rintro B B' ⟨lam, S, T, -, hS, -, h1, -, -, rfl⟩ ⟨lam', S', T', -, -, hT', -, h2, h3, rfl⟩ x hx
    rw [h3, mem_sdiff]
    refine ⟨mem_Rl.2 (mem_proj.1 hx).1, ubDisj_up E hS hT' (fun y hy hy' => ?_) hx⟩
    rw [← h1] at hy
    rw [← h2, mem_sdiff] at hy'
    exact hy'.2 hy
  exact Subset.antisymm (key h h') (key h' h)

/-- Complementing trees for the forcing notion `ℙ` give the interpretation in the extensions by `ℙ`. -/
theorem isInterp_of_isCompl [IsZFC V] {A S T lam : V} {ℙ : ForcingNotion V}
    (h : SetModel.IsCompl ℙ A S T lam) (G : Generic ℙ) :
    IsInterp G.chkEmb A (proj (G.chkEmb S) (G.chkEmb lam)) :=
  ⟨lam, S, T, h.isOrd, h.tree₀, h.tree₁, h.proj₀.symm, h.proj₁.symm, h.generic G, rfl⟩

open Classical in
/-- The interpretation of `A` in the extension `W` of `V`. For `W = V[G]` this is the set `A_G`. -/
noncomputable def interp [IsZF V] [IsZF W] (E : EndEmb V W) (A : V) : W :=
  if h : ∃ B, IsInterp E A B then h.choose else ∅

/-- **Remark 4.1** (`rem:4.1`). Suppose that `A ⊆ ω^ω` is universally Baire and that `V[G]` is a generic
extension of `V`. Then the interpretation `A_G` of `A` exists, it does not depend on the trees, and it
is a universally Baire set in `V[G]`. -/
theorem remark4_1 [IsZFC V] [Countable V] {A : V} (hA : IsUB A) {ℙ : ForcingNotion V}
    (G : Generic ℙ) :
    (∃ B, IsInterp G.chkEmb A B) ∧
      (∀ B B', IsInterp G.chkEmb A B → IsInterp G.chkEmb A B' → B = B') ∧
      ∀ B, IsInterp G.chkEmb A B → IsUB B := by
  refine ⟨?_, fun B B' h h' => h.unique h', ?_⟩
  · obtain ⟨S, T, lam, h⟩ := hA.exists_isCompl ℙ
    exact ⟨_, isInterp_of_isCompl h G⟩
  · intro B hB
    have hBR : B ⊆ Rl G.Ext := by
      obtain ⟨lam, S, T, -, -, -, -, -, -, rfl⟩ := hB
      exact fun x hx => mem_Rl.2 (mem_proj.1 hx).1
    refine isUB_of_isCompl hBR fun 𝕊 => ?_
    -- the trees for the two-step iteration
    obtain ⟨𝕎, h𝕎⟩ := G.exists_iteration 𝕊
    obtain ⟨S, T, lam, h⟩ := hA.exists_isCompl 𝕎
    have key : ∀ H : Generic 𝕊, proj (H.chkEmb (G.chkEmb S)) (H.chkEmb (G.chkEmb lam)) =
        Rl H.Ext \ proj (H.chkEmb (G.chkEmb T)) (H.chkEmb (G.chkEmb lam)) := fun H => by
      obtain ⟨K, F, hF⟩ := h𝕎 H
      refine ubCompl_down (H.chkEmb.comp G.chkEmb) F h.tree₀ h.tree₁ ?_
      simp only [EndEmb.comp_apply, hF]
      exact h.generic K
    obtain ⟨H, -⟩ := exists_generic 𝕊 𝕊.isPoset.1.choose_spec
    have h1 := ubCompl_down G.chkEmb H.chkEmb h.tree₀ h.tree₁ (key H)
    have h2 : IsInterp G.chkEmb A (proj (G.chkEmb S) (G.chkEmb lam)) :=
      ⟨lam, S, T, h.isOrd, h.tree₀, h.tree₁, h.proj₀.symm, h.proj₁.symm, h1, rfl⟩
    refine ⟨G.chkEmb S, G.chkEmb T, G.chkEmb lam, G.chkEmb.isOrd_iff.2 h.isOrd,
      G.chkEmb.isTreeOn h.tree₀, G.chkEmb.isTreeOn h.tree₁, hB.unique h2 ▸ rfl, ?_, key⟩
    rw [hB.unique h2, h1]
    refine ext fun x => ?_
    rw [mem_sdiff, mem_sdiff]
    exact ⟨fun hx => ⟨mem_Rl.2 (mem_proj.1 hx).1, fun h' => h'.2 hx⟩, fun hx => by
      by_contra h'; exact hx.2 ⟨hx.1, h'⟩⟩

end Interp

/-! ### The class `L(Γ^∞, ℝ)` -/

variable (V) in
/-- **Definition 4.2** (`def:4.2`). The set `Γ^∞` of the universally Baire sets is `uBs V`, with the
elements given by `definition4_2`. For a generic extension `V[g]` of `V` the pair `(Γ^∞_g, ℝ_g)`
consists of `uBs` and `Rl` of the model `V[g]`. The class `LGam V` is `L(Γ^∞, ℝ)`. -/
def LGam [IsZF V] (x : V) : Prop := InL (opair (Rl V) (uBs V)) x

@[defn] protected theorem DP.lGam [IsZF V] {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => LGam V (f c) := by unfold LGam; prove_def

instance isZF_lGam [IsZF V] : IsZF (classSub (LGam V)) := isZF_inL _

/-- **Definition 4.2** (`def:4.2`). The set `Γ^∞` is the set of all `A ⊆ ℝ` that are universally Baire. -/
theorem definition4_2 [IsZF V] {A : V} : A ∈ uBs V ↔ A ⊆ Rl V ∧ IsUB A :=
  ⟨fun h => ⟨(mem_uBs.1 h).1, mem_uBs.1 h⟩, fun h => mem_uBs.2 h.2⟩

/-- The predicate `Sealed V` is the equality `Γ^∞ = P(ℝ) ∩ L(Γ^∞, ℝ)`. -/
theorem sealed_iff_eq [IsZF V] :
    Sealed V ↔ uBs V = sep (power (Rl V)) (LGam V) := by
  constructor
  · intro h
    exact ext fun A => by rw [mem_uBs, h A, mem_sep, mem_power, and_comm]; rfl
  · intro h A
    have h1 : A ∈ uBs V ↔ A ∈ sep (power (Rl V)) (LGam V) := by rw [← h]
    rw [← mem_uBs, h1, mem_sep, mem_power, and_comm]; rfl

/-! ### The embeddings `π_GH` -/

/-- The ordinal `Θ^{L(A, ℝ)}`: the supremum of the ordinals that are the image of `ℝ` under a function
in `L(A, ℝ)`. -/
noncomputable def ThtL [IsZF V] (A : V) : V := lst fun θ => ∀ α, IsOrd α →
  (∃ π, InL (opair A (Rl V)) π ∧ IsFunc π (Rl V) α ∧ ∀ β, β ∈ α → ∃ x, x ∈ Rl V ∧ app π x = β) →
    α ⊆ θ

@[defn] protected theorem DT.thtL [IsZF V] {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => ThtL (f c) := by unfold ThtL; prove_def

/-- The images of the reals in a transitive submodel with the same reals. -/
theorem ub_isImR_iff [IsZF V] {W : Type u} [L.Structure W] [IsZF W] (e : EndEmb W V)
    (hR : e (Rl W) = Rl V) {α : W} : IsImR α ↔ ∃ π : W, IsFunc (e π) (Rl V) (e α) ∧
      ∀ β, β ∈ e α → ∃ x, x ∈ Rl V ∧ app (e π) x = β := by
  refine exists_congr fun g => ?_
  rw [← hR, e.isFunc_iff, e.forall_mem]
  refine and_congr_right fun _ => forall_congr' fun β => imp_congr_right fun _ => ?_
  rw [e.exists_mem]
  exact exists_congr fun x => and_congr_right fun _ => by rw [← e.map_app, e.eq_iff]

/-- The ordinal `Θ^{L(A, ℝ)}` is the ordinal `Θ` in the sense of `L(A, ℝ)`. -/
theorem thtL_eq [IsZF V] (A : V) : ThtL A = (Tht (classSub (InL (opair A (Rl V)))) : V) := by
  let e := InL.emb (opair A (Rl V))
  have h1 : ∀ α, IsImR α ↔ ∃ π, InL (opair A (Rl V)) π ∧ IsFunc π (Rl V) (e α) ∧
      ∀ β, β ∈ e α → ∃ x, x ∈ Rl V ∧ app π x = β := fun α =>
    (ub_isImR_iff e (InL.coe_Rl A)).trans
      ⟨fun ⟨π, h⟩ => ⟨π, π.2, h⟩, fun ⟨π, hπ, h⟩ => ⟨⟨π, hπ⟩, h⟩⟩
  have h2 : ∀ θ, (∀ α, IsOrd α → IsImR α → α ⊆ θ) ↔ ∀ α, IsOrd α →
      (∃ π, InL (opair A (Rl V)) π ∧ IsFunc π (Rl V) α ∧
        ∀ β, β ∈ α → ∃ x, x ∈ Rl V ∧ app π x = β) → α ⊆ e θ := fun θ => by
    constructor
    · intro h α hα h3
      obtain ⟨α, rfl⟩ : ∃ α', e α' = α := InL.exists_ord _ hα
      exact e.subset_iff.2 (h α (e.isOrd_iff.1 hα) ((h1 α).2 h3))
    · exact fun h α hα h3 => e.subset_iff.1 (h _ (e.isOrd_iff.2 hα) ((h1 α).1 h3))
  refine (lst_eq_iff.2 ?_).symm
  change (IsOrd (e (Tht _)) ∧ _) ∨ _
  rcases lst_eq_iff.1 (rfl : Tht (classSub (InL (opair A (Rl V)))) = _) with ⟨h3, h4, h5⟩ | ⟨h3, h4⟩
  · exact .inl ⟨e.isOrd_iff.2 h3, (h2 _).1 h4, e.forall_mem.2 fun γ hγ h => h5 γ hγ ((h2 γ).2 h)⟩
  · refine .inr ⟨?_, by rw [h4]; exact e.map_empty⟩
    rintro β ⟨hβ, h5, h6⟩
    obtain ⟨β, rfl⟩ : ∃ β', e β' = β := InL.exists_ord _ hβ
    exact h3 β ⟨e.isOrd_iff.1 hβ, (h2 β).2 h5, fun γ hγ h => h6 (e γ) (e.mem_iff.2 hγ) ((h2 γ).1 h)⟩

variable (V) in
/-- **Definition 4.6(1), (2)** (`def:4.6`). The ordinal
`Θ_G = sup {Θ^{L(A, ℝ_G)} | A ∈ Γ^∞_G}`, for `V` in the role of `V[G]`. -/
noncomputable def ThtG [IsZF V] : V := bigU (uBs V) ThtL

variable (V) in
/-- **Definition 4.6(3), (4)** (`def:4.6`). The set
`L_{Θ_G}(Γ^∞_G, ℝ_G) = ⋃ {L_{Θ_G}(A, ℝ_G) | A ∈ Γ^∞_G}`, for `V` in the role of `V[G]`. -/
noncomputable def LTh [IsZF V] : V := bigU (uBs V) fun A => Lv (opair A (Rl V)) (ThtG V)

/-- The function `π : M → N` is an elementary embedding of `(M, ∈)` in `(N, ∈)` for the formulas of the
class `Φ`. -/
def IsFmlEmb [IsZF V] (Φ : ∀ {n : ℕ}, L.BoundedFormula Empty n → Prop) (π M N : V) : Prop :=
  IsFunc π M N ∧ ∀ {n : ℕ} (φ : L.BoundedFormula Empty n), Φ φ → ∀ c : Fin n → V,
    (∀ i, c i ∈ M) → (RC (· ∈ N) φ (fun i => app π (c i)) ↔ RC (· ∈ M) φ c)

section PiGH

variable {W : Type u} [L.Structure W]

/-- **Definition 4.6** (`def:4.6`). The function `π` is the embedding
`π_GH : L_{Θ_G}(Γ^∞_G, ℝ_G) → L_{Θ_H}(Γ^∞_H, ℝ_H)`: it is a `Σ₀`-embedding with `π(A) = A_H` for all
`A ∈ Γ^∞_G`. Here `V[G]` is `V`, `V[H]` is `W`, and `E` is the inclusion. -/
def IsPiGH [IsZF V] [IsZF W] (E : EndEmb V W) (π : W) : Prop :=
  IsFmlEmb IsDelta0 π (E (LTh V)) (LTh W) ∧ ∀ A, IsUB A → app π (E A) = interp E A

end PiGH

end Woodin2019
