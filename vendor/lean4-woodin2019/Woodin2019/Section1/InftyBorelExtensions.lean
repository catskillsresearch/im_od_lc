module

public import Woodin2019.Section1.InftyBorelProducts
public import Woodin2019.Section6.ChainConditionBasic
public import SetModel.SetTheory.LargeCardinals

/-!
# Extensions of inner models (Sections 1.2 and 1.6)

* `adjCls N X`: the class `N[X]`, or `N(X)`: the union of the classes `L(V_α ∩ N, X)`. It is the
  least transitive class that contains `N` and `X`, and the ordinals, and satisfies ZF. The notes
  write `HOD[A]`, `N[x]` and `N(ω^ω)`.
* `extCls N g` (Section 6): the class `N[g]` of the values of the names of `N`, for a filter `g`.
* `IsCompleteBA B R`: the set `B` with the order `R` is a complete Boolean algebra.
* `IsSymSys P R Γ F`: a symmetric system: a forcing notion `(P, R)`, a group `Γ` of automorphisms of
  it, and a normal filter `F` of subgroups of `Γ`.
* `actN π τ`: the action of the automorphism `π` on the name `τ`.
* `IsHSym P Γ F τ`: the name `τ` is hereditarily symmetric.
* `IsSymmExt N M`: the class `M` is a symmetric forcing extension of the inner model `N`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### The class `N[X]` -/

/-- The class `N[X]`, for an inner model `N` and a set `X`: the union of the classes
`L(V_α ∩ N, X)`, where `α` is an ordinal. -/
def adjCls (N : V → Prop) (X y : V) : Prop :=
  ∃ α, IsOrd α ∧ InL (opair (sep (Vs α) N) X) y

theorem InL.ib_opair {X x y : V} (hx : InL X x) (hy : InL X y) : InL X (opair x y) :=
  ((InL.emb X).map_opair ⟨x, hx⟩ ⟨y, hy⟩) ▸ Subtype.property _

section Adjoin

variable {N : V → Prop} {X y α β : V}

/-- The classes whose union is `N[X]` increase with `α`. -/
theorem ib_inL_mono (hN : IsInnerModel N) (hα : IsOrd α) (hβ : IsOrd β) (h : α ⊆ β)
    (hy : InL (opair (sep (Vs α) N) X) y) : InL (opair (sep (Vs β) N) X) y := by
  refine InL.trans (InL.ib_opair ?_ (inL_right _ _)) hy
  let e := InL.emb (opair (sep (Vs β) N) X)
  let b : classSub (InL (opair (sep (Vs β) N) X)) := ⟨sep (Vs β) N, inL_left _ _⟩
  let a : classSub (InL (opair (sep (Vs β) N) X)) := ⟨α, InL.ord _ hα⟩
  have h1 : e (sep b fun x => rk x ∈ a) = sep (Vs α) N := by
    rw [e.map_sep (P' := fun x => rk x ∈ α) fun w _ => by
      rw [← e.map_rk]; exact e.mem_iff (x := rk w) (y := a)]
    refine SetModel.ext fun x => ?_
    rw [mem_sep, mem_sep hN.definable]
    change x ∈ sep (Vs β) N ∧ _ ↔ _
    rw [mem_sep hN.definable, mem_Vs hα, mem_Vs hβ]
    exact ⟨fun h2 => ⟨h2.2, h2.1.2⟩, fun h2 => ⟨⟨h _ h2.1, h2.2⟩, h2.1⟩⟩
  exact h1 ▸ Subtype.property _

theorem adjCls_of_mem (hN : IsInnerModel N) (hy : N y) : adjCls N X y :=
  ⟨succ (rk y), (isOrd_rk y).succ, (inL_left _ _).mem
    ((mem_sep hN.definable).2 ⟨mem_Vs_succ_rk y, hy⟩)⟩

theorem adjCls_self (N : V → Prop) (X : V) : adjCls N X X := ⟨∅, isOrd_empty, inL_right _ _⟩

theorem adjCls.mem (h : adjCls N X y) {z : V} (hz : z ∈ y) : adjCls N X z :=
  let ⟨α, hα, h⟩ := h; ⟨α, hα, h.mem hz⟩

/-- **Minimality of `N[X]`**: a transitive class that contains `N`, `X` and the ordinals and
satisfies ZF contains `N[X]`. -/
theorem adjCls_least (hN : IsInnerModel N) {M : V → Prop} (hM : ∀ x y, M x → y ∈ x → M y)
    [IsZF (classSub M)] (hNM : ∀ x, N x → M x) (hX : M X) (hy : adjCls N X y) : M y := by
  obtain ⟨α, hα, hy⟩ := hy
  let e := classEmb hM
  have h1 : e (opair ⟨_, hNM _ (hN.Vs_mem hα)⟩ ⟨X, hX⟩) = opair (sep (Vs α) N) X :=
    e.map_opair _ _
  obtain ⟨z, rfl⟩ := InL.exists_of_emb e (fun β hβ => ⟨⟨β, hNM _ (hN.ord _ hβ)⟩, rfl⟩) ⟨_, h1⟩ hy
  exact z.property

/-- If `X` belongs to the generic extension `N[g]`, and `g` can be constructed from `X` and a set of
`N`, then `N[X] = N[g]`. -/
theorem adjCls_iff_extCls {P R g : V} (h : GenData N P R g) (hX : extCls N g X) (hα : IsOrd α)
    (hg : InL (opair (sep (Vs α) N) X) g) (y : V) : adjCls N X y ↔ extCls N g y := by
  have := h.inner.zfc
  have hM := h.isInnerModel
  have := hM.zfc
  constructor
  · exact adjCls_least h.inner hM.trans (fun x hx => h.extCls_of_mem hx) hX
  · rintro ⟨τ, hτ, rfl⟩
    have hγ : IsOrd (α ∪ succ (rk τ)) := hα.union (isOrd_rk τ).succ
    refine ⟨_, hγ, ?_⟩
    have h1 := ib_inL_mono h.inner hα hγ (fun _ hx => mem_union.2 (.inl hx)) hg
    have h2 : InL (opair (sep (Vs (α ∪ succ (rk τ))) N) X) τ := (inL_left _ _).mem
      ((mem_sep h.inner.definable).2
        ⟨(mem_Vs hγ).2 (mem_union.2 (.inr (mem_succ.2 (.inr rfl)))), hτ⟩)
    exact ((InL.emb _).map_ev ⟨g, h1⟩ ⟨τ, h2⟩) ▸ Subtype.property _

end Adjoin

/-! ### Closure of `N(Y)` -/

theorem adjCls.ib_opair {N : V → Prop} (hN : IsInnerModel N) {Y x y : V} (hx : adjCls N Y x)
    (hy : adjCls N Y y) : adjCls N Y (opair x y) := by
  obtain ⟨α, hα, hx⟩ := hx
  obtain ⟨β, hβ, hy⟩ := hy
  exact ⟨α ∪ β, hα.union hβ, InL.ib_opair
    (ib_inL_mono hN hα (hα.union hβ) (fun _ h => mem_union.2 (.inl h)) hx)
    (ib_inL_mono hN hβ (hα.union hβ) (fun _ h => mem_union.2 (.inr h)) hy)⟩

/-- The class `N(Y)` is closed under the absolute functions. -/
theorem adjCls.ib_apply {N : V → Prop} {Y c : V} {f : ∀ A : ZModel.{u}, A → A}
    (hf : ∀ (B C : ZModel.{u}) (e : EndEmb B C) (x : B), e (f B x) = f C (e x))
    (hc : adjCls N Y c) : adjCls N Y (f ⟨V⟩ c) := by
  obtain ⟨α, hα, h⟩ := hc
  exact ⟨α, hα, hf ⟨classSub (InL (opair (sep (Vs α) N) Y))⟩ ⟨V⟩ (InL.emb _) ⟨c, h⟩ ▸
    Subtype.property _⟩

/-! ### Complete Boolean algebras -/

/-- The element `s` of the partial order `(B, R)` is the least upper bound of the set `X ⊆ B`. -/
def IsLubB (B R X s : V) : Prop :=
  s ∈ B ∧ (∀ b, b ∈ X → Le B R b s) ∧ ∀ t, t ∈ B → (∀ b, b ∈ X → Le B R b t) → Le B R s t

/-- The elements `b` and `c` of the partial order `(B, R)` are complements: only a least element
lies below both, and only a greatest element lies above both. -/
def IsComplB (B R b c : V) : Prop := b ∈ B ∧ c ∈ B ∧
  (∀ e, Le B R e b → Le B R e c → ∀ d, d ∈ B → Le B R e d) ∧
    ∀ e, Le B R b e → Le B R c e → ∀ d, d ∈ B → Le B R d e

/-- The set `B` with the relation `R` is a **complete Boolean algebra**: `R` is a partial order of
`B`, which has two different elements, every subset of `B` has a least upper bound, every element
has a complement, and the distributive law holds: if `s` is the least upper bound of `b` and `c`, if
`d ≤ a` and `d ≤ s`, and if `e` is an upper bound of the elements below `a` and `b` and of the
elements below `a` and `c`, then `d ≤ e`. -/
def IsCompleteBA (B R : V) : Prop :=
  IsPoset B R ∧ (∀ b c, Le B R b c → Le B R c b → b = c) ∧ (∃ b c, b ∈ B ∧ c ∈ B ∧ b ≠ c) ∧
  (∀ X, X ⊆ B → ∃ s, IsLubB B R X s) ∧ (∀ b, b ∈ B → ∃ c, IsComplB B R b c) ∧
  ∀ a b c s d e, a ∈ B → e ∈ B → IsLubB B R (upair b c) s → Le B R d a → Le B R d s →
    (∀ z, Le B R z a → Le B R z b → Le B R z e) → (∀ z, Le B R z a → Le B R z c → Le B R z e) →
      Le B R d e

/-- The subset `G` of the Boolean algebra `(B, R)` is an **`N`-generic ultrafilter**: it is a filter
on the set `P` of the elements that are not least, it contains an element of each pair of
complements, and it meets every dense subset of `P` that belongs to the class `N`. -/
def IsGenUltra (N : V → Prop) (B R G : V) : Prop :=
  IsGenericOver N (sep B fun b => ∃ c, c ∈ B ∧ ¬ Le B R b c) R G ∧
    ∀ b c, IsComplB B R b c → b ∈ G ∨ c ∈ G

/-- **A criterion for complete Boolean algebras.** The elements `b ∈ B` have values `A b`, which are
different subsets of `S ≠ ∅`, the order is the inclusion of the values, and the values are closed
under complements in `S` and under the unions given by the subsets of `B`. -/
theorem isCompleteBA_of_val {Ω : Type*} {B R : V} {S : Set Ω} (A : V → Set Ω) (hS : S.Nonempty)
    (hR : ∀ b c, b ∈ B → c ∈ B → (opair b c ∈ R ↔ A b ⊆ A c))
    (hinj : ∀ b c, b ∈ B → c ∈ B → A b = A c → b = c) (hAS : ∀ b, b ∈ B → A b ⊆ S)
    (hsup : ∀ X, X ⊆ B → ∃ s, s ∈ B ∧ A s = {x | ∃ b, b ∈ X ∧ x ∈ A b})
    (hcompl : ∀ b, b ∈ B → ∃ c, c ∈ B ∧ A c = S \ A b) : IsCompleteBA B R := by
  have hle : ∀ b c, Le B R b c ↔ b ∈ B ∧ c ∈ B ∧ A b ⊆ A c := fun b c =>
    ⟨fun h => ⟨h.1, h.2.1, (hR b c h.1 h.2.1).1 h.2.2⟩,
      fun h => ⟨h.1, h.2.1, (hR b c h.1 h.2.1).2 h.2.2⟩⟩
  obtain ⟨o, ho, ho'⟩ := hsup ∅ fun _ h => (notMem_empty _ h).elim
  have ho'' : A o = ∅ := by rw [ho']; ext x; simp
  -- the least upper bound is the union
  have hlub : ∀ X s, X ⊆ B → IsLubB B R X s → A s = {x | ∃ b, b ∈ X ∧ x ∈ A b} := by
    rintro X s hX ⟨h1, h2, h3⟩
    obtain ⟨t, ht, ht'⟩ := hsup X hX
    refine Set.Subset.antisymm ?_ ?_
    · rw [← ht']
      refine ((hle _ _).1 (h3 t ht fun b hb => (hle _ _).2 ⟨hX b hb, ht, ?_⟩)).2.2
      rw [ht']; exact fun x hx => ⟨b, hb, hx⟩
    · rintro x ⟨b, hb, hx⟩; exact ((hle _ _).1 (h2 b hb)).2.2 hx
  -- intersections
  have hinter : ∀ a b, a ∈ B → b ∈ B → ∃ c, c ∈ B ∧ A c = A a ∩ A b := fun a b ha hb => by
    obtain ⟨a', ha', h1⟩ := hcompl a ha
    obtain ⟨b', hb', h2⟩ := hcompl b hb
    obtain ⟨c, hc, h3⟩ := hsup (upair a' b') fun z hz => by
      rcases mem_upair.1 hz with rfl | rfl <;> assumption
    obtain ⟨d, hd, h4⟩ := hcompl c hc
    refine ⟨d, hd, ?_⟩
    rw [h4, h3]
    ext x
    have h5 := @hAS a ha x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_upair, Set.mem_inter_iff, exists_eq_or_imp,
      exists_eq_left, h1, h2]
    tauto
  refine ⟨⟨⟨o, ho⟩, fun p hp => (hle _ _).2 ⟨hp, hp, subset_rfl⟩, fun p q r h1 h2 => ?_⟩,
    fun b c h1 h2 => ?_, ?_, fun X hX => ?_, fun b hb => ?_, ?_⟩
  · have h1 := (hle _ _).1 h1
    have h2 := (hle _ _).1 h2
    exact (hle _ _).2 ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩
  · have h1 := (hle _ _).1 h1
    exact hinj b c h1.1 h1.2.1 (h1.2.2.antisymm ((hle _ _).1 h2).2.2)
  · obtain ⟨c, hc, h1⟩ := hcompl o ho
    refine ⟨o, c, ho, hc, fun h => ?_⟩
    rw [← h, ho'', Set.sdiff_empty] at h1
    exact hS.ne_empty h1.symm
  · obtain ⟨s, hs, h1⟩ := hsup X hX
    refine ⟨s, hs, fun b hb => (hle _ _).2 ⟨hX b hb, hs, ?_⟩, fun t ht h2 =>
      (hle _ _).2 ⟨hs, ht, ?_⟩⟩
    · rw [h1]; exact fun x hx => ⟨b, hb, hx⟩
    · rw [h1]; rintro x ⟨b, hb, hx⟩; exact ((hle _ _).1 (h2 b hb)).2.2 hx
  · obtain ⟨c, hc, h1⟩ := hcompl b hb
    refine ⟨c, hb, hc, fun e h2 h3 d hd => ?_, fun e h2 h3 d hd => ?_⟩
    · have h2 := (hle _ _).1 h2
      refine (hle _ _).2 ⟨h2.1, hd, fun x hx => ?_⟩
      have h4 := ((hle _ _).1 h3).2.2 hx
      rw [h1] at h4
      exact (h4.2 (h2.2.2 hx)).elim
    · have h2 := (hle _ _).1 h2
      refine (hle _ _).2 ⟨hd, h2.2.1, fun x hx => ?_⟩
      by_cases h4 : x ∈ A b
      · exact h2.2.2 h4
      · exact ((hle _ _).1 h3).2.2 (h1 ▸ ⟨hAS d hd hx, h4⟩)
  · intro a b c s d e ha he hs h1 h2 h3 h4
    by_cases hbc : b ∈ B ∧ c ∈ B
    · have h5 := hlub _ s (fun z hz => by
        rcases mem_upair.1 hz with rfl | rfl; exacts [hbc.1, hbc.2]) hs
      have h1 := (hle _ _).1 h1
      refine (hle _ _).2 ⟨h1.1, he, fun x hx => ?_⟩
      have h6 := ((hle _ _).1 h2).2.2 hx
      rw [h5] at h6
      obtain ⟨z, hz, h7⟩ := h6
      rcases mem_upair.1 hz with rfl | rfl
      · obtain ⟨m, hm, hm'⟩ := hinter a z ha hbc.1
        have h8 := h3 m ((hle _ _).2 ⟨hm, ha, hm' ▸ Set.inter_subset_left⟩)
          ((hle _ _).2 ⟨hm, hbc.1, hm' ▸ Set.inter_subset_right⟩)
        exact ((hle _ _).1 h8).2.2 (hm' ▸ ⟨h1.2.2 hx, h7⟩)
      · obtain ⟨m, hm, hm'⟩ := hinter a z ha hbc.2
        have h8 := h4 m ((hle _ _).2 ⟨hm, ha, hm' ▸ Set.inter_subset_left⟩)
          ((hle _ _).2 ⟨hm, hbc.2, hm' ▸ Set.inter_subset_right⟩)
        exact ((hle _ _).1 h8).2.2 (hm' ▸ ⟨h1.2.2 hx, h7⟩)
    · exact (hbc ⟨(hs.2.1 b (by simp)).1, (hs.2.1 c (by simp)).1⟩).elim

/-! ### Symmetric systems -/

/-- The identity function on `P`. -/
noncomputable def idF (P : V) : V := lam P fun p => p

/-- The function `π` is an automorphism of the forcing notion `(P, R)`. -/
def IsAutP (P R π : V) : Prop :=
  IsInj π P P ∧ (∀ q, q ∈ P → ∃ p, p ∈ P ∧ app π p = q) ∧
    ∀ p q, p ∈ P → q ∈ P → (Le P R p q ↔ Le P R (app π p) (app π q))

/-- The set `Γ` is a group of automorphisms of the forcing notion `(P, R)`. The composition of `π`
and `σ` is `cmp π σ`. -/
def IsAutGrp (P R Γ : V) : Prop :=
  (∀ π, π ∈ Γ → IsAutP P R π) ∧ idF P ∈ Γ ∧ (∀ π σ, π ∈ Γ → σ ∈ Γ → cmp π σ ∈ Γ) ∧
    ∀ π, π ∈ Γ → ∃ σ, σ ∈ Γ ∧ cmp π σ = idF P ∧ cmp σ π = idF P

/-- The conjugate `π K π⁻¹` in the group `Γ`: the set of the `σ ∈ Γ` with `σ π = π k` for some
`k ∈ K`. -/
noncomputable def cnj (Γ K π : V) : V := sep Γ fun σ => ∃ k, k ∈ K ∧ cmp σ π = cmp π k

/-- A **symmetric system**: `(P, R)` is a forcing notion, `Γ` is a group of automorphisms of
`(P, R)`, and `F` is a normal filter of subgroups of `Γ`. -/
def IsSymSys (P R Γ F : V) : Prop :=
  IsPoset P R ∧ IsAutGrp P R Γ ∧ Γ ∈ F ∧ (∀ K, K ∈ F → K ⊆ Γ ∧ IsAutGrp P R K) ∧
  (∀ K H, K ∈ F → K ⊆ H → H ⊆ Γ → IsAutGrp P R H → H ∈ F) ∧
  (∀ K H, K ∈ F → H ∈ F → K ∩ H ∈ F) ∧ ∀ K π, K ∈ F → π ∈ Γ → cnj Γ K π ∈ F

open Classical in
/-- One step of the action of `π` on a name, from its values on the transitive closure. -/
noncomputable def actStep (π t h : V) : V :=
  if t = nm (psnd t) then
    nm (repl (sep (psnd t) fun z => ∃ c s, z = opair c s ∧ s ∈ dom π) fun z =>
      opair (app h (pfst z)) (app π (psnd z)))
  else t

/-- The action of the automorphism `π` on the name `t`: the names `x̌` are fixed, and the name with
the elements `c` under the conditions `s` is sent to the name with the elements `π(c)` under the
conditions `π(s)`. -/
noncomputable def actN (π t : V) : V := recT (actStep π) t

/-- The name `τ` is **hereditarily symmetric**: it belongs to a set `T` of names that contains all
possible elements of its members, and for all `b ∈ T` the group of the `π ∈ Γ` with `π(b) = b`
belongs to the filter `F`. -/
def IsHSym (P Γ F τ : V) : Prop :=
  ∃ T, τ ∈ T ∧ NClosed P T ∧ ∀ b, b ∈ T → sep Γ (fun π => actN π b = b) ∈ F

section Def

open Classical

variable {f g h k l : (Fin n → V) → V}

@[defn] protected theorem DP.isLubB (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => IsLubB (f c) (g c) (h c) (k c) := by unfold Woodin2019.IsLubB; prove_def

@[defn] protected theorem DP.isComplB (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => IsComplB (f c) (g c) (h c) (k c) := by unfold Woodin2019.IsComplB; prove_def

@[defn] protected theorem DP.isCompleteBA (hf : DT f) (hg : DT g) :
    DP fun c => IsCompleteBA (f c) (g c) := by unfold Woodin2019.IsCompleteBA; prove_def

@[defn] protected theorem DT.idF (hf : DT f) : DT fun c => idF (f c) := by
  unfold Woodin2019.idF; prove_def

@[defn] protected theorem DP.isAutP (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsAutP (f c) (g c) (h c) := by unfold Woodin2019.IsAutP; prove_def

@[defn] protected theorem DP.isAutGrp (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsAutGrp (f c) (g c) (h c) := by unfold Woodin2019.IsAutGrp; prove_def

@[defn] protected theorem DT.cnj (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => cnj (f c) (g c) (h c) := by unfold Woodin2019.cnj; prove_def

@[defn] protected theorem DP.isSymSys (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => IsSymSys (f c) (g c) (h c) (k c) := by unfold Woodin2019.IsSymSys; prove_def

@[defn] protected theorem DT.actStep (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => actStep (f c) (g c) (h c) := by
  unfold Woodin2019.actStep
  exact DT.ite (by prove_def) (by prove_def) (by prove_def)

@[defn] protected theorem DT.actN (hf : DT f) (hg : DT g) : DT fun c => actN (f c) (g c) := by
  unfold Woodin2019.actN; prove_def

@[defn] protected theorem DP.isHSym (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => IsHSym (f c) (g c) (h c) (k c) := by
  unfold Woodin2019.IsHSym NClosed; prove_def

end Def

/-- The class `M` is a **symmetric forcing extension** of the inner model `N`: there are a symmetric
system `(P, R, Γ, F)` in `N` and an `N`-generic filter `H` on `(P, R)` such that `M` is the class of
the values of the hereditarily symmetric names. The filter `H` need not belong to `V`. So the
generic extension `H.Ext` is built from the names of the structure `(N, ∈)`, and the last clause is
expressed by an isomorphism `j` of `(M, ∈)` with the class of these values in `H.Ext` that is the
identity on `N`: it sends `x ∈ N` to the value of the name `x̌`. -/
def IsSymmExt (N M : V → Prop) [IsZF (classSub N)] : Prop :=
  ∃ (ℙ : ForcingNotion (classSub N)) (Γ F : classSub N), IsSymSys ℙ.P ℙ.R Γ F ∧
    ∃ (H : Generic ℙ) (j : classSub M → H.Ext), (∀ x y, j x ∈ j y ↔ x ∈ y) ∧
      (∀ z, (∃ x, j x = z) ↔ ∃ τ, IsHSym ℙ.P Γ F τ ∧ z = H.val τ) ∧
        ∀ x (hx : N x), ∃ hx' : M x, j ⟨x, hx'⟩ = H.val (chk ⟨x, hx⟩)

end Woodin2019
