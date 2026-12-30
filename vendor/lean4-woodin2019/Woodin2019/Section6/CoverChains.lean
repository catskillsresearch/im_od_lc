module

public import Woodin2019.Section6.ElementaryCovers

/-!
# The chain of elementary substructures in the proof of Lemma 6.12

Let `N` be an inner model with the `δ`-cover and the `δ`-approximation property. The proof of Lemma 6.12
compares `N` with an inner model `N₀`, and Theorem 6.15 applies the same argument to a transitive set
in place of `N₀`. This file has the argument for a class `P` with the closure properties that it uses.

* `IsChainClass P δ λ`: these closure properties.
* `IsCoverChain N P δ λ α X T S R`: the sequences `⟨τ_η⟩`, `⟨τ_η^N⟩` and `⟨τ_η^P⟩` satisfy the clauses (2.1)
  to (2.6) of the notes.
* `IsChainClass.exists_chain`: such sequences exist.
* `IsChainClass.mem_of_initial_segments`: if `X ∈ P` is a subset of the limit ordinal `α` and `X ∩ β ∈ N`
  for all `β < α`, then `X ∈ N`.
* `IsChainClass.mem_of_subset`: the claim (1.1) of the notes, by induction on `α`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The closure properties of the class `P` that the proof of Lemma 6.12 uses, for the regular cardinal `δ`
and the cardinal `λ`. The class `P` stands for the inner model `N₀` of the notes. The small subsets of
`P ∩ H(λ)` have covers in `P` that are elementary substructures of `P ∩ H(λ)`. -/
structure IsChainClass (P : V → Prop) (δ l : V) : Prop where
  definable : DP fun c : Fin 1 → V => P (c 0)
  trans : ∀ x y, P x → y ∈ x → P y
  inter : ∀ X β, P X → P β → P (X ∩ β)
  collapse : ∀ t x, P t → x ∈ t → P (col t x)
  cover : ∀ x, x ⊆ sep (Hc l) P → SizeLt x δ →
    ∃ τ, x ⊆ τ ∧ P τ ∧ SizeLt τ δ ∧ IsElemSub τ (sep (Hc l) P)
  chain : ∀ T, IsFn T δ → (∀ ξ, ξ ∈ δ → P (app T ξ) ∧ SizeLt (app T ξ) δ) →
    (∀ ξ η, η ∈ δ → ξ ∈ η → app T ξ ⊆ app T η) → P (bigU δ (app T))

/-- **The clauses (2.1) to (2.6) in the proof of Lemma 6.12.** The sequence `T = ⟨τ_η : η < δ⟩` is an increasing
sequence of elementary substructures of the structure `(H(λ), N ∩ H(λ), P ∩ H(λ))`, and
`S = ⟨τ_η^N : η < δ⟩` and `R = ⟨τ_η^P : η < δ⟩` are the sequences of the covers. The class `P` stands for the
inner model `N₀` of the notes. The covers have size less than `δ`. -/
structure IsCoverChain (N P : V → Prop) (δ l α X T S R : V) : Prop where
  elem : ∀ η, η ∈ δ → IsElemSubP (app T η) (Hc l) (twoPred (sep (Hc l) N) (sep (Hc l) P))
  mono : ∀ ξ η, η ∈ δ → ξ ∈ η → app T ξ ⊆ app T η
  /-- Clause (2.1). -/
  mem_zero : X ∈ app T ∅ ∧ ∀ β, β ∈ α → ∃ ξ, ξ ∈ app T ∅ ∩ α ∧ β ∈ ξ
  /-- Clause (2.2). -/
  small : ∀ η, η ∈ δ → SizeLt (app T η) δ
  /-- Clause (2.3). -/
  cover_right : ∀ η, η ∈ δ → P (app R η) ∧ SizeLt (app R η) δ ∧ IsElemSub (app R η) (sep (Hc l) P)
  /-- Clause (2.4). -/
  cover_left : ∀ η, η ∈ δ → N (app S η) ∧ SizeLt (app S η) δ ∧ IsElemSub (app S η) (sep (Hc l) N)
  /-- Clause (2.5). -/
  right : ∀ η, η ∈ δ → app T η ∩ sep (Hc l) P ⊆ app R η ∧ app R η ⊆ app T (succ η)
  /-- Clause (2.6). -/
  left : ∀ η, η ∈ δ → app T η ∩ sep (Hc l) N ⊆ app S η ∧ app S η ⊆ app T (succ η)

/-- The inverse `π` of the transitive collapse of `t`: the element `y` of the extensional set `t` with
`col t y = z`. -/
noncomputable def uncol (t z : V) : V := sUnion (sep t fun y => col t y = z)

@[defn] protected theorem DT.uncol {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => uncol (f c) (g c) := by unfold Woodin2019.uncol; prove_def

theorem uncol_col {t y : V} (ht : IsExt t) (hy : y ∈ t) : uncol t (col t y) = y := by
  refine SetModel.ext fun z => ?_
  rw [uncol, mem_sUnion]
  constructor
  · rintro ⟨y', h1, h2⟩
    obtain ⟨h3, h4⟩ := (mem_sep).1 h1
    exact ht.col_inj h3 hy h4 ▸ h2
  · exact fun h => ⟨y, (mem_sep).2 ⟨hy, rfl⟩, h⟩

/-- The collapse of a set `m` agrees on the subsets of a transitive set `K` with the collapse of
`m ∩ K`. -/
theorem col_eq_of_inter {m t K x : V} (hK : IsTrans K) (h : ∀ z, z ∈ t ↔ z ∈ m ∧ z ∈ K) (hx : x ⊆ K) :
    col m x = col t x := by
  refine SetModel.ext fun z => ?_
  rw [mem_col, mem_col]
  have h1 : ∀ y, y ∈ x → y ∈ m → col m y = col t y := fun y hy hym =>
    col_congr (T := K) (fun a ha _ b hb _ => hK a ha b hb) (fun b hb => by rw [h]; simp [hb])
      (fun a ha _ b hb _ => hK a ha b hb) (hx y hy) hym
  constructor
  · rintro ⟨y, h2, h3, rfl⟩
    exact ⟨y, h2, (h y).2 ⟨h3, hx y h2⟩, h1 y h2 h3⟩
  · rintro ⟨y, h2, h3, rfl⟩
    exact ⟨y, h2, ((h y).1 h3).1, (h1 y h2 ((h y).1 h3).1).symm⟩

end Defs

variable {V : Type u} [L.Structure V] [IsZFC V] {N P : V → Prop} {δ l : V}

/-- An inner model contains the collapse of its set `x` by its set `t`. -/
theorem _root_.Woodin2019.IsInnerModel.col_mem (hN : IsInnerModel N) {t x : V} (ht : N t) (hx : N x) :
    N (col t x) := by
  have := hN.zfc
  exact (hN.emb.map_col ⟨t, ht⟩ ⟨x, hx⟩) ▸ Subtype.property _

/-- An inner model contains the union of the sets `π(Y ∩ ξ)` for `ξ < γ`, where `π` is the inverse of the
transitive collapse of its set `t`. -/
theorem _root_.Woodin2019.IsInnerModel.bigU_uncol_mem (hN : IsInnerModel N) {t γ Y : V} (ht : N t)
    (hγ : N γ) (hY : N Y) : N (bigU γ fun ξ => uncol t (Y ∩ ξ)) := by
  have := hN.zfc
  let t' : classSub N := ⟨t, ht⟩
  let Y' : classSub N := ⟨Y, hY⟩
  have h1 : ∀ z : classSub N, hN.emb (uncol t' z) = uncol t z := fun z => by
    unfold uncol
    rw [hN.emb.map_sUnion, hN.emb.map_sep (P' := fun y => col t y = z) fun w _ => ?_]
    · rfl
    · rw [← hN.emb.inj.eq_iff, hN.emb.map_col]; rfl
  exact (hN.emb.map_bigU (x := ⟨γ, hγ⟩) (F := fun ξ => uncol t' (Y' ∩ ξ)) (F' := fun ξ => uncol t (Y ∩ ξ))
    (fun w _ => by rw [h1]; exact congrArg _ (hN.emb.map_inter Y' w)) (by prove_def) (by prove_def)) ▸
      Subtype.property _

namespace IsChainClass

/-- **The chain in the proof of Lemma 6.12.** Let `X ∈ H(λ)`, and let `σ` be a cofinal subset of `α ∈ H(λ)`
of size less than `δ`. Then there are sequences that satisfy the clauses (2.1) to (2.6). -/
theorem exists_chain (hP : IsChainClass P δ l) (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ)
    (hc : HasCover N δ) (hl : IsCard l) (hδl : δ ∈ l) {α X σ : V} (hα : α ∈ Hc l) (hX : X ∈ Hc l)
    (hσα : σ ⊆ α) (hσδ : SizeLt σ δ) (hσ : ∀ β, β ∈ α → ∃ ξ, ξ ∈ σ ∧ β ∈ ξ) :
    ∃ T S R, IsFn R δ ∧ IsCoverChain N P δ l α X T S R := by
  have hS := hδ.smallCard hω
  have hδO : IsOrd δ := hδ.1.1
  have hωl : omega ∈ l := hl.1.trans hω hδl
  have hNd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  have hPd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => P (f c) := fun hf =>
    hP.definable.comp₁ hf
  let H := Hc l
  let A := sep H N
  let B := sep H P
  have hA : A ⊆ H := fun x hx => ((mem_sep hN.definable).1 hx).1
  have hB : B ⊆ H := fun x hx => ((mem_sep hP.definable).1 hx).1
  have h0 : (∅ : V) ∈ H := mem_Hc_of_subset_ord hl hωl hωl fun z hz => (notMem_empty _ hz).elim
  -- the elementary substructures, and the covers in `N` and in `P`
  obtain ⟨J, -, hJ⟩ := exists_fn (R := fun x τ => x ⊆ τ ∧ SizeLt τ δ ∧ IsElemSubP τ H (twoPred A B))
    (sep (power H) fun x => SizeLt x δ) fun x hx => by
      obtain ⟨h1, h2⟩ := (mem_sep).1 hx
      exact exists_isElemSubP hS h0 (twoPred_subset_Hc hl hωl hA hB) (mem_power.1 h1) h2
  obtain ⟨D, -, hD⟩ := exists_fn (R := fun x τ => x ⊆ τ ∧ N τ ∧ SizeLt τ δ ∧ IsElemSub τ A)
    (sep (power A) fun x => SizeLt x δ) fun x hx => by
      obtain ⟨h1, h2⟩ := (mem_sep).1 hx
      exact exists_elementary_cover hN hδ hω hc hl (mem_power.1 h1) h2
  obtain ⟨E, -, hE⟩ := exists_fn (R := fun x τ => x ⊆ τ ∧ P τ ∧ SizeLt τ δ ∧ IsElemSub τ B)
    (sep (power B) fun x => SizeLt x δ) fun x hx => by
      obtain ⟨h1, h2⟩ := (mem_sep).1 hx
      exact hP.cover x (mem_power.1 h1) h2
  have hDx : ∀ x, SizeLt x δ → x ∩ A ⊆ app D (x ∩ A) ∧ N (app D (x ∩ A)) ∧ SizeLt (app D (x ∩ A)) δ ∧
      IsElemSub (app D (x ∩ A)) A := fun x hx => hD _ ((mem_sep).2
        ⟨mem_power.2 fun y hy => (mem_inter.1 hy).2, SmallCard.subset (fun y hy => (mem_inter.1 hy).1) hx⟩)
  have hEx : ∀ x, SizeLt x δ → x ∩ B ⊆ app E (x ∩ B) ∧ P (app E (x ∩ B)) ∧ SizeLt (app E (x ∩ B)) δ ∧
      IsElemSub (app E (x ∩ B)) B := fun x hx => hE _ ((mem_sep).2
        ⟨mem_power.2 fun y hy => (mem_inter.1 hy).2, SmallCard.subset (fun y hy => (mem_inter.1 hy).1) hx⟩)
  -- the recursion
  let G : V → V := fun x => x ∪ (app D (x ∩ A) ∪ app E (x ∩ B))
  have hG : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => G (f c) := fun {m f} hf => by
    change DT fun c : Fin m → V => f c ∪ (app D (f c ∩ A) ∪ app E (f c ∩ B)); prove_def
  let T : V → V := recV fun α f => app J ((σ ∪ upair X X) ∪ bigU α fun β => G (app f β))
  have hTd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => T (f c) := fun hf => by
    change DT fun c => recV _ _; prove_def
  have hT : ∀ α, T α = app J ((σ ∪ upair X X) ∪ bigU α fun β => G (T β)) := fun α => by
    change recV _ α = _
    rw [recV_eq]
    congr 2
    exact bigU_congr fun β hβ => by rw [app_lam hβ]
  have hσH : σ ∪ upair X X ⊆ H := fun x hx => by
    rcases mem_union.1 hx with hx | hx
    · exact isTrans_Hc hl α hα x (hσα x hx)
    · rw [mem_upair, or_self] at hx
      exact hx ▸ hX
  have key : ∀ α, IsOrd α → α ∈ δ → (σ ∪ upair X X) ∪ bigU α (fun β => G (T β)) ⊆ T α ∧
      SizeLt (T α) δ ∧ IsElemSubP (T α) H (twoPred A B) := by
    intro α hα
    refine IsOrd.induction (P := fun α => α ∈ δ → (σ ∪ upair X X) ∪ bigU α (fun β => G (T β)) ⊆ T α ∧
      SizeLt (T α) δ ∧ IsElemSubP (T α) H (twoPred A B)) (fun α hα ih hαδ => ?_) hα
    have ih' := fun β hβ => (ih β hβ (hδO.trans hβ hαδ)).2
    have h1 := hJ ((σ ∪ upair X X) ∪ bigU α fun β => G (T β)) ((mem_sep).2 ⟨mem_power.2 fun x hx => ?_,
      hS.union (hS.union hσδ (hS.singleton X)) (hS.bigU ⟨α, hαδ, .refl α⟩ (hG (hTd (.var 0)))
        fun β hβ => hS.union (ih' β hβ).1 (hS.union (hDx _ (ih' β hβ).1).2.2.1
          (hEx _ (ih' β hβ).1).2.2.1))⟩)
    · rwa [← hT α] at h1
    · rcases mem_union.1 hx with hx | hx
      · exact hσH x hx
      · obtain ⟨β, hβ, hx⟩ := (mem_bigU).1 hx
        rcases mem_union.1 hx with hx | hx
        · exact (ih' β hβ).2.1 x hx
        · rcases mem_union.1 hx with hx | hx
          · exact hA x ((hDx _ (ih' β hβ).1).2.2.2.1 x hx)
          · exact hB x ((hEx _ (ih' β hβ).1).2.2.2.1 x hx)
  replace key := fun α hα => key α (hδO.mem hα) hα
  have hstep : ∀ ξ η, η ∈ δ → ξ ∈ η → G (T ξ) ⊆ T η := fun ξ η hη hξ x hx =>
    (key η hη).1 x (mem_union.2 (.inr ((mem_bigU).2 ⟨ξ, hξ, hx⟩)))
  have hs : ∀ η, η ∈ δ → succ η ∈ δ := fun η hη => hδ.1.2.2 η hη
  have h00 : (∅ : V) ∈ δ := hδO.trans empty_mem_omega hω
  have hsub : ∀ x, x ∈ σ ∪ upair X X → x ∈ T ∅ := fun x hx => (key _ h00).1 x (mem_union.2 (.inl hx))
  refine ⟨lam δ T, lam δ fun η => app D (T η ∩ A), lam δ fun η => app E (T η ∩ B), isFn_lam δ, ?_⟩
  exact {
    elem := fun η hη => by rw [app_lam hη]; exact (key η hη).2.2
    mono := fun ξ η hη hξ x hx => by
      rw [app_lam (hδO.trans hξ hη)] at hx
      rw [app_lam hη]
      exact hstep ξ η hη hξ x (mem_union.2 (.inl hx))
    mem_zero := by
      rw [app_lam h00]
      refine ⟨hsub X (mem_union.2 (.inr (mem_upair.2 (.inl rfl)))), fun β hβ => ?_⟩
      obtain ⟨ξ, hξ, h1⟩ := hσ β hβ
      exact ⟨ξ, mem_inter.2 ⟨hsub ξ (mem_union.2 (.inl hξ)), hσα ξ hξ⟩, h1⟩
    small := fun η hη => by rw [app_lam hη]; exact (key η hη).2.1
    cover_right := fun η hη => by rw [app_lam hη]; exact (hEx _ (key η hη).2.1).2
    cover_left := fun η hη => by
      rw [app_lam hη]
      exact (hDx _ (key η hη).2.1).2
    right := fun η hη => by
      rw [app_lam hη, app_lam hη, app_lam (hs η hη)]
      exact ⟨(hEx _ (key η hη).2.1).1, fun x hx => hstep η _ (hs η hη) (mem_succ.2 (.inr rfl)) x
        (mem_union.2 (.inr (mem_union.2 (.inr hx))))⟩
    left := fun η hη => by
      rw [app_lam hη, app_lam hη, app_lam (hs η hη)]
      exact ⟨(hDx _ (key η hη).2.1).1, fun x hx => hstep η _ (hs η hη) (mem_succ.2 (.inr rfl)) x
        (mem_union.2 (.inr (mem_union.2 (.inl hx))))⟩ }

/-- Two elements of the union of an increasing sequence belong to one of the sets. -/
theorem _root_.Woodin2019.exists_mem_app_of_mono (hδ : IsOrd δ) {T x y : V}
    (hT : ∀ ξ η, η ∈ δ → ξ ∈ η → app T ξ ⊆ app T η) (hx : x ∈ bigU δ (app T)) (hy : y ∈ bigU δ (app T)) :
    ∃ η, η ∈ δ ∧ x ∈ app T η ∧ y ∈ app T η := by
  obtain ⟨ξ, hξ, hx⟩ := (mem_bigU).1 hx
  obtain ⟨η, hη, hy⟩ := (mem_bigU).1 hy
  rcases (hδ.mem hξ).trichotomy (hδ.mem hη) with h | rfl | h
  exacts [⟨η, hη, hT ξ η hη h x hx, hy⟩, ⟨ξ, hξ, hx, hy⟩, ⟨ξ, hξ, hx, hT η ξ hξ h y hy⟩]

/-- The sequences of the covers are increasing. -/
theorem _root_.Woodin2019.IsCoverChain.mono_cover {α X T S R : V} (h : IsCoverChain N P δ l α X T S R)
    (hδ : IsReg δ) {ξ η : V} (hη : η ∈ δ) (hξ : ξ ∈ η) :
    app S ξ ⊆ app S η ∧ app R ξ ⊆ app R η := by
  have hηO := hδ.1.1.mem hη
  have hξδ := hδ.1.1.trans hξ hη
  have h1 : app T (succ ξ) ⊆ app T η := by
    rcases (hηO.mem hξ).succ.mem_or_subset hηO with h1 | h1
    · exact h.mono _ η hη h1
    · refine (Subset.antisymm h1 fun z hz => ?_ : η = succ ξ) ▸ Subset.refl _
      exact (mem_succ.1 hz).elim (fun hz => hηO.trans hz hξ) fun hz => hz ▸ hξ
  exact ⟨fun x hx => (h.left η hη).1 x (mem_inter.2 ⟨h1 x ((h.left ξ hξδ).2 x hx),
      (h.cover_left ξ hξδ).2.2.1 x hx⟩),
    fun x hx => (h.right η hη).1 x (mem_inter.2 ⟨h1 x ((h.right ξ hξδ).2 x hx),
      (h.cover_right ξ hξδ).2.2.1 x hx⟩)⟩

/-- The unions of the sequences of covers are the traces of the union of the sequence `⟨τ_η⟩`. -/
theorem _root_.Woodin2019.IsCoverChain.inter_eq {α X T S R : V} (h : IsCoverChain N P δ l α X T S R)
    (hδ : IsReg δ) :
    bigU δ (app T) ∩ sep (Hc l) N = bigU δ (app S) ∧ bigU δ (app T) ∩ sep (Hc l) P = bigU δ (app R) := by
  constructor <;> refine SetModel.ext fun x => ?_ <;> rw [mem_inter, mem_bigU, mem_bigU] <;> constructor
  · rintro ⟨⟨ξ, hξ, hx⟩, hx'⟩
    exact ⟨ξ, hξ, (h.left ξ hξ).1 x (mem_inter.2 ⟨hx, hx'⟩)⟩
  · rintro ⟨ξ, hξ, hx⟩
    exact ⟨⟨_, hδ.1.2.2 ξ hξ, (h.left ξ hξ).2 x hx⟩, (h.cover_left ξ hξ).2.2.1 x hx⟩
  · rintro ⟨⟨ξ, hξ, hx⟩, hx'⟩
    exact ⟨ξ, hξ, (h.right ξ hξ).1 x (mem_inter.2 ⟨hx, hx'⟩)⟩
  · rintro ⟨ξ, hξ, hx⟩
    exact ⟨⟨_, hδ.1.2.2 ξ hξ, (h.right ξ hξ).2 x hx⟩, (h.cover_right ξ hξ).2.2.1 x hx⟩

/-- **The main step in the proof of Lemma 6.12.** Let `N` be an inner model with the `δ`-cover and the
`δ`-approximation property, and let `P` be a class with the closure properties `IsChainClass P δ λ`,
such that `N` contains the elements of `P` that are subsets of an ordinal less than `δ⁺`. Let `X ∈ P` be a
subset of the limit ordinal `α < λ` such that `X ∩ β ∈ N` for all `β < α`. Then `X ∈ N`.

The proof is that of the notes. By the `δ`-approximation property the cofinality of `α` is less than `δ`
without loss of generality. Let `τ` be the union of the chain `⟨τ_η : η < δ⟩`. Then `τ ∩ N ∈ N` and
`τ ∩ P ∈ P`. The union `X_τ` of the images of the sets `X ∩ β`, for `β ∈ τ ∩ α`, under the transitive collapse
of `τ` is a subset of an ordinal less than `δ⁺` and belongs to `P`, and therefore to `N`. If `π` is the
inverse of the transitive collapse of `τ ∩ N`, then `X ∩ β = π(X_τ ∩ ξ)` for `β = π(ξ)`, and `X` is the union
of these sets. -/
theorem mem_of_initial_segments (hP : IsChainClass P δ l) (hN : IsInnerModel N) (hδ : IsReg δ)
    (hω : omega ∈ δ) (hc : HasCover N δ) (ha : HasApprox N δ) (hl : IsCard l) (hδl : δ ∈ l)
    (hH : ∀ β, β ∈ cardSucc δ → ∀ x, x ⊆ β → P x → N x) {α X : V} (hαl : α ∈ l)
    (hsα : ∀ β, β ∈ α → succ β ∈ α) (hPα : P α) (hX : P X) (hXα : X ⊆ α)
    (h : ∀ β, β ∈ α → N (X ∩ β)) : N X := by
  have hδO : IsOrd δ := hδ.1.1
  have hωδ : omega ⊆ δ := hδO.1 _ hω
  have hωl : omega ∈ l := hl.1.trans hω hδl
  have hα : IsOrd α := hl.1.mem hαl
  have hαN := hN.ord _ hα
  -- the reduction to the case `cof(α) < δ`
  by_cases hcof : ∃ σ, σ ⊆ α ∧ SizeLt σ δ ∧ ∀ β, β ∈ α → ∃ ξ, ξ ∈ σ ∧ β ∈ ξ
  swap
  · refine ha X (fun x hx => hN.trans _ _ hαN (hXα x hx)) fun s hs hsδ => ?_
    have h1 : ¬ ∀ β, β ∈ α → ∃ ξ, ξ ∈ s ∩ α ∧ β ∈ ξ := fun h1 => hcof
      ⟨s ∩ α, fun x hx => (mem_inter.1 hx).2, SmallCard.subset (fun x hx => (mem_inter.1 hx).1) hsδ, h1⟩
    push Not at h1
    obtain ⟨β, hβ, h1⟩ := h1
    have h2 : X ∩ s = (X ∩ succ β) ∩ s := SetModel.ext fun x => by
      simp only [mem_inter]
      refine ⟨fun ⟨h3, h4⟩ => ⟨⟨h3, ?_⟩, h4⟩, fun h3 => ⟨h3.1.1, h3.2⟩⟩
      have h5 := hXα x h3
      rcases (hα.mem hβ).mem_or_subset (hα.mem h5) with h6 | h6
      · exact (h1 x (mem_inter.2 ⟨h4, h5⟩) h6).elim
      · exact ((hα.mem h5).mem_succ_iff (hα.mem hβ)).2 h6
    exact h2 ▸ hN.inter (h _ (hsα β hβ)) hs
  obtain ⟨σ, hσα, hσδ, hσ⟩ := hcof
  -- the chain
  have hHt := isTrans_Hc hl
  have hαH := mem_Hc_of_subset_ord hl hωl hαl (Subset.refl α)
  have hXH := mem_Hc_of_subset_ord hl hωl hαl hXα
  obtain ⟨T, S, R, hR, hch⟩ := hP.exists_chain hN hδ hω hc hl hδl hαH hXH hσα hσδ hσ
  obtain ⟨hτN, hτP⟩ := hch.inter_eq hδ
  have h00 : (∅ : V) ∈ δ := hδO.trans empty_mem_omega hω
  -- `τ ∩ N ∈ N` and `τ ∩ P ∈ P`
  have hNt : N (bigU δ (app S)) := bigU_mem_of_approx hN hδ hω ha (fun ξ hξ => (hch.cover_left ξ hξ).1)
    fun ξ η hη hξ => (hch.mono_cover hδ hη hξ).1
  have hPr : P (bigU δ (app R)) := hP.chain R hR (fun ξ hξ =>
    ⟨(hch.cover_right ξ hξ).1, (hch.cover_right ξ hξ).2.1⟩)
    fun ξ η hη hξ => (hch.mono_cover hδ hη hξ).2
  -- the set `τ ∩ N` is extensional, by the clause (2.4)
  have htE : IsExt (bigU δ (app S)) := fun x y hx hy hxy => by
    obtain ⟨η, hη, h1, h2⟩ := exists_mem_app_of_mono hδO
      (fun ξ η hη hξ => (hch.mono_cover hδ hη hξ).1) hx hy
    exact (hch.cover_left η hη).2.2.isExt (isTrans_Hc_inter hN hl) x y h1 h2 fun z hz =>
      hxy z ((mem_bigU).2 ⟨η, hη, hz⟩)
  -- the set `τ` contains `X`, a cofinal subset of `α`, and with `β < α` also `X ∩ β`
  have hXτ : X ∈ bigU δ (app T) := (mem_bigU).2 ⟨_, h00, hch.mem_zero.1⟩
  have hατ : ∀ u, u ∈ α → ∃ β, β ∈ bigU δ (app T) ∧ β ∈ α ∧ u ∈ β := fun u hu => by
    obtain ⟨β, hβ, h1⟩ := hch.mem_zero.2 u hu
    exact ⟨β, (mem_bigU).2 ⟨_, h00, (mem_inter.1 hβ).1⟩, (mem_inter.1 hβ).2, h1⟩
  have hXβ : ∀ β, β ∈ α → β ∈ bigU δ (app T) → X ∩ β ∈ bigU δ (app T) := fun β _ hβτ => by
    obtain ⟨η, hη, h1, h2⟩ := exists_mem_app_of_mono hδO hch.mono hXτ hβτ
    exact (mem_bigU).2 ⟨η, hη, (hch.elem η hη).isElemSub.inter_mem hHt h1 h2
      (mem_Hc_of_subset_ord hl hωl hαl fun z hz => hXα z (mem_inter.1 hz).1)⟩
  have hτδ : bigU δ (app T) ≼ᶜ δ := bigU_leC_card (leC_of_subset hωδ) (.refl δ) (by prove_def)
    fun ξ hξ => by
      obtain ⟨μ, hμ, h1⟩ := hch.small ξ hξ
      exact h1.trans (leC_of_subset (hδO.1 _ hμ))
  generalize bigU δ (app T) = τ at *
  generalize bigU δ (app S) = t at *
  generalize bigU δ (app R) = r at *
  have ht : ∀ z, z ∈ t ↔ z ∈ τ ∧ z ∈ sep (Hc l) N := fun z => by rw [← hτN, mem_inter]
  have hr : ∀ z, z ∈ r ↔ z ∈ τ ∧ z ∈ sep (Hc l) P := fun z => by rw [← hτP, mem_inter]
  have hαA : α ⊆ sep (Hc l) N := fun β hβ =>
    (mem_sep hN.definable).2 ⟨hHt α hαH β hβ, hN.ord _ (hα.mem hβ)⟩
  have hαB : α ⊆ sep (Hc l) P := fun β hβ =>
    (mem_sep hP.definable).2 ⟨hHt α hαH β hβ, hP.trans _ _ hPα hβ⟩
  -- the collapse of `τ` agrees on the subsets of `α` with the collapse of `τ ∩ N`
  have hcol : ∀ {x}, x ⊆ α → col τ x = col t x := fun hx =>
    col_eq_of_inter (isTrans_Hc_inter hN hl) ht (Subset.trans hx hαA)
  -- the union `X_τ` of the images of the sets `X ∩ β`
  obtain ⟨Y, hY⟩ : ∃ Y, Y = bigU (τ ∩ α) fun β => col τ (X ∩ β) := ⟨_, rfl⟩
  have hYX : Y = col τ X := SetModel.ext fun z => by
    rw [hY, mem_bigU]
    constructor
    · rintro ⟨β, -, hz⟩
      obtain ⟨u, hu, h1, rfl⟩ := mem_col.1 hz
      exact col_mem_col (mem_inter.1 hu).1 h1
    · intro hz
      obtain ⟨u, hu, h1, rfl⟩ := mem_col.1 hz
      obtain ⟨β, h2, h3, h4⟩ := hατ u (hXα u hu)
      exact ⟨β, mem_inter.2 ⟨h2, h3⟩, col_mem_col (mem_inter.2 ⟨hu, h4⟩) h1⟩
  have hPY : P Y := by
    rw [hYX, col_eq_of_inter (fun x hx y hy => (mem_sep hP.definable).2
      ⟨hHt x ((mem_sep hP.definable).1 hx).1 y hy, hP.trans _ _ ((mem_sep hP.definable).1 hx).2 hy⟩) hr
      (Subset.trans hXα hαB)]
    exact hP.collapse r X hPr ((hr X).2 ⟨hXτ, (mem_sep hP.definable).2 ⟨hXH, hX⟩⟩)
  -- the image `α_τ` of `α` is less than `δ⁺`
  have hατ' : col τ α ∈ cardSucc δ := by
    refine ((cardSucc_spec (leC_of_subset hωδ)).2 _).2 ⟨hα.col.1, LeC.trans ?_ hτδ⟩
    rw [col_eq]
    exact (repl_leC _).trans (leC_of_subset fun x hx => (mem_inter.1 hx).2)
  have hNY : N Y := hH _ hατ' Y (hYX ▸ fun z hz => by
    obtain ⟨u, hu, h1, rfl⟩ := mem_col.1 hz
    exact col_mem_col (hXα u hu) h1) hPY
  -- `X ∩ β = π(X_τ ∩ ξ)`, where `ξ` is the image of `β`
  have hπ : ∀ β, β ∈ α → β ∈ t → uncol t (Y ∩ col t β) = X ∩ β := fun β hβ hβt => by
    have h1 : Y ∩ col t β = col t (X ∩ β) := SetModel.ext fun z => by
      rw [mem_inter, hYX, hcol hXα]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨u, hu, hut, rfl⟩ := mem_col.1 h1
        obtain ⟨v, hv, hvt, h3⟩ := mem_col.1 h2
        exact col_mem_col (mem_inter.2 ⟨hu, htE.col_inj hut hvt h3 ▸ hv⟩) hut
      · intro h1
        obtain ⟨u, hu, hut, rfl⟩ := mem_col.1 h1
        exact ⟨col_mem_col (mem_inter.1 hu).1 hut, col_mem_col (mem_inter.1 hu).2 hut⟩
    rw [h1]
    exact uncol_col htE ((ht _).2 ⟨hXβ β hβ ((ht β).1 hβt).1, (mem_sep hN.definable).2
      ⟨mem_Hc_of_subset_ord hl hωl hαl fun z hz => hXα z (mem_inter.1 hz).1, h β hβ⟩⟩)
  have hXeq : X = bigU (col t α) fun ξ => uncol t (Y ∩ ξ) := SetModel.ext fun x => by
    rw [mem_bigU]
    constructor
    · intro hx
      obtain ⟨β, h1, h2, h3⟩ := hατ x (hXα x hx)
      have h4 := (ht β).2 ⟨h1, hαA β h2⟩
      exact ⟨col t β, col_mem_col h2 h4, hπ β h2 h4 ▸ mem_inter.2 ⟨hx, h3⟩⟩
    · rintro ⟨ξ, hξ, hx⟩
      obtain ⟨β, hβ, hβt, rfl⟩ := mem_col.1 hξ
      rw [hπ β hβ hβt] at hx
      exact (mem_inter.1 hx).1
  exact hXeq ▸ hN.bigU_uncol_mem hNt (hN.col_mem hNt hαN) hNY

/-- **The claim (1.1) in the proof of Lemma 6.12.** Under the hypotheses of `mem_of_initial_segments`,
every element of `P` that is a subset of an ordinal `α < λ` with `α ∈ P` belongs to `N`. -/
theorem mem_of_subset (hP : IsChainClass P δ l) (hN : IsInnerModel N) (hδ : IsReg δ)
    (hω : omega ∈ δ) (hc : HasCover N δ) (ha : HasApprox N δ) (hl : IsCard l) (hδl : δ ∈ l)
    (hH : ∀ β, β ∈ cardSucc δ → ∀ x, x ⊆ β → P x → N x) {α X : V} (hαl : α ∈ l) (hPα : P α) (hX : P X)
    (hXα : X ⊆ α) : N X := by
  have hPd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => P (f c) := fun hf =>
    hP.definable.comp₁ hf
  have hNd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  refine (IsOrd.induction (P := fun α => α ∈ l → P α → ∀ X, P X → X ⊆ α → N X)
    (fun α hα ih hαl hPα X hX hXα => ?_) (hl.1.mem hαl)) hαl hPα X hX hXα
  have h1 : ∀ β, β ∈ α → N (X ∩ β) := fun β hβ =>
    ih β hβ (hl.1.trans hβ hαl) (hP.trans _ _ hPα hβ) _ (hP.inter X β hX (hP.trans _ _ hPα hβ))
      fun x hx => (mem_inter.1 hx).2
  by_cases hsα : ∀ β, β ∈ α → succ β ∈ α
  · exact hP.mem_of_initial_segments hN hδ hω hc ha hl hδl hH hαl hsα hPα hX hXα h1
  · push Not at hsα
    obtain ⟨β, hβ, h2⟩ := hsα
    have h3 : ∀ x, x ∈ X → x ∈ β ∨ x = β := fun x hx => by
      have h4 := hXα x hx
      rcases (hα.mem hβ).succ.mem_or_subset hα with h5 | h5
      · exact (h2 h5).elim
      · exact mem_succ.1 (h5 x h4)
    by_cases hβX : β ∈ X
    · have h4 : X = (X ∩ β) ∪ upair β β := SetModel.ext fun x => by
        rw [mem_union, mem_inter, mem_upair, or_self]
        exact ⟨fun hx => (h3 x hx).imp (fun h => ⟨hx, h⟩) id, fun h => h.elim (·.1) (· ▸ hβX)⟩
      have h5 := hN.ord _ (hα.mem hβ)
      exact h4 ▸ hN.union (h1 β hβ) (hN.upair h5 h5)
    · have h4 : X = X ∩ β := SetModel.ext fun x => by
        rw [mem_inter]
        exact ⟨fun hx => ⟨hx, (h3 x hx).resolve_right fun h => hβX (h ▸ hx)⟩, (·.1)⟩
      exact h4 ▸ h1 β hβ

end IsChainClass

end Woodin2019
