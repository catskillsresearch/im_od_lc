module

public import Woodin2019.Section6.ProductDistributive
public import Woodin2019.Section1.LargeCardinals

/-!
# The reduced product of forcing notions

* `addP μ`: the conditions of the partial order for adding a generic subset of `μ`, the functions from
  an ordinal `ν < μ` to `2`. The order is the reverse inclusion.
* `prodP κ m`, `prodR U κ m`: the reduced product `(∏_{α < κ} addP (m α)) / U`, for an ultrafilter `U`
  on `κ`. The conditions are the functions in the product, and `f ≤ g` if `g(α) ⊆ f(α)` for almost
  all `α`.
* `isDistr_prod`: the reduced product is distributive for families of size less than `m(α₀)`, if
  the values of `m` are regular cardinals that increase with `α` and `U` is uniform.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The conditions of the partial order for adding a generic subset of `μ`: the functions from an
ordinal `ν < μ` to `2`. -/
noncomputable def addP (μ : V) : V := bigU μ fun ν => funcs ν (succ (succ ∅))

@[defn] protected theorem DT.addP {f : (Fin n → V) → V} (hf : DT f) : DT fun c => addP (f c) := by
  unfold addP; prove_def

theorem mem_addP {μ s : V} : s ∈ addP μ ↔ ∃ ν, ν ∈ μ ∧ IsFunc s ν (succ (succ ∅)) :=
  (mem_bigU (by prove_def)).trans (by simp only [mem_funcs])

/-- The conditions of the reduced product: the functions `f` on `κ` with `f(α) ∈ addP (m α)`. -/
noncomputable def prodP (κ m : V) : V :=
  sep (funcs κ (bigU κ fun α => addP (app m α))) fun f => ∀ α, α ∈ κ → app f α ∈ addP (app m α)

@[defn] protected theorem DT.prodP {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => prodP (f c) (g c) := by unfold prodP; prove_def

theorem mem_prodP {κ m f : V} : f ∈ prodP κ m ↔ IsFn f κ ∧ ∀ α, α ∈ κ → app f α ∈ addP (app m α) := by
  have h : f ∈ prodP κ m ↔ f ∈ funcs κ (bigU κ fun α => addP (app m α)) ∧
    ∀ α, α ∈ κ → app f α ∈ addP (app m α) := mem_sep
  rw [h, mem_funcs]
  refine ⟨fun h => ⟨h.1.isFn, h.2⟩, fun h => ⟨h.1.isFunc fun α hα => ?_, h.2⟩⟩
  exact (mem_bigU (by prove_def)).2 ⟨α, hα, h.2 α hα⟩

/-- The order of the reduced product: `f ≤ g` if `g(α) ⊆ f(α)` for almost all `α`. -/
noncomputable def prodR (U κ m : V) : V :=
  sep (prod (prodP κ m) (prodP κ m)) fun w =>
    sep κ (fun α => app (psnd w) α ⊆ app (pfst w) α) ∈ U

@[defn] protected theorem DT.prodR {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => prodR (f c) (g c) (h c) := by unfold prodR; prove_def

/-- The order of the product in which `f ≤ g` if `g(α) ⊆ f(α)` for all `α ≥ α₀`. -/
noncomputable def prodE (κ m α₀ : V) : V :=
  sep (prod (prodP κ m) (prodP κ m)) fun w =>
    ∀ α, α ∈ κ → α₀ ⊆ α → app (psnd w) α ⊆ app (pfst w) α

@[defn] protected theorem DT.prodE {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => prodE (f c) (g c) (h c) := by unfold prodE; prove_def

theorem le_prodE {κ m α₀ f g : V} : Le (prodP κ m) (prodE κ m α₀) f g ↔
    f ∈ prodP κ m ∧ g ∈ prodP κ m ∧ ∀ α, α ∈ κ → α₀ ⊆ α → app g α ⊆ app f α := by
  have h : opair f g ∈ prodE κ m α₀ ↔ opair f g ∈ prod (prodP κ m) (prodP κ m) ∧
    ∀ α, α ∈ κ → α₀ ⊆ α → app (psnd (opair f g)) α ⊆ app (pfst (opair f g)) α := mem_sep
  unfold Le
  rw [h, opair_mem_prod, pfst_opair, psnd_opair]
  tauto

end Defs

variable {V : Type u} [L.Structure V] [IsZFC V] {U κ m : V}

theorem le_prodR {f g : V} : Le (prodP κ m) (prodR U κ m) f g ↔
    f ∈ prodP κ m ∧ g ∈ prodP κ m ∧ AE U κ fun α => app g α ⊆ app f α := by
  have h : opair f g ∈ prodR U κ m ↔ opair f g ∈ prod (prodP κ m) (prodP κ m) ∧
    AE U κ fun α => app (psnd (opair f g)) α ⊆ app (pfst (opair f g)) α := mem_sep
  unfold Le
  rw [h, opair_mem_prod, pfst_opair, psnd_opair]
  tauto

theorem empty_mem_addP {μ : V} (h : ∅ ∈ μ) : (∅ : V) ∈ addP μ :=
  mem_addP.2 ⟨∅, h, fun p hp => absurd hp (notMem_empty p), fun x hx => absurd hx (notMem_empty x)⟩

/-- The union of a directed set of fewer than `μ` conditions of `addP μ` is a condition. -/
theorem sUnion_mem_addP {μ E : V} (hμ : SmallCard μ) (hE : SizeLt E μ) (h : ∀ s, s ∈ E → s ∈ addP μ)
    (hdir : ∀ s t, s ∈ E → t ∈ E → ∃ u, u ∈ E ∧ s ⊆ u ∧ t ⊆ u) : sUnion E ∈ addP μ := by
  have hd : ∀ s, s ∈ E → dom s ∈ μ ∧ IsFunc s (dom s) (succ (succ ∅)) := fun s hs => by
    obtain ⟨ν, hν, h1⟩ := mem_addP.1 (h s hs)
    rw [h1.isFn.dom_eq]; exact ⟨hν, h1⟩
  obtain ⟨β, hβ, h1⟩ := hμ.bounded hE (F := dom) (by prove_def) fun s hs => (hd s hs).1
  have hν : ∀ ξ, ξ ∈ sUnion (repl E dom) ↔ ∃ s, s ∈ E ∧ ξ ∈ dom s := fun ξ => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨d, hd, h2⟩
      obtain ⟨s, hs, rfl⟩ := (mem_repl (by prove_def)).1 hd
      exact ⟨s, hs, h2⟩
    · rintro ⟨s, hs, h2⟩; exact ⟨_, mem_repl_of_mem hs (by prove_def), h2⟩
  have hνo : IsOrd (sUnion (repl E dom)) := isOrd_sUnion fun α hα => by
    obtain ⟨s, hs, rfl⟩ := (mem_repl (by prove_def)).1 hα
    exact hμ.isOrd.mem (hd s hs).1
  refine mem_addP.2 ⟨_, hνo.mem_of_subset_of_mem hμ.isOrd (fun ξ hξ => ?_) hβ, fun p hp => ?_,
    fun ξ hξ => ?_⟩
  · obtain ⟨s, hs, h2⟩ := (hν ξ).1 hξ
    exact (hμ.isOrd.mem hβ).trans h2 (h1 s hs)
  · obtain ⟨s, hs, h2⟩ := mem_sUnion.1 hp
    obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 ((hd s hs).2.1 p h2)
    exact opair_mem_prod.2 ⟨(hν x).2 ⟨s, hs, hx⟩, hy⟩
  · obtain ⟨s, hs, h2⟩ := (hν ξ).1 hξ
    obtain ⟨y, hy, hu⟩ := (hd s hs).2.2 ξ h2
    refine ⟨y, mem_sUnion.2 ⟨s, hs, hy⟩, fun z hz => ?_⟩
    obtain ⟨t, ht, h3⟩ := mem_sUnion.1 hz
    obtain ⟨u, huE, h4, h5⟩ := hdir s t hs ht
    have h6 : ξ ∈ dom u := mem_dom.2 ⟨y, h4 _ hy⟩
    obtain ⟨w, -, h7⟩ := (hd u huE).2.2 ξ h6
    exact (h7 z (h5 _ h3)).trans (h7 y (h4 _ hy)).symm

/-- The reduced product is a forcing notion. -/
theorem isPoset_prod (hU : IsCompleteUltrafilter U κ) (hm : ∀ α, α ∈ κ → SmallCard (app m α)) :
    IsPoset (prodP κ m) (prodR U κ m) := by
  refine ⟨⟨lam κ fun _ => ∅, mem_prodP.2 ⟨isFn_lam _, fun α hα => ?_⟩⟩, fun p hp => ?_,
    fun p q r h1 h2 => ?_⟩
  · rw [app_lam hα]
    exact empty_mem_addP ((hm α hα).isOrd.trans empty_mem_omega (hm α hα).2.1)
  · exact le_prodR.2 ⟨hp, hp, hU.ae_of_forall (P := fun α => app p α ⊆ app p α) fun _ _ _ h => h⟩
  · obtain ⟨hp, -, h1⟩ := le_prodR.1 h1
    obtain ⟨-, hr, h2⟩ := le_prodR.1 h2
    exact le_prodR.2 ⟨hp, hr, hU.ae_mono (hU.ae_and (P := fun α => app q α ⊆ app p α)
      (Q := fun α => app r α ⊆ app q α) h1 h2) fun α _ h z hz => h.1 z (h.2 z hz)⟩

theorem isPoset_prodE {α₀ : V} (hm : ∀ α, α ∈ κ → SmallCard (app m α)) :
    IsPoset (prodP κ m) (prodE κ m α₀) := by
  refine ⟨⟨lam κ fun _ => ∅, mem_prodP.2 ⟨isFn_lam _, fun α hα => ?_⟩⟩, fun p hp => ?_,
    fun p q r h1 h2 => ?_⟩
  · rw [app_lam hα]
    exact empty_mem_addP ((hm α hα).isOrd.trans empty_mem_omega (hm α hα).2.1)
  · exact le_prodE.2 ⟨hp, hp, fun _ _ _ _ h => h⟩
  · obtain ⟨hp, -, h1⟩ := le_prodE.1 h1
    obtain ⟨-, hr, h2⟩ := le_prodE.1 h2
    exact le_prodE.2 ⟨hp, hr, fun α hα h z hz => h1 α hα h z (h2 α hα h z hz)⟩

/-- In the order `prodE κ m α₀`, a directed set of fewer than `m(α₀)` conditions has a lower bound:
the union, at each `α ≥ α₀`. -/
theorem dirClosed_prodE {α₀ : V} (hm : ∀ α, α ∈ κ → SmallCard (app m α))
    (hmono : ∀ α, α ∈ κ → α₀ ⊆ α → app m α₀ ⊆ app m α) :
    DirClosed (app m α₀) (prodP κ m) (prodE κ m α₀) := by
  rintro E ⟨-, hEP, hEd⟩ hEs
  have hF : ∀ α z, z ∈ sep (repl E fun g => app g α) (fun _ => α₀ ⊆ α) ↔
      (∃ g, g ∈ E ∧ z = app g α) ∧ α₀ ⊆ α := fun α z => by
    rw [mem_sep (by prove_def), mem_repl (by prove_def)]
  let f : V := lam κ fun α => sUnion (sep (repl E fun g => app g α) fun _ => α₀ ⊆ α)
  have hf : ∀ α, α ∈ κ → app f α = sUnion (sep (repl E fun g => app g α) fun _ => α₀ ⊆ α) :=
    fun α hα => app_lam hα
  have hfP : f ∈ prodP κ m := by
    refine mem_prodP.2 ⟨isFn_lam _, fun α hα => ?_⟩
    rw [hf α hα]
    refine sUnion_mem_addP (hm α hα) ?_ (fun s hs => ?_) fun s t hs ht => ?_
    · by_cases h : α₀ ⊆ α
      · obtain ⟨β, hβ, h1⟩ := hEs
        exact SmallCard.subset (fun z hz => ((mem_sep (by prove_def)).1 hz).1)
          (SmallCard.repl (by prove_def) ⟨β, hmono α hα h β hβ, h1⟩)
      · refine SmallCard.subset (y := ∅) (fun z hz => (h ((hF α z).1 hz).2).elim)
          ⟨∅, (hm α hα).isOrd.trans empty_mem_omega (hm α hα).2.1, .refl _⟩
    · obtain ⟨⟨g, hg, rfl⟩, -⟩ := (hF α s).1 hs
      exact (mem_prodP.1 (hEP g hg)).2 α hα
    · obtain ⟨⟨g, hg, rfl⟩, h⟩ := (hF α s).1 hs
      obtain ⟨⟨g', hg', rfl⟩, -⟩ := (hF α t).1 ht
      obtain ⟨r, hr, h1, h2⟩ := hEd g g' hg hg'
      exact ⟨app r α, (hF α _).2 ⟨⟨r, hr, rfl⟩, h⟩, (le_prodE.1 h1).2.2 α hα h,
        (le_prodE.1 h2).2.2 α hα h⟩
  refine ⟨f, hfP, fun p hp => le_prodE.2 ⟨hfP, hEP p hp, fun α hα h z hz => ?_⟩⟩
  rw [hf α hα]
  exact mem_sUnion.2 ⟨app p α, (hF α _).2 ⟨⟨p, hp, rfl⟩, h⟩, hz⟩

/-- **The claim (2.1)** in the proof of Lemma 6.57. A family of fewer than `m(α₀)` dense open sets of
the reduced product has a dense intersection. A decreasing sequence of functions, on the coordinates
`α ≥ α₀`, is constructed whose classes belong to the dense sets. -/
theorem isDistr_prod (hU : IsCompleteUltrafilter U κ) (hu : IsUniform U κ) {α₀ I : V} (hα₀ : α₀ ∈ κ)
    (hκ : IsOrd κ) (hm : ∀ α, α ∈ κ → SmallCard (app m α))
    (hmono : ∀ α, α ∈ κ → α₀ ⊆ α → app m α₀ ⊆ app m α) (hI : SizeLt I (app m α₀)) :
    IsDistr (prodP κ m) (prodR U κ m) I := by
  intro D hd ho p hp
  have hae : AE U κ fun α => α₀ ⊆ α := hU.ae_mono (P := fun α => α₀ ∈ α) (hu α₀ hα₀)
    fun α hα h z hz => (hκ.mem hα).trans hz h
  -- the order of the product refines the order of the reduced product
  have hle : ∀ f g, Le (prodP κ m) (prodE κ m α₀) f g → Le (prodP κ m) (prodR U κ m) f g :=
    fun f g h => by
      obtain ⟨hf, hg, h⟩ := le_prodE.1 h
      exact le_prodR.2 ⟨hf, hg, hU.ae_mono hae fun α hα h' => h α hα h'⟩
  obtain ⟨q, hq, h1⟩ := (dirClosed_prodE hm hmono).dense_inter (hm α₀ hα₀) (isPoset_prodE hm) hI
    (D := fun i q => opair i q ∈ D) (by prove_def) (fun i hi p hp => by
      obtain ⟨q, hq, h1⟩ := hd i hi p hp
      obtain ⟨hqP, -, h2⟩ := le_prodR.1 hq
      -- a function in the class of `q` that extends `p` at every coordinate
      obtain ⟨q', hq', h3⟩ := exists_fn κ (R := fun α y => (app p α ⊆ app q α ∧ y = app q α) ∨
        (¬ app p α ⊆ app q α ∧ y = app p α)) (fun α _ => by
          by_cases h : app p α ⊆ app q α
          · exact ⟨_, .inl ⟨h, rfl⟩⟩
          · exact ⟨_, .inr ⟨h, rfl⟩⟩) (by prove_def)
      have hq'P : q' ∈ prodP κ m := mem_prodP.2 ⟨hq', fun α hα => by
        rcases h3 α hα with ⟨-, h⟩ | ⟨-, h⟩
        · rw [h]; exact (mem_prodP.1 hqP).2 α hα
        · rw [h]; exact (mem_prodP.1 hp).2 α hα⟩
      refine ⟨q', le_prodE.2 ⟨hq'P, hp, fun α hα _ => ?_⟩, ho i q q' hi h1 (le_prodR.2 ⟨hq'P, hqP,
        hU.ae_mono (P := fun α => app p α ⊆ app q α) h2 fun α hα h => ?_⟩)⟩
      · rcases h3 α hα with ⟨h, h'⟩ | ⟨-, h'⟩
        · rw [h']; exact h
        · rw [h']; exact fun _ h => h
      · rcases h3 α hα with ⟨-, h'⟩ | ⟨h'', -⟩
        · rw [h']; exact fun _ h => h
        · exact (h'' h).elim)
    (fun i q r hi h1 hr => ho i q r hi h1 (hle r q hr)) hp
  exact ⟨q, hle q p hq, h1⟩

end Woodin2019
