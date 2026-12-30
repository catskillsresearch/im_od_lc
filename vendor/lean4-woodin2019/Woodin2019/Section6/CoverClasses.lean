module

public import Woodin2019.Basic.Hereditary
public import Woodin2019.Section6.Cover
public import SetModel.SetTheory.OrderType
public import SetModel.SetTheory.Mostowski

/-!
# Unions of chains, codes, and an argument for relations on ordinals

The unions of increasing sequences in inner models with the approximation property, the codes of the
elements of an inner model by relations on ordinals, and a version of the argument of Lemma 6.12 for relations
on ordinals, without elementary substructures. It applies to classes that need not be models of ZFC. The
proofs of Lemma 6.12 and Theorem 6.15 that follow the notes do not use this version.

* `relCol τ E`: the image of the relation `E` on the set `τ` of ordinals under the transitive collapse
  of `τ`. `relPull τ F`: the relation on `τ` whose image is `F`.
* `IsRelCollapse θ E e`: the function `e` on `θ` is the transitive collapse of the relation `E`.
* `bigU_mem_of_approx`, `bigU_mem_of_approxIn`: the unions of increasing sequences of length `δ`.
* `IsCoverClass P p δ`: the closure properties of a class `P` that the argument for relations uses. The
  set `p` contains the elements of `P` that are relations on an ordinal in `p`.
* `IsCoverClass.subset`: such a class is contained in `N`, if `p ⊆ N` and `N` has the `δ`-cover and
  the `δ`-approximation property.
* `lemma6_12_relations`: the resulting proof of the statement of Lemma 6.12.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section Defs

variable [IsZF V]

/-- The image of the relation `E`, restricted to `τ`, under the transitive collapse of `τ`. -/
noncomputable def relCol (τ E : V) : V :=
  repl (E ∩ prod τ τ) fun w => opair (col τ (pfst w)) (col τ (psnd w))

/-- The relation on `τ` that the transitive collapse of `τ` takes to `F`. -/
noncomputable def relPull (τ F : V) : V :=
  sep (prod τ τ) fun w => opair (col τ (pfst w)) (col τ (psnd w)) ∈ F

@[defn] protected theorem DT.relCol {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => relCol (f c) (g c) := by unfold Woodin2019.relCol; prove_def

@[defn] protected theorem DT.relPull {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => relPull (f c) (g c) := by unfold Woodin2019.relPull; prove_def

/-- The function `e` on `θ` is the transitive collapse of the relation `E`:
`e(α) = {e(β) | β < θ, β E α}`. -/
def IsRelCollapse (θ E e : V) : Prop :=
  IsFn e θ ∧ ∀ α, α ∈ θ → ∀ z, z ∈ app e α ↔ ∃ β, β ∈ θ ∧ opair β α ∈ E ∧ z = app e β

/-- The closure properties of a class `P` that the argument for relations on ordinals uses. -/
structure IsCoverClass (P : V → Prop) (p δ : V) : Prop where
  definable : DP fun c : Fin 1 → V => P (c 0)
  trans : ∀ x y, P x → y ∈ x → P y
  code : ∀ x, P x → ∃ θ E e, IsOrd θ ∧ P θ ∧ P E ∧ E ⊆ prod θ θ ∧ IsRelCollapse θ E e ∧
    ∃ α, α ∈ θ ∧ app e α = x
  cover : ∀ θ σ, IsOrd θ → P θ → σ ⊆ θ → SizeLt σ δ → ∃ τ, P τ ∧ τ ⊆ θ ∧ σ ⊆ τ ∧ SizeLt τ δ
  chain : ∀ T, IsFn T δ → (∀ ξ, ξ ∈ δ → P (app T ξ) ∧ SizeLt (app T ξ) δ) →
    (∀ ξ η, η ∈ δ → ξ ∈ η → app T ξ ⊆ app T η) → P (bigU δ (app T))
  collapse : ∀ θ τ E, IsOrd θ → P θ → P τ → P E → τ ⊆ θ → P (relCol τ E)
  small : ∀ β F, IsOrd β → β ∈ p → P F → F ⊆ prod β β → F ∈ p

end Defs

theorem mem_relCol [IsZF V] {τ E z : V} : z ∈ relCol τ E ↔
    ∃ a b, a ∈ τ ∧ b ∈ τ ∧ opair a b ∈ E ∧ z = opair (col τ a) (col τ b) := by
  refine (mem_repl).trans ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, h2⟩ := mem_inter.1 hw
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 h2
    exact ⟨a, b, ha, hb, h1, by simp⟩
  · rintro ⟨a, b, ha, hb, h, rfl⟩
    exact ⟨opair a b, mem_inter.2 ⟨h, opair_mem_prod.2 ⟨ha, hb⟩⟩, by simp⟩

theorem opair_mem_relPull [IsZF V] {τ F a b : V} : opair a b ∈ relPull τ F ↔
    (a ∈ τ ∧ b ∈ τ) ∧ opair (col τ a) (col τ b) ∈ F := by
  refine (mem_sep).trans ?_
  simp [opair_mem_prod]

/-- A relation on a set `τ` of ordinals is recovered from its image under the collapse of `τ`. -/
theorem relPull_relCol [IsZF V] {τ E : V} (hτ : ∀ a, a ∈ τ → IsOrd a) :
    relPull τ (relCol τ E) = E ∩ prod τ τ := by
  have hE := isExt_of_isOrd hτ
  refine SetModel.ext fun w => ?_
  constructor
  · intro hw
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_sep).1 hw).1
    obtain ⟨a', b', ha', hb', h, h1⟩ := mem_relCol.1 (opair_mem_relPull.1 hw).2
    obtain ⟨h2, h3⟩ := opair_inj.1 h1
    rw [hE.col_inj ha ha' h2, hE.col_inj hb hb' h3]
    exact mem_inter.2 ⟨h, opair_mem_prod.2 ⟨ha', hb'⟩⟩
  · intro hw
    obtain ⟨h1, h2⟩ := mem_inter.1 hw
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 h2
    exact opair_mem_relPull.2 ⟨⟨ha, hb⟩, mem_relCol.2 ⟨a, b, ha, hb, h1, rfl⟩⟩

end Woodin2019

namespace Woodin2019.IsInnerModel

open Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop} (hN : IsInnerModel N)

include hN

theorem relCol_mem {τ E : V} (hτ : N τ) (hE : N E) : N (relCol τ E) := by
  have := hN.zfc
  let t : classSub N := ⟨τ, hτ⟩
  let r : classSub N := ⟨E, hE⟩
  have h : hN.emb (relCol t r) = relCol τ E := hN.emb.eq_of fun u => by
    rw [mem_relCol]
    constructor
    · rintro ⟨a, b, ha, hb, h, rfl⟩
      let a' : classSub N := ⟨a, hN.trans _ _ hτ ha⟩
      let b' : classSub N := ⟨b, hN.trans _ _ hτ hb⟩
      refine ⟨SetModel.opair (col t a') (col t b'), mem_relCol.2 ⟨a', b', coe_mem_coe.1 ha,
        coe_mem_coe.1 hb, ?_, rfl⟩, ?_⟩
      · refine hN.emb.mem_iff.1 ?_
        rw [EndEmb.map_opair]; exact h
      · rw [EndEmb.map_opair, EndEmb.map_col, EndEmb.map_col]; rfl
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨a, b, ha, hb, h, rfl⟩ := mem_relCol.1 hw
      refine ⟨a, b, coe_mem_coe.2 ha, coe_mem_coe.2 hb, ?_, ?_⟩
      · have := hN.emb.mem_iff.2 h
        rw [EndEmb.map_opair] at this; exact this
      · rw [EndEmb.map_opair, EndEmb.map_col, EndEmb.map_col]; rfl
  exact h ▸ Subtype.property _

theorem relPull_mem {τ F : V} (hτ : N τ) (hF : N F) : N (relPull τ F) := by
  have := hN.zfc
  let t : classSub N := ⟨τ, hτ⟩
  let r : classSub N := ⟨F, hF⟩
  have h : hN.emb (relPull t r) = relPull τ F := hN.emb.eq_of fun u => by
    constructor
    · intro hu
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_sep).1 hu).1
      let a' : classSub N := ⟨a, hN.trans _ _ hτ ha⟩
      let b' : classSub N := ⟨b, hN.trans _ _ hτ hb⟩
      refine ⟨SetModel.opair a' b', opair_mem_relPull.2 ⟨⟨coe_mem_coe.1 ha, coe_mem_coe.1 hb⟩,
        hN.emb.mem_iff.1 ?_⟩, ?_⟩
      · rw [EndEmb.map_opair, EndEmb.map_col, EndEmb.map_col]
        exact (opair_mem_relPull.1 hu).2
      · rw [EndEmb.map_opair]; rfl
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_sep).1 hw).1
      rw [EndEmb.map_opair]
      refine opair_mem_relPull.2 ⟨⟨coe_mem_coe.2 ha, coe_mem_coe.2 hb⟩, ?_⟩
      have := hN.emb.mem_iff.2 (opair_mem_relPull.1 hw).2
      rw [EndEmb.map_opair, EndEmb.map_col, EndEmb.map_col] at this
      exact this
  exact h ▸ Subtype.property _

/-- The collapse of a relation `E ∈ N` on an ordinal has its values in `N`. -/
theorem coll_mem {θ E e : V} (hθ : N θ) (hE : N E) (he : IsRelCollapse θ E e) {α : V} (hα : α ∈ θ) :
    N (SetModel.app e α) := by
  have := hN.zfc
  let t : classSub N := ⟨θ, hθ⟩
  let r : classSub N := ⟨E, hE⟩
  have hE' : ∀ a b : classSub N, SetModel.opair a b ∈ r ↔ SetModel.opair (a : V) b ∈ E := fun a b => by
    rw [← hN.emb.mem_iff, EndEmb.map_opair]; rfl
  -- the relation is well-founded in `N`, by the rank of the values of `e`
  obtain ⟨c, hc⟩ := exists_collapse (S := t) (R := fun b a => SetModel.opair b a ∈ r) (by prove_def)
    fun B hB ⟨x₀, hx₀⟩ => by
      obtain ⟨γ, -, ⟨x, hx, h1⟩, hmin⟩ := (isOrd_rk (SetModel.app e (x₀ : V))).exists_least
        (P := fun γ => ∃ y, y ∈ (B : V) ∧ rk (SetModel.app e y) = γ) ⟨x₀, coe_mem_coe.2 hx₀, rfl⟩
      let x' : classSub N := ⟨x, hN.trans _ _ B.property hx⟩
      have hx' : x' ∈ B := coe_mem_coe.1 hx
      refine ⟨x', hx', fun y hy h2 => hmin (rk (SetModel.app e (y : V))) ?_
        ⟨y, coe_mem_coe.2 hy, rfl⟩⟩
      rw [← h1]
      exact rk_mem ((he.2 x (coe_mem_coe.2 (hB x' hx')) _).2 ⟨y, coe_mem_coe.2 (hB y hy),
        (hE' y x').1 h2, rfl⟩)
  -- the collapse in `N`, seen in `V`
  have hc' : ∀ a, a ∈ θ → ∀ z, z ∈ SetModel.app (c : V) a ↔
      ∃ b, b ∈ θ ∧ SetModel.opair b a ∈ E ∧ z = SetModel.app (c : V) b := by
    refine (hN.emb.forall_mem (x := t)).2 fun a ha z => ?_
    have h1 : ∀ b : classSub N, SetModel.app (c : V) b = ((SetModel.app c b : classSub N) : V) :=
      fun b => (hN.emb.map_app c b).symm
    change z ∈ SetModel.app (c : V) (a : V) ↔ _
    rw [h1]
    constructor
    · intro hz
      obtain ⟨w, hw, rfl⟩ := hN.emb.mem_map.1 hz
      obtain ⟨b, hb, h, rfl⟩ := (hc a ha w).1 hw
      exact ⟨b, coe_mem_coe.2 hb, (hE' b a).1 h, (h1 b).symm⟩
    · rintro ⟨b, hb, h, rfl⟩
      let b' : classSub N := ⟨b, hN.trans _ _ hθ hb⟩
      have h2 := hN.emb.mem_iff.2 ((hc a ha _).2 ⟨b', coe_mem_coe.1 hb, (hE' b' a).2 h, rfl⟩)
      exact (h1 b').symm ▸ h2
  have key : ∀ x, ∀ a, a ∈ θ → SetModel.app e a = x → SetModel.app (c : V) a = x := by
    refine mem_induction (P := fun x => ∀ a, a ∈ θ → SetModel.app e a = x →
      SetModel.app (c : V) a = x) (by prove_def) fun x ih a ha hx => SetModel.ext fun z => ?_
    subst hx
    rw [hc' a ha, he.2 a ha]
    refine exists_congr fun b => and_congr_right fun hb => and_congr_right fun h => ?_
    rw [ih _ ((he.2 a ha _).2 ⟨b, hb, h, rfl⟩) b hb rfl]
  have h : ((SetModel.app c ⟨α, hN.trans _ _ hθ hα⟩ : classSub N) : V) = SetModel.app e α :=
    (hN.emb.map_app c ⟨α, hN.trans _ _ hθ hα⟩).trans (key _ α hα rfl)
  exact h ▸ Subtype.property _

/-- For a function `g ∈ N` on `θ`, the relation `g(a) ∈ g(b)` on `θ` belongs to `N`. -/
theorem exists_pullback {θ g : V} (hθ : N θ) (hg : N g) : ∃ E, N E ∧ E ⊆ SetModel.prod θ θ ∧
    ∀ a b, SetModel.opair a b ∈ E ↔ (a ∈ θ ∧ b ∈ θ) ∧ SetModel.app g a ∈ SetModel.app g b := by
  have := hN.zfc
  let t : classSub N := ⟨θ, hθ⟩
  let g' : classSub N := ⟨g, hg⟩
  let E' : classSub N :=
    sep (SetModel.prod t t) fun w => SetModel.app g' (pfst w) ∈ SetModel.app g' (psnd w)
  refine ⟨E', E'.property, fun w hw => ?_, fun a b => ?_⟩
  · obtain ⟨w', hw', rfl⟩ := hN.emb.mem_map.1 (show w ∈ hN.emb E' from hw)
    have h5 := hN.emb.mem_iff.2 ((mem_sep).1 hw').1
    rwa [EndEmb.map_prod] at h5
  · have key : ∀ a b : classSub N, SetModel.opair (a : V) (b : V) ∈ (E' : V) ↔
        ((a : V) ∈ θ ∧ (b : V) ∈ θ) ∧ SetModel.app g (a : V) ∈ SetModel.app g (b : V) := fun a b => by
      have e1 : SetModel.opair (a : V) (b : V) = hN.emb (SetModel.opair a b) :=
        (hN.emb.map_opair a b).symm
      have e2 : ∀ c : classSub N, SetModel.app g (c : V) = hN.emb (SetModel.app g' c) :=
        fun c => (hN.emb.map_app g' c).symm
      rw [e1, e2, e2]
      refine hN.emb.mem_iff.trans ((mem_sep).trans ?_)
      rw [opair_mem_prod, pfst_opair, psnd_opair, hN.emb.mem_iff]
      exact and_congr_left' (and_congr coe_mem_coe.symm coe_mem_coe.symm)
    constructor
    · intro h
      have h5 := hN.of_opair (hN.trans _ _ E'.property h)
      exact (key ⟨a, h5.1⟩ ⟨b, h5.2⟩).1 h
    · intro h
      exact (key ⟨a, hN.trans _ _ hθ h.1.1⟩ ⟨b, hN.trans _ _ hθ h.1.2⟩).2 h

/-- A function `g ∈ N` from `θ` onto a transitive set is the collapse of a relation of `N` on `θ`. -/
theorem exists_code_of_surj {θ g t : V} (hθ : N θ) (hg : N g) (ht : IsTrans t) (h1 : IsFunc g θ t)
    (h3 : ∀ z, z ∈ t → ∃ β, β ∈ θ ∧ SetModel.app g β = z) :
    ∃ E, N E ∧ E ⊆ SetModel.prod θ θ ∧ IsRelCollapse θ E g := by
  obtain ⟨E, h4, h5, hE⟩ := hN.exists_pullback hθ hg
  refine ⟨E, h4, h5, h1.isFn, fun α hα z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨β, hβ, rfl⟩ := h3 z (ht _ (h1.app_mem hα) z hz)
    exact ⟨β, hβ, (hE β α).2 ⟨⟨hβ, hα⟩, hz⟩, rfl⟩
  · rintro ⟨β, hβ, h, rfl⟩
    exact ((hE β α).1 h).2

theorem tc_mem {x : V} (hx : N x) : N (tc x) := by
  have := hN.zfc
  exact (hN.emb.map_tc ⟨x, hx⟩) ▸ Subtype.property _

/-- Every element of an inner model is coded by a relation on an ordinal, which belongs to the inner
model together with its collapse. -/
theorem exists_code {x : V} (hx : N x) : ∃ θ E e, IsOrd θ ∧ N E ∧ N e ∧ E ⊆ SetModel.prod θ θ ∧
    IsRelCollapse θ E e ∧ (∃ α, α ∈ θ ∧ SetModel.app e α = x) ∧
    ∀ κ, IsCard κ → SizeLt (tc (SetModel.upair x x)) κ → θ ∈ κ := by
  obtain ⟨θ, g, hθ, hg, ⟨⟨h1, -⟩, h3⟩, h4⟩ := hN.exists_enum (hN.tc_mem (hN.upair hx hx))
  obtain ⟨E, h5, h6, h7⟩ := hN.exists_code_of_surj (hN.ord _ hθ) hg (isTrans_tc _) h1 h3
  exact ⟨θ, E, g, hθ, h5, hg, h6, h7, h3 x (subset_tc _ _ (mem_upair.2 (.inl rfl))), h4⟩

/-- If a function of `N` injects the nonempty set `x ∈ N` into `y ∈ N`, then a function of `N` maps
`y` onto `x`. -/
theorem exists_surj_mem {x y i : V} (hx : N x) (hy : N y) (hi : N i) (h : IsInj i x y)
    (hne : ∃ a, a ∈ x) : ∃ f, N f ∧ IsFunc f y x ∧ ∀ b, b ∈ x → ∃ a, a ∈ y ∧ SetModel.app f a = b := by
  have := hN.zfc
  let x' : classSub N := ⟨x, hx⟩
  let y' : classSub N := ⟨y, hy⟩
  have h1 : IsInj (⟨i, hi⟩ : classSub N) x' y' :=
    (hN.emb.isInj_iff (f := ⟨i, hi⟩) (x := x') (y := y')).1 h
  obtain ⟨a, ha⟩ := hne
  obtain ⟨f, h2, h3⟩ := exists_surj ⟨_, h1⟩ ⟨⟨a, hN.trans _ _ hx ha⟩, coe_mem_coe.1 ha⟩
  refine ⟨f, f.property, (hN.emb.isFunc_iff (f := f) (x := y') (y := x')).2 h2, fun b hb => ?_⟩
  obtain ⟨a, ha, h4⟩ := h3 ⟨b, hN.trans _ _ hx hb⟩ (coe_mem_coe.1 hb)
  exact ⟨a, coe_mem_coe.2 ha, (hN.emb.map_app f a).symm.trans (congrArg _ h4)⟩

/-- The union of the values of a function of `N` belongs to `N`. -/
theorem bigU_app_mem {T θ : V} (hT : N T) (hθ : N θ) : N (bigU θ (SetModel.app T)) := by
  have := hN.zfc
  let T' : classSub N := ⟨T, hT⟩
  exact (hN.emb.map_bigU (x := ⟨θ, hθ⟩) (F := SetModel.app T') (F' := SetModel.app T)
    (fun w _ => hN.emb.map_app T' w) (by prove_def) (by prove_def)) ▸ Subtype.property _

end Woodin2019.IsInnerModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop} {δ : V}

/-! ### Unions of chains -/

/-- The union of an increasing sequence of length `δ` agrees on every set of size less than `δ` with an
element of the sequence. -/
theorem exists_inter_eq (hδ : IsReg δ) (hω : omega ∈ δ) {T s : V}
    (hT : ∀ ξ η, η ∈ δ → ξ ∈ η → app T ξ ⊆ app T η) (hs : SizeLt s δ) :
    ∃ η, η ∈ δ ∧ bigU δ (app T) ∩ s = app T η ∩ s := by
  obtain ⟨g, hg, hg'⟩ := exists_fn (R := fun x ξ => ξ ∈ δ ∧ x ∈ app T ξ) (bigU δ (app T) ∩ s)
    fun x hx => (mem_bigU).1 (mem_inter.1 hx).1
  obtain ⟨η, hη, h⟩ := (hδ.smallCard hω).bounded
    (.mono (leC_of_subset fun x hx => (mem_inter.1 hx).2) hs : SizeLt (bigU δ (app T) ∩ s) δ)
    (F := app g) (by prove_def) fun x hx => (hg' x hx).1
  refine ⟨η, hη, SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact mem_inter.2 ⟨hT _ η hη (h x hx) x (hg' x hx).2, (mem_inter.1 hx).2⟩
  · exact mem_inter.2 ⟨(mem_bigU).2 ⟨η, hη, (mem_inter.1 hx).1⟩, (mem_inter.1 hx).2⟩

/-- An inner model with the `δ`-approximation property contains the unions of its increasing sequences
of length `δ`. The sequence need not belong to the inner model. -/
theorem bigU_mem_of_approx (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ)
    (ha : HasApprox N δ) {T : V} (h : ∀ ξ, ξ ∈ δ → N (app T ξ))
    (hT : ∀ ξ η, η ∈ δ → ξ ∈ η → app T ξ ⊆ app T η) : N (bigU δ (app T)) :=
  ha _ (fun x hx => by
    obtain ⟨ξ, hξ, hx⟩ := (mem_bigU).1 hx
    exact hN.trans _ _ (h ξ hξ) hx) fun s hs hsδ => by
    obtain ⟨η, hη, he⟩ := exists_inter_eq hδ hω hT hsδ
    exact he ▸ hN.inter (h η hη) hs

/-- Let `M` be an inner model that is closed under sequences of length `δ`, and let `N₀ ⊆ M` be an inner
model with the `δ`-approximation property in `M`. Then `N₀` contains the unions of its increasing sequences
of length `δ`: the sequence belongs to `M`, and the approximation property in `M` applies to its union. -/
theorem bigU_mem_of_approxIn {M N₀ : V → Prop} (hM : IsInnerModel M) (hcl : IsClosedSeq M δ)
    (hN₀ : IsInnerModel N₀) (hsub : ∀ x, N₀ x → M x) (hδ : IsReg δ) (hω : omega ∈ δ)
    (ha : HasApproxIn M N₀ δ) {T : V} (hT : IsFn T δ) (h : ∀ ξ, ξ ∈ δ → N₀ (app T ξ))
    (hmono : ∀ ξ η, η ∈ δ → ξ ∈ η → app T ξ ⊆ app T η) : N₀ (bigU δ (app T)) := by
  have h1 : M T := hcl T hT fun ξ hξ => hsub _ (h ξ hξ)
  refine ha _ (hM.bigU_app_mem h1 (hM.ord _ hδ.1.1)) (fun x hx => ?_) fun s hs hsδ => ?_
  · obtain ⟨ξ, hξ, hx⟩ := (mem_bigU).1 hx
    exact hN₀.trans _ _ (h ξ hξ) hx
  · obtain ⟨η, hη, he⟩ := exists_inter_eq hδ hω hmono hsδ.sizeLt
    exact he ▸ hN₀.inter (h η hη) hs

/-! ### The argument for relations -/

/-- The small part of a relation on `θ` is a relation on a small subset of `θ`. -/
theorem exists_small_field (hδ : IsReg δ) (hω : omega ∈ δ) {θ E s : V} (hE : E ⊆ prod θ θ)
    (hs : SizeLt s δ) : ∃ σ, σ ⊆ θ ∧ SizeLt σ δ ∧ E ∩ s ⊆ prod σ σ := by
  have hS := hδ.smallCard hω
  have hs' : SizeLt (E ∩ s) δ := .mono (leC_of_subset fun x hx => (mem_inter.1 hx).2) hs
  refine ⟨repl (E ∩ s) pfst ∪ repl (E ∩ s) psnd, fun x hx => ?_,
    hS.union (SmallCard.repl (by prove_def) hs') (SmallCard.repl (by prove_def) hs'), fun w hw => ?_⟩
  · rcases mem_union.1 hx with hx | hx <;>
    · obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hx
      obtain ⟨a, b, h1, h2, rfl⟩ := mem_prod.1 (hE w (mem_inter.1 hw).1)
      simpa using by assumption
  · obtain ⟨a, b, -, -, rfl⟩ := mem_prod.1 (hE w (mem_inter.1 hw).1)
    exact opair_mem_prod.2 ⟨mem_union.2 (.inl ((mem_repl).2 ⟨_, hw, by simp⟩)),
      mem_union.2 (.inr ((mem_repl).2 ⟨_, hw, by simp⟩))⟩

/-- If the small part `E ∩ s` is a relation on `τ`, then it is the intersection of `s` with the
restriction of `E` to `τ`. -/
theorem inter_eq_of_subset_prod {E s τ : V} (h : E ∩ s ⊆ prod τ τ) :
    E ∩ s = (E ∩ prod τ τ) ∩ s := SetModel.ext fun w => by
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · obtain ⟨h3, h4⟩ := mem_inter.1 hw
    exact mem_inter.2 ⟨mem_inter.2 ⟨h3, h w hw⟩, h4⟩
  · obtain ⟨h3, h4⟩ := mem_inter.1 hw
    exact mem_inter.2 ⟨(mem_inter.1 h3).1, h4⟩

/-- The main step of the argument for relations. Let `P` be a class with the closure properties
`IsCoverClass P p δ`, for a set `p ⊆ N` that contains the ordinals less than `δ⁺`. Then every relation
on an ordinal that belongs to `P` belongs to `N`.

As in the notes, a chain of length `δ` of small covers, alternately in `N` and in `P`, has a union `τ`
that belongs to both classes, and the image of the relation under the transitive collapse of `τ`
belongs to `H(δ⁺)`. -/
theorem IsCoverClass.rel_mem {P : V → Prop} {p : V} (hP : IsCoverClass P p δ) (hN : IsInnerModel N)
    (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ) (ha : HasApprox N δ)
    (hp : ∀ x, x ∈ p → N x) (hp' : cardSucc δ ⊆ p) {θ E : V} (hθ : IsOrd θ) (hPθ : P θ) (hE : P E)
    (hEθ : E ⊆ prod θ θ) : N E := by
  have hPd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => P (f c) := fun hf =>
    DP.comp₁ hP.definable hf
  have hNd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  have hNθ := hN.ord _ hθ
  have hS := hδ.smallCard hω
  have hδO : IsOrd δ := hδ.1.1
  refine ha E (fun x hx => hN.trans _ _ (hN.prod hNθ hNθ) (hEθ x hx)) fun s hs hsδ => ?_
  -- the field `σ` of the small part of `E`
  obtain ⟨σ, hσθ, hσ, hσ'⟩ := exists_small_field hδ hω hEθ hsδ
  -- small covers in `N` and in `P`
  have hdom : ∀ x, x ∈ sep (power θ) (fun x => SizeLt x δ) ↔ x ⊆ θ ∧ SizeLt x δ := fun x => by
    rw [mem_sep, mem_power]
  obtain ⟨C, -, hC⟩ := exists_fn (R := fun x τ => N τ ∧ τ ⊆ θ ∧ x ⊆ τ ∧ SizeLt τ δ)
    (sep (power θ) fun x => SizeLt x δ) fun x hx => by
      obtain ⟨h1, h2⟩ := (hdom x).1 hx
      obtain ⟨τ, h3, h4, h5⟩ := hc x (fun y hy => hN.ord _ (hθ.mem (h1 y hy))) h2
      exact ⟨τ ∩ θ, hN.inter h3 hNθ, fun y hy => (mem_inter.1 hy).2,
        fun y hy => mem_inter.2 ⟨h4 y hy, h1 y hy⟩, SmallCard.subset (fun y hy => (mem_inter.1 hy).1) h5⟩
  obtain ⟨D, -, hD⟩ := exists_fn (R := fun x τ => P τ ∧ τ ⊆ θ ∧ x ⊆ τ ∧ SizeLt τ δ)
    (sep (power θ) fun x => SizeLt x δ) fun x hx => by
      obtain ⟨h1, h2⟩ := (hdom x).1 hx
      exact hP.cover θ x hθ hPθ h1 h2
  -- the chain
  let T : V → V := recV fun α g => app D (app C (σ ∪ bigU α (app g)))
  have hTd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => T (f c) := fun hf => by
    change DT fun c => recV _ _; prove_def
  let S : V → V := fun α => app C (σ ∪ bigU α T)
  have hSd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => S (f c) := fun hf => by
    change DT fun c => app C (σ ∪ bigU _ T); prove_def
  have hT : ∀ α, T α = app D (S α) := fun α => by
    change recV _ α = app D (app C _)
    rw [recV_eq]
    congr 3
    exact bigU_congr fun β hβ => app_lam hβ
  have key : ∀ α, IsOrd α → α ∈ δ → (N (S α) ∧ P (T α)) ∧ (T α ⊆ θ ∧ SizeLt (S α) δ ∧
      SizeLt (T α) δ) ∧ (σ ⊆ S α ∧ S α ⊆ T α) ∧ ∀ β, β ∈ α → T β ⊆ S α := by
    intro α hα
    refine IsOrd.induction (P := fun α => α ∈ δ → (N (S α) ∧ P (T α)) ∧ (T α ⊆ θ ∧
      SizeLt (S α) δ ∧ SizeLt (T α) δ) ∧ (σ ⊆ S α ∧ S α ⊆ T α) ∧ ∀ β, β ∈ α → T β ⊆ S α)
      (fun α hα ih hαδ => ?_) hα
    have h1 := hC (σ ∪ bigU α T) ((hdom _).2 ⟨fun x hx => ?_, ?_⟩)
    · have h2 := hD (S α) ((hdom _).2 ⟨h1.2.1, h1.2.2.2⟩)
      rw [← hT] at h2
      exact ⟨⟨h1.1, h2.1⟩, ⟨h2.2.1, h1.2.2.2, h2.2.2.2⟩, ⟨fun x hx => h1.2.2.1 x
        (mem_union.2 (.inl hx)), h2.2.2.1⟩, fun β hβ x hx => h1.2.2.1 x
        (mem_union.2 (.inr ((mem_bigU).2 ⟨β, hβ, hx⟩)))⟩
    · rcases mem_union.1 hx with hx | hx
      · exact hσθ x hx
      · obtain ⟨β, hβ, hx⟩ := (mem_bigU).1 hx
        exact (ih β hβ (hδO.trans hβ hαδ)).2.1.1 x hx
    · exact hS.union hσ (hS.bigU ⟨α, hαδ, .refl α⟩ (hTd (.var 0)) fun β hβ =>
        (ih β hβ (hδO.trans hβ hαδ)).2.1.2.2)
  replace key := fun α hα => key α (hδO.mem hα) hα
  have hlim := hδ.isCard.isLim (hδO.1 _ hω)
  -- the union of the chain belongs to `N` and to `P`
  have hτT : bigU δ (app (lam δ T)) = bigU δ T := bigU_congr fun β hβ => app_lam hβ
  have hτS : bigU δ (app (lam δ S)) = bigU δ T := SetModel.ext fun x => by
    rw [mem_bigU, mem_bigU]
    constructor
    · rintro ⟨ξ, hξ, hx⟩
      rw [app_lam hξ] at hx
      exact ⟨ξ, hξ, (key ξ hξ).2.2.1.2 x hx⟩
    · rintro ⟨ξ, hξ, hx⟩
      have h1 := hlim.2.2 ξ hξ
      exact ⟨succ ξ, h1, by
        rw [app_lam h1]; exact (key _ h1).2.2.2 ξ (mem_succ.2 (.inr rfl)) x hx⟩
  have hNτ : N (bigU δ T) := hτS ▸ bigU_mem_of_approx hN hδ hω ha
    (fun ξ hξ => by rw [app_lam hξ]; exact (key ξ hξ).1.1) fun ξ η hη hξ x hx => by
      rw [app_lam (hδO.trans hξ hη)] at hx
      rw [app_lam hη]
      exact (key η hη).2.2.2 ξ hξ x ((key ξ (hδO.trans hξ hη)).2.2.1.2 x hx)
  have hPτ : P (bigU δ T) := hτT ▸ hP.chain (lam δ T) (isFn_lam δ (hTd (.var 0)))
    (fun ξ hξ => by rw [app_lam hξ]; exact ⟨(key ξ hξ).1.2, (key ξ hξ).2.1.2.2⟩)
    fun ξ η hη hξ x hx => by
      rw [app_lam (hδO.trans hξ hη)] at hx
      rw [app_lam hη]
      exact (key η hη).2.2.1.2 x ((key η hη).2.2.2 ξ hξ x hx)
  have hτθ : bigU δ T ⊆ θ := fun x hx => by
    obtain ⟨ξ, hξ, hx⟩ := (mem_bigU).1 hx
    exact (key ξ hξ).2.1.1 x hx
  have hωδ : omega ⊆ δ := hδO.1 _ hω
  have hτδ : bigU δ T ≼ᶜ δ := bigU_leC_card (leC_of_subset hωδ) (.refl δ) (hTd (.var 0))
    fun ξ hξ => by
      obtain ⟨α, hα, h1⟩ := (key ξ hξ).2.1.2.2
      exact h1.trans (leC_of_subset (hδO.1 _ hα))
  have hστ : σ ⊆ bigU δ T := fun x hx => by
    have h0 : (∅ : V) ∈ δ := hωδ _ empty_mem_omega
    exact (mem_bigU).2 ⟨∅, h0, (key _ h0).2.2.1.2 x ((key _ h0).2.2.1.1 x hx)⟩
  generalize bigU δ T = τ at hNτ hPτ hτθ hτδ hστ
  -- the collapse of `τ`
  have hτO : ∀ a, a ∈ τ → IsOrd a := fun a h => hθ.mem (hτθ a h)
  have hβ : col τ τ ∈ cardSucc δ := by
    refine ((cardSucc_spec (leC_of_subset hωδ)).2 _).2 ⟨isOrd_otp hτO, LeC.trans ?_ hτδ⟩
    rw [col_eq]
    exact (repl_leC _).trans (leC_of_subset fun x hx => (mem_inter.1 hx).1)
  have hF : N (relCol τ E) := hp _ (hP.small _ _ (isOrd_otp hτO) (hp' _ hβ)
    (hP.collapse θ τ E hθ hPθ hPτ hE hτθ) fun w hw => by
      obtain ⟨a, b, h1, h2, -, rfl⟩ := mem_relCol.1 hw
      exact opair_mem_prod.2 ⟨col_mem_col h1 h1, col_mem_col h2 h2⟩)
  have h1 := hN.relPull_mem hNτ hF
  rw [relPull_relCol hτO] at h1
  rw [inter_eq_of_subset_prod (Subset.trans hσ' fun w hw => by
    obtain ⟨a, b, h2, h3, rfl⟩ := mem_prod.1 hw
    exact opair_mem_prod.2 ⟨hστ a h2, hστ b h3⟩)]
  exact hN.inter h1 hs

/-- A class with the closure properties `IsCoverClass P p δ` is contained in `N`, if `N` has the
`δ`-cover and the `δ`-approximation property and `p ⊆ N` contains the ordinals less than `δ⁺`. -/
theorem IsCoverClass.subset {P : V → Prop} {p : V} (hP : IsCoverClass P p δ) (hN : IsInnerModel N)
    (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ) (ha : HasApprox N δ)
    (hp : ∀ x, x ∈ p → N x) (hp' : cardSucc δ ⊆ p) {x : V} (hx : P x) : N x := by
  obtain ⟨θ, E, e, hθ, hPθ, hE, hEθ, he, α, hα, rfl⟩ := hP.code x hx
  exact hN.coll_mem (hN.ord _ hθ) (hP.rel_mem hN hδ hω hc ha hp hp' hθ hPθ hE hEθ) he hα

/-! ### Lemma 6.12 -/

/-- An inner model that is closed under sequences of length `δ` contains its subsets of size at most
`δ`. -/
theorem IsClosedSeq.mem_of_leC {M : V → Prop} (hM : IsInnerModel M) (hcl : IsClosedSeq M δ) {σ : V}
    (hσ : ∀ x, x ∈ σ → M x) (h : σ ≼ᶜ δ) : M σ := by
  by_cases h0 : ∃ x, x ∈ σ
  · obtain ⟨f, hf, h1⟩ := exists_surj h h0
    have h2 : ran f = σ := SetModel.ext fun x => by
      rw [mem_ran]
      constructor
      · rintro ⟨ξ, h3⟩
        have h4 := (opair_mem_prod.1 (hf.1 _ h3)).1
        exact (hf.opair_mem_iff h4).1 h3 ▸ hf.app_mem h4
      · intro hx
        obtain ⟨a, ha, h3⟩ := h1 x hx
        exact ⟨a, (hf.opair_mem_iff ha).2 h3.symm⟩
    exact h2 ▸ hM.ran (hcl f hf.isFn fun α hα => hσ _ (hf.app_mem hα))
  · rw [show σ = ∅ from SetModel.ext fun x => ⟨fun hx => (h0 ⟨x, hx⟩).elim,
      fun hx => (notMem_empty _ hx).elim⟩]
    exact hM.empty

/-- The class `N₀` of Lemma 6.12 has the closure properties `IsCoverClass`. -/
theorem isCoverClass_of_coverIn {M N₀ : V → Prop} (hM : IsInnerModel M) (hcl : IsClosedSeq M δ)
    (hN₀ : IsInnerModel N₀) (hsub : ∀ x, N₀ x → M x) (hδ : IsReg δ) (hω : omega ∈ δ)
    (hc : HasCoverIn M N₀ δ) (ha : HasApproxIn M N₀ δ) :
    IsCoverClass N₀ (sep (Hc (cardSucc δ)) N₀) δ where
  definable := hN₀.definable
  trans := hN₀.trans
  code := fun x hx => by
    obtain ⟨θ, E, e, h1, h2, -, h3, h4, h5, -⟩ := hN₀.exists_code hx
    exact ⟨θ, E, e, h1, hN₀.ord _ h1, h2, h3, h4, h5⟩
  cover := fun θ σ hθ hθN hσ hs => by
    have h1 : ∀ x, x ∈ σ → N₀ x := fun x hx => hN₀.trans _ _ hθN (hσ x hx)
    have h2 : M σ := hcl.mem_of_leC hM (fun x hx => hsub x (h1 x hx)) <| by
      obtain ⟨α, hα, h⟩ := hs
      exact h.trans (leC_of_subset (hδ.1.1.1 _ hα))
    obtain ⟨τ, h3, h4, h5⟩ := hc σ h2 h1 ((hM.sizeLtIn_iff_sizeLt h2 hδ.isCard).2 hs)
    exact ⟨τ ∩ θ, hN₀.inter h3 hθN, fun x hx => (mem_inter.1 hx).2,
      fun x hx => mem_inter.2 ⟨h4 x hx, hσ x hx⟩,
      .mono (leC_of_subset fun x hx => (mem_inter.1 hx).1) h5.sizeLt⟩
  chain := fun T hT h hmono =>
    bigU_mem_of_approxIn hM hcl hN₀ hsub hδ hω ha hT (fun ξ hξ => (h ξ hξ).1) hmono
  collapse := fun _ _ _ _ _ h1 h2 _ => hN₀.relCol_mem h1 h2
  small := fun β F hβ hβp hF hsub => by
    have h1 := cardSucc_spec (leC_of_subset (hδ.1.1.1 _ hω))
    have hω' : omega ∈ cardSucc δ := h1.1.isOrd.trans hω (mem_cardSucc_self hδ.1.1 (hδ.1.1.1 _ hω))
    have h2 : β ∈ Hc (cardSucc δ) := ((mem_sep hN₀.definable).1 hβp).1
    exact (mem_sep hN₀.definable).2 ⟨rel_mem_Hc h1.1.1 hω' h2 h2 hsub, hF⟩

/-- Another proof of the statement of Lemma 6.12. The sets `τ_η` of the chain are sets of ordinals, not elementary
substructures, and the argument is applied to a relation on an ordinal: the `δ`-approximation property
of `N` reduces the claim to the part of the relation in the union `τ` of the chain, so that neither
elementarity nor an induction on the ordinal is needed. The proof of the notes is that of
`lemma6_12`. -/
theorem lemma6_12_relations (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover N δ)
    (ha : HasApprox N δ) {M N₀ : V → Prop} (hM : IsInnerModel M) (hcl : IsClosedSeq M δ)
    (hN₀ : IsInnerModel N₀) (hsub : ∀ x, N₀ x → M x) (hc₀ : HasCoverIn M N₀ δ)
    (ha₀ : HasApproxIn M N₀ δ) (h : ∀ x, x ∈ Hc (cardSucc δ) → N₀ x → N x) : ∀ x, N₀ x → N x := by
  have h1 := cardSucc_spec (leC_of_subset (hδ.1.1.1 _ hω))
  refine fun x hx => (isCoverClass_of_coverIn hM hcl hN₀ hsub hδ hω hc₀ ha₀).subset hN hδ hω hc ha
    (fun x hx => ?_) (fun α hα => ?_) hx
  · obtain ⟨h2, h3⟩ := (mem_sep hN₀.definable).1 hx
    exact h x h2 h3
  · exact (mem_sep hN₀.definable).2 ⟨ord_mem_Hc h1.1.1.isCard (h1.1.1.1.1.1 _
      (h1.1.isOrd.trans hω (mem_cardSucc_self hδ.1.1 (hδ.1.1.1 _ hω)))) hα,
      hN₀.ord _ (h1.1.isOrd.mem hα)⟩

end Woodin2019
