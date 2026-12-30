module

public import Woodin2019.Basic.Cardinals
public import Woodin2019.Basic.InnerModels
public import SetModel.Forcing.GenericExtension

/-!
# Generic extensions of inner models, and chain conditions

Let `N` be an inner model, let `(P, R)` be a forcing notion of `N` and let `g` be an `N`-generic filter
on it. The class `N[g]` of the values `ev g τ` of the names `τ ∈ N` is identified with the generic
extension `G.Ext` that is built from the names of the structure `(N, ∈)`. So the theorems on `G.Ext`,
in particular the truth lemma, apply to `N[g]`.

**The data.** `GenData N P R g` collects the hypotheses. It follows from `IsForcingExt N P R g`
(`IsForcingExt.genData`). With `[IsZFC (classSub N)]`, which is `hN.zfc`, for `h : GenData N P R g`:

* `h.notion`: the forcing notion `(P, R)`, as a `ForcingNotion (classSub N)`.
* `h.filter`: the filter `g`, as a `Generic h.notion`; `h.mem_filter`.
* `h.emb : EndEmb h.filter.Ext V`: the end embedding with range `N[g]`; `h.emb_val`: it sends the value
  of the name `τ` to `ev g τ`; `h.emb_chk`: it sends `x̌` to `x`; `h.extCls_iff`: its range.

**The class `N[g]`.** `extCls N g` is the class of the sets `ev g τ` with `τ ∈ N`.

* `h.isInnerModel`: it is an inner model.
* `h.extCls_of_mem`, `h.extCls_filter`: it contains `N` and `g`.
* `h.extCls_least`: every inner model that contains `N` and `g` contains `N[g]`.

**The case `V = N[g]`.** For `h : IsForcingExt N P R g`:

* `h.exists_emb`: every set is a value of `h.emb`; `h.full`: the embedding is `Full`.
* `h.equiv`: the isomorphism `h.filter.Ext ≃[L] V`.
* `h.up_iff`: a notion that one formula defines in all models holds of names in `V` exactly if it
  holds in `h.filter.Ext`.

**Forcing a membership.** `h.mem_ev_iff`: for `x, τ ∈ N`, `x ∈ ev g τ` if and only if a condition
`p ∈ g` forces `x̌ ∈ τ` in `N`.

**Chain conditions.** `IsAC P R A` says that `A` is an antichain of the forcing notion `(P, R)`, and
`IsCC P R δ` that all antichains have size less than `δ`.

* `isCCIn_iff`, `isCCIn_univ`: the bridges to `IsCCIn`.
* `EndEmb.Full.isCC_iff`: the chain condition in an extension and in `V`, for `h.full`.
* `exists_maximal_ac`: maximal antichains in a set of conditions.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

/-! ### Chain conditions -/

section ChainCondition

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- `A` is an antichain of the forcing notion `(P, R)`: a set of conditions such that no two different
elements have a common extension. -/
def IsAC (P R A : V) : Prop :=
  A ⊆ P ∧ ∀ p q, p ∈ A → q ∈ A → (∃ r, Le P R r p ∧ Le P R r q) → p = q

@[defn] protected theorem DP.isAC {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsAC (f c) (g c) (h c) := by unfold IsAC; prove_def

/-- The forcing notion `(P, R)` is `δ`-cc: every antichain has size less than `δ`. -/
def IsCC (P R δ : V) : Prop := ∀ A, IsAC P R A → SizeLt A δ

@[defn] protected theorem DP.isCC {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsCC (f c) (g c) (h c) := by unfold IsCC; prove_def

theorem sizeLtIn_univ {x κ : V} : SizeLtIn (fun _ => True) x κ ↔ SizeLt x κ := by
  simp [SizeLtIn, SizeLt, LeC]

/-- The chain condition in the universe. -/
theorem isCCIn_univ {P R δ : V} : IsCCIn (fun _ => True) P R δ ↔ IsCC P R δ := by
  simp only [IsCCIn, IsCC, IsAC, sizeLtIn_univ, true_implies, and_imp]

/-- The chain condition in an inner model `N` is the chain condition in the structure `(N, ∈)`. -/
theorem isCCIn_iff {N : V → Prop} [IsZF (classSub N)] (htr : ∀ x y, N x → y ∈ x → N y)
    (P R δ : classSub N) : IsCCIn N (P : V) (R : V) (δ : V) ↔ IsCC P R δ := by
  let e := classEmb htr
  have he : ∀ x : classSub N, e x = (x : V) := classEmb_apply htr
  have hle : ∀ p q : classSub N, Le (P : V) (R : V) (p : V) (q : V) ↔ Le P R p q := fun p q =>
    e.le_iff
  constructor
  · intro h A hA
    refine (sizeLtIn_iff htr A δ).1 (h A A.property (e.subset_iff.2 hA.1) ?_)
    rintro p q hp hq ⟨r, h1, h2⟩
    obtain ⟨p, hp', rfl⟩ := (e.mem_map (x := A)).1 hp
    obtain ⟨q, hq', rfl⟩ := (e.mem_map (x := A)).1 hq
    obtain ⟨r, -, rfl⟩ := (e.mem_map (x := P)).1 h1.1
    exact congrArg _ (hA.2 p q hp' hq' ⟨r, (hle _ _).1 h1, (hle _ _).1 h2⟩)
  · intro h A hNA hA hAC
    refine (sizeLtIn_iff htr ⟨A, hNA⟩ δ).2 (h ⟨A, hNA⟩ ⟨e.subset_iff.1 hA, ?_⟩)
    rintro p q hp hq ⟨r, h1, h2⟩
    exact Subtype.ext (hAC p q (e.mem_iff.2 hp) (e.mem_iff.2 hq) ⟨r, (hle _ _).2 h1, (hle _ _).2 h2⟩)

/-- The chain condition is absolute for an end embedding whose range contains the subsets of its
elements. -/
theorem _root_.SetModel.EndEmb.Full.isCC_iff {W : Type*} [L.Structure W] [IsZF W] {e : EndEmb W V}
    (he : e.Full) {P R δ : W} : IsCC (e P) (e R) (e δ) ↔ IsCC P R δ := by
  constructor
  · intro h A hA
    refine he.sizeLt_iff.1 (h _ ⟨e.subset_iff.2 hA.1, ?_⟩)
    rintro p q hp hq ⟨r, h1, h2⟩
    obtain ⟨p, hp', rfl⟩ := e.mem_map.1 hp
    obtain ⟨q, hq', rfl⟩ := e.mem_map.1 hq
    obtain ⟨r, -, rfl⟩ := e.mem_map.1 h1.1
    exact congrArg _ (hA.2 p q hp' hq' ⟨r, e.le_iff.1 h1, e.le_iff.1 h2⟩)
  · intro h A hA
    obtain ⟨A, rfl⟩ := he _ _ hA.1
    refine he.sizeLt_iff.2 (h _ ⟨e.subset_iff.1 hA.1, ?_⟩)
    rintro p q hp hq ⟨r, h1, h2⟩
    exact e.inj (hA.2 _ _ (e.mem_iff.2 hp) (e.mem_iff.2 hq) ⟨e r, e.le_iff.2 h1, e.le_iff.2 h2⟩)

end ZF

/-- A set `D` of conditions has a maximal antichain `A`: every element of `D` is compatible with an
element of `A`. -/
theorem exists_maximal_ac [IsZFC V] {P R D : V} (hP : IsPoset P R) (hD : D ⊆ P) :
    ∃ A, A ⊆ D ∧ IsAC P R A ∧ ∀ d, d ∈ D → ∃ a, a ∈ A ∧ ∃ r, Le P R r a ∧ Le P R r d := by
  obtain ⟨α, f, hα, hf, hr, -⟩ := exists_ordinal_enum D
  -- `c ξ = ∅` if the element with the index `ξ` belongs to the antichain
  let H : V → V → V := fun ξ h => tr (∀ η, η ∈ ξ → app h η = ∅ →
    ¬ ∃ r, Le P R r (app f η) ∧ Le P R r (app f ξ))
  have hH : DT fun c : Fin 2 → V => H (c 0) (c 1) := by prove_def
  let c : V → V := recV H
  have hcd : DT fun d : Fin 1 → V => c (d 0) := by prove_def
  have hc : ∀ ξ, c ξ = ∅ ↔ ∀ η, η ∈ ξ → c η = ∅ →
      ¬ ∃ r, Le P R r (app f η) ∧ Le P R r (app f ξ) := fun ξ => by
    change recV H ξ = ∅ ↔ _
    rw [recV_eq ξ hH]
    refine tr_eq_empty.trans (forall_congr' fun η => imp_congr_right fun hη => ?_)
    rw [app_lam hη hcd]
  have hmem : ∀ d, d ∈ D ↔ ∃ ξ, ξ ∈ α ∧ d = app f ξ := fun d => by
    rw [← hr, mem_ran]
    constructor
    · rintro ⟨ξ, h⟩
      have h1 := (opair_mem_prod.1 (hf.1 _ h)).1
      exact ⟨ξ, h1, (hf.opair_mem_iff h1).1 h⟩
    · rintro ⟨ξ, h, rfl⟩; exact ⟨ξ, hf.opair_app_mem h⟩
  have hA : ∀ d, d ∈ sep D (fun d => ∃ ξ, ξ ∈ α ∧ d = app f ξ ∧ c ξ = ∅) ↔
      d ∈ D ∧ ∃ ξ, ξ ∈ α ∧ d = app f ξ ∧ c ξ = ∅ := fun d => mem_sep
  refine ⟨sep D fun d => ∃ ξ, ξ ∈ α ∧ d = app f ξ ∧ c ξ = ∅, fun d hd => ((hA d).1 hd).1,
    ⟨fun d hd => hD d ((hA d).1 hd).1, ?_⟩, fun d hd => ?_⟩
  · rintro p q hp hq ⟨r, h1, h2⟩
    obtain ⟨-, ξ, hξ, rfl, h3⟩ := (hA p).1 hp
    obtain ⟨-, η, hη, rfl, h4⟩ := (hA q).1 hq
    rcases (hα.mem hξ).trichotomy (hα.mem hη) with h | rfl | h
    · exact ((hc η).1 h4 ξ h h3 ⟨r, h1, h2⟩).elim
    · rfl
    · exact ((hc ξ).1 h3 η h h4 ⟨r, h2, h1⟩).elim
  · obtain ⟨ξ, hξ, rfl⟩ := (hmem d).1 hd
    by_cases h : c ξ = ∅
    · exact ⟨_, (hA _).2 ⟨hd, ξ, hξ, rfl, h⟩, _, hP.refl (hD _ hd), hP.refl (hD _ hd)⟩
    · rw [hc] at h
      push Not at h
      obtain ⟨η, hη, h1, h2⟩ := h
      have h3 := hα.trans hη hξ
      exact ⟨_, (hA _).2 ⟨(hmem _).2 ⟨η, h3, rfl⟩, η, h3, rfl, h1⟩, h2⟩

end ChainCondition

/-! ### Generic extensions of inner models -/

section GenData

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The class `N[g]` of the values of the names of `N` for the filter `g`. -/
def extCls (N : V → Prop) (g x : V) : Prop := ∃ τ, N τ ∧ x = ev g τ

/-- `g` is an `N`-generic filter on the forcing notion `(P, R)` of the inner model `N`. -/
structure GenData (N : V → Prop) (P R g : V) : Prop where
  inner : IsInnerModel N
  mem_P : N P
  mem_R : N R
  isPoset : IsPoset P R
  generic : IsGenericOver N P R g

variable {N : V → Prop} {P R g : V}

theorem IsForcingExt.genData (hN : IsInnerModel N) (h : IsForcingExt N P R g) : GenData N P R g :=
  ⟨hN, h.mem_P, h.mem_R, h.isPoset, h.generic⟩

namespace GenData

variable [IsZFC (classSub N)] (h : GenData N P R g)

/-- The forcing notion `(P, R)` in the structure `(N, ∈)`. -/
def notion : ForcingNotion (classSub N) where
  P := ⟨P, h.mem_P⟩
  R := ⟨R, h.mem_R⟩
  isPoset := (h.inner.emb.isPoset_iff (P := ⟨P, h.mem_P⟩) (R := ⟨R, h.mem_R⟩)).1 h.isPoset

/-- The filter `g`, as a generic filter over the structure `(N, ∈)`. -/
def filter : Generic h.notion where
  carrier := {p | (p : V) ∈ g}
  mem_P := fun hp => coe_mem_coe.1 (h.generic.subset _ hp)
  up := fun hp hpq => h.generic.up _ _ hp (h.inner.emb.le_iff.2 hpq)
  dir := fun {p q} hp hq => by
    obtain ⟨r, hr, h1, h2⟩ := h.generic.dir _ _ hp hq
    exact ⟨⟨r, h.inner.trans _ _ h.mem_P h1.1⟩, hr, h.inner.emb.le_iff.1 h1, h.inner.emb.le_iff.1 h2⟩
  meets := fun D hD => by
    obtain ⟨p, hp, hpD⟩ := h.generic.meets _ (D ∩ h.notion.P).property
      (h.inner.emb.subset_iff.2 fun z hz => (mem_inter.1 hz).2) fun p hp => by
        obtain ⟨p, hp', rfl⟩ := (h.inner.emb.mem_map (x := h.notion.P)).1 hp
        obtain ⟨d, h1, h2⟩ := hD p hp'
        exact ⟨d, coe_mem_coe.2 (mem_inter.2 ⟨h1, h2.1⟩), h.inner.emb.le_iff.2 h2⟩
    exact ⟨⟨p, h.inner.trans _ _ h.mem_P (h.generic.subset _ hp)⟩,
      (mem_inter.1 (coe_mem_coe.1 hpD)).1, hp⟩

theorem mem_filter {p : classSub N} : p ∈ h.filter ↔ (p : V) ∈ g := Iff.rfl

/-- The end embedding of the generic extension of `(N, ∈)` in `V`. Its range is the class `N[g]`. -/
noncomputable def emb : EndEmb h.filter.Ext V :=
  Generic.evEmb (G := h.filter) h.inner.emb (g := g) fun _ => Iff.rfl

theorem emb_val (τ : classSub N) : h.emb (h.filter.val τ) = ev g τ := rfl

theorem emb_chk (x : classSub N) : h.emb (h.filter.chkEmb x) = x :=
  Generic.evEmb_chk h.inner.emb (fun _ => Iff.rfl) x

theorem extCls_iff {x : V} : extCls N g x ↔ ∃ y, x = h.emb y := by
  constructor
  · rintro ⟨τ, hτ, rfl⟩; exact ⟨h.filter.val ⟨τ, hτ⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨τ, rfl⟩ := h.filter.val_surjective y
    exact ⟨τ, τ.property, rfl⟩

include h in
theorem extCls_of_mem {x : V} (hx : N x) : extCls N g x :=
  h.extCls_iff.2 ⟨_, (h.emb_chk ⟨x, hx⟩).symm⟩

/-- The filter `g` is the image of the generic filter as an element of the extension. -/
theorem emb_gen : h.emb h.filter.gen = g := by
  refine h.emb.eq_of fun u => ⟨fun hu => ?_, ?_⟩
  · let p : classSub N := ⟨u, h.inner.trans _ _ h.mem_P (h.generic.subset _ hu)⟩
    exact ⟨h.filter.chkEmb p, h.filter.chk_mem_gen.2 hu, (h.emb_chk p).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨p, hp, rfl⟩ := h.filter.mem_gen.1 hw
    exact (h.emb_chk p).symm ▸ hp

include h in
theorem extCls_filter : extCls N g g := h.extCls_iff.2 ⟨_, h.emb_gen.symm⟩

omit [IsZFC (classSub N)] in
/-- `N[g]` is the least inner model that contains `N` and `g`. -/
theorem extCls_least {M : V → Prop} (hM : IsInnerModel M) (hNM : ∀ x, N x → M x) (hg : M g) {x : V}
    (hx : extCls N g x) : M x := by
  have := hM.zfc
  obtain ⟨τ, hτ, rfl⟩ := hx
  exact (hM.emb.map_ev ⟨g, hg⟩ ⟨τ, hNM _ hτ⟩) ▸ Subtype.property _

include h in
/-- The class `N[g]` is an inner model. -/
theorem isInnerModel : IsInnerModel (extCls N g) where
  definable := by
    have hN := h.inner.definable
    have hN' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := h.inner.dp
    unfold extCls; prove_def
  trans := fun x y hx hy => by
    obtain ⟨w, rfl⟩ := h.extCls_iff.1 hx
    obtain ⟨w, -, rfl⟩ := h.emb.mem_map.1 hy
    exact h.extCls_iff.2 ⟨w, rfl⟩
  ord := fun α hα => h.extCls_of_mem (h.inner.ord α hα)
  zfc := by
    let f : h.filter.Ext ≃ classSub (extCls N g) := Equiv.ofBijective
      (fun y => ⟨h.emb y, h.extCls_iff.2 ⟨y, rfl⟩⟩)
      ⟨fun y z hyz => h.emb.inj (congrArg Subtype.val hyz), fun ⟨w, hw⟩ => by
        obtain ⟨y, rfl⟩ := h.extCls_iff.1 hw; exact ⟨y, rfl⟩⟩
    exact IsZFC.of_equiv (equivOfMem f fun x y => by
      rw [← SetModel.coe_mem_coe]; exact h.emb.mem_iff)

/-- A condition of `g` forces `x̌ ∈ τ` exactly if `x` belongs to the value of `τ`. -/
theorem mem_ev_iff {x τ : classSub N} :
    (x : V) ∈ ev g τ ↔ ∃ p, p ∈ h.filter ∧ FMem h.notion.P h.notion.R p (chk x) τ := by
  rw [← h.emb_val, ← h.emb_chk x, h.emb.mem_iff]; exact h.filter.val_mem_val

end GenData

namespace IsForcingExt

variable (h : IsForcingExt N P R g) (hN : IsInnerModel N) [IsZFC (classSub N)]

theorem exists_emb (x : V) : ∃ y, x = (h.genData hN).emb y :=
  (h.genData hN).extCls_iff.1 (h.exists_name x)

theorem full : (h.genData hN).emb.Full := fun _ u _ => h.exists_emb hN u

/-- If `V = N[g]`, then `V` is isomorphic to the generic extension of `(N, ∈)`. -/
noncomputable def equiv : (h.genData hN).filter.Ext ≃[L] V :=
  equivOfMem (Equiv.ofBijective (h.genData hN).emb ⟨(h.genData hN).emb.inj, fun w =>
    let ⟨y, hy⟩ := h.exists_emb hN w; ⟨y, hy.symm⟩⟩) fun _ _ => (h.genData hN).emb.mem_iff

@[simp] theorem equiv_apply (y : (h.genData hN).filter.Ext) :
    h.equiv hN y = (h.genData hN).emb y := rfl

/-- A notion that one formula defines in all models has the same meaning in `V = N[g]` and in the
generic extension of `(N, ∈)`. -/
theorem up_iff {n : ℕ} {Q : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hQ : UP Q)
    (c : Fin n → (h.genData hN).filter.Ext) :
    Q ⟨V⟩ (fun i => (h.genData hN).emb (c i)) ↔ Q ⟨(h.genData hN).filter.Ext⟩ c := by
  obtain ⟨φ, hφ⟩ := hQ
  rw [hφ, hφ]
  exact realize_emb (h.equiv hN).toElementaryEmbedding φ c

end IsForcingExt

end GenData

end Woodin2019
