module

public import Woodin2019.Defs
public import SetModel.Forcing.Distributive
public import SetModel.Forcing.GenericExtension

/-!
# Distributive forcing

* `IsDistr P R I`: a family of dense open sets of the forcing notion `(P, R)`, indexed by the set `I`,
  has a dense intersection. For an ordinal `γ` this says that `(P, R)` is `(γ, ∞)`-distributive.
* `IsDistr.mono`, `IsDistr.bigU`: the change of the index set.
* `Generic.exists_eq_chk_of_distr`: such a forcing notion adds no functions from `I` to a set of the
  ground model. `Generic.exists_eq_chk_of_values`: the same for functions with values in the ground
  model. `Generic.exists_eq_chk_subset`: it adds no subsets of `I`.
* `Generic.exists_below`: a family of conditions of the generic filter, indexed by `I`, has a lower
  bound in the filter.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The forcing notion `(P, R)` is **distributive** for families indexed by `I`: if the sets
`D_i = {q : ⟨i, q⟩ ∈ D}` are dense and open for all `i ∈ I`, then `⋂_{i ∈ I} D_i` is dense. For an
ordinal `I = γ` this is the notion of a `(γ, ∞)`-distributive forcing notion. -/
def IsDistr (P R I : V) : Prop :=
  ∀ D : V, (∀ i, i ∈ I → ∀ p, p ∈ P → ∃ q, Le P R q p ∧ opair i q ∈ D) →
    (∀ i q r, i ∈ I → opair i q ∈ D → Le P R r q → opair i r ∈ D) →
    ∀ p, p ∈ P → ∃ q, Le P R q p ∧ ∀ i, i ∈ I → opair i q ∈ D

@[defn] protected theorem DP.isDistr {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => IsDistr (f c) (g c) (h c) := by unfold IsDistr; prove_def

end Defs

variable {V : Type u} [L.Structure V] [IsZFC V]

theorem IsDistr.mono {P R I J : V} (hP : IsPoset P R) (h : IsDistr P R I) (hJ : J ≼ᶜ I) :
    IsDistr P R J := by
  obtain ⟨e, he, hinj⟩ := hJ
  intro D hd ho p hp
  have hS : ∀ i q, opair i q ∈ sep (prod I P) (fun w => ∀ j, j ∈ J → app e j = pfst w →
      opair j (psnd w) ∈ D) ↔ (i ∈ I ∧ q ∈ P) ∧ ∀ j, j ∈ J → app e j = i → opair j q ∈ D :=
    fun i q => by rw [mem_sep (by prove_def), opair_mem_prod, pfst_opair, psnd_opair]
  obtain ⟨q, hq, h1⟩ := h _ (fun i hi p hp => by
      by_cases h : ∃ j, j ∈ J ∧ app e j = i
      · obtain ⟨j, hj, rfl⟩ := h
        obtain ⟨q, hq, h1⟩ := hd j hj p hp
        exact ⟨q, hq, (hS _ q).2 ⟨⟨hi, hq.1⟩, fun j' hj' h2 => hinj _ _ hj' hj h2 ▸ h1⟩⟩
      · exact ⟨p, hP.2.1 p hp, (hS i p).2 ⟨⟨hi, hp⟩, fun j hj h1 => (h ⟨j, hj, h1⟩).elim⟩⟩)
    (fun i q r hi h1 hr => (hS i r).2 ⟨⟨hi, hr.1⟩, fun j hj h2 =>
      ho j q r hj (((hS i q).1 h1).2 j hj h2) hr⟩) p hp
  exact ⟨q, hq, fun j hj => ((hS _ q).1 (h1 _ (he.app_mem hj))).2 j hj rfl⟩

/-- If a forcing notion is distributive for `I` and for each of the sets `F(i)`, `i ∈ I`, then it is
distributive for the union of the sets `F(i)`. -/
theorem IsDistr.bigU {P R I : V} {F : V → V} (h : IsDistr P R I)
    (hF : DT fun c : Fin 1 → V => F (c 0)) (h' : ∀ i, i ∈ I → IsDistr P R (F i)) :
    IsDistr P R (bigU I F) := by
  intro D hd ho p hp
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  have hS : ∀ i q, opair i q ∈ sep (prod I P) (fun w => ∀ j, j ∈ F (pfst w) → opair j (psnd w) ∈ D) ↔
      (i ∈ I ∧ q ∈ P) ∧ ∀ j, j ∈ F i → opair j q ∈ D :=
    fun i q => by rw [mem_sep (by prove_def), opair_mem_prod, pfst_opair, psnd_opair]
  have hU : ∀ i j, i ∈ I → j ∈ F i → j ∈ SetModel.bigU I F := fun i j hi hj =>
    (mem_bigU hF).2 ⟨i, hi, hj⟩
  obtain ⟨q, hq, h1⟩ := h _ (fun i hi p hp => by
      obtain ⟨q, hq, h1⟩ := h' i hi D (fun j hj => hd j (hU i j hi hj))
        (fun j q r hj => ho j q r (hU i j hi hj)) p hp
      exact ⟨q, hq, (hS i q).2 ⟨⟨hi, hq.1⟩, h1⟩⟩)
    (fun i q r hi h1 hr => (hS i r).2 ⟨⟨hi, hr.1⟩, fun j hj =>
      ho j q r (hU i j hi hj) (((hS i q).1 h1).2 j hj) hr⟩) p hp
  refine ⟨q, hq, fun j hj => ?_⟩
  obtain ⟨i, hi, hj⟩ := (mem_bigU hF).1 hj
  exact ((hS i q).1 (h1 i hi)).2 j hj

/-- A distributive forcing notion adds no functions from `I` to a set of the ground model. -/
theorem _root_.SetModel.Generic.exists_eq_chk_of_distr {ℙ : ForcingNotion V} (G : Generic ℙ)
    {I Y : V} (hc : IsDistr ℙ.P ℙ.R I) {f : G.Ext}
    (hf : IsFunc f (G.val (chk I)) (G.val (chk Y))) :
    ∃ f₀, IsFunc f₀ I Y ∧ f = G.val (chk f₀) := by
  have hP := ℙ.isPoset
  obtain ⟨τ, rfl⟩ := G.val_surjective f
  obtain ⟨φ, hφ, -⟩ :=
    (by unfold opair; prove_same :
      DP2 (fun c : Fin 3 → G.Ext => opair (c 0) (c 1) ∈ c 2) fun c : Fin 3 → G.Ext =>
        opair (c 0) (c 1) ∈ c 2)
  let F : V → V → V → Prop := fun q i y => Forces ℙ.P ℙ.R φ q ![chk i, chk y, τ]
  have hF : ∀ {n : ℕ} {f g h : (Fin n → V) → V},
      DT f → DT g → DT h → DP fun c => F (f c) (g c) (h c) := by
    intro n f g h hf hg hh
    refine (DP.forces φ (v := ![fun c => chk (g c), fun c => chk (h c), fun _ => τ]) (.const _)
      (.const _) hf ?_).congr fun c => iff_of_eq (congrArg (Forces ℙ.P ℙ.R φ (f c)) ?_)
    · intro i; fin_cases i
      · exact (by prove_def : DT fun c => chk (g c))
      · exact (by prove_def : DT fun c => chk (h c))
      · exact .const _
    · ext i; fin_cases i <;> rfl
  have hval : ∀ i y, opair (G.val (chk i)) (G.val (chk y)) ∈ G.val τ ↔ ∃ q, q ∈ G ∧ F q i y :=
      fun i y => by
    have h1 := G.realize_iff φ ![chk i, chk y, τ]
    rw [show (fun j => G.val (![chk i, chk y, τ] j)) = ![G.val (chk i), G.val (chk y), G.val τ]
        from by
      ext j; fin_cases j <;> rfl, ← hφ] at h1
    exact h1
  let D : V → V → Prop :=
    fun i q => q ∈ ℙ.P ∧ ((∃ y, F q i y) ∨ ∀ r, Le ℙ.P ℙ.R r q → ∀ y, ¬ F r i y)
  have hDd : DP fun c : Fin 2 → V => D (c 0) (c 1) := by prove_def
  have hD' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => D (f c) (g c) :=
    fun hf hg => DP.comp₂ hDd hf hg
  have hS : ∀ i q, opair i q ∈ sep (prod I ℙ.P) (fun w => D (pfst w) (psnd w)) ↔
      (i ∈ I ∧ q ∈ ℙ.P) ∧ D i q := fun i q => by
    rw [mem_sep (by prove_def), opair_mem_prod, pfst_opair, psnd_opair]
  obtain ⟨q, hq, h1⟩ := G.meets' (D := fun q => ∀ i, i ∈ I → D i q) (by prove_def) fun p hp => by
    obtain ⟨q, hq, h⟩ := hc _ (fun i hi p hp => by
      by_cases h : ∃ r, Le ℙ.P ℙ.R r p ∧ ∃ y, F r i y
      · obtain ⟨r, hr, h⟩ := h; exact ⟨r, hr, (hS i r).2 ⟨⟨hi, hr.1⟩, hr.1, .inl h⟩⟩
      · push Not at h; exact ⟨p, hP.refl hp, (hS i p).2 ⟨⟨hi, hp⟩, hp, .inr h⟩⟩)
      (fun i q r hi h hr => (hS i r).2 ⟨⟨hi, hr.1⟩, hr.1, ((hS i q).1 h).2.2.imp
        (fun ⟨y, h⟩ => ⟨y, Forces.mono hP h hr⟩) fun h r' hr' => h r' (hP.trans hr' hr)⟩) p hp
    exact ⟨q, hq, fun i hi => ((hS i q).1 (h i hi)).2⟩
  -- the values are decided by `q`
  have h2 : ∀ i, i ∈ I → ∃ y, F q i y := fun i hi => by
    refine (h1 i hi).2.resolve_right fun h => ?_
    obtain ⟨y, hy, -⟩ := hf.2 (G.val (chk i)) (by simpa)
    obtain ⟨-, y, -, rfl⟩ := opair_mem_prod.1 (hf.1 _ hy) |>.imp_right fun h => G.mem_val_chk.1 h
    obtain ⟨r, hr, h3⟩ := (hval i y).1 hy
    obtain ⟨r', -, h4, h5⟩ := G.dir hq hr
    exact h r' h4 y (Forces.mono hP h3 h5)
  have h3 : ∀ i y, F q i y → opair (G.val (chk i)) (G.val (chk y)) ∈ G.val τ :=
    fun i y h => (hval i y).2 ⟨q, hq, h⟩
  let f₀ : V := sep (prod I Y) fun p => ∃ i, ∃ y, p = opair i y ∧ F q i y
  have hf₀ : ∀ i y, opair i y ∈ f₀ ↔ (i ∈ I ∧ y ∈ Y) ∧ F q i y := fun i y => by
    rw [show f₀ = sep (prod I Y) fun p => ∃ i, ∃ y, p = opair i y ∧ F q i y from rfl, mem_sep,
      opair_mem_prod]
    refine and_congr_right fun _ => ⟨?_, fun h => ⟨i, y, rfl, h⟩⟩
    rintro ⟨i', y', h, h'⟩
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h
    exact h'
  have hfn : IsFunc f₀ I Y := by
    refine ⟨fun p hp => ((mem_sep).1 hp).1, fun i hi => ?_⟩
    obtain ⟨y, hy⟩ := h2 i hi
    have h4 := h3 i y hy
    have hyY : y ∈ Y := by simpa using (opair_mem_prod.1 (hf.1 _ h4)).2
    refine ⟨y, (hf₀ i y).2 ⟨⟨hi, hyY⟩, hy⟩, fun y' hy' => ?_⟩
    have h5 := h3 i y' ((hf₀ i y').1 hy').2
    have hi' : G.val (chk i) ∈ G.val (chk I) := by simpa
    have h6 := ((hf.opair_mem_iff hi').1 h5).trans ((hf.opair_mem_iff hi').1 h4).symm
    simpa using h6
  refine ⟨f₀, hfn, ?_⟩
  have hfn' : IsFunc (G.val (chk f₀)) (G.val (chk I)) (G.val (chk Y)) := G.chkEmb.isFunc_iff.2 hfn
  refine hf.ext hfn' fun u hu => ?_
  obtain ⟨i, hi, rfl⟩ := G.mem_val_chk.1 hu
  have h4 := h3 i _ ((hf₀ i _).1 (hfn.opair_app_mem hi)).2
  rw [← (hf.opair_mem_iff hu).1 h4]
  exact G.chkEmb.map_app f₀ i

variable {ℙ : ForcingNotion V} (G : Generic ℙ) {I : V}

/-- A distributive forcing notion adds no functions on `I` with values in the ground model. -/
theorem _root_.SetModel.Generic.exists_eq_chk_of_values (hc : IsDistr ℙ.P ℙ.R I) {f : G.Ext}
    (hf : IsFn f (G.chkEmb I)) (hv : ∀ x, x ∈ G.chkEmb I → ∃ y, app f x = G.chkEmb y) :
    ∃ f₀, IsFn f₀ I ∧ f = G.chkEmb f₀ := by
  obtain ⟨β, hβ⟩ := G.isGenExt.exists_eq_of_isOrd ℙ.isPoset G.isGen (isOrd_rk (ran f))
  have hβo : IsOrd β := G.chkEmb.isOrd_iff.1 (hβ ▸ isOrd_rk _)
  obtain ⟨f₀, hf₀, h⟩ := G.exists_eq_chk_of_distr hc (Y := Vs β) (f := f) (hf.isFunc fun x hx => by
    obtain ⟨y, hy⟩ := hv x hx
    rw [hy]
    refine G.chkEmb.mem_iff.2 ((mem_Vs hβo).2 (G.chkEmb.mem_iff.1 ?_))
    rw [hβ, G.chkEmb.map_rk, ← hy]
    exact rk_mem (mem_ran.2 ⟨x, (hf.opair_mem_iff hx).2 rfl⟩))
  exact ⟨f₀, hf₀.isFn, h⟩

/-- A distributive forcing notion adds no subsets of `I`. -/
theorem _root_.SetModel.Generic.exists_eq_chk_subset (hc : IsDistr ℙ.P ℙ.R I) {A : G.Ext}
    (hA : A ⊆ G.chkEmb I) : ∃ A₀, A₀ ⊆ I ∧ A = G.chkEmb A₀ := by
  obtain ⟨f, hf, h1⟩ := exists_fn (G.chkEmb I) (R := fun x y => (x ∈ A ∧ y = ∅) ∨
    (x ∉ A ∧ y = succ ∅)) (fun x _ => by
      by_cases h : x ∈ A
      · exact ⟨_, .inl ⟨h, rfl⟩⟩
      · exact ⟨_, .inr ⟨h, rfl⟩⟩) (by prove_def)
  obtain ⟨f₀, hf₀, rfl⟩ := G.exists_eq_chk_of_values hc hf fun x hx => by
    rcases h1 x hx with h | h
    · exact ⟨∅, h.2.trans G.chkEmb.map_empty.symm⟩
    · exact ⟨succ ∅, h.2.trans (by rw [G.chkEmb.map_succ, G.chkEmb.map_empty])⟩
  refine ⟨sep I fun x => app f₀ x = ∅, fun x hx => ((mem_sep).1 hx).1, ext fun x => ?_⟩
  have h2 : ∀ x, x ∈ I → (G.chkEmb x ∈ A ↔ app f₀ x = ∅) := fun x hx => by
    have h3 := h1 _ (G.chkEmb.mem_iff.2 hx)
    rw [← G.chkEmb.map_app] at h3
    constructor
    · intro h
      refine G.chkEmb.inj ?_
      rw [G.chkEmb.map_empty]
      exact (h3.resolve_right fun h' => h'.1 h).2
    · intro h
      by_contra h4
      have h5 := (h3.resolve_left fun h' => h4 h'.1).2
      rw [h, G.chkEmb.map_empty] at h5
      exact notMem_empty _ (h5 ▸ mem_succ.2 (.inr rfl))
  constructor
  · intro hx
    obtain ⟨x, hx', rfl⟩ := G.chkEmb.mem_map.1 (hA x hx)
    exact G.chkEmb.mem_iff.2 ((mem_sep).2 ⟨hx', (h2 x hx').1 hx⟩)
  · intro hx
    obtain ⟨x, hx', rfl⟩ := G.chkEmb.mem_map.1 hx
    obtain ⟨h3, h4⟩ := (mem_sep).1 hx'
    exact (h2 x h3).2 h4

/-- A family of conditions of the generic filter, indexed by `I`, has a lower bound in the filter. -/
theorem _root_.SetModel.Generic.exists_below (hc : IsDistr ℙ.P ℙ.R I) {h : V}
    (hh : ∀ i, i ∈ I → app h i ∈ G) : ∃ q, q ∈ G ∧ ∀ i, i ∈ I → Le ℙ.P ℙ.R q (app h i) := by
  have hP := ℙ.isPoset
  have hS : ∀ i q, opair i q ∈ sep (prod I ℙ.P) (fun w => Le ℙ.P ℙ.R (psnd w) (app h (pfst w)) ∨
      ∀ r, Le ℙ.P ℙ.R r (psnd w) → ¬ Le ℙ.P ℙ.R r (app h (pfst w))) ↔ (i ∈ I ∧ q ∈ ℙ.P) ∧
      (Le ℙ.P ℙ.R q (app h i) ∨ ∀ r, Le ℙ.P ℙ.R r q → ¬ Le ℙ.P ℙ.R r (app h i)) := fun i q => by
    rw [mem_sep (by prove_def), opair_mem_prod, pfst_opair, psnd_opair]
  obtain ⟨q, hq, h1⟩ := G.meets' (D := fun q => ∀ i, i ∈ I → Le ℙ.P ℙ.R q (app h i) ∨
      ∀ r, Le ℙ.P ℙ.R r q → ¬ Le ℙ.P ℙ.R r (app h i)) (by prove_def) fun p hp => by
    obtain ⟨q, hq, h1⟩ := hc _ (fun i hi p hp => by
        by_cases h2 : ∃ r, Le ℙ.P ℙ.R r p ∧ Le ℙ.P ℙ.R r (app h i)
        · obtain ⟨r, hr, h3⟩ := h2
          exact ⟨r, hr, (hS i r).2 ⟨⟨hi, hr.1⟩, .inl h3⟩⟩
        · push Not at h2
          exact ⟨p, hP.refl hp, (hS i p).2 ⟨⟨hi, hp⟩, .inr h2⟩⟩)
      (fun i q r hi h1 hr => (hS i r).2 ⟨⟨hi, hr.1⟩, ((hS i q).1 h1).2.imp (fun h => hP.trans hr h)
        fun h r' hr' => h r' (hP.trans hr' hr)⟩) p hp
    exact ⟨q, hq, fun i hi => ((hS i q).1 (h1 i hi)).2⟩
  refine ⟨q, hq, fun i hi => (h1 i hi).resolve_right fun h2 => ?_⟩
  obtain ⟨r, -, hr, hr'⟩ := G.dir hq (hh i hi)
  exact h2 r hr hr'


end Woodin2019
