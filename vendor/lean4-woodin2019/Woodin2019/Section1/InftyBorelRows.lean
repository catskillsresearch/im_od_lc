module

public import Woodin2019.Section1.InftyBorelFamilies
public import Woodin2019.Section1.InftyBorelPermutations

/-!
# Reals as sequences of reals (Section 1.6)

A real `z ∈ ω^ω` codes the sequence of its rows `rwR z i : n ↦ z(pr(i, n))`, `i < ω`, and so a point
of `(ω^ω)^ω`.

* `jnR Z`: a real with the rows `Z(i)`, for `Z : ω → ω^ω`.
* `Exd s z`: the rows of `z` extend the finite sequence `s` of reals.
* `rwZ k z`, `rwP ρ z`, `rwM k x y`: the real with the rows of `z` below `k` and the row `0` from
  `k` on, the real with the rows `z_{ρ(i)}`, and the real with the rows of `x` below `k` and those
  of `y` from `k` on.
* `DepOn k A`: the set `A ⊆ ω^ω` depends only on the rows below `k`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Rows -/

/-- The row `n ↦ z(pr(i, n))` of the real `z`. -/
noncomputable def rwR (z i : V) : V := lam omega fun n => app z (pr i n)

/-- The real with the rows `Z(i)`, `i < ω`. -/
noncomputable def jnR (Z : V) : V := lam omega fun l => app (app Z (prl l)) (prr l)

/-- The rows of the real `z` extend the sequence `s` of reals. -/
def Exd (s z : V) : Prop := ∀ i, i ∈ dom s → rwR z i = app s i

variable (V) in
/-- The real with the value `0`. -/
noncomputable def zrR : V := lam omega fun _ => ∅

open Classical in
/-- The real with the rows of `z` below `k`, and the row `0` from `k` on. -/
noncomputable def rwZ (k z : V) : V := jnR (lam omega fun i => if i ∈ k then rwR z i else zrR V)

/-- The real with the rows `z_{ρ(i)}`. -/
noncomputable def rwP (ρ z : V) : V := jnR (lam omega fun i => rwR z (app ρ i))

open Classical in
/-- The real with the rows of `x` below `k` and the rows of `y` from `k` on. -/
noncomputable def rwM (k x y : V) : V :=
  jnR (lam omega fun i => if i ∈ k then rwR x i else rwR y i)

/-- The set `A` of reals depends only on the rows below `k`. -/
def DepOn (k A : V) : Prop := ∀ z z', z ∈ Rl V → z' ∈ Rl V →
  (∀ i, i ∈ k → rwR z i = rwR z' i) → z ∈ A → z' ∈ A

section Def

open Classical

variable {f g h : (Fin n → V) → V}

@[defn] protected theorem DT.rwR (hf : DT f) (hg : DT g) : DT fun c => rwR (f c) (g c) := by
  unfold Woodin2019.rwR; prove_def

@[defn] protected theorem DT.jnR (hf : DT f) : DT fun c => jnR (f c) := by
  unfold Woodin2019.jnR; prove_def

@[defn] protected theorem DP.exd (hf : DT f) (hg : DT g) : DP fun c => Exd (f c) (g c) := by
  unfold Woodin2019.Exd; prove_def

@[defn] protected theorem DT.zrR : DT fun _ : Fin n → V => zrR V := .const _

@[defn] protected theorem DT.rwZ (hf : DT f) (hg : DT g) : DT fun c => rwZ (f c) (g c) := by
  unfold Woodin2019.rwZ; prove_def

@[defn] protected theorem DT.rwP (hf : DT f) (hg : DT g) : DT fun c => rwP (f c) (g c) := by
  unfold Woodin2019.rwP; prove_def

@[defn] protected theorem DT.rwM (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => rwM (f c) (g c) (h c) := by unfold Woodin2019.rwM; prove_def

@[defn] protected theorem DP.depOn (hf : DT f) (hg : DT g) : DP fun c => DepOn (f c) (g c) := by
  unfold Woodin2019.DepOn; prove_def

end Def

section Uniform

open Classical

variable {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.rwR (hf : UT f) (hg : UT g) :
    UT fun A c => rwR (f A c) (g A c) := by unfold Woodin2019.rwR; prove_up

@[defnu] protected theorem UT.jnR (hf : UT f) : UT fun A c => jnR (f A c) := by
  unfold Woodin2019.jnR; prove_up

@[defnu] protected theorem UP.exd (hf : UT f) (hg : UT g) :
    UP fun A c => Exd (f A c) (g A c) := by unfold Woodin2019.Exd; prove_up

@[defnu] protected theorem UT.zrR : UT fun (A : ZModel.{u}) (_ : Fin n → A) => zrR A := by
  unfold Woodin2019.zrR; prove_up

@[defnu] protected theorem UT.rwZ (hf : UT f) (hg : UT g) :
    UT fun A c => rwZ (f A c) (g A c) := by unfold Woodin2019.rwZ; prove_up

@[defnu] protected theorem UT.rwP (hf : UT f) (hg : UT g) :
    UT fun A c => rwP (f A c) (g A c) := by unfold Woodin2019.rwP; prove_up

@[defnu] protected theorem UT.rwM (hf : UT f) (hg : UT g) (hh : UT h) :
    UT fun A c => rwM (f A c) (g A c) (h A c) := by unfold Woodin2019.rwM; prove_up

@[defnu] protected theorem UT.atR (hf : UT f) : UT fun A c => atR (f A c) := by
  unfold Woodin2019.atR; prove_up

end Uniform

section Rows

variable {s z z' x y i k ρ Z A m : V}

theorem app_rwR {l : V} (hl : l ∈ (omega : V)) : app (rwR z i) l = app z (pr i l) := app_lam hl

theorem rwR_mem (hz : z ∈ Rl V) (hi : i ∈ (omega : V)) : rwR z i ∈ Rl V :=
  mem_Rl.2 ((isFn_lam _).isFunc fun n hn => by
    rw [app_lam hn]; exact (mem_Rl.1 hz).app_mem (pr_mem hi hn))

theorem jnR_mem (hZ : IsFunc Z omega (Rl V)) : jnR Z ∈ Rl V :=
  mem_Rl.2 ((isFn_lam _).isFunc fun l hl => by
    rw [app_lam hl]; exact (mem_Rl.1 (hZ.app_mem (prl_mem l))).app_mem (prr_mem l))

theorem rwR_jnR (hZ : IsFunc Z omega (Rl V)) (hi : i ∈ (omega : V)) : rwR (jnR Z) i = app Z i := by
  have h1 := mem_Rl.1 (hZ.app_mem hi)
  refine (mem_Rl.1 (rwR_mem (jnR_mem hZ) hi)).ext h1 fun n hn => ?_
  rw [app_rwR hn, jnR, app_lam (pr_mem hi hn), prl_pr hi hn, prr_pr hi hn]

theorem zrR_mem : zrR V ∈ Rl V :=
  mem_Rl.2 ((isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact empty_mem_omega)

open Classical in
theorem ib_rwZ_aux (hz : z ∈ Rl V) :
    IsFunc (lam omega fun i => if i ∈ k then rwR z i else zrR V) omega (Rl V) :=
  (isFn_lam _).isFunc fun i hi => by
    rw [app_lam hi]; split_ifs <;> [exact rwR_mem hz hi; exact zrR_mem]

theorem rwZ_mem (hz : z ∈ Rl V) : rwZ k z ∈ Rl V := jnR_mem (ib_rwZ_aux hz)

theorem rwR_rwZ (hz : z ∈ Rl V) (hi : i ∈ (omega : V)) (hik : i ∈ k) :
    rwR (rwZ k z) i = rwR z i := by
  classical
  rw [rwZ, rwR_jnR (ib_rwZ_aux hz) hi, app_lam hi, ite_eq_left hik]

/-- The real `rwZ k z` depends only on the rows of `z` below `k`. -/
theorem rwZ_congr (h : ∀ i, i ∈ k → rwR z i = rwR z' i) : rwZ k z = rwZ k z' := by
  classical
  unfold rwZ
  congr 1
  refine lam_congr fun i _ => ?_
  by_cases hi : i ∈ k
  · rw [ite_eq_left hi, ite_eq_left hi, h i hi]
  · rw [ite_eq_right hi, ite_eq_right hi]

theorem ib_rwP_aux (hz : z ∈ Rl V) (hρ : IsFunc ρ omega omega) :
    IsFunc (lam omega fun i => rwR z (app ρ i)) omega (Rl V) :=
  (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact rwR_mem hz (hρ.app_mem hi)

theorem rwP_mem (hz : z ∈ Rl V) (hρ : IsFunc ρ omega omega) : rwP ρ z ∈ Rl V :=
  jnR_mem (ib_rwP_aux hz hρ)

theorem rwR_rwP (hz : z ∈ Rl V) (hρ : IsFunc ρ omega omega) (hi : i ∈ (omega : V)) :
    rwR (rwP ρ z) i = rwR z (app ρ i) := by
  rw [rwP, rwR_jnR (ib_rwP_aux hz hρ) hi, app_lam hi]

open Classical in
theorem ib_rwM_aux (hx : x ∈ Rl V) (hy : y ∈ Rl V) :
    IsFunc (lam omega fun i => if i ∈ k then rwR x i else rwR y i) omega (Rl V) :=
  (isFn_lam _).isFunc fun i hi => by
    rw [app_lam hi]; split_ifs <;> [exact rwR_mem hx hi; exact rwR_mem hy hi]

theorem rwM_mem (hx : x ∈ Rl V) (hy : y ∈ Rl V) : rwM k x y ∈ Rl V := jnR_mem (ib_rwM_aux hx hy)

theorem rwR_rwM_left (hx : x ∈ Rl V) (hy : y ∈ Rl V) (hi : i ∈ (omega : V)) (hik : i ∈ k) :
    rwR (rwM k x y) i = rwR x i := by
  classical
  rw [rwM, rwR_jnR (ib_rwM_aux hx hy) hi, app_lam hi, ite_eq_left hik]

theorem rwR_rwM_right (hx : x ∈ Rl V) (hy : y ∈ Rl V) (hi : i ∈ (omega : V)) (hik : i ∉ k) :
    rwR (rwM k x y) i = rwR y i := by
  classical
  rw [rwM, rwR_jnR (ib_rwM_aux hx hy) hi, app_lam hi, ite_eq_right hik]

/-- The real `rwM k x y` depends only on `y` and the rows of `x` below `k`. -/
theorem rwM_congr {x' : V} (h : ∀ i, i ∈ k → rwR x i = rwR x' i) : rwM k x y = rwM k x' y := by
  classical
  unfold rwM
  congr 1
  refine lam_congr fun i _ => ?_
  by_cases hi : i ∈ k
  · rw [ite_eq_left hi, ite_eq_left hi, h i hi]
  · rw [ite_eq_right hi, ite_eq_right hi]

/-- Every finite sequence of reals has an extension. -/
theorem exists_exd (hs : s ∈ FinSeq (Rl V)) : ∃ z, z ∈ Rl V ∧ Exd s z := by
  classical
  obtain ⟨hd, hf⟩ := mem_FinSeq_dom hs
  have h1 : IsFunc (lam omega fun i => if i ∈ dom s then app s i else zrR V) omega (Rl V) :=
    (isFn_lam _).isFunc fun i hi => by
      rw [app_lam hi]; split_ifs with h <;> [exact hf.app_mem h; exact zrR_mem]
  refine ⟨_, jnR_mem h1, fun i hi => ?_⟩
  have hiω := isOrd_omega.1 _ hd i hi
  rw [rwR_jnR h1 hiω, app_lam hiω, ite_eq_left hi]

/-- The sequence of the rows of `z` below `k` is `sect k z`. -/
theorem sect_mem_FinSeq (hk : k ∈ (omega : V)) (hz : z ∈ Rl V) :
    sect k z ∈ FinSeq (Rl V) ∧ dom (sect k z) = k ∧ Exd (sect k z) z := by
  have h1 : IsFunc (sect k z) k (Rl V) := (isFn_lam _).isFunc fun i hi => by
    rw [app_lam hi]; exact rwR_mem hz (isOrd_omega.1 _ hk i hi)
  refine ⟨mem_FinSeq.2 ⟨k, hk, h1⟩, h1.dom_eq, fun i hi => ?_⟩
  rw [h1.dom_eq] at hi
  exact (app_lam hi).symm

theorem Exd.mono {t : V} (hs : s ∈ FinSeq (Rl V)) (ht : t ∈ FinSeq (Rl V)) (h : s ⊆ t)
    (hz : Exd t z) : Exd s z := fun i hi => by
  have h1 := (mem_FinSeq_dom hs).2
  have h2 := (mem_FinSeq_dom ht).2
  obtain ⟨y, hy⟩ := mem_dom.1 hi
  have h3 : i ∈ dom t := mem_dom.2 ⟨y, h _ hy⟩
  rw [hz i h3]
  exact ((h2.opair_mem_iff h3).1 (h _ (h1.opair_app_mem hi))).symm

/-- If `z` extends `s`, then `s` is a subset of `sect k z` for `k ≥ dom s`. -/
theorem Exd.subset_sect (hs : s ∈ FinSeq (Rl V)) (hz : Exd s z) (hk : dom s ⊆ k) :
    s ⊆ sect k z := fun p hp => by
  obtain ⟨i, hi, rfl⟩ := (mem_FinSeq_dom hs).2.isFn.mem_iff.1 hp
  have h1 : IsFn (sect k z) k := isFn_lam _
  refine h1.mem_iff.2 ⟨i, hk i hi, ?_⟩
  rw [sect, app_lam (hk i hi), ← hz i hi]; rfl

/-- Two reals that extend the same sequence `s` agree on the rows below `dom s`. -/
theorem Exd.eq (hz : Exd s z) (hz' : Exd s z') : ∀ i, i ∈ dom s → rwR z i = rwR z' i :=
  fun i hi => (hz i hi).trans (hz' i hi).symm

theorem DepOn.mono (h : DepOn k A) (hkm : k ⊆ m) : DepOn m A := fun z z' hz hz' h1 =>
  h z z' hz hz' fun i hi => h1 i (hkm i hi)

theorem DepOn.iff (h : DepOn k A) (hz : z ∈ Rl V) (hz' : z' ∈ Rl V)
    (h1 : ∀ i, i ∈ k → rwR z i = rwR z' i) : z ∈ A ↔ z' ∈ A :=
  ⟨h z z' hz hz' h1, h z' z hz' hz fun i hi => (h1 i hi).symm⟩

/-- The set `A` depends only on the rows below `k` exactly if `A` contains `z` if it contains
`rwZ k z`, and conversely. -/
theorem depOn_iff (hk : k ∈ (omega : V)) :
    DepOn k A ↔ ∀ z, z ∈ Rl V → (rwZ k z ∈ A ↔ z ∈ A) := by
  constructor
  · intro h z hz
    exact h.iff (rwZ_mem hz) hz fun i hi => rwR_rwZ hz (isOrd_omega.1 _ hk i hi) hi
  · intro h z z' hz hz' h1 hzA
    rw [← h z' hz', ← rwZ_congr h1, h z hz]; exact hzA

end Rows

/-! ### Absoluteness -/

section Absolute

open Classical

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

theorem map_rwR (z i : W) : e (rwR z i) = rwR (e z) (e i) := by
  rw [rwR, e.map_lam (F' := fun n => app (e z) (pr (e i) n)) fun n _ => by
    rw [e.map_app, e.map_pr], e.map_omega]; rfl

theorem map_jnR (Z : W) : e (jnR Z) = jnR (e Z) := by
  rw [jnR, e.map_lam (F' := fun l => app (app (e Z) (prl l)) (prr l)) fun n _ => by
    rw [e.map_app, e.map_app, e.map_prl, e.map_prr], e.map_omega]; rfl

theorem map_zrR : e (zrR W) = zrR U := by
  rw [zrR, e.map_lam (F' := fun _ => ∅) fun n _ => e.map_empty, e.map_omega]; rfl

theorem map_rwZ (k z : W) : e (rwZ k z) = rwZ (e k) (e z) := by
  rw [rwZ, map_jnR, e.map_lam (F' := fun i => if i ∈ e k then rwR (e z) i else zrR U) fun i _ => ?_,
    e.map_omega]
  · rfl
  · rw [apply_ite e, map_rwR, map_zrR]; exact if_congr e.mem_iff.symm rfl rfl

theorem map_rwP (ρ z : W) : e (rwP ρ z) = rwP (e ρ) (e z) := by
  rw [rwP, map_jnR, e.map_lam (F' := fun i => rwR (e z) (app (e ρ) i)) fun i _ => by
    rw [map_rwR, e.map_app], e.map_omega]; rfl

theorem map_rwM (k x y : W) : e (rwM k x y) = rwM (e k) (e x) (e y) := by
  rw [rwM, map_jnR, e.map_lam (F' := fun i => if i ∈ e k then rwR (e x) i else rwR (e y) i)
    fun i _ => ?_, e.map_omega]
  · rfl
  · rw [apply_ite e, map_rwR, map_rwR]; exact if_congr e.mem_iff.symm rfl rfl

theorem map_atR (x : W) : e (atR x) = atR (e x) := by
  rw [atR, e.map_sep (P' := fun s => s ⊆ e x) fun s _ => e.subset_iff, e.map_FinSeq, e.map_omega]
  rfl

theorem exd_emb {s z : W} : Exd (e s) (e z) ↔ Exd s z := by
  unfold Exd
  rw [← e.map_dom, e.forall_mem]
  exact forall₂_congr fun i _ => by rw [← map_rwR, ← e.map_app, e.eq_iff]

end Absolute

end Woodin2019
