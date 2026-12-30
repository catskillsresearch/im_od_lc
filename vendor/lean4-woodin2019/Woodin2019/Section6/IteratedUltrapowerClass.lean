module

public import Woodin2019.Section6.IteratedUltrapower
public import Woodin2019.Section6.ClassTransfer
public import Woodin2019.Section6.ExtenderModelsGeneric

/-!
# The image of the `ω`-th iterate under the first ultrapower embedding

Let `(M_n, U_n)`, for `n ≤ ω`, be the iterates of `(N, U)`. An index is a pair `(m, f)` of a natural number
and a function `f` on the finite sequences of ordinals below `κ`; its value in `M_ω` is
`i 0 ω (f)(⟨κ_0, …, κ_{m-1}⟩)`.

* `itV i κ p`: the value of the index `p`; `itE U p q`: the relation on the indices that corresponds to
  membership (`IsIteration.itV_mem_iff`). It is defined from `U` alone.
* `IsIteration.tail`: the iterates `M_1, M_2, …, M_ω` are the iterates of `(M_1, U_1)`.
* `IsIteration.map_itV`: the image of the value of an index `p` under `j_U = i 0 1` is the value of `j_U(p)` for
  the iterates of `(M_1, U_1)`.
* `IsIteration.map_lim`, `IsIteration.map_crit`: `j_U(i 0 ω (x)) = i 0 ω (x)` and `j_U(κ_n) = κ_{n+1}`.
* `IsIteration.imCls_eq`: `j_U(M_ω) = M_ω`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The value of the index `p = (m, f)` in the last iterate: `i 0 ω (f)(⟨κ_0, …, κ_{m-1}⟩)`. -/
noncomputable def itV (i : V → V → V → V) (κ p : V) : V :=
  app (i ∅ omega (psnd p)) (rst (critS i κ) (pfst p))

/-- The pair `p` is an index: a natural number and a function on the finite sequences of elements of `κ`. -/
def IsIdx (κ p : V) : Prop :=
  pfst p ∈ (omega : V) ∧ p = opair (pfst p) (psnd p) ∧ IsFn (psnd p) (FinSeq κ)

/-- The relation on the indices that corresponds to membership of their values:
`f(s ↾ m) ∈ g(s ↾ n)` for every increasing sequence `s` of length `max(m, n)` of elements of some `A ∈ U`. -/
def itE (U p q : V) : Prop := ∃ A, A ∈ U ∧ ∀ s, s ∈ incS A (pfst p ∪ pfst q) →
  app (psnd p) (rst s (pfst p)) ∈ app (psnd q) (rst s (pfst q))

@[defn] protected theorem DP.isIdx {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsIdx (f c) (g c) := by unfold IsIdx; prove_def

@[defn] protected theorem DP.itE {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => itE (f c) (g c) (h c) := by unfold itE; prove_def

theorem isIdx_opair {κ m f : V} : IsIdx κ (opair m f) ↔ m ∈ (omega : V) ∧ IsFn f (FinSeq κ) := by
  rw [IsIdx, pfst_opair, psnd_opair]
  simp

theorem IsIdx.exists {κ p : V} (h : IsIdx κ p) :
    ∃ m f, m ∈ (omega : V) ∧ IsFn f (FinSeq κ) ∧ p = opair m f := ⟨_, _, h.1, h.2.2, h.2.1⟩

end Defs

/-- Two functions `a` and `b` on a set `D` of indices are equal if they satisfy the same membership relation
and if the elements of their values are values. -/
theorem eq_of_mem_iff {V : Type u} [L.Structure V] [IsZF V] {D : V} {a b : V → V} {R : V → V → Prop}
    (hda : DT fun c : Fin 1 → V => a (c 0)) (hdb : DT fun c : Fin 1 → V => b (c 0))
    (ha : ∀ p, p ∈ D → ∀ q, q ∈ D → (a p ∈ a q ↔ R p q)) (hb : ∀ p, p ∈ D → ∀ q, q ∈ D → (b p ∈ b q ↔ R p q))
    (hsa : ∀ q, q ∈ D → ∀ z, z ∈ a q → ∃ p, p ∈ D ∧ z = a p)
    (hsb : ∀ q, q ∈ D → ∀ z, z ∈ b q → ∃ p, p ∈ D ∧ z = b p) : ∀ p, p ∈ D → a p = b p := by
  have hda' := fun {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) => DT.subst hda (t := fun _ => f) fun _ => hf
  have hdb' := fun {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) => DT.subst hdb (t := fun _ => f) fun _ => hf
  have key : ∀ y p, p ∈ D → a p = y → b p = y := by
    refine mem_induction (P := fun y => ∀ p, p ∈ D → a p = y → b p = y) (by prove_def) fun y ih p hp hy => ?_
    subst hy
    refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := hsb p hp z hz
      have h1 := (ha q hq p hp).2 ((hb q hq p hp).1 hz)
      rwa [ih _ h1 q hq rfl]
    · obtain ⟨q, hq, rfl⟩ := hsa p hp z hz
      rw [← ih _ hz q hq rfl]
      exact (hb q hq p hp).2 ((ha q hq p hp).1 hz)
  exact fun p hp => (key _ p hp rfl).symm

/-- The index `n + 1` for `n < ω`, and `ω` for `n = ω`. -/
noncomputable def itSh {V : Type u} [L.Structure V] [IsZF V] (n : V) : V := succ n ∩ omega

@[defn] protected theorem DT.itSh {V : Type u} [L.Structure V] [IsZF V] {r : ℕ} {f : (Fin r → V) → V}
    (hf : DT f) : DT fun c => itSh (f c) := by unfold Woodin2019.itSh; prove_def

section Shift

variable {V : Type u} [L.Structure V] [IsZFC V] {m n : V}

theorem itSh_of_mem (hn : n ∈ (omega : V)) : itSh n = succ n := SetModel.ext fun z => by
  rw [itSh, mem_inter]
  exact ⟨And.left, fun h => ⟨h, isOrd_omega.trans h (succ_mem_omega hn)⟩⟩

theorem itSh_omega : itSh (omega : V) = omega := SetModel.ext (V := V) fun _ =>
  mem_inter.trans ⟨And.right, fun h => ⟨mem_succ.2 (.inl h), h⟩⟩

theorem itSh_mem (hn : n ∈ succ (omega : V)) : itSh n ∈ succ (omega : V) := by
  rcases mem_succ.1 hn with h | h
  · rw [itSh_of_mem h]
    exact mem_succ.2 (.inl (succ_mem_omega h))
  · rw [h, itSh_omega]
    exact mem_succ.2 (.inr rfl)

theorem itSh_mem_succ (hn : n ∈ succ (omega : V)) (hm : m ∈ succ n) : itSh m ∈ succ (itSh n) := by
  have hnO := isOrd_omega.succ.mem hn
  refine ((isOrd_omega.succ.mem (itSh_mem (IsIteration.mem_succ_omega_of hn hm))).mem_succ_iff
    (isOrd_omega.succ.mem (itSh_mem hn))).2 fun z hz => ?_
  rw [itSh, mem_inter] at hz ⊢
  exact ⟨(mem_succ.1 hz.1).elim (fun h => hnO.succ.trans h hm) (fun h => h ▸ hm), hz.2⟩

end Shift

open IsIteration

namespace IsIteration

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop} {U κ A T k l m n p q x y z β : V}
  {M : V → V → Prop} {i : V → V → V → V}

variable (h : IsIteration N U κ M i)

include h

theorem dt_itV {r : ℕ} {f : (Fin r → V) → V} (hf : DT f) : DT fun c => itV i κ (f c) := by
  have hd := fun {r : ℕ} {f g k : (Fin r → V) → V} (hf : DT f) (hg : DT g) (hk : DT k) => h.dt hf hg hk
  have hcd : DT fun c : Fin r → V => critS i κ := .const _
  unfold itV
  prove_def

variable (hN : IsInnerModel N)

include hN

theorem rst_mem_FinSeq (hn : n ∈ succ (omega : V)) (hm : m ∈ (omega : V)) (hmn : m ∈ succ n) :
    rst (critS i κ) m ∈ FinSeq (i ∅ n κ) :=
  FinSeq_mono (h.crit_subset hN hn hmn) _ (h.rst_mem hN hm).2.1

/-- The theorem of Łoś for the indices. -/
theorem itV_mem_iff (hp : IsIdx κ p) (hpN : N p) (hq : IsIdx κ q) (hqN : N q) :
    itV i κ p ∈ itV i κ q ↔ itE U p q := by
  obtain ⟨m, f, hm, hf, rfl⟩ := hp.exists
  obtain ⟨n, g, hn, hg, rfl⟩ := hq.exists
  have hfN := (hN.of_opair hpN).2
  have hgN := (hN.of_opair hqN).2
  simp only [itV, itE, pfst_opair, psnd_opair]
  have hω := omega_mem_succ (V := V)
  have hmO := isOrd_of_mem_omega hm
  have hnO := isOrd_of_mem_omega hn
  obtain ⟨hk, hmk, hnk⟩ : m ∪ n ∈ (omega : V) ∧ m ⊆ m ∪ n ∧ n ⊆ m ∪ n := by
    refine ⟨?_, fun z hz => mem_union.2 (.inl hz), fun z hz => mem_union.2 (.inr hz)⟩
    rcases hmO.mem_or_subset hnO with h1 | h1
    · rwa [show m ∪ n = n from SetModel.ext fun z => by
        rw [mem_union]; exact ⟨fun h2 => h2.elim (hnO.trans · h1) id, .inr⟩]
    · rwa [show m ∪ n = m from SetModel.ext fun z => by
        rw [mem_union]; exact ⟨fun h2 => h2.elim id (h1 z), .inl⟩]
  set k := m ∪ n with hkd
  have hE := h.emb_zero hω
  have hM := h.isInnerModel hN hω
  have hmN := hN.trans _ _ hN.omega hm
  have hnN := hN.trans _ _ hN.omega hn
  have hfix : ∀ m, m ∈ (omega : V) → i ∅ omega m = m := fun m hm => by
    refine h.map_eq hN hω (empty_mem_succ hω) empty_mem_omega ?_
    rw [h.map_zero (h.κ_mem hN)]
    exact h.isOrd.trans hm (h.omega_mem hN)
  have hF : S1T fun A (c : Fin 4 → A) => sep (dom (c 0)) fun s =>
    app (c 0) (rst s (c 1)) ∈ app (c 2) (rst s (c 3)) := by prove_s1
  have hT : N (sep (dom f) fun s => app f (rst s m) ∈ app g (rst s n)) := hN.s1T_mem₄
    (F := fun _ f m g n => sep (dom f) fun s => app f (rst s m) ∈ app g (rst s n)) hF hfN hmN hgN hnN
  have h1 := h.mem_iff hN hω hk (mem_succ_of_mem_omega hk) hT
  rw [hE.map_s1T₄ hN hM (F := fun _ f m g n => sep (dom f) fun s => app f (rst s m) ∈ app g (rst s n)) hF
    hfN hmN hgN hnN, hfix m hm, hfix n hn, mem_sep (by prove_def), rst_rst hmk, rst_rst hnk] at h1
  have h2 : IsFn (i ∅ omega f) (FinSeq (i ∅ omega κ)) := by
    have h3 := (hE.d1_iff hN hM (P := fun A (c : Fin 2 → A) => IsFn (c 0) (FinSeq (c 1))) (by prove_s1)
      ![f, κ] fun j => by fin_cases j <;> [exact hfN; exact h.κ_mem hN]).2 hf
    exact h3
  rw [h2.dom_eq, and_iff_right (h.rst_mem_FinSeq hN hω hk (mem_succ_of_mem_omega hk))] at h1
  rw [h1]
  refine exists_congr fun A => and_congr_right fun hA => forall₂_congr fun s hs => ?_
  rw [mem_sep (by prove_def), hf.dom_eq]
  exact and_iff_right (FinSeq_mono ((h.ult_zero hN).subset A hA) _ (mem_incS.1 hs).1)

/-- Every element of `M_ω` is the value of an index. -/
theorem exists_idx (hy : M omega y) : ∃ p, N p ∧ IsIdx κ p ∧ y = itV i κ p := by
  obtain ⟨m, f, hm, -, hf, h1, rfl⟩ := h.exists_rep hN omega_mem_succ hy
  exact ⟨opair m f, hN.opair (hN.trans _ _ hN.omega hm) hf, isIdx_opair.2 ⟨hm, h1⟩,
    by rw [itV, pfst_opair, psnd_opair]⟩

theorem itV_mem (hp : IsIdx κ p) (hpN : N p) : M omega (itV i κ p) := by
  obtain ⟨m, f, hm, hf, rfl⟩ := hp.exists
  have hω := omega_mem_succ (V := V)
  have hM := h.isInnerModel hN hω
  rw [itV, pfst_opair, psnd_opair]
  exact hM.app ((h.emb_zero hω).mem _ (hN.of_opair hpN).2) (hM.trans _ _ (hM.s1T_mem₄
    (F := fun _ a _ _ _ => FinSeq a) (by prove_s1) (hM.ord _ (h.isOrd_crit hN hω))
      (hM.ord _ (h.isOrd_crit hN hω)) (hM.ord _ (h.isOrd_crit hN hω)) (hM.ord _ (h.isOrd_crit hN hω)))
        (h.rst_mem_FinSeq hN hω hm (mem_succ_of_mem_omega hm)))

/-- An element of the value of an index `q ∈ V_β` is the value of an index in `V_β`, if `β > κ` is a limit
ordinal. -/
theorem exists_idx_mem (hβ : IsLim β) (hκβ : κ ∈ β) (hq : IsIdx κ q) (hqN : N q) (hqβ : q ∈ Vs β)
    (hz : z ∈ itV i κ q) : ∃ p, N p ∧ IsIdx κ p ∧ p ∈ Vs β ∧ z = itV i κ p := by
  have hω := omega_mem_succ (V := V)
  have hE := h.emb_zero hω
  have hM := h.isInnerModel hN hω
  obtain ⟨p₀, hp₀, hi₀, rfl⟩ := h.exists_idx hN (hM.trans _ _ (h.itV_mem hN hq hqN) hz)
  obtain ⟨n, g, hn, hg, rfl⟩ := hi₀.exists
  obtain ⟨m, f, hm, hf, rfl⟩ := hq.exists
  have hfN := (hN.of_opair hqN).2
  have hgN := (hN.of_opair hp₀).2
  simp only [itV, pfst_opair, psnd_opair] at hz ⊢
  have ht := h.rst_mem_FinSeq hN hω hn (mem_succ_of_mem_omega hn)
  have ht' := h.rst_mem_FinSeq hN hω hm (mem_succ_of_mem_omega hm)
  set t := rst (critS i κ) n with htd
  have hFn : ∀ {f}, N f → IsFn f (FinSeq κ) → IsFn (i ∅ omega f) (FinSeq (i ∅ omega κ)) := fun {f} hfN hf =>
    (hE.d1_iff hN hM (P := fun A (c : Fin 2 → A) => IsFn (c 0) (FinSeq (c 1))) (by prove_s1)
      ![f, κ] fun j => by fin_cases j <;> [exact hfN; exact h.κ_mem hN]).2 hf
  -- the values of `g` outside of `Y` are replaced by `∅`
  set Y := sUnion (ran f) with hY
  have hF : S1T fun A (c : Fin 4 → A) => lam (dom (c 0)) fun s =>
    sUnion (sep (sUnion (ran (c 1))) fun x => x = app (c 0) s) := by prove_s1
  set g' := lam (dom g) fun s => sUnion (sep Y fun x => x = app g s) with hg'
  have hg'N : N g' := hN.s1T_mem₄ (F := fun _ g f _ _ => lam (dom g) fun s =>
    sUnion (sep (sUnion (ran f)) fun x => x = app g s)) hF hgN hfN hfN hfN
  have hg'i : i ∅ omega g' = lam (dom (i ∅ omega g)) fun s =>
      sUnion (sep (sUnion (ran (i ∅ omega f))) fun x => x = app (i ∅ omega g) s) :=
    hE.map_s1T₄ hN hM (F := fun _ g f _ _ => lam (dom g) fun s =>
      sUnion (sep (sUnion (ran f)) fun x => x = app g s)) hF hgN hfN hfN hfN
  have hval : ∀ {Y a : V}, a ∈ Y → sUnion (sep Y fun x => x = a) = a := fun {Y a} ha =>
    SetModel.ext fun w => by
      rw [mem_sUnion]
      constructor
      · rintro ⟨x, hx, hw⟩
        exact ((mem_sep (by prove_def)).1 hx).2 ▸ hw
      · exact fun hw => ⟨a, (mem_sep (by prove_def)).2 ⟨ha, rfl⟩, hw⟩
  have h1 : app (i ∅ omega g') t = app (i ∅ omega g) t := by
    rw [hg'i, app_lam ((hFn hgN hg).dom_eq ▸ ht) (by prove_def)]
    refine hval (mem_sUnion.2 ⟨_, mem_ran.2 ⟨_, (hFn hfN hf).opair_app_mem ht'⟩, hz⟩)
  have hg'f : IsFn g' (FinSeq κ) := by
    have h2 : IsFn g' (dom g) := isFn_lam _ (by prove_def)
    rwa [hg.dom_eq] at h2
  refine ⟨opair n g', hN.opair (hN.trans _ _ hN.omega hn) hg'N, isIdx_opair.2 ⟨hn, hg'f⟩,
    ?_, by rw [pfst_opair, psnd_opair, h1]⟩
  have hT := isTrans_Vs hβ.1
  have hYβ : Y ∈ Vs β := by
    have h2 : f ∈ Vs β := hT _ (hT _ hqβ (upair m f) (by simp [opair])) _ (by simp)
    refine isTrans_mem_Vs hβ (fun w hw => ?_) (sUnion_mem_Vs hβ (sUnion_mem_Vs hβ (sUnion_mem_Vs hβ h2)))
    obtain ⟨v, hv, hw⟩ := mem_sUnion.1 hw
    obtain ⟨s, hs⟩ := mem_ran.1 hv
    exact mem_sUnion.2 ⟨v, mem_sUnion_sUnion_right hs, hw⟩
  have hκV : κ ∈ Vs β := ord_mem_Vs hβ hκβ
  have hB : FinSeq κ ∈ Vs β := FinSeq_mem_Vs hβ (hβ.1.trans (h.omega_mem hN) hκβ) hκV
  have hg'β : g' ∈ Vs β := by
    refine isTrans_mem_Vs hβ (fun w hw => ?_) (prod_mem_Vs hβ hB (power_mem_Vs hβ (sUnion_mem_Vs hβ hYβ)))
    obtain ⟨s, hs, rfl⟩ := hg'f.mem_iff.1 hw
    refine opair_mem_prod.2 ⟨hs, mem_power.2 fun v hv => ?_⟩
    rw [hg', app_lam (hg.dom_eq ▸ hs) (by prove_def)] at hv
    obtain ⟨x, hx, hv⟩ := mem_sUnion.1 hv
    exact mem_sUnion.2 ⟨x, ((mem_sep (by prove_def)).1 hx).1, hv⟩
  exact opair_mem_Vs hβ (ord_mem_Vs hβ (hβ.1.trans (h.isOrd.trans hn (h.omega_mem hN)) hκβ)) hg'β

/-- The iterates `M_1, M_2, …, M_ω` are the iterates of `(M_1, U_1)`. -/
theorem tail : IsIteration (M (succ ∅)) (i ∅ (succ ∅) U) (i ∅ (succ ∅) κ) (fun n => M (itSh n))
    fun m n => i (itSh m) (itSh n) := by
  have hd := fun {r : ℕ} {f g k : (Fin r → V) → V} (hf : DT f) (hg : DT g) (hk : DT k) => h.dt hf hg hk
  have hdp := fun {r : ℕ} {f g : (Fin r → V) → V} (hf : DT f) (hg : DT g) => h.dp hf hg
  have h0 : itSh (∅ : V) = succ ∅ := itSh_of_mem empty_mem_omega
  have h1 : succ (∅ : V) ∈ succ (omega : V) := mem_succ_of_mem_omega (succ_mem_omega empty_mem_omega)
  have hz : (∅ : V) ∈ succ (omega : V) := empty_mem_succ omega_mem_succ
  -- the image of an element of `N`
  have hc : ∀ n, n ∈ succ (omega : V) → ∀ x, N x → i (itSh ∅) (itSh n) (i ∅ (succ ∅) x) = i ∅ (itSh n) x :=
    fun n hn x hx => by
      rw [h0]
      exact h.comp _ (itSh_mem hn) _ (h0 ▸ itSh_mem_succ hn (empty_mem_succ hn)) ∅ (empty_mem_succ h1) x
        ((h.zero x).2 hx)
  refine ⟨by prove_def, by prove_def, (h.emb_zero h1).mem _ h.mem, h.isOrd_crit hN h1, fun x => by rw [h0],
    fun n hn => h.trans _ (itSh_mem hn), fun n hn m hm => h.emb _ (itSh_mem hn) _ (itSh_mem_succ hn hm),
    fun n hn => h.refl _ (itSh_mem hn), fun n hn m hm k hk => h.comp _ (itSh_mem hn) _ (itSh_mem_succ hn hm)
      _ (itSh_mem_succ (mem_succ_omega_of hn hm) hk), fun n hn => ?_, fun y hy => ?_⟩
  · rw [hc n (mem_succ_of_mem_omega hn) U h.mem, hc n (mem_succ_of_mem_omega hn) κ (h.κ_mem hN),
      itSh_of_mem hn, itSh_of_mem (succ_mem_omega hn)]
    exact h.ult _ (succ_mem_omega hn)
  · rw [itSh_omega] at hy
    obtain ⟨n, x, hn, hx, rfl⟩ := h.limit y hy
    have hn1 := succ_mem_omega hn
    have hnn : n ∈ succ (succ n) := mem_succ.2 (.inl (mem_succ.2 (.inr rfl)))
    refine ⟨n, i n (succ n) x, hn, ?_, ?_⟩
    · rw [itSh_of_mem hn]
      exact (h.emb _ (mem_succ_of_mem_omega hn1) n hnn).mem x hx
    · rw [itSh_of_mem hn, itSh_omega]
      exact (h.comp _ omega_mem_succ _ (mem_succ_of_mem_omega hn1) n hnn x hx).symm

/-- The critical points of the tail. -/
theorem tail_crit (hn : n ∈ (omega : V)) :
    i (itSh ∅) (itSh n) (i ∅ (succ ∅) κ) = i ∅ (succ n) κ := by
  have h0 : itSh (∅ : V) = succ ∅ := itSh_of_mem empty_mem_omega
  have hn' := mem_succ_of_mem_omega hn
  have h2 := itSh_mem_succ hn' (empty_mem_succ hn')
  rw [h0] at h2 ⊢
  rw [h.comp _ (itSh_mem hn') _ h2 ∅ (empty_mem_succ (mem_succ_of_mem_omega (succ_mem_omega
    empty_mem_omega))) κ ((h.zero κ).2 (h.κ_mem hN)), itSh_of_mem hn]

end IsIteration

section Image

variable {V : Type u} [L.Structure V] [IsZFC V] {U κ p y : V} {M : V → V → Prop} {i : V → V → V → V}

/-- The indices for the iterates of `(M_1, U_1)` that belong to the image of `V_β`, and their values. -/
theorem IsIteration.map_idx (h : IsIteration (fun _ => True) U κ M i) {β : V} (hβ : IsLim β) (hκβ : κ ∈ β) :
    (∀ q, q ∈ i ∅ (succ ∅) (sep (Vs β) (IsIdx κ)) ↔
      M (succ ∅) q ∧ IsIdx (i ∅ (succ ∅) κ) q ∧ q ∈ Vs (i ∅ (succ ∅) β)) ∧
    IsFn (i ∅ (succ ∅) (lam (sep (Vs β) (IsIdx κ)) (itV i κ))) (i ∅ (succ ∅) (sep (Vs β) (IsIdx κ))) ∧
    ∀ q, q ∈ i ∅ (succ ∅) (sep (Vs β) (IsIdx κ)) →
      app (i ∅ (succ ∅) (lam (sep (Vs β) (IsIdx κ)) (itV i κ))) q =
        itV (fun m n => i (itSh m) (itSh n)) (i ∅ (succ ∅) κ) q := by
  have hT := isInnerModel_true (V := V)
  have h1 : succ (∅ : V) ∈ succ (omega : V) :=
    IsIteration.mem_succ_of_mem_omega (succ_mem_omega empty_mem_omega)
  have hM := h.isInnerModel hT h1
  have hE := h.emb_zero h1
  have hi := hE.isEmbedding hM
  have := hM.zfc
  have ht := h.tail hT
  have hdV := fun {r : ℕ} {f : (Fin r → V) → V} (hf : DT f) => h.dt_itV hf
  have hdV' := fun {r : ℕ} {f : (Fin r → V) → V} (hf : DT f) => ht.dt_itV hf
  set j := i ∅ (succ ∅) with hj
  set D := sep (Vs β) (IsIdx κ) with hD
  set c := lam D (itV i κ) with hcd
  have hcf : IsFn c D := isFn_lam _ (by prove_def)
  have hjc : IsFn (j c) (j D) := (hE.d1_iff hT hM (P := fun A (c : Fin 2 → A) => IsFn (c 0) (c 1))
    (by prove_s1) ![c, D] fun _ => trivial).2 hcf
  have hmem : ∀ q, q ∈ j D ↔ M (succ ∅) q ∧ IsIdx (j κ) q ∧ q ∈ Vs (j β) := fun q => by
    have h2 : j D = sep (j (Vs β)) (IsIdx (j κ)) := by
      have hF : S1T fun A (c : Fin 4 → A) => sep (c 0) fun p =>
          pfst p ∈ (omega : A) ∧ p = opair (pfst p) (psnd p) ∧ IsFn (psnd p) (FinSeq (c 1)) := by prove_s1
      exact hE.map_s1T₄ hT hM (F := fun _ a k _ _ => sep a (IsIdx k)) hF (a := Vs β) (b := κ) (c := κ)
        (d := κ) trivial trivial trivial trivial
    rw [h2, mem_sep (by prove_def), hi.mem_map_Vs hβ.1]
    tauto
  refine ⟨hmem, hjc, ?_⟩
  -- the statements about `c` that transfer
  have hidx : ∀ p, p ∈ D → p ∈ Vs β ∧ IsIdx κ p := fun p hp => (mem_sep (by prove_def)).1 hp
  have hcv : ∀ p, p ∈ D → app c p = itV i κ p := fun p hp => app_lam hp (by prove_def)
  have h2 : ∀ p, p ∈ j D → ∀ q, q ∈ j D → (app (j c) p ∈ app (j c) q ↔ itE (j U) p q) := by
    refine (hE.d1_iff hT hM (P := fun A (c : Fin 3 → A) => ∀ p, p ∈ c 1 → ∀ q, q ∈ c 1 →
      (app (c 0) p ∈ app (c 0) q ↔ ∃ B, B ∈ c 2 ∧ ∀ s, s ∈ incS B (pfst p ∪ pfst q) →
        app (psnd p) (rst s (pfst p)) ∈ app (psnd q) (rst s (pfst q)))) (by prove_s1) ![c, D, U]
          fun _ => trivial).2 fun p hp q hq => ?_
    have hp : p ∈ D := hp
    have hq : q ∈ D := hq
    change app c p ∈ app c q ↔ itE U p q
    rw [hcv p hp, hcv q hq]
    exact h.itV_mem_iff hT (hidx p hp).2 trivial (hidx q hq).2 trivial
  have h3 : ∀ q, q ∈ j D → ∀ z, z ∈ app (j c) q → ∃ p, p ∈ j D ∧ z = app (j c) p := by
    refine (hE.d1_iff hT hM (P := fun A (c : Fin 2 → A) => ∀ q, q ∈ c 1 → ∀ z, z ∈ app (c 0) q →
      ∃ p, p ∈ c 1 ∧ z = app (c 0) p) (by prove_s1) ![c, D] fun _ => trivial).2 fun q hq z hz => ?_
    have hq : q ∈ D := hq
    have hz : z ∈ app c q := hz
    rw [hcv q hq] at hz
    obtain ⟨p, -, h4, h5, rfl⟩ := h.exists_idx_mem hT hβ hκβ (hidx q hq).2 trivial (hidx q hq).1 hz
    have hp : p ∈ D := (mem_sep (by prove_def)).2 ⟨h5, h4⟩
    exact ⟨p, hp, (hcv p hp).symm⟩
  have hjβ : IsLim (j β) := by
    have h4 : IsLim (hi.toFun β) := (hi.up_iff (P := fun _ c => IsLim (c 0)) (by prove_up) ![β]).2 hβ
    exact hM.emb.isLim_iff.2 h4
  refine eq_of_mem_iff (by prove_def) (by prove_def) h2 (fun p hp q hq => ?_) h3 fun q hq z hz => ?_
  · have h4 := (hmem p).1 hp
    have h5 := (hmem q).1 hq
    exact ht.itV_mem_iff hM h4.2.1 h4.1 h5.2.1 h5.1
  · have h5 := (hmem q).1 hq
    obtain ⟨p, h6, h7, h8, h9⟩ := ht.exists_idx_mem hM hjβ (hi.mem_iff.2 hκβ) h5.2.1 h5.1 h5.2.2 hz
    exact ⟨p, (hmem p).2 ⟨h6, h7, h8⟩, h9⟩

/-- The first ultrapower embedding `j_U` maps the value of `(m, f)` in `M_ω` to the value of `(m, j_U(f))` in
the last iterate of `(M_1, U_1)`. -/
theorem IsIteration.map_itV (h : IsIteration (fun _ => True) U κ M i) (hp : IsIdx κ p) :
    i ∅ (succ ∅) (itV i κ p) =
      itV (fun m n => i (itSh m) (itSh n)) (i ∅ (succ ∅) κ) (i ∅ (succ ∅) p) := by
  have hT := isInnerModel_true (V := V)
  have h1 : succ (∅ : V) ∈ succ (omega : V) :=
    IsIteration.mem_succ_of_mem_omega (succ_mem_omega empty_mem_omega)
  have hi := (h.emb_zero h1).isEmbedding (h.isInnerModel hT h1)
  obtain ⟨β, hβr, hm⟩ := exists_isReg_mem _ (isOrd_rk (opair κ p))
  have hβ : IsLim β := hβr.1
  have h2 := mem_of_opair_mem_Vs hβ ((mem_Vs hβ.1).2 hm)
  obtain ⟨h3, -, h5⟩ := h.map_idx hβ (ord_of_mem_Vs hβ h.isOrd h2.1)
  have hdV := fun {r : ℕ} {f : (Fin r → V) → V} (hf : DT f) => h.dt_itV hf
  have hp' : p ∈ sep (Vs β) (IsIdx κ) := (mem_sep (by prove_def)).2 ⟨h2.2, hp⟩
  have h6 := h5 _ (hi.mem_iff.2 hp')
  rwa [← hi.map_app, app_lam hp' (by prove_def)] at h6

/-- **`j_U(M_ω) = M_ω`**, where `j_U` is the embedding of `V` in `M_1`. -/
theorem IsIteration.imCls_eq (h : IsIteration (fun _ => True) U κ M i) :
    imCls (i ∅ (succ ∅)) (M omega) y ↔ M omega y := by
  have hT := isInnerModel_true (V := V)
  have h1 : succ (∅ : V) ∈ succ (omega : V) :=
    IsIteration.mem_succ_of_mem_omega (succ_mem_omega empty_mem_omega)
  have hE := h.emb_zero h1
  have hM := h.isInnerModel hT h1
  have hi := hE.isEmbedding hM
  have ht := h.tail hT
  have hMω := h.isInnerModel hT IsIteration.omega_mem_succ
  have hdV := fun {r : ℕ} {f : (Fin r → V) → V} (hf : DT f) => h.dt_itV hf
  have hMd := fun {r : ℕ} {f g : (Fin r → V) → V} (hf : DT f) (hg : DT g) => h.dp hf hg
  have hran : ∀ c, i ∅ (succ ∅) (ran c) = ran (i ∅ (succ ∅) c) := fun c =>
    hE.map_s1T₄ hT hM (F := fun _ a _ _ _ => ran a) (by prove_s1) (a := c) (b := c) (c := c) (d := c)
      trivial trivial trivial trivial
  constructor
  · rintro ⟨α, hα, hy⟩
    obtain ⟨g, hg, hg'⟩ := exists_fn (R := fun z p => IsIdx κ p ∧ z = itV i κ p) (sep (Vs α) (M omega))
      fun z hz => by
        obtain ⟨p, -, h2, h3⟩ := h.exists_idx hT ((mem_sep (by prove_def)).1 hz).2
        exact ⟨p, h2, h3⟩
    obtain ⟨β, hβr, hm⟩ := exists_isReg_mem _ (isOrd_rk (opair κ g))
    have hβ : IsLim β := hβr.1
    have h2 := mem_of_opair_mem_Vs hβ ((mem_Vs hβ.1).2 hm)
    obtain ⟨h3, h4, h5⟩ := h.map_idx hβ (ord_of_mem_Vs hβ h.isOrd h2.1)
    set c := lam (sep (Vs β) (IsIdx κ)) (itV i κ) with hc
    have h6 : sep (Vs α) (M omega) ⊆ ran c := fun z hz => by
      have h7 := hg' z hz
      have h8 := hg.opair_app_mem hz
      have hp : app g z ∈ sep (Vs β) (IsIdx κ) := (mem_sep (by prove_def)).2
        ⟨(mem_of_opair_mem_Vs hβ (isTrans_Vs hβ.1 _ h2.2 _ h8)).2, h7.1⟩
      refine mem_ran.2 ⟨app g z, ?_⟩
      have h9 := (isFn_lam (x := sep (Vs β) (IsIdx κ)) (F := itV i κ) (by prove_def)).opair_app_mem hp
      rwa [app_lam hp (by prove_def), ← h7.2] at h9
    have h7 := (hE.subset_iff hT hM trivial trivial).2 h6 y hy
    rw [hran] at h7
    obtain ⟨q, hq⟩ := mem_ran.1 h7
    have hqD := h4.mem_iff.1 hq
    obtain ⟨q', hq', h8⟩ := hqD
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h8
    rw [h5 _ hq']
    have h9 := (h3 _).1 hq'
    have h10 := ht.itV_mem hM h9.2.1 h9.1
    rwa [itSh_omega] at h10
  · intro hy
    obtain ⟨q, h2, h3, rfl⟩ := ht.exists_idx hM (y := y) (by rwa [itSh_omega])
    obtain ⟨β, hβr, hm⟩ := exists_isReg_mem _ (isOrd_rk (opair κ q))
    have hβ : IsLim β := hβr.1
    have h4 := mem_of_opair_mem_Vs hβ ((mem_Vs hβ.1).2 hm)
    obtain ⟨h5, h6, h7⟩ := h.map_idx hβ (ord_of_mem_Vs hβ h.isOrd h4.1)
    set c := lam (sep (Vs β) (IsIdx κ)) (itV i κ) with hc
    have hq := (h5 q).2 ⟨h2, h3, Vs_mono hβ.1 (hi.isOrd_iff.2 hβ.1) (hi.subset_map hβ.1) _ h4.2⟩
    have h8 : ran c ⊆ sep (Vs (rk (ran c))) (M omega) := fun z hz => by
      refine (mem_sep (by prove_def)).2 ⟨subset_Vs_rk _ _ hz, ?_⟩
      obtain ⟨p, hp⟩ := mem_ran.1 hz
      obtain ⟨p', hp', h9⟩ := (isFn_lam (x := sep (Vs β) (IsIdx κ)) (F := itV i κ) (by prove_def)).mem_iff.1 hp
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h9
      rw [app_lam hp' (by prove_def)]
      exact h.itV_mem hT ((mem_sep (by prove_def)).1 hp').2 trivial
    refine ⟨rk (ran c), isOrd_rk _, (hE.subset_iff hT hM trivial trivial).2 h8 _ ?_⟩
    rw [hran, ← h7 q hq]
    exact mem_ran.2 ⟨q, h6.opair_app_mem hq⟩

/-- The value of the index `(0, f)` for a constant function `f`. -/
theorem IsIteration.itV_const (h : IsIteration (fun _ => True) U κ M i) (x : V) :
    itV i κ (opair ∅ (lam (FinSeq κ) fun _ => x)) = i ∅ omega x := by
  have hT := isInnerModel_true (V := V)
  have hrst : ∀ f : V, rst f ∅ = ∅ := fun f => SetModel.ext fun w => by
    rw [mem_rst_iff]
    exact ⟨fun ⟨_, z, hz, _⟩ => (notMem_empty _ hz).elim, fun h => (notMem_empty _ h).elim⟩
  have hF : S1T fun A (c : Fin 4 → A) => lam (FinSeq (c 0)) fun _ => c 1 := by prove_s1
  rw [itV, pfst_opair, psnd_opair, hrst, (h.emb_zero omega_mem_succ).map_s1T₄ hT
    (h.isInnerModel hT omega_mem_succ) (F := fun _ a b _ _ => lam (FinSeq a) fun _ => b) hF (a := κ) (b := x)
      (c := x) (d := x) trivial trivial trivial trivial, app_lam (empty_mem_FinSeq _) (by prove_def)]

/-- `j_U(i 0 ω (x)) = i 0 ω (x)` for every set `x`. -/
theorem IsIteration.map_lim (h : IsIteration (fun _ => True) U κ M i) (x : V) :
    i ∅ (succ ∅) (i ∅ omega x) = i ∅ omega x := by
  have hT := isInnerModel_true (V := V)
  have h0 := mem_succ_omega_of omega_mem_succ (empty_mem_succ (omega_mem_succ (V := V)))
  have h1 : succ (∅ : V) ∈ succ (omega : V) := mem_succ_of_mem_omega (succ_mem_omega empty_mem_omega)
  have hE := h.emb_zero h1
  have hM := h.isInnerModel hT h1
  have hκ1 := h.isOrd_crit hT h1
  set c := lam (FinSeq κ) fun _ => x with hc
  have h2 : IsIdx κ (opair ∅ c) := isIdx_opair.2 ⟨empty_mem_omega, isFn_lam _ (by prove_def)⟩
  have hrst : ∀ f : V, rst f ∅ = ∅ := fun f => SetModel.ext fun w => by
    rw [mem_rst_iff]
    exact ⟨fun ⟨_, z, hz, _⟩ => (notMem_empty _ hz).elim, fun h => (notMem_empty _ h).elim⟩
  have h3 := h.map_itV h2
  have hF : S1T fun A (c : Fin 4 → A) => lam (FinSeq (c 0)) fun _ => c 1 := by prove_s1
  -- the image of a constant function
  have h4 : ∀ {j : V → V} {K : V → Prop}, IsClassEmb j (fun _ => True) K → IsInnerModel K →
      j c = lam (FinSeq (j κ)) fun _ => j x := fun hj hK =>
    hj.map_s1T₄ hT hK (F := fun _ a b _ _ => lam (FinSeq a) fun _ => b) hF (a := κ) (b := x) (c := x) (d := x)
      trivial trivial trivial trivial
  have h5 : i ∅ (succ ∅) (opair ∅ c) = opair ∅ (i ∅ (succ ∅) c) := by
    have h6 := hE.map_s1T₄ hT hM (F := fun _ a b _ _ => opair a b) (by prove_s1) (a := ∅) (b := c)
      (c := c) (d := c) trivial trivial trivial trivial
    rw [h6, (hE.isEmbedding hM).map_empty]
  have he : ∀ {a : V}, (∅ : V) ∈ FinSeq a := fun {a} => mem_FinSeq.2 ⟨∅, empty_mem_omega, isFunc_empty_empty _⟩
  have ht := h.tail hT
  have h7 : i (itSh ∅) (itSh omega) (i ∅ (succ ∅) c) = i ∅ omega c := by
    rw [itSh_of_mem empty_mem_omega, itSh_omega]
    exact h.comp _ omega_mem_succ _ h1 ∅ (empty_mem_succ h1) c ((h.zero c).2 trivial)
  rw [h5, itV, itV, pfst_opair, psnd_opair, pfst_opair, psnd_opair, hrst, hrst, h7,
    h4 (h.emb_zero omega_mem_succ) (h.isInnerModel hT omega_mem_succ), app_lam he (by prove_def)] at h3
  exact h3

/-- `j_U(κ_n) = κ_{n+1}`. -/
theorem IsIteration.map_crit (h : IsIteration (fun _ => True) U κ M i) {n : V} (hn : n ∈ (omega : V)) :
    i ∅ (succ ∅) (i ∅ n κ) = i ∅ (succ n) κ := by
  have hT := isInnerModel_true (V := V)
  have h1 : succ (∅ : V) ∈ succ (omega : V) := mem_succ_of_mem_omega (succ_mem_omega empty_mem_omega)
  have hE := h.emb_zero h1
  have hM := h.isInnerModel hT h1
  have hi := hE.isEmbedding hM
  have ht := h.tail hT
  have hn1 := succ_mem_omega hn
  have hF : S1T fun A (c : Fin 4 → A) => lam (FinSeq (c 0)) fun s => app s (sUnion (dom s)) := by prove_s1
  set c := lam (FinSeq κ) fun s => app s (sUnion (dom s)) with hc
  have h2 : IsIdx κ (opair (succ n) c) := isIdx_opair.2 ⟨hn1, isFn_lam _ (by prove_def)⟩
  have h3 := h.map_itV h2
  have h4 : ∀ {j : V → V} {K : V → Prop}, IsClassEmb j (fun _ => True) K → IsInnerModel K →
      j c = lam (FinSeq (j κ)) fun s => app s (sUnion (dom s)) := fun hj hK =>
    hj.map_s1T₄ hT hK (F := fun _ a _ _ _ => lam (FinSeq a) fun s => app s (sUnion (dom s))) hF (a := κ)
      (b := κ) (c := κ) (d := κ) trivial trivial trivial trivial
  have hnm : i ∅ (succ ∅) (succ n) = succ n := by
    refine h.map_eq hT h1 (empty_mem_succ h1) empty_mem_omega ?_
    rw [h.map_zero (h.κ_mem hT)]
    exact h.isOrd.trans hn1 (h.omega_mem hT)
  have h5 : i ∅ (succ ∅) (opair (succ n) c) = opair (succ n) (i ∅ (succ ∅) c) := by
    have h6 := hE.map_s1T₄ hT hM (F := fun _ a b _ _ => opair a b) (by prove_s1) (a := succ n) (b := c)
      (c := c) (d := c) trivial trivial trivial trivial
    rw [h6, hnm]
  have h7 : i (itSh ∅) (itSh omega) (i ∅ (succ ∅) c) = i ∅ omega c := by
    rw [itSh_of_mem empty_mem_omega, itSh_omega]
    exact h.comp _ omega_mem_succ _ h1 ∅ (empty_mem_succ h1) c ((h.zero c).2 trivial)
  have h7' : i (itSh ∅) (itSh omega) (i ∅ (succ ∅) κ) = i ∅ omega κ := by
    rw [itSh_of_mem empty_mem_omega, itSh_omega]
    exact h.comp _ omega_mem_succ _ h1 ∅ (empty_mem_succ h1) κ ((h.zero κ).2 trivial)
  have h8 := sUnion_succ (isOrd_of_mem_omega hn).1
  have h9 := h.rst_mem_FinSeq hT omega_mem_succ hn1 (mem_succ_of_mem_omega hn1)
  have h10 := ht.rst_mem_FinSeq hM omega_mem_succ hn1 (mem_succ_of_mem_omega hn1)
  obtain ⟨-, -, h11, h12⟩ := h.rst_mem hT hn1
  obtain ⟨-, -, h13, h14⟩ := ht.rst_mem hM hn1
  have h15 := h.tail_crit hT hn
  rw [h5, itV, itV, pfst_opair, psnd_opair, pfst_opair, psnd_opair, h7,
    h4 (h.emb_zero omega_mem_succ) (h.isInnerModel hT omega_mem_succ), app_lam h9 (by prove_def),
    app_lam (h7' ▸ h10) (by prove_def), h11, h13, h8, h12 n (mem_succ.2 (.inr rfl)),
    h14 n (mem_succ.2 (.inr rfl)), h15] at h3
  exact h3

end Image

end Woodin2019
