module

public import Woodin2019.Section1.InftyBorelRows
public import Woodin2019.Section1.InftyBorelCollapse
public import Woodin2019.Section1.InftyBorelClasses

/-!
# The forcing notion `P_∞^N` (Section 1.6)

Let `N` be a strongly `(∼_∞)`-closed inner model. The conditions of the forcing notion `P_∞^N` of
the proof of Theorem 1.58 are the classes `[w]` of the codes `w ∈ B_∞^(k) ∩ N`, `k < ω`. Here `A_w ≠ ∅`
is required, which the notes do not say, and the class of `w` contains the codes of the sets
`A_w × (ω^ω)^(m - k)`. In the notes these are different conditions, since `[w] ≤ [v]` requires that `w` has
at least as many coordinates as `v`. The generic extensions are the same. So the
conditions are the nonempty subsets of `(ω^ω)^ω` that depend on finitely many coordinates and have a
code in `N`. A real codes a point of `(ω^ω)^ω` by its rows, and the conditions are elements of the
algebra `B_∞^N`.

* `pfP N`: the set of the conditions. The order is `[w] ≤ [v]` if `A_w ⊆ A_v`.
* `eP P Y`: the set of the pairs `(p, s)` such that all points that extend `s` belong to `p`.
* `gfT`: the term for the generic sequence of reals.
* `finSys_of`, `exists_finSys`: `P_∞^N` is a forcing notion of sets with finite support (`FinSys`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {N : V → Prop}

/-! ### The conditions -/

/-- The set of the conditions of `P_∞^N`: the classes `[w]`, `w ∈ N`, such that `A_w` is nonempty
and depends only on finitely many rows. -/
noncomputable def pfP (N : V → Prop) : V :=
  sep (bPos N) fun b => ∃ k, k ∈ (omega : V) ∧ DepOn k (aS b)

/-- The set of the pairs `(p, s)`, `p ∈ P`, `s ∈ Y^{<ω}`, such that all reals of `Y` with rows that
extend `s` belong to the set of `p`. -/
noncomputable def eP (P Y : V) : V := sep (prod P (FinSeq Y)) fun q =>
  ∀ z, z ∈ Y → Exd (psnd q) z → ∃ u, u ∈ pfst q ∧ TrC (atR z) u

/-- The function `A` is the action of the finite permutations on the conditions in `P`: the image of
`p` under `ρ` is given by the set of the reals `x` such that the real with the rows `x_{ρ(i)}`
belongs to the set of `p`. -/
def IsActOn (P A : V) : Prop := ∀ ρ p, IsFP ρ → p ∈ P → app A (opair ρ p) ∈ P ∧
  ∀ x, x ∈ Rl V → (x ∈ aS (app A (opair ρ p)) ↔ rwP ρ x ∈ aS p)

/-- The values `S(⟨i, n⟩, m)` are the conditions in `P` of the reals whose row `i` has the value `m`
at `n`. -/
def IsDigOn (P S : V) : Prop := ∀ i n m, i ∈ (omega : V) → n ∈ (omega : V) → m ∈ (omega : V) →
  app S (opair (pr i n) m) ∈ P ∧
    ∀ x, x ∈ Rl V → (x ∈ aS (app S (opair (pr i n) m)) ↔ app (rwR x i) n = m)

/-- The sequence of reals that is given by a filter `g`, if `S(l, m)` is the condition
`{z | z(l) = m}`: its element `i` has the value `m` at `n` if `S(pr(i, n), m) ∈ g`. -/
noncomputable def gfT (B : ZModel.{u}) (g S : B) : B :=
  lam omega fun i => lam omega fun n => sUnion (sep omega fun m => app S (opair (pr i n) m) ∈ g)

theorem ut_gfT : UT fun B (c : Fin 2 → B) => gfT B (c 0) (c 1) := by
  unfold Woodin2019.gfT; prove_up

theorem map_gfT (B C : ZModel.{u}) (e : EndEmb B C) (g S : B) :
    e (gfT B g S) = gfT C (e g) (e S) := by
  rw [gfT, e.map_lam (F' := fun i => lam omega fun n => sUnion (sep omega fun m =>
    app (e S) (opair (pr i n) m) ∈ e g)) fun i _ => ?_, e.map_omega]
  · rfl
  rw [e.map_lam (F' := fun n => sUnion (sep omega fun m =>
    app (e S) (opair (pr (e i) n) m) ∈ e g)) fun n _ => ?_, e.map_omega]
  rw [e.map_sUnion, e.map_sep (P' := fun m => app (e S) (opair (pr (e i) (e n)) m) ∈ e g)
    fun m _ => ?_, e.map_omega]
  rw [← e.map_pr, ← e.map_opair, ← e.map_app, e.mem_iff]

theorem mem_eP {P Y p s : V} : opair p s ∈ eP P Y ↔ (p ∈ P ∧ s ∈ FinSeq Y) ∧
    ∀ z, z ∈ Y → Exd s z → ∃ u, u ∈ p ∧ TrC (atR z) u := by
  rw [eP, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

theorem mem_eP' {P p s : V} : opair p s ∈ eP P (Rl V) ↔ (p ∈ P ∧ s ∈ FinSeq (Rl V)) ∧
    ∀ z, z ∈ Rl V → Exd s z → z ∈ aS p := by
  rw [mem_eP]
  exact and_congr_right fun _ => forall₃_congr fun z hz _ => (mem_aS.trans (and_iff_right hz)).symm

theorem map_eP {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (P Y : W) : e (eP P Y) = eP (e P) (e Y) := by
  rw [eP, e.map_sep (P' := fun q => ∀ z, z ∈ e Y → Exd (psnd q) z → ∃ u, u ∈ pfst q ∧
    TrC (atR z) u) fun q _ => ?_, e.map_prod, e.map_FinSeq]
  · rfl
  rw [e.forall_mem]
  refine forall₂_congr fun z _ => imp_congr (by rw [← e.map_psnd, exd_emb]) ?_
  rw [← e.map_pfst, e.exists_mem]
  exact exists_congr fun u => and_congr_right fun _ => by rw [← map_atR, trC_emb]

section Conditions

variable {p q s A : V} (hN : IsInnerModel N)

include hN

theorem mem_pfP : p ∈ pfP N ↔ p ∈ bAlg N ∧ (∃ x, x ∈ aS p) ∧
    ∃ k, k ∈ (omega : V) ∧ DepOn k (aS p) := by
  rw [pfP, mem_sep, mem_bPos' hN, and_assoc]

/-- A nonempty set with a code in `N` that depends only on finitely many rows gives a condition. -/
theorem bCls_mem_pfP (h : HasC N A) (h0 : ∃ x, x ∈ A) (hk : ∃ k, k ∈ (omega : V) ∧ DepOn k A) :
    bCls N A ∈ pfP N ∧ aS (bCls N A) = A := by
  have h1 := aS_bCls hN h
  exact ⟨(mem_pfP hN).2 ⟨(mem_bAlg' hN).2 ⟨A, h, rfl⟩, by rw [h1]; exact h0,
    by rw [h1]; exact hk⟩, h1⟩

/-- The set of the conditions of `P_∞^N` belongs to `N`. -/
theorem pfP_mem (hc : IsSimClosed N) : N (pfP N) := by
  have := hN.zfc
  have hB := bAlg_mem hN hc
  have hP := bPos_mem hN hc
  obtain ⟨K, hK, hKf, h1⟩ := exists_clsFun hN hc (hN.prod hN.omega hB) (isRep_of_abs
    (Φ := fun A x i _ => ∃ u, u ∈ psnd i ∧ TrC (atR (rwZ (pfst i) x)) u) (by prove_up) hN hc
    (hN.prod hN.omega hB) hN.empty fun A B e x i _ => by
      rw [← e.map_psnd, e.exists_mem]
      exact exists_congr fun u => and_congr_right fun _ => by
        rw [← e.map_pfst, ← map_rwZ, ← map_atR, trC_emb])
  have h2 : pfP N = sep (bPos N) fun b => ∃ k, k ∈ (omega : V) ∧ app K (opair k b) = b := by
    refine SetModel.ext fun b => ?_
    rw [pfP, mem_sep, mem_sep]
    refine and_congr_right fun hb => exists_congr fun k => and_congr_right fun hk => ?_
    have hb := ((mem_bPos' hN).1 hb).1
    have hkb := opair_mem_prod.2 ⟨hk, hb⟩
    rw [depOn_iff hk]
    have h3 : ∀ x, x ∈ Rl V → (x ∈ aS (app K (opair k b)) ↔ rwZ k x ∈ aS b) := fun x hx => by
      rw [h1 _ hkb, pfst_opair, psnd_opair, mem_aS, and_iff_right hx, and_iff_right (rwZ_mem hx)]
    constructor
    · refine fun h => aS_inj hN (hKf.app_mem hkb) hb (SetModel.ext fun x => ?_)
      by_cases hx : x ∈ Rl V
      · rw [h3 x hx, h x hx]
      · exact iff_of_false (fun h4 => hx (mem_aS.1 h4).1) fun h4 => hx (mem_aS.1 h4).1
    · exact fun h x hx => by rw [← h3 x hx, h]
  let e := hN.emb
  obtain ⟨K, rfl⟩ : ∃ K' : classSub N, e K' = K := ⟨⟨K, hK⟩, rfl⟩
  have h3 : e (sep ⟨_, hP⟩ fun b => ∃ k, k ∈ (omega : classSub N) ∧
      app K (opair k b) = b) = pfP N := by
    rw [h2, e.map_sep (P' := fun b => ∃ k, k ∈ (omega : V) ∧ app (e K) (opair k b) = b)
      fun b _ => ?_]
    · rfl
    · rw [← e.map_omega, e.exists_mem]
      refine exists_congr fun k => and_congr_right fun _ => ?_
      rw [← e.map_opair, ← e.map_app, e.eq_iff]
  exact h3 ▸ Subtype.property _

/-! ### The action of the finite permutations -/

/-- The finite permutations act on the conditions: the image of `[w]` under `ρ` is given by the set
of the reals `x` such that the real with the rows `x_{ρ(i)}` belongs to `A_w`. -/
theorem exists_act (hc : IsSimClosed N) : ∃ A, N A ∧ IsActOn (pfP N) A := by
  have := hN.zfc
  have hP := pfP_mem hN hc
  have hfp : N (fpS V) := (map_fpS hN.emb) ▸ Subtype.property _
  have hI := hN.prod hfp hP
  obtain ⟨A, hA, hAf, h1⟩ := exists_clsFun hN hc hI (isRep_of_abs
    (Φ := fun A x i _ => ∃ u, u ∈ psnd i ∧ TrC (atR (rwP (pfst i) x)) u) (by prove_up) hN hc
    hI hN.empty fun A B e x i _ => by
      rw [← e.map_psnd, e.exists_mem]
      exact exists_congr fun u => and_congr_right fun _ => by
        rw [← e.map_pfst, ← map_rwP, ← map_atR, trC_emb])
  refine ⟨A, hA, fun ρ p hρ hp => ?_⟩
  have hi := opair_mem_prod.2 ⟨mem_fpS.2 hρ, hp⟩
  have h2 : ∀ x, x ∈ Rl V → (x ∈ aS (app A (opair ρ p)) ↔ rwP ρ x ∈ aS p) := fun x hx => by
    rw [h1 _ hi, pfst_opair, psnd_opair, mem_aS, and_iff_right hx, and_iff_right (rwP_mem hx hρ.1)]
  refine ⟨(mem_pfP hN).2 ⟨hAf.app_mem hi, ?_, ?_⟩, h2⟩
  · obtain ⟨hpB, ⟨y, hy⟩, k, hk, hd⟩ := (mem_pfP hN).1 hp
    obtain ⟨σ, hσ, -, h3⟩ := hρ.exists_inv
    have hyR := (mem_aS.1 hy).1
    have h4 := rwP_mem hyR hσ.1
    refine ⟨rwP σ y, (h2 _ h4).2 (hd y _ hyR (rwP_mem h4 hρ.1) (fun i hi => ?_) hy)⟩
    have hiω := isOrd_omega.1 _ hk i hi
    rw [rwR_rwP h4 hρ.1 hiω, rwR_rwP hyR hσ.1 (hρ.app_mem hiω), (h3 i hiω).1]
  · obtain ⟨hpB, -, k, hk, hd⟩ := (mem_pfP hN).1 hp
    obtain ⟨-, -, m, hm, hmρ⟩ := id hρ
    have hmk := ib_union_mem_omega hm hk
    refine ⟨m ∪ k, hmk, fun z z' hz hz' h3 h4 => (h2 z' hz').2 (hd _ _ (rwP_mem hz hρ.1)
      (rwP_mem hz' hρ.1) (fun i hi => ?_) ((h2 z hz).1 h4))⟩
    have hiω := isOrd_omega.1 _ hk i hi
    rw [rwR_rwP hz hρ.1 hiω, rwR_rwP hz' hρ.1 hiω, h3 _ (hρ.app_mem_of_supB hmρ hmk
      (fun z hz => mem_union.2 (.inl hz)) (mem_union.2 (.inr hi)))]

/-- The conditions `{z | z(l) = m}`. -/
theorem exists_digits (hc : IsSimClosed N) : ∃ S, N S ∧ IsDigOn (pfP N) S := by
  have := hN.zfc
  have hI := hN.prod hN.omega hN.omega
  obtain ⟨S, hS, hSf, h1⟩ := exists_clsFun hN hc hI (isRep_of_abs
    (Φ := fun A x i _ => app x (pfst i) = psnd i) (by prove_up) hN hc
    hI hN.empty fun A B e x i _ => by rw [← e.map_psnd, ← e.map_pfst, ← e.map_app, e.eq_iff])
  refine ⟨S, hS, fun i n m hi hn hm => ?_⟩
  have h0 := opair_mem_prod.2 ⟨pr_mem hi hn, hm⟩
  have h2 : ∀ x, x ∈ Rl V → (x ∈ aS (app S (opair (pr i n) m)) ↔ app (rwR x i) n = m) :=
    fun x hx => by
      rw [h1 _ h0, pfst_opair, psnd_opair, and_iff_right hx, app_rwR hn]
  refine ⟨(mem_pfP hN).2 ⟨hSf.app_mem h0, ?_, succ i, succ_mem_omega hi,
    fun z z' hz hz' h3 h4 => ?_⟩, h2⟩
  · have h3 : (lam omega fun _ => m) ∈ Rl V :=
      mem_Rl.2 ((isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact hm)
    exact ⟨_, (h2 _ h3).2 (by rw [app_rwR hn, app_lam (pr_mem hi hn)])⟩
  · rw [h2 z' hz', ← h3 i (mem_succ.2 (.inr rfl)), ← h2 z hz]; exact h4

/-- **Genericity and one set.** Let `C` have a code in `N`. By Lemma 1.52(2) the filter `G_x` of the
real `x` meets the dense set of the `b ∈ B_∞^N` that are contained in `C` or disjoint from `C`. -/
theorem exists_contained_or_disjoint (hc : IsSimClosed N) {C x : V} (hC : HasC N C)
    (hx : x ∈ Rl V) : ∃ B, HasC N B ∧ x ∈ B ∧ (B ⊆ C ∨ ∀ z, z ∈ B → z ∉ C) := by
  have hG := (lemma1_52_2 hN hc hx).1.1
  have hC' := hC.compl hN
  have h1 := (mem_bAlg' hN).2 ⟨C, hC, rfl⟩
  have h2 := (mem_bAlg' hN).2 ⟨_, hC', rfl⟩
  have hBN := bAlg_mem hN hc
  have hP : ∀ {b}, b ∈ bPos N → b ∈ bAlg N := fun hb => ((mem_sep).1 hb).1
  have hD : N (sep (bPos N) fun b =>
      opair b (bCls N C) ∈ bLe N ∨ opair b (bCls N (Rl V \ C)) ∈ bLe N) := by
    have := hN.zfc
    let R : classSub N := ⟨bLe N, bLe_mem hN hc⟩
    let c : classSub N := ⟨_, hN.trans _ _ hBN h1⟩
    let c' : classSub N := ⟨_, hN.trans _ _ hBN h2⟩
    refine hN.sep_mem (bPos_mem hN hc) ((by prove_def : DP fun d : Fin 1 → classSub N =>
      opair (d 0) c ∈ R ∨ opair (d 0) c' ∈ R).congr fun d => ?_)
    rw [← hN.emb.mem_iff, ← hN.emb.mem_iff, hN.emb.map_opair, hN.emb.map_opair]; rfl
  obtain ⟨b, hb, hbD⟩ := hG.meets _ hD (fun b hb => ((mem_sep).1 hb).1) fun b hb => by
    have hbC := hasC_aS hN (hP hb)
    obtain ⟨y, hy⟩ := ((mem_bPos' hN).1 hb).2
    -- the part of `b` in a set `E` with a code
    have key : ∀ E, HasC N E → y ∈ E → ∃ q, q ∈ bPos N ∧ aS q ⊆ E ∧ Le (bPos N) (bLe N) q b :=
      fun E hE hyE => by
        have h3 := hbC.inter hN hE
        have h4 := (mem_bAlg' hN).2 ⟨_, h3, rfl⟩
        have h5 : bCls N (aS b ∩ E) ∈ bPos N := (mem_bPos' hN).2
          ⟨h4, y, by rw [aS_bCls hN h3]; exact mem_inter.2 ⟨hy, hyE⟩⟩
        refine ⟨_, h5, by rw [aS_bCls hN h3]; exact fun z hz => (mem_inter.1 hz).2, h5, hb, ?_⟩
        rw [mem_bLe' hN h4 (hP hb), aS_bCls hN h3]; exact fun z hz => (mem_inter.1 hz).1
    by_cases hyC : y ∈ C
    · obtain ⟨q, hq, hqC, hqb⟩ := key C hC hyC
      refine ⟨q, (mem_sep).2 ⟨hq, .inl ?_⟩, hqb⟩
      rw [mem_bLe' hN (hP hq) h1, aS_bCls hN hC]; exact hqC
    · obtain ⟨q, hq, hqC, hqb⟩ := key _ hC' (mem_sdiff.2 ⟨hbC.subset _ hy, hyC⟩)
      refine ⟨q, (mem_sep).2 ⟨hq, .inr ?_⟩, hqb⟩
      rw [mem_bLe' hN (hP hq) h2, aS_bCls hN hC']; exact hqC
  obtain ⟨hbP, h3⟩ := (mem_sep).1 hbD
  refine ⟨aS b, hasC_aS hN (hP hbP), ?_, ?_⟩
  · obtain ⟨u, hu, h4⟩ := ((mem_sep).1 hb).2
    exact mem_aS'.2 ⟨u, hu, h4⟩
  · rw [mem_bLe' hN (hP hbP) h1, mem_bLe' hN (hP hbP) h2, aS_bCls hN hC, aS_bCls hN hC'] at h3
    exact h3.imp id fun h3 z hz => (mem_sdiff.1 (h3 z hz)).2

/-- **The step of the claim (2.1)** in the proof of Theorem 1.58. Let `D ∈ N` be a set of
conditions, and let `s ∈ (ω^ω)^k` be such that no element of `D` contains the points that extend
some `t ⊇ s`. Then some condition contains the points that extend `s`, and is disjoint from the
elements of `D`. By the strong closure of `N` the projection `C` to `(ω^ω)^k` of the union of `D`
has a code in `N`. The filter given by `s` is `N`-generic (Lemma 1.52(2),
`exists_contained_or_disjoint`), so that it contains a set that is contained in `C` or disjoint from
`C`, and `s ∉ C`. -/
theorem exists_disjoint_cond (hs : IsStrongSimClosed N) {D : V} (hD : N D) (hDP : D ⊆ pfP N)
    (hsY : s ∈ FinSeq (Rl V)) (h : ∀ d t, d ∈ D → opair d t ∈ eP (pfP N) (Rl V) → ¬ s ⊆ t) :
    ∃ p, opair p s ∈ eP (pfP N) (Rl V) ∧ ∀ d t, d ∈ D → opair d t ∈ eP (pfP N) (Rl V) →
      opair p t ∉ eP (pfP N) (Rl V) := by
  have hdB : ∀ d, d ∈ D → d ∈ bAlg N := fun d hd => ((mem_pfP hN).1 (hDP d hd)).1
  obtain ⟨w, hw, hwB, hwD⟩ := ib_exists_sup hN hD hdB
  have hwD' : ∀ x, x ∈ bSet w ↔ ∃ d, d ∈ D ∧ x ∈ aS d := fun x => by
    rw [hwD]; exact exists_congr fun d => and_congr_right fun _ => mem_aS'.symm
  obtain ⟨hk, hsf⟩ := mem_FinSeq_dom hsY
  let C : V := sep (Rl V) fun x => ∃ y, y ∈ Rl V ∧ TrC (atR (rwM (dom s) x y)) w
  have hCm : ∀ x, x ∈ C ↔ x ∈ Rl V ∧ ∃ y, y ∈ Rl V ∧ rwM (dom s) x y ∈ bSet w := fun x => by
    rw [show x ∈ C ↔ _ from mem_sep]
    exact and_congr_right fun hx => exists_congr fun y => and_congr_right fun hy =>
      (mem_bSet_iff (rwM_mem hx hy)).symm
  have hC : HasC N C := by
    refine HasC.proj hN hs (Φ := fun A v a =>
      TrC (atR (rwM (pfst a) (vj0 v) (vj1 v))) (psnd a)) (by prove_up)
        (hN.opair (hN.trans _ _ hN.omega hk) hw) (fun A B e v a => ?_) fun x => ?_
    · rw [← map_vj0, ← map_vj1, ← e.map_pfst, ← e.map_psnd, ← map_rwM, ← map_atR, trC_emb]
    · rw [show x ∈ C ↔ _ from mem_sep]
      refine and_congr_right fun hx => exists_congr fun y => and_congr_right fun hy => ?_
      rw [vj0_vjn hx hy, vj1_vjn hx hy, pfst_opair, psnd_opair]
  -- the points that extend `s` do not belong to the projection
  have h1 : ∀ z, z ∈ Rl V → Exd s z → z ∉ C := fun z hz hsz hzC => by
    obtain ⟨-, y, hy, h2⟩ := (hCm z).1 hzC
    have hv := rwM_mem (k := dom s) hz hy
    obtain ⟨d, hd, h3⟩ := (hwD' _).1 h2
    obtain ⟨-, -, k, hkω, hdk⟩ := (mem_pfP hN).1 (hDP d hd)
    have h4 : Exd s (rwM (dom s) z y) := fun i hi => by
      rw [rwR_rwM_left hz hy (isOrd_omega.1 _ hk i hi) hi, hsz i hi]
    have hkk := ib_union_mem_omega hk hkω
    obtain ⟨h5, h6, h7⟩ := sect_mem_FinSeq hkk hv
    refine h d _ hd (mem_eP'.2 ⟨⟨hDP d hd, h5⟩, fun z' hz' h8 => ?_⟩)
      (h4.subset_sect hsY fun i hi => mem_union.2 (.inl hi))
    exact hdk _ _ hv hz' (fun i hi => h7.eq h8 i (by
      rw [h6]; exact mem_union.2 (.inr hi))) h3
  have h2 : ∀ {z z'}, z ∈ Rl V → z' ∈ Rl V → (∀ i, i ∈ dom s → rwR z i = rwR z' i) → z ∈ C →
      z' ∈ C := fun {z z'} hz hz' h3 h5 => by
    obtain ⟨-, y, hy, h6⟩ := (hCm z).1 h5
    exact (hCm z').2 ⟨hz', y, hy, by rwa [← rwM_congr h3]⟩
  -- the real with the rows of `s` and further rows `0`
  have h0 : ∀ {z i}, z ∈ Rl V → i ∈ dom s → rwR (rwM (dom s) z (zrR V)) i = rwR z i :=
    fun hz hi => rwR_rwM_left hz zrR_mem (isOrd_omega.1 _ hk _ hi) hi
  obtain ⟨z₀, hz₀, hsz₀⟩ := exists_exd hsY
  have hx₀ := rwM_mem (k := dom s) hz₀ (zrR_mem (V := V))
  obtain ⟨A, hA, hxA, hAC⟩ := exists_contained_or_disjoint hN hs.1 hC hx₀
  have hAC : ∀ z, z ∈ A → z ∉ C := hAC.resolve_left fun h3 =>
    h1 _ hx₀ (fun i hi => (h0 hz₀ hi).trans (hsz₀ i hi)) (h3 _ hxA)
  -- the cylinder of the set `A`
  let B : V := sep (Rl V) fun z => rwM (dom s) z (zrR V) ∈ A
  have hBm : ∀ z, z ∈ B ↔ z ∈ Rl V ∧ rwM (dom s) z (zrR V) ∈ A := fun z => mem_sep
  have hB : HasC N B := by
    obtain ⟨u, hu, -, rfl⟩ := hA
    refine HasC.of_abs hN hs.1 (Φ := fun A v a =>
      TrC (atR (rwM (pfst a) v (zrR A))) (psnd a)) (by prove_up)
        (hN.opair (hN.trans _ _ hN.omega hk) hu) (fun A B e v a => ?_) fun x => ?_
    · rw [← map_zrR e, ← e.map_pfst, ← e.map_psnd, ← map_rwM, ← map_atR, trC_emb]
    · rw [hBm, pfst_opair, psnd_opair]
      exact and_congr_right fun hx => mem_bSet_iff (rwM_mem hx zrR_mem)
  have hBs : ∀ z, z ∈ Rl V → Exd s z → z ∈ B := fun z hz hsz => (hBm z).2
    ⟨hz, by rw [rwM_congr fun i hi => (hsz i hi).trans (hsz₀ i hi).symm]; exact hxA⟩
  have hBC : ∀ z, z ∈ B → z ∉ C := fun z hz hzC => by
    obtain ⟨hz, h3⟩ := (hBm z).1 hz
    exact hAC _ h3 (h2 hz (rwM_mem hz zrR_mem) (fun i hi => (h0 hz hi).symm) hzC)
  obtain ⟨h3, h4⟩ := bCls_mem_pfP hN hB ⟨z₀, hBs z₀ hz₀ hsz₀⟩ ⟨_, hk, fun z z' hz hz' h5 h6 =>
    (hBm z').2 ⟨hz', by rw [← rwM_congr h5]; exact ((hBm z).1 h6).2⟩⟩
  refine ⟨_, mem_eP'.2 ⟨⟨h3, hsY⟩, fun z hz hsz => ?_⟩, fun d t hd hdt hpt => ?_⟩
  · rw [h4]; exact hBs z hz hsz
  · obtain ⟨⟨-, ht⟩, h5⟩ := mem_eP'.1 hdt
    obtain ⟨z, hz, htz⟩ := exists_exd ht
    have h6 := (mem_eP'.1 hpt).2 z hz htz
    rw [h4] at h6
    refine hBC z h6 ((hCm z).2 ⟨hz, z, hz, (hwD' _).2 ⟨d, hd, ?_⟩⟩)
    obtain ⟨-, -, k, hkω, hdk⟩ := (mem_pfP hN).1 (hDP d hd)
    refine hdk z _ hz (rwM_mem hz hz) (fun i hi => ?_) (h5 z hz htz)
    have hiω := isOrd_omega.1 _ hkω i hi
    by_cases h7 : i ∈ dom s
    · rw [rwR_rwM_left hz hz hiω h7]
    · rw [rwR_rwM_right hz hz hiω h7]

/-- **The forcing notion `P_∞^N`** is a forcing notion of sets with finite support, for a strongly
`(∼_∞)`-closed inner model `N`. -/
theorem finSys_of (hs : IsStrongSimClosed N) {S : V} (hS : N S) (hdig : IsDigOn (pfP N) S)
    (hA : N A) (hact : IsActOn (pfP N) A) :
    FinSys N (Rl V) (pfP N) (bLe N) (eP (pfP N) (Rl V)) S A gfT := by
  have hc := hs.1
  have hPB : ∀ p, p ∈ pfP N → p ∈ bAlg N := fun p hp => ((mem_pfP hN).1 hp).1
  have hle : ∀ p q, p ∈ pfP N → q ∈ pfP N → (∀ s, opair p s ∈ eP (pfP N) (Rl V) →
      opair q s ∈ eP (pfP N) (Rl V)) → aS p ⊆ aS q := fun p q hp hq h z hz => by
    obtain ⟨-, -, k, hk, hd⟩ := (mem_pfP hN).1 hp
    have hzR := (mem_aS.1 hz).1
    obtain ⟨h1, h2, h3⟩ := sect_mem_FinSeq hk hzR
    exact (mem_eP'.1 (h _ (mem_eP'.2 ⟨⟨hp, h1⟩, fun z' hz' h4 =>
      hd z z' hzR hz' (fun i hi => h3.eq h4 i (by rw [h2]; exact hi)) hz⟩))).2 z hzR h3
  have hle' : ∀ p q, p ∈ pfP N → q ∈ pfP N → aS p ⊆ aS q → ∀ s, opair p s ∈ eP (pfP N) (Rl V) →
      opair q s ∈ eP (pfP N) (Rl V) := fun p q hp hq h s hs => by
    obtain ⟨⟨-, h1⟩, h2⟩ := mem_eP'.1 hs
    exact mem_eP'.2 ⟨⟨hq, h1⟩, fun z hz hsz => h z (h2 z hz hsz)⟩
  refine {
    inner := hN
    ne := ⟨_, zrR_mem⟩
    tr := fun y hy z hz => .inr ?_
    mem_P := pfP_mem hN hc
    mem_R := bLe_mem hN hc
    mem_S := hS
    mem_A := hA
    mem_E := ?_
    P_ne := ?_
    E_sub := fun p s h => (mem_eP'.1 h).1
    E_mono := fun p s t h ht hst => ?_
    E_ne := fun p hp => ?_
    E_cont := fun p s m hp hs hm h => ?_
    E_le := fun p q hp hq => ?_
    E_inj := fun p q hp hq h => ?_
    E_meet := fun p q s hp hq => ?_
    E_dense := fun D s hD hDP hsY h => exists_disjoint_cond hN hs hD hDP hsY h
    act := fun ρ p hρ hp => ⟨(hact ρ p hρ hp).1, fun m s hm hmρ hsY hms => ?_⟩
    gF_ut := ut_gfT
    gF_map := map_gfT
    gF_spec := ?_ }
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_Rl.1 hy).1 z hz)
    exact hN.opair (hN.trans _ _ hN.omega ha) (hN.trans _ _ hN.omega hb)
  · have h1 := (adjCls_of_mem (X := Rl V) hN (pfP_mem hN hc)).ib_opair hN (adjCls_self N (Rl V))
    have h2 := h1.ib_apply (f := fun A x => eP (pfst x) (psnd x)) fun B C e x => by
      rw [map_eP, e.map_pfst, e.map_psnd]
    simpa only [pfst_opair, psnd_opair] using h2
  · exact ⟨_, (hdig ∅ ∅ ∅ empty_mem_omega empty_mem_omega empty_mem_omega).1⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := mem_eP'.1 h
    exact mem_eP'.2 ⟨⟨h1, ht⟩, fun z hz htz => h3 z hz (htz.mono h2 ht hst)⟩
  · obtain ⟨-, ⟨z, hz⟩, k, hk, hd⟩ := (mem_pfP hN).1 hp
    have hzR := (mem_aS.1 hz).1
    obtain ⟨h1, h2, h3⟩ := sect_mem_FinSeq hk hzR
    exact ⟨_, mem_eP'.2 ⟨⟨hp, h1⟩, fun z' hz' h4 =>
      hd z z' hzR hz' (fun i hi => h3.eq h4 i (by rw [h2]; exact hi)) hz⟩⟩
  · refine mem_eP'.2 ⟨⟨hp, hs⟩, fun z hz hsz => ?_⟩
    have hk := ib_union_mem_omega (mem_FinSeq_dom hs).1 hm
    obtain ⟨h1, h2, h3⟩ := sect_mem_FinSeq hk hz
    exact (mem_eP'.1 (h _ h1 (hsz.subset_sect hs fun i hi => mem_union.2 (.inl hi))
      (by rw [h2]; exact fun i hi => mem_union.2 (.inr hi)))).2 z hz h3
  · rw [mem_bLe' hN (hPB p hp) (hPB q hq)]
    exact ⟨hle' p q hp hq, hle p q hp hq⟩
  · refine aS_inj hN (hPB p hp) (hPB q hq) (SetModel.ext fun z => ⟨?_, ?_⟩)
    · exact fun hz => hle p q hp hq (fun s hs => (h s).1 hs) z hz
    · exact fun hz => hle q p hq hp (fun s hs => (h s).2 hs) z hz
  · obtain ⟨⟨h1, hsY⟩, h2⟩ := mem_eP'.1 hp
    obtain ⟨⟨h3, -⟩, h4⟩ := mem_eP'.1 hq
    obtain ⟨z, hz, hsz⟩ := exists_exd hsY
    obtain ⟨-, -, k, hk, hd⟩ := (mem_pfP hN).1 h1
    obtain ⟨-, -, l, hl, hd'⟩ := (mem_pfP hN).1 h3
    obtain ⟨h5, h6⟩ := bCls_mem_pfP hN ((hasC_aS hN (hPB p h1)).inter hN (hasC_aS hN (hPB q h3)))
      ⟨z, mem_inter.2 ⟨h2 z hz hsz, h4 z hz hsz⟩⟩ ⟨k ∪ l, ib_union_mem_omega hk hl,
        fun z z' hz hz' h7 h8 => mem_inter.2
          ⟨hd z z' hz hz' (fun i hi => h7 i (mem_union.2 (.inl hi))) (mem_inter.1 h8).1,
            hd' z z' hz hz' (fun i hi => h7 i (mem_union.2 (.inr hi))) (mem_inter.1 h8).2⟩⟩
    refine ⟨_, mem_eP'.2 ⟨⟨h5, hsY⟩, fun z hz hsz => ?_⟩, ⟨h5, h1, ?_⟩, ⟨h5, h3, ?_⟩⟩
    · rw [h6]; exact mem_inter.2 ⟨h2 z hz hsz, h4 z hz hsz⟩
    · rw [mem_bLe' hN (hPB _ h5) (hPB p h1), h6]; exact fun z hz => (mem_inter.1 hz).1
    · rw [mem_bLe' hN (hPB _ h5) (hPB q h3), h6]; exact fun z hz => (mem_inter.1 hz).2
  · obtain ⟨h1, h2⟩ := hact ρ p hρ hp
    obtain ⟨hd, hf⟩ := mem_FinSeq_dom hsY
    have h3 := pm_mem hsY hρ hmρ hms
    have hω := isOrd_omega.1 _ hd
    rw [mem_eP', mem_eP', and_iff_right ⟨h1, hsY⟩, and_iff_right ⟨hp, h3⟩]
    constructor
    · intro h y hy hsy
      obtain ⟨-, -, k, hk, hdk⟩ := (mem_pfP hN).1 hp
      obtain ⟨σ, hσ, hσm, h4⟩ := hρ.exists_inv
      have h5 := rwP_mem hy hσ.1
      refine hdk _ y (rwP_mem h5 hρ.1) hy (fun i hi => ?_) ((h2 _ h5).1 (h _ h5 fun i hi => ?_))
      · have hiω := isOrd_omega.1 _ hk i hi
        rw [rwR_rwP h5 hρ.1 hiω, rwR_rwP hy hσ.1 (hρ.app_mem hiω), (h4 i hiω).1]
      · have h6 := hσ.app_mem_of_supB (hσm m hmρ) hd hms hi
        rw [rwR_rwP hy hσ.1 (hω i hi), hsy _ (by rw [dom_pm]; exact h6), app_pm h6,
          (h4 i (hω i hi)).2]
    · intro h z hz hsz
      refine (h2 z hz).2 (h _ (rwP_mem hz hρ.1) fun i hi => ?_)
      rw [dom_pm] at hi
      rw [rwR_rwP hz hρ.1 (hω i hi), app_pm hi, hsz _ (hρ.app_mem_of_supB hmρ hd hms hi)]
  · intro U _ _ e g hg hg'
    -- the sequence `g|j` belongs to `V`
    have hrst : ∀ j, j ∈ (omega : V) → ∃ t, t ∈ FinSeq (Rl V) ∧ dom t = j ∧ e t ⊆ g ∧
        ∀ i, i ∈ j → e (app t i) = app g (e i) := fun j hj => by
      have h1 : e j ∈ (omega : U) := by rw [← e.map_omega]; exact e.mem_iff.2 hj
      have h2 := isOrd_omega.1 _ h1
      have h3 := hg.rst h2
      have h4 : rst g (e j) ∈ e (FinSeq (Rl V)) := by
        rw [e.map_FinSeq]; exact mem_FinSeq.2 ⟨_, h1, h3⟩
      obtain ⟨t, ht, h5⟩ := e.mem_map.1 h4
      refine ⟨t, ht, e.inj ?_, ?_, fun i hi => ?_⟩
      · rw [e.map_dom, ← h5, h3.dom_eq]
      · rw [← h5]; exact fun z hz => rst_subset z hz
      · rw [e.map_app, ← h5, hg.isFn.app_rst h2 (e.mem_iff.2 hi)]
    have hRl : ∀ i, i ∈ (omega : V) → ∃ y, y ∈ Rl V ∧ app g (e i) = e y := fun i hi =>
      let ⟨y, h1, h2⟩ := e.mem_map.1 (hg.app_mem (show e i ∈ (omega : U) by
        rw [← e.map_omega]; exact e.mem_iff.2 hi))
      ⟨y, h1, h2⟩
    -- the digits
    have key : ∀ i n m y, i ∈ (omega : V) → n ∈ (omega : V) → m ∈ (omega : V) → y ∈ Rl V →
        app g (e i) = e y → (e (app S (opair (pr i n) m)) ∈
          hGen (e (pfP N)) (e (eP (pfP N) (Rl V))) g ↔ app y n = m) :=
        fun i n m y hi hn hm hy h => by
      obtain ⟨h1, h2⟩ := hdig i n m hi hn hm
      rw [hGen, mem_sep, e.mem_iff, and_iff_right h1]
      constructor
      · rintro ⟨s', h3, h4⟩
        obtain ⟨p, s, h5, h6, rfl⟩ := e.opair_mem.1 h4
        obtain rfl := e.inj h6
        obtain ⟨⟨-, hsY⟩, h7⟩ := mem_eP'.1 h5
        have hd := (mem_FinSeq_dom hsY).1
        obtain ⟨t, ht, htd, htg, htv⟩ := hrst _ (ib_union_mem_omega hd (succ_mem_omega hi))
        have hit : i ∈ dom s ∪ succ i := mem_union.2 (.inr (mem_succ.2 (.inr rfl)))
        have hst : s ⊆ t := by
          refine ib_subset_of_app hsY ht (by rw [htd]; exact fun z hz => mem_union.2 (.inl hz))
            fun j hj => e.inj ?_
          rw [htv j (mem_union.2 (.inl hj))]
          have hjω := isOrd_omega.1 _ hd j hj
          refine ((hg.opair_mem_iff (by rw [← e.map_omega]; exact e.mem_iff.2 hjω)).1 ?_).symm
          rw [← e.map_opair]
          exact h3 _ (e.mem_iff.2 ((mem_FinSeq_dom hsY).2.opair_app_mem hj))
        obtain ⟨z, hz, htz⟩ := exists_exd ht
        have h8 := (h2 z hz).1 (h7 z hz (htz.mono hsY ht hst))
        rwa [htz i (by rw [htd]; exact hit), e.inj ((htv i hit).trans h)] at h8
      · intro h3
        obtain ⟨t, ht, htd, htg, htv⟩ := hrst _ (succ_mem_omega hi)
        have hit : i ∈ succ i := mem_succ.2 (.inr rfl)
        refine ⟨e t, htg, ?_⟩
        rw [← e.map_opair, e.mem_iff, mem_eP', and_iff_right ⟨h1, ht⟩]
        intro z hz htz
        rw [h2 z hz, htz i (by rw [htd]; exact hit), e.inj ((htv i hit).trans h), h3]
    refine (isFn_lam _).ext hg.isFn fun i hi => ?_
    change app (gfT ⟨U⟩ _ _) i = _
    rw [gfT, app_lam hi]
    rw [← e.map_omega] at hi
    obtain ⟨i, hi', rfl⟩ := e.mem_map.1 hi
    obtain ⟨y, hy, h1⟩ := hRl i hi'
    have hyR := mem_Rl.1 hy
    have hyU : IsFunc (e y) (omega : U) omega := by
      rw [← e.map_omega]; exact e.isFunc_iff.2 hyR
    rw [h1]
    refine (isFn_lam _).ext hyU.isFn fun n hn => ?_
    rw [app_lam hn]
    rw [← e.map_omega] at hn
    obtain ⟨n, hn', rfl⟩ := e.mem_map.1 hn
    have h2 : ∀ m : U, m ∈ (sep omega fun m => app (e S) (opair (pr (e i) (e n)) m) ∈
        hGen (e (pfP N)) (e (eP (pfP N) (Rl V))) g) ↔ m = e (app y n) := fun m => by
      rw [mem_sep]
      constructor
      · rintro ⟨h3, h4⟩
        rw [← e.map_omega] at h3
        obtain ⟨m, hm, rfl⟩ := e.mem_map.1 h3
        rw [← e.map_pr, ← e.map_opair, ← e.map_app, key i n m y hi' hn' hm hy h1] at h4
        rw [h4]
      · rintro rfl
        have h3 := hyR.app_mem hn'
        refine ⟨by rw [← e.map_omega]; exact e.mem_iff.2 h3, ?_⟩
        rw [← e.map_pr, ← e.map_opair, ← e.map_app, key i n _ y hi' hn' h3 hy h1]
    refine SetModel.ext fun z => ?_
    rw [mem_sUnion, ← e.map_app]
    exact ⟨fun ⟨m, hm, hz⟩ => (h2 m).1 hm ▸ hz, fun hz => ⟨_, (h2 _).2 rfl, hz⟩⟩

theorem exists_finSys (hs : IsStrongSimClosed N) :
    ∃ S A, FinSys N (Rl V) (pfP N) (bLe N) (eP (pfP N) (Rl V)) S A gfT := by
  obtain ⟨A, hA, hact⟩ := exists_act hN hs.1
  obtain ⟨S, hS, hdig⟩ := exists_digits hN hs.1
  exact ⟨S, A, finSys_of hN hs hS hdig hA hact⟩

end Conditions

end Woodin2019
