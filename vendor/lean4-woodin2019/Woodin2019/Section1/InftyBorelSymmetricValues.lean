module

public import Woodin2019.Section1.InftyBorelSymmetricNames

/-!
# The class `N(Y)` is a symmetric extension of `N` (Section 1.6)

Let `V` be countable, let `(P, R)` be a forcing notion of sets with finite support in the inner
model `N` (`FinSys`), and let `G : ω → Y` be `V`-generic for `Coll(ω, Y)`.

* `FinSys.exists_name`: every element of `N(Y)` is the value of a hereditarily symmetric name of
  `N`.
* `FinSys.exists_value`: every value of a hereditarily symmetric name of `N` belongs to `N(Y)`.
* `FinSys.isSymmExt`: the class `N(Y)` is a symmetric forcing extension of `N`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

theorem DP.ib_adjCls {N : V → Prop} (hN : IsInnerModel N) {f g : (Fin n → V) → V} (hf : DT f)
    (hg : DT g) : DP fun c => adjCls N (f c) (g c) := by
  have hNd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  unfold adjCls; prove_def

/-- The identity does not change the value of a name. -/
theorem val_actN_idF {ℙ : ForcingNotion V} (G : Generic ℙ) (a : V) :
    G.val (actN (idF ℙ.P) a) = G.val a := by
  rw [← G.ev_gen, map_actN, ← G.ev_gen]
  have h5 : dom (G.chkEmb (idF ℙ.P)) = G.chkEmb ℙ.P := by
    rw [← G.chkEmb.map_dom, (isAutP_idF ℙ.P ℙ.R).dom_eq]
  refine ev_actN (fun s hs => ?_) (fun s hs => ?_) _
  · obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hs
    rw [h5]; exact G.chkEmb.mem_iff.2 (G.mem_P hp)
  · rw [h5] at hs
    obtain ⟨p, hp, rfl⟩ := G.chkEmb.mem_map.1 hs
    rw [← G.chkEmb.map_app, ib_app_idF hp]

/-- Some sequence in the generic filter lists a given finite subset of `Y`. -/
theorem coll_ran {Y a : V} (G : Generic (collN Y)) (ha : a ∈ fins Y) : ∃ s, s ∈ G ∧ a ⊆ ran s := by
  obtain ⟨s₀, hs₀⟩ := G.exists_mem
  obtain ⟨s, hs, -, h⟩ := coll_meets G (D := fun s => a ⊆ ran s) (by prove_def) hs₀
    fun t ht _ => by
      refine fins_induction (P := fun a => ∃ r, r ∈ FinSeq Y ∧ t ⊆ r ∧ a ⊆ ran r)
        ⟨t, ht, fun _ h => h, fun _ h => (notMem_empty _ h).elim⟩ (fun a x _ hx ih => ?_) ha
      obtain ⟨r, hr, h1, h2⟩ := ih
      refine ⟨snoc r x, snoc_mem_FinSeq hr hx, fun z hz => ib_subset_snoc r x z (h1 z hz),
        fun z hz => ?_⟩
      rcases mem_union.1 hz with hz | hz
      · obtain ⟨i, hi⟩ := mem_ran.1 (h2 z hz)
        exact mem_ran.2 ⟨i, ib_subset_snoc r x _ hi⟩
      · rw [mem_upair, or_self] at hz
        subst hz
        exact mem_ran.2 ⟨dom r, mem_union.2 (.inr (by simp))⟩
  exact ⟨s, hs, h⟩

theorem rst_mem_coll {Y s k : V} {G : Generic (collN Y)} (hs : s ∈ G) (hk : k ∈ (omega : V))
    (hks : k ⊆ dom s) : rst s k ∈ G ∧ dom (rst s k) = k := by
  have h1 := (mem_FinSeq_dom (coll_mem G hs)).2.rst hks
  exact ⟨coll_up G hs (mem_FinSeq.2 ⟨k, hk, h1⟩) fun z hz => rst_subset z hz, h1.dom_eq⟩

theorem coll_eq {Y s t : V} {G : Generic (collN Y)} (hY : ∃ y, y ∈ Y) (hs : s ∈ G) (ht : t ∈ G)
    (h : dom s = dom t) : s = t := G.chkEmb.inj (by
  rw [← rst_gfn G hY hs, h, rst_gfn G hY ht])

/-! ### Sets of values of codes -/

/-- The set of the values of the codes `t ∈ T` for the sequences `s|n`, such that `s` extends the
sequence `r` with the domain `k`, and the points that extend `s` belong to a condition `p` with
`(p, (n, t)) ∈ D`. -/
noncomputable def vlS (P E Y k r T D : V) : V :=
  repl (sep (prod (FinSeq Y) (prod omega T)) fun z => k ⊆ dom (pfst z) ∧ rst (pfst z) k = r ∧
    pfst (psnd z) ⊆ dom (pfst z) ∧ ∃ p, p ∈ P ∧ opair p (pfst z) ∈ E ∧ opair p (psnd z) ∈ D)
      fun z => tmY (rst (pfst z) (pfst (psnd z))) Y (psnd (psnd z))

theorem mem_vlS {P E Y k r T D x : V} : x ∈ vlS P E Y k r T D ↔
    ∃ s n t, s ∈ FinSeq Y ∧ n ∈ (omega : V) ∧ t ∈ T ∧ k ⊆ dom s ∧ rst s k = r ∧ n ⊆ dom s ∧
      (∃ p, p ∈ P ∧ opair p s ∈ E ∧ opair p (opair n t) ∈ D) ∧ x = tmY (rst s n) Y t := by
  rw [vlS, mem_repl]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_sep).1 hz
    obtain ⟨s, w, hs, hw, rfl⟩ := mem_prod.1 h1
    obtain ⟨n, t, hn, ht, rfl⟩ := mem_prod.1 hw
    simp only [pfst_opair, psnd_opair] at h2 ⊢
    exact ⟨s, n, t, hs, hn, ht, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, rfl⟩
  · rintro ⟨s, n, t, hs, hn, ht, h1, h2, h3, h4, rfl⟩
    refine ⟨opair s (opair n t), (mem_sep).2 ⟨opair_mem_prod.2 ⟨hs, opair_mem_prod.2 ⟨hn, ht⟩⟩, ?_⟩,
      ?_⟩
    · simp only [pfst_opair, psnd_opair]; exact ⟨h1, h2, h3, h4⟩
    · simp only [pfst_opair, psnd_opair]

theorem map_vlS {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (P E Y k r T D : W) :
    e (vlS P E Y k r T D) = vlS (e P) (e E) (e Y) (e k) (e r) (e T) (e D) := by
  refine e.eq_of fun x => ?_
  rw [mem_vlS]
  constructor
  · rintro ⟨s, n, t, hs, hn, ht, h1, h2, h3, ⟨p, hp, h4, h5⟩, rfl⟩
    rw [← e.map_FinSeq] at hs
    rw [← e.map_omega] at hn
    obtain ⟨s, hs', rfl⟩ := e.mem_map.1 hs
    obtain ⟨n, hn', rfl⟩ := e.mem_map.1 hn
    obtain ⟨t, ht', rfl⟩ := e.mem_map.1 ht
    obtain ⟨p, hp', rfl⟩ := e.mem_map.1 hp
    simp only [← e.map_opair, ← e.map_dom, ← e.map_rst, e.mem_iff, e.eq_iff, e.subset_iff]
      at h1 h2 h3 h4 h5
    exact ⟨_, mem_vlS.2 ⟨s, n, t, hs', hn', ht', h1, h2, h3, ⟨p, hp', h4, h5⟩, rfl⟩, by
      rw [map_tmY, e.map_rst]⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, n, t, hs, hn, ht, h1, h2, h3, ⟨p, hp, h4, h5⟩, rfl⟩ := mem_vlS.1 hx
    refine ⟨e s, e n, e t, by rw [← e.map_FinSeq]; exact e.mem_iff.2 hs, by
      rw [← e.map_omega]; exact e.mem_iff.2 hn, e.mem_iff.2 ht, ?_, ?_, ?_, ⟨e p, e.mem_iff.2 hp,
      ?_, ?_⟩, by rw [map_tmY, e.map_rst]⟩ <;>
      simp only [← e.map_opair, ← e.map_dom, ← e.map_rst, e.mem_iff, e.eq_iff, e.subset_iff] <;>
      assumption

theorem adjCls.vlS {N : V → Prop} (hN : IsInnerModel N) {P E Y k r T D : V} (hP : N P)
    (hE : adjCls N Y E) (hk : N k) (hr : adjCls N Y r) (hT : N T) (hD : N D) :
    adjCls N Y (vlS P E Y k r T D) := by
  have hN' : ∀ {x}, N x → adjCls N Y x := fun hx => adjCls_of_mem hN hx
  have h1 := (hN' hP).ib_opair hN (hE.ib_opair hN ((adjCls_self N Y).ib_opair hN
    ((hN' hk).ib_opair hN (hr.ib_opair hN ((hN' hT).ib_opair hN (hN' hD))))))
  have h2 := h1.ib_apply (f := fun A x => Woodin2019.vlS (pfst x) (pfst (psnd x))
    (pfst (psnd (psnd x))) (pfst (psnd (psnd (psnd x)))) (pfst (psnd (psnd (psnd (psnd x)))))
    (pfst (psnd (psnd (psnd (psnd (psnd x)))))) (psnd (psnd (psnd (psnd (psnd (psnd x)))))))
    fun B C e x => by simp only [map_vlS, e.map_pfst, e.map_psnd]
  simpa only [pfst_opair, psnd_opair] using h2

namespace FinSys

variable {N : V → Prop} {Y P R E S A p q ρ s t k m : V} {gF : ∀ B : ZModel.{u}, B → B → B}
  (h : FinSys N Y P R E S A gF)

include h

variable [IsZFC (classSub N)]

/-- The set `t` is a hereditarily symmetric name of `N`. -/
def HSN (t : V) : Prop := ∃ ht : N t, IsHSym h.notion.P (gmS h.notion.P ⟨A, h.mem_A⟩)
  (flS h.notion.P h.notion.R ⟨A, h.mem_A⟩) ⟨t, ht⟩

theorem dp_HSN : DP fun c : Fin 1 → V => h.HSN (c 0) := by
  have h1 := DP.ib_relP h.inner.definable (k := 4)
    (Φ := fun A c => IsHSym (c 0) (c 1) (c 2) (c 3)) (by prove_up)
    (w := ![fun _ : Fin 1 → V => ((h.notion.P : classSub N) : V),
      fun _ => ((gmS h.notion.P ⟨A, h.mem_A⟩ : classSub N) : V),
      fun _ => ((flS h.notion.P h.notion.R ⟨A, h.mem_A⟩ : classSub N) : V), fun c => c 0])
    fun i => by fin_cases i <;> [exact .const _; exact .const _; exact .const _; exact .var 0]
  refine h1.congr fun c => ?_
  constructor
  · rintro ⟨h2, h3⟩
    refine (ib_relP_iff ![h.notion.P, gmS h.notion.P ⟨A, h.mem_A⟩,
      flS h.notion.P h.notion.R ⟨A, h.mem_A⟩, ⟨c 0, h2⟩] fun i => ?_).2 h3
    fin_cases i <;> rfl
  · intro h2
    have h3 : N (c 0) := h2.1 3
    refine ⟨h3, (ib_relP_iff ![h.notion.P, gmS h.notion.P ⟨A, h.mem_A⟩,
      flS h.notion.P h.notion.R ⟨A, h.mem_A⟩, ⟨c 0, h3⟩] fun i => ?_).1 h2⟩
    fin_cases i <;> rfl

variable (G : Generic (collN Y))

/-- The value of a code for the generic filter. -/
theorem genEmb_tmG_gen (n t : classSub N) :
    h.genEmb G (tmG gF ⟨(h.gen G).Ext⟩ (h.gen G).gen
      ((h.gen G).val (chk ⟨S, h.mem_S⟩)) ((h.gen G).val (chk n)) ((h.gen G).val (chk t))) =
        tmY (rst (gfn G) (G.chkEmb (n : V))) (G.chkEmb Y) (G.chkEmb (t : V)) := by
  have h1 : h.genEmb G (gF ⟨(h.gen G).Ext⟩ (h.gen G).gen ((h.gen G).val (chk ⟨S, h.mem_S⟩))) =
    gfn G := h.genEmb_fn G
  have h2 : ran (gfn G) = G.chkEmb Y := by
    have h3 := gfn_isFunc G h.ne
    refine SetModel.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨i, hi⟩ := mem_ran.1 hy; exact (opair_mem_prod.1 (h3.1 _ hi)).2
    · obtain ⟨i, hi, rfl⟩ := gfn_surj G h.ne hy; exact mem_ran.2 ⟨i, h3.opair_app_mem hi⟩
  rw [tmG, map_tmY, EndEmb.map_rst, EndEmb.map_ran, h1, h2]
  exact congrArg₂ (fun a b => tmY (rst (gfn G) a) (G.chkEmb Y) b) (h.genEmb_chk G n)
    (h.genEmb_chk G t)

omit [IsZFC (classSub N)] in
theorem rst_gfnM (hρ : IsFP ρ) (hρk : FixA k ρ) (hk : k ∈ (omega : V)) :
    rst (h.gfnM G ρ) (G.chkEmb k) = rst (gfn G) (G.chkEmb k) := by
  have h1 : G.chkEmb k ⊆ (omega : G.Ext) := by
    rw [← G.chkEmb.map_omega]
    exact G.chkEmb.subset_iff.2 (isOrd_omega.1 _ hk)
  have h2 := (h.gfnM_isFunc G hρ).1.isFn
  have h3 := (gfn_isFunc G h.ne).isFn
  refine (h2.rst h1).ext (h3.rst h1) fun i hi => ?_
  rw [h2.app_rst h1 hi, h3.app_rst h1 hi, h.app_gfnM G hρ (h1 i hi), (fixA_emb G.chkEmb).2 hρk i hi]

/-- The names of the parameters of the term `tmG`. -/
noncomputable def pmN (τ n t : classSub N) : Fin 5 → classSub N :=
  ![τ, genN h.notion.P, chk ⟨S, h.mem_S⟩, chk n, chk t]

variable [Countable V]

/-- **Moved conditions.** If `p` forces `τ` to be an element of the value of the code `t` for the
first `n` values of the generic function, and if `ρ` fixes the numbers below `n`, then the same
holds for the images of `p` and `τ` under `ρ`. -/
theorem forces_moved {φ : L.BoundedFormula Empty 5} (hφ : ∀ (B : ZModel.{u}) (c : Fin 5 → B),
    c 0 ∈ tmG gF B (c 1) (c 2) (c 3) (c 4) ↔ φ.Realize Empty.elim c) {p ρ n t τ : classSub N}
    (hρ : IsFP ρ) (hn : n ∈ (omega : classSub N)) (hρn : FixA n ρ)
    (hp : Forces h.notion.P h.notion.R φ p (h.pmN τ n t)) :
    Forces h.notion.P h.notion.R φ (app (acF h.notion.P ⟨A, h.mem_A⟩ ρ) p)
      (h.pmN (actN (acF h.notion.P ⟨A, h.mem_A⟩ ρ) τ) n t) := by
  have hπ := h.isAutP ρ hρ
  have hρ' : IsFP (ρ : V) := (isFP_emb h.inner.emb).2 hρ
  have hρn' : FixA (n : V) ρ := (fixA_emb h.inner.emb).2 hρn
  have hn' : (n : V) ∈ (omega : V) := (h.inner.emb.map_omega) ▸ h.inner.emb.mem_iff.2 hn
  have h1 := forces_actN hπ hp
  refine h.forces_of_gen (coe_mem_coe.2 (hπ.app_mem hp.mem)) fun G hG => ?_
  have h2 := (hφ ⟨(h.gen G).Ext⟩ _).2 (((h.gen G).realize_iff φ _).2 ⟨_, hG, h1⟩)
  refine (hφ ⟨(h.gen G).Ext⟩ _).1 ?_
  have h3 : tmG gF ⟨(h.gen G).Ext⟩
      ((h.gen G).val (actN (acF h.notion.P ⟨A, h.mem_A⟩ ρ) (genN h.notion.P)))
      ((h.gen G).val (chk ⟨S, h.mem_S⟩)) ((h.gen G).val (chk n)) ((h.gen G).val (chk t)) =
        tmG gF ⟨(h.gen G).Ext⟩ (h.gen G).gen
      ((h.gen G).val (chk ⟨S, h.mem_S⟩)) ((h.gen G).val (chk n)) ((h.gen G).val (chk t)) :=
    (h.genEmb G).inj (by
      rw [h.genEmb_tmG G ρ n t hρ, h.genEmb_tmG_gen G n t, h.rst_gfnM G hρ' hρn' hn'])
  have h4 : (h.gen G).val (actN (acF h.notion.P ⟨A, h.mem_A⟩ ρ) τ) ∈ tmG gF ⟨(h.gen G).Ext⟩
      ((h.gen G).val (actN (acF h.notion.P ⟨A, h.mem_A⟩ ρ) (genN h.notion.P)))
      ((h.gen G).val (actN (acF h.notion.P ⟨A, h.mem_A⟩ ρ) (chk ⟨S, h.mem_S⟩)))
      ((h.gen G).val (actN (acF h.notion.P ⟨A, h.mem_A⟩ ρ) (chk n)))
      ((h.gen G).val (actN (acF h.notion.P ⟨A, h.mem_A⟩ ρ) (chk t))) := h2
  rw [actN_chk, actN_chk, actN_chk, h3] at h4
  exact h4

omit [Countable V] in
/-- The value of a name `τ` of `N` for the filter `G^N`. -/
theorem genEmb_val' (τ : classSub N) : h.genEmb G ((h.gen G).val τ) =
    ev (hGen (pfst (G.chkEmb (opair P E))) (psnd (G.chkEmb (opair P E))) (sUnion G.gen))
      (G.chkEmb (τ : V)) := by
  rw [G.chkEmb.map_opair, pfst_opair, psnd_opair]; rfl

omit [Countable V] in
/-- The truth lemma for the elements of the value of a code. -/
theorem realize_tmG {φ : L.BoundedFormula Empty 5} (hφ : ∀ (B : ZModel.{u}) (c : Fin 5 → B),
    c 0 ∈ tmG gF B (c 1) (c 2) (c 3) (c 4) ↔ φ.Realize Empty.elim c) (τ n t : classSub N) :
    (h.gen G).val τ ∈ tmG gF ⟨(h.gen G).Ext⟩ (h.gen G).gen ((h.gen G).val (chk ⟨S, h.mem_S⟩))
      ((h.gen G).val (chk n)) ((h.gen G).val (chk t)) ↔
        ∃ p, p ∈ h.gen G ∧ Forces h.notion.P h.notion.R φ p (h.pmN τ n t) :=
  Iff.trans (hφ ⟨(h.gen G).Ext⟩ fun i => (h.gen G).val (h.pmN τ n t i))
    ((h.gen G).realize_iff φ (h.pmN τ n t))

omit [Countable V] in
/-- The truth lemma for the values of the codes that belong to the value of a name. -/
theorem realize_tmG' {φ : L.BoundedFormula Empty 5} (hφ : ∀ (B : ZModel.{u}) (c : Fin 5 → B),
    tmG gF B (c 1) (c 2) (c 3) (c 4) ∈ c 0 ↔ φ.Realize Empty.elim c) (τ n t : classSub N) :
    tmG gF ⟨(h.gen G).Ext⟩ (h.gen G).gen ((h.gen G).val (chk ⟨S, h.mem_S⟩))
      ((h.gen G).val (chk n)) ((h.gen G).val (chk t)) ∈ (h.gen G).val τ ↔
        ∃ p, p ∈ h.gen G ∧ Forces h.notion.P h.notion.R φ p (h.pmN τ n t) :=
  Iff.trans (hφ ⟨(h.gen G).Ext⟩ fun i => (h.gen G).val (h.pmN τ n t i))
    ((h.gen G).realize_iff φ (h.pmN τ n t))

/-- If `p` forces the value of the code `t` to be an element of `τ`, and if the permutation `ρ`
fixes `τ` and moves `p` into the filter, then the value of `t` for the function `g ∘ ρ` is an
element of the value of `τ`. -/
theorem moved_mem {φ : L.BoundedFormula Empty 5} (hφ : ∀ (B : ZModel.{u}) (c : Fin 5 → B),
    tmG gF B (c 1) (c 2) (c 3) (c 4) ∈ c 0 ↔ φ.Realize Empty.elim c) {τ n t ρ p : classSub N}
    (hρ : IsFP ρ) (hτ : actN (acF h.notion.P ⟨A, h.mem_A⟩ ρ) τ = τ)
    (hp : Forces h.notion.P h.notion.R φ p (h.pmN τ n t))
    (hpG : app (acF h.notion.P ⟨A, h.mem_A⟩ ρ) p ∈ h.gen G) :
    tmY (rst (h.gfnM G ρ) (G.chkEmb (n : V))) (G.chkEmb Y) (G.chkEmb (t : V)) ∈
      h.genEmb G ((h.gen G).val τ) := by
  have h1 := forces_actN (h.isAutP ρ hρ) hp
  have h2 : tmG gF ⟨(h.gen G).Ext⟩
      ((h.gen G).val (actN (acF h.notion.P ⟨A, h.mem_A⟩ ρ) (genN h.notion.P)))
      ((h.gen G).val (actN (acF h.notion.P ⟨A, h.mem_A⟩ ρ) (chk ⟨S, h.mem_S⟩)))
      ((h.gen G).val (actN (acF h.notion.P ⟨A, h.mem_A⟩ ρ) (chk n)))
      ((h.gen G).val (actN (acF h.notion.P ⟨A, h.mem_A⟩ ρ) (chk t))) ∈
        (h.gen G).val (actN (acF h.notion.P ⟨A, h.mem_A⟩ ρ) τ) :=
    (hφ ⟨(h.gen G).Ext⟩ fun i =>
      (h.gen G).val (actN (acF h.notion.P ⟨A, h.mem_A⟩ ρ) (h.pmN τ n t i))).2
        (((h.gen G).realize_iff φ fun i =>
          actN (acF h.notion.P ⟨A, h.mem_A⟩ ρ) (h.pmN τ n t i)).2 ⟨_, hpG, h1⟩)
  rw [actN_chk, actN_chk, actN_chk, hτ] at h2
  rw [← h.genEmb_tmG G ρ n t hρ]
  exact (h.genEmb G).mem_iff.2 h2

/-- Let `S₀` be a set of hereditarily symmetric names, and let `S'` be the set of their images under
the group. The name of the pairs `(σ, p)`, `σ ∈ S'`, such that `p` forces `σ` to be an element of
the value of the code `t` for the first `n` values of the generic function is hereditarily
symmetric: it is fixed by the permutations that fix the numbers below `n`. -/
theorem exists_symName {φ : L.BoundedFormula Empty 5} (hφ : ∀ (B : ZModel.{u}) (c : Fin 5 → B),
    c 0 ∈ tmG gF B (c 1) (c 2) (c 3) (c 4) ↔ φ.Realize Empty.elim c) {S₀ n t : classSub N}
    (hn : n ∈ (omega : classSub N)) (hS₀ : ∀ σ, σ ∈ S₀ → IsHSym h.notion.P
      (gmS h.notion.P ⟨A, h.mem_A⟩) (flS h.notion.P h.notion.R ⟨A, h.mem_A⟩) σ) :
    ∃ τ, IsHSym h.notion.P (gmS h.notion.P ⟨A, h.mem_A⟩)
      (flS h.notion.P h.notion.R ⟨A, h.mem_A⟩) τ ∧ ∀ c p, NE h.notion.P τ c p ↔
        (∃ π σ, π ∈ gmS h.notion.P ⟨A, h.mem_A⟩ ∧ σ ∈ S₀ ∧ c = actN π σ) ∧
          Forces h.notion.P h.notion.R φ p (h.pmN c n t) := by
  have hS := h.symSys
  have hΓ := hS.2.1
  let S' : classSub N := repl (prod (gmS h.notion.P ⟨A, h.mem_A⟩) S₀)
    fun z => actN (pfst z) (psnd z)
  have hS' : ∀ c : classSub N, c ∈ S' ↔ ∃ π σ, π ∈ gmS h.notion.P ⟨A, h.mem_A⟩ ∧ σ ∈ S₀ ∧
      c = actN π σ := fun c => by
    rw [show c ∈ S' ↔ _ from mem_repl]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨π, τ, h1, h2, rfl⟩ := mem_prod.1 hz
      exact ⟨π, τ, h1, h2, by rw [pfst_opair, psnd_opair]⟩
    · rintro ⟨π, τ, h1, h2, rfl⟩
      exact ⟨_, opair_mem_prod.2 ⟨h1, h2⟩, by rw [pfst_opair, psnd_opair]⟩
  have hdF : DP fun z : Fin 1 → classSub N =>
      Forces h.notion.P h.notion.R φ (psnd (z 0)) (h.pmN (pfst (z 0)) n t) := by
    refine DP.forces φ (.const _) (.const _) (by prove_def)
      (v := fun i z => h.pmN (pfst (z 0)) n t i) fun i => ?_
    fin_cases i <;> [exact (by prove_def : DT fun z : Fin 1 → classSub N => pfst (z 0));
      exact .const _; exact .const _; exact .const _; exact .const _]
  obtain ⟨X, hXs⟩ : ∃ X : classSub N, ∀ z, z ∈ X ↔ z ∈ prod S' h.notion.P ∧
      Forces h.notion.P h.notion.R φ (psnd z) (h.pmN (pfst z) n t) :=
    ⟨sep (prod S' h.notion.P) fun z =>
      Forces h.notion.P h.notion.R φ (psnd z) (h.pmN (pfst z) n t), fun z => mem_sep hdF⟩
  have hX : ∀ c p : classSub N, opair c p ∈ X ↔ c ∈ S' ∧ p ∈ h.notion.P ∧
      Forces h.notion.P h.notion.R φ p (h.pmN c n t) := fun c p => by
    rw [hXs, opair_mem_prod, pfst_opair, psnd_opair, and_assoc]
  have hXp : ∀ z, z ∈ X → ∃ c p, z = opair c p := fun z hz => by
    obtain ⟨c, p, -, -, rfl⟩ := mem_prod.1 ((hXs z).1 hz).1
    exact ⟨c, p, rfl⟩
  -- the permutations that fix the numbers below `n` fix the name
  have hmove : ∀ ρ : classSub N, IsFP ρ → FixA n ρ → ∀ c p, opair c p ∈ X →
      opair (actN (acF h.notion.P ⟨A, h.mem_A⟩ ρ) c) (app (acF h.notion.P ⟨A, h.mem_A⟩ ρ) p) ∈ X :=
    fun ρ hρ hρn c p hcp => by
      obtain ⟨h1, h2, h3⟩ := (hX c p).1 hcp
      have hπ := h.isAutP ρ hρ
      refine (hX _ _).2 ⟨?_, hπ.app_mem h2, h.forces_moved hφ hρ hn hρn h3⟩
      obtain ⟨π, τ, h4, h5, rfl⟩ := (hS' c).1 h1
      exact (hS' _).2 ⟨_, τ, hΓ.2.2.1 _ π (mem_gmS.2 ⟨ρ, hρ, rfl⟩) h4, h5,
        (actN_cmp hπ (hΓ.1 π h4) τ).symm⟩
  have hfix : ∀ ρ : classSub N, IsFP ρ → FixA n ρ →
      actN (acF h.notion.P ⟨A, h.mem_A⟩ ρ) (nm X) = nm X := fun ρ hρ hρn => by
    have hπ := h.isAutP ρ hρ
    rw [actN_nm]
    congr 1
    refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨c, p, h1, -, rfl⟩ := mem_actP.1 hz
      exact hmove ρ hρ hρn c p h1
    · obtain ⟨c, p, rfl⟩ := hXp z hz
      obtain ⟨σ, hσ, -, h1⟩ := hρ.exists_inv
      have hπ' := h.isAutP σ hσ
      have hσn : FixA n σ := fun i hi => by
        have h2 := (h1 i (isOrd_omega.1 _ hn i hi)).1
        rwa [hρn i hi] at h2
      obtain ⟨h2, h3, -⟩ := (hX c p).1 hz
      have h4 : SetModel.cmp (acF h.notion.P ⟨A, h.mem_A⟩ ρ) (acF h.notion.P ⟨A, h.mem_A⟩ σ) =
          idF h.notion.P := by
        rw [← h.isFPActN.2.2 ρ σ hρ hσ, ← h.isFPActN.2.1]
        congr 1
        exact (hρ.cmp hσ).1.isFn.ext (isFP_id _).1.isFn fun i hi => by
          rw [ib_app_cmp hσ hi, (h1 i hi).2, ib_app_idF hi]
      refine mem_actP.2 ⟨_, _, hmove σ hσ hσn c p hz, by
        rw [hπ.dom_eq]; exact hπ'.app_mem h3, ?_⟩
      rw [← actN_cmp hπ hπ', h4, ← hπ'.app_cmp h3, h4, ib_app_idF h3]
      obtain ⟨π, τ, h5, -, rfl⟩ := (hS' c).1 h2
      rw [actN_idF_actN (hΓ.1 π h5)]
  have hid : actN (idF h.notion.P) (nm X) = nm X := by
    rw [← h.isFPActN.2.1]
    exact hfix _ (isFP_id _) fun i hi => ib_app_idF (isOrd_omega.1 _ hn i hi)
  refine ⟨nm X, .intro (mem_flS.2 ⟨fun z hz => (mem_symG.1 hz).1, isAutGrp_symG hΓ hid, n, hn,
    fun ρ hρ hρn => mem_symG.2 ⟨mem_gmS.2 ⟨ρ, hρ, rfl⟩, hfix ρ hρ hρn⟩⟩) fun c p hc => ?_,
    fun c p => ?_⟩
  · obtain ⟨π, τ, h1, h2, rfl⟩ := (hS' c).1 ((hX c p).1 (NE_nm.1 hc).2).1
    exact (hS₀ τ h2).actN hS h1
  · rw [NE_nm, hX, hS']
    exact ⟨fun h1 => ⟨h1.2.1, h1.2.2.2⟩, fun h1 => ⟨h1.2.mem, h1.1, h1.2.mem, h1.2⟩⟩

/-- **Every element of `N(Y)` is the value of a hereditarily symmetric name.** The proof is by
induction. Let `x` be the value of the code `t ∈ N` for the first `n` values of the generic
function, and let `S₀` be a set of hereditarily symmetric names that has values for all elements of
`x`. The name of `exists_symName` has the value `x`. -/
theorem exists_name (x : V) (hx : adjCls N Y x) (G : Generic (collN Y)) :
    ∃ τ, h.HSN τ ∧
      ev (hGen (pfst (G.chkEmb (opair P E))) (psnd (G.chkEmb (opair P E))) (sUnion G.gen))
        (G.chkEmb τ) = G.chkEmb x := by
  have hΨ : UP.{u} fun A (c : Fin 4 → A) =>
      ev (hGen (pfst (c 3)) (psnd (c 3)) (sUnion (c 0))) (c 2) = c 1 := by prove_up
  have hd := ib_dp_forall_gen (ℙ := collN Y) (a := opair P E)
    (Ψ := fun A g y t a => ev (hGen (pfst a) (psnd a) (sUnion g)) t = y) hΨ h.dp_HSN
  have had : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => adjCls N Y (f c) :=
    fun hf => DP.ib_adjCls h.inner (.const _) hf
  revert G hx
  refine mem_induction (P := fun x => adjCls N Y x → ∀ G : Generic (collN Y), ∃ τ, h.HSN τ ∧
    ev (hGen (pfst (G.chkEmb (opair P E))) (psnd (G.chkEmb (opair P E))) (sUnion G.gen))
      (G.chkEmb τ) = G.chkEmb x) ((had (.var 0)).imp hd) (fun x ih hx G => ?_) x
  obtain ⟨b, hb⟩ := ib_exists_bound (ℙ := collN Y) (a := opair P E)
    (Ψ := fun A g y t a => ev (hGen (pfst a) (psnd a) (sUnion g)) t = y) hΨ h.dp_HSN
      fun y hy => ih y hy (hx.mem hy)
  obtain ⟨φ, hφ⟩ : UP.{u} fun A (c : Fin 5 → A) => c 0 ∈ tmG gF A (c 1) (c 2) (c 3) (c 4) :=
    .mem (.var 0) (UT.tmG h.gF_ut (.var 1) (.var 2) (.var 3) (.var 4))
  -- the set of names
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : classSub N, ∀ τ : classSub N, τ ∈ S₀ ↔ (τ : V) ∈ Vs (succ (rk b)) ∧
      IsHSym h.notion.P (gmS h.notion.P ⟨A, h.mem_A⟩)
        (flS h.notion.P h.notion.R ⟨A, h.mem_A⟩) τ := by
    refine ⟨sep ⟨sep (Vs (succ (rk b))) N, h.inner.Vs_mem (isOrd_rk b).succ⟩ (IsHSym h.notion.P
      (gmS h.notion.P ⟨A, h.mem_A⟩) (flS h.notion.P h.notion.R ⟨A, h.mem_A⟩)), fun τ => ?_⟩
    rw [mem_sep, ← coe_mem_coe]
    exact and_congr_left fun _ => (mem_sep h.inner.definable).trans (and_iff_left τ.property)
  -- the code of `x`
  obtain ⟨a, ha, hcode⟩ := exists_tmY h.inner h.tr hx
  obtain ⟨s, hs, has⟩ := coll_ran G ha
  obtain ⟨t₀, ht₀, hxt⟩ := hcode s (coll_mem G hs) has
  have hdω := (mem_FinSeq_dom (coll_mem G hs)).1
  obtain ⟨n, hns⟩ : ∃ n : classSub N, (n : V) = dom s :=
    ⟨⟨dom s, h.inner.trans _ _ h.inner.omega hdω⟩, rfl⟩
  have hn : n ∈ (omega : classSub N) :=
    h.inner.emb.mem_iff.1 (by rw [h.inner.emb.map_omega, h.inner.emb_apply, hns]; exact hdω)
  obtain ⟨τ₀, hsym, hτ₀⟩ := h.exists_symName hφ (t := ⟨t₀, ht₀⟩) hn fun σ hσ => ((hS₀ σ).1 hσ).2
  -- the value of the name
  refine ⟨_, ⟨τ₀.property, hsym⟩, (h.genEmb_val' G τ₀).symm.trans ?_⟩
  have hval := h.genEmb_tmG_gen G n ⟨t₀, ht₀⟩
  rw [hns, rst_gfn G h.ne hs, ← map_tmY G.chkEmb, ← hxt] at hval
  suffices h0 : (h.gen G).val τ₀ = tmG gF ⟨(h.gen G).Ext⟩ (h.gen G).gen
      ((h.gen G).val (chk ⟨S, h.mem_S⟩)) ((h.gen G).val (chk n))
        ((h.gen G).val (chk ⟨t₀, ht₀⟩)) by rw [h0]; exact hval
  refine SetModel.ext fun z => ?_
  rw [(h.gen G).mem_val]
  constructor
  · rintro ⟨c, p, h1, h2, rfl⟩
    exact (h.realize_tmG G hφ c n ⟨t₀, ht₀⟩).2 ⟨p, h2, ((hτ₀ c p).1 h1).2⟩
  · intro hz
    have h1 : h.genEmb G z ∈ G.chkEmb x := hval ▸ (h.genEmb G).mem_iff.2 hz
    obtain ⟨y, hy, h2⟩ := G.chkEmb.mem_map.1 h1
    obtain ⟨τ, hτb, ⟨hτN, hτ⟩, h3⟩ := hb y hy G
    have h4 : (⟨τ, hτN⟩ : classSub N) ∈ S₀ :=
      (hS₀ _).2 ⟨(mem_Vs (isOrd_rk b).succ).2 (mem_succ.2 (.inl (rk_mem hτb))), hτ⟩
    have h5 : (h.gen G).val (actN (idF h.notion.P) ⟨τ, hτN⟩) = z := by
      rw [val_actN_idF]
      exact (h.genEmb G).inj ((h.genEmb_val' G ⟨τ, hτN⟩).trans (h3.trans h2.symm))
    subst h5
    obtain ⟨p, hp, h7⟩ := (h.realize_tmG G hφ _ n ⟨t₀, ht₀⟩).1 hz
    exact ⟨_, p, (hτ₀ _ p).2 ⟨⟨_, _, h.symSys.2.1.2.1, h4, rfl⟩, h7⟩, hp, rfl⟩

/-- **Every value of a hereditarily symmetric name belongs to `N(Y)`.** The proof is by induction.
Let `G` be generic, let `k` be such that the permutations that fix the numbers below `k` fix the
name `τ`, and let `r` be the restriction of `G` to `k`. The value of `τ` is the set of the values of
the codes `t` for `s|n`, such that `s` extends `r`, the points that extend `s` belong to a condition
`p`, and `p` forces the value of `t` for the first `n` values of the generic function to be an
element of `τ`: if `s` is not an initial segment of `G`, a finite permutation that fixes the numbers
below `k` moves `p` into `G^N` and `s` to an initial segment of `G`. -/
theorem exists_value (τ : V) (hτ : h.HSN τ) (G : Generic (collN Y)) :
    ∃ x, adjCls N Y x ∧
      ev (hGen (pfst (G.chkEmb (opair P E))) (psnd (G.chkEmb (opair P E))) (sUnion G.gen))
        (G.chkEmb τ) = G.chkEmb x := by
  have hΨ : UP.{u} fun A (c : Fin 4 → A) =>
      ev (hGen (pfst (c 3)) (psnd (c 3)) (sUnion (c 0))) (c 1) = c 2 := by prove_up
  have had : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => adjCls N Y (f c) :=
    fun hf => DP.ib_adjCls h.inner (.const _) hf
  have hNd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := h.inner.dp
  have hd := ib_dp_forall_gen (ℙ := collN Y) (a := opair P E) (D := adjCls N Y)
    (Ψ := fun A g y t a => ev (hGen (pfst a) (psnd a) (sUnion g)) y = t) hΨ (had (.var 0))
  revert G hτ
  refine name_induction (P := P) (Q := fun τ => h.HSN τ → ∀ G : Generic (collN Y), ∃ x,
    adjCls N Y x ∧ ev (hGen (pfst (G.chkEmb (opair P E))) (psnd (G.chkEmb (opair P E)))
      (sUnion G.gen)) (G.chkEmb τ) = G.chkEmb x) (h.dp_HSN.imp hd) (fun τ ih hτ G => ?_) τ
  obtain ⟨hτN, hτ⟩ := hτ
  obtain ⟨τ', hτ'⟩ : ∃ τ' : classSub N, τ' = ⟨τ, hτN⟩ := ⟨_, rfl⟩
  rw [← hτ'] at hτ
  have hττ : (τ' : V) = τ := by rw [hτ']
  -- the possible elements of the name
  obtain ⟨T₁, h1, h2⟩ := exists_nclosed P τ
  have hcs : ∀ c s, NE P τ c s → h.HSN c := fun c s hc => by
    obtain ⟨c', s', rfl, rfl, h3⟩ := (h.inner.emb.nE_iff (P := h.notion.P) (a := τ')).1
      (by rw [h.inner.emb_apply τ', hττ]; exact hc)
    exact ⟨c'.property, hτ.of_NE h3⟩
  obtain ⟨b, hb⟩ := ib_exists_bound (ℙ := collN Y) (a := opair P E) (D := adjCls N Y)
    (x := sep T₁ fun c => ∃ s, NE P τ c s)
    (Ψ := fun A g y t a => ev (hGen (pfst a) (psnd a) (sUnion g)) y = t) hΨ (had (.var 0))
      fun c hc => by
        obtain ⟨-, s, hs⟩ := (mem_sep).1 hc
        exact ih c s hs (hcs c s hs)
  -- the codes
  obtain ⟨B, hB⟩ := exists_collection (F := fun z t => (∃ t, N t ∧ pfst z = tmY (psnd z) Y t) →
    N t ∧ pfst z = tmY (psnd z) Y t) (prod b (FinSeq Y)) fun z _ => by
      by_cases h3 : ∃ t, N t ∧ pfst z = tmY (psnd z) Y t
      · exact ⟨h3.choose, fun _ => h3.choose_spec⟩
      · exact ⟨∅, fun h4 => (h3 h4).elim⟩
  have hBo := (isOrd_rk B).succ
  obtain ⟨T, hT⟩ : ∃ T : classSub N, (T : V) = sep (Vs (succ (rk B))) N :=
    ⟨⟨_, h.inner.Vs_mem hBo⟩, rfl⟩
  have hBT : ∀ t, t ∈ B → N t → t ∈ (T : V) := fun t ht htN => by
    rw [hT]
    exact (mem_sep h.inner.definable).2 ⟨(mem_Vs hBo).2 (mem_succ.2 (.inl (rk_mem ht))), htN⟩
  -- the support
  obtain ⟨-, -, k, hk, hksym⟩ := mem_flS.1 hτ.symG_mem
  have hkω : (k : V) ∈ (omega : V) := h.inner.emb.map_omega ▸ h.inner.emb.mem_iff.2 hk
  obtain ⟨r, hr, hrk⟩ := coll_exists_dom G h.ne hkω
  obtain ⟨ψ, hψ⟩ : UP.{u} fun A (c : Fin 5 → A) => tmG gF A (c 1) (c 2) (c 3) (c 4) ∈ c 0 :=
    .mem (UT.tmG h.gF_ut (.var 1) (.var 2) (.var 3) (.var 4)) (.var 0)
  obtain ⟨D, hD⟩ : ∃ D : classSub N, ∀ p n t, opair p (opair n t) ∈ D ↔
      (p ∈ h.notion.P ∧ n ∈ (omega : classSub N) ∧ t ∈ T) ∧
        Forces h.notion.P h.notion.R ψ p (h.pmN τ' n t) := by
    refine ⟨sep (prod h.notion.P (prod omega T)) fun z => Forces h.notion.P h.notion.R ψ (pfst z)
      (h.pmN τ' (pfst (psnd z)) (psnd (psnd z))), fun p n t => ?_⟩
    rw [mem_sep ?_, opair_mem_prod, opair_mem_prod, pfst_opair, psnd_opair, pfst_opair, psnd_opair]
    refine DP.forces ψ (.const _) (.const _) (by prove_def)
      (v := fun i z => h.pmN τ' (pfst (psnd (z 0))) (psnd (psnd (z 0))) i) fun i => ?_
    fin_cases i <;> [exact .const _; exact .const _; exact .const _;
      exact (by prove_def : DT fun z : Fin 1 → classSub N => chk (pfst (psnd (z 0))));
      exact (by prove_def : DT fun z : Fin 1 → classSub N => chk (psnd (psnd (z 0))))]
  refine ⟨vlS P E Y k r T D, .vlS h.inner h.mem_P h.mem_E k.property ?_ T.property D.property, ?_⟩
  · have h3 : adjCls N Y (FinSeq Y) := (adjCls_self N Y).ib_apply (f := fun _ x => FinSeq x)
      fun B C e x => e.map_FinSeq x
    exact h3.mem (coll_mem G hr)
  have hval := h.genEmb_val' G τ'
  rw [hττ] at hval
  rw [← hval]
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := (h.genEmb G).mem_map.1 hz
    obtain ⟨c, s₁, h3, -, rfl⟩ := (h.gen G).mem_val.1 hw
    have h4 : NE P τ (c : V) (s₁ : V) := by
      have h5 := (h.inner.emb.nE_iff (P := h.notion.P) (a := τ')).2 ⟨c, s₁, rfl, rfl, h3⟩
      rw [h.inner.emb_apply τ', hττ] at h5
      exact h5
    obtain ⟨x, hxb, hxY, hx⟩ := hb c ((mem_sep).2 ⟨h2 τ h1 c s₁ h4, s₁, h4⟩) G
    rw [← h.genEmb_val' G c] at hx
    rw [hx]
    refine G.chkEmb.mem_iff.2 (mem_vlS.2 ?_)
    obtain ⟨a, ha, hcode⟩ := exists_tmY h.inner h.tr hxY
    obtain ⟨s₀, hs₀, has⟩ := coll_ran G ha
    have hs₀Y := coll_mem G hs₀
    obtain ⟨t, htB, ht⟩ := hB (opair x s₀) (opair_mem_prod.2 ⟨hxb, hs₀Y⟩)
    rw [pfst_opair, psnd_opair] at ht
    obtain ⟨htN, hxt⟩ := ht (hcode s₀ hs₀Y has)
    have hdω := (mem_FinSeq_dom hs₀Y).1
    obtain ⟨n, hns⟩ : ∃ n : classSub N, (n : V) = dom s₀ :=
      ⟨⟨dom s₀, h.inner.trans _ _ h.inner.omega hdω⟩, rfl⟩
    obtain ⟨t', ht'⟩ : ∃ t' : classSub N, (t' : V) = t := ⟨⟨t, htN⟩, rfl⟩
    have h5 := h.genEmb_tmG_gen G n t'
    rw [hns, rst_gfn G h.ne hs₀, ht', ← map_tmY G.chkEmb, ← hxt, ← hx] at h5
    have h6 := (h.genEmb G).inj h5
    rw [← h6] at hw
    obtain ⟨p, hp, h7⟩ := (h.realize_tmG' G hψ τ' n t').1 hw
    obtain ⟨s₂, hs₂, h8⟩ := (mem_gen G).1 hp
    obtain ⟨r₁, hr₁, h9, h10⟩ := coll_dir G hs₀ hs₂
    obtain ⟨r₂, hr₂, h11, h12⟩ := coll_long G h.ne hr₁ hkω
    have h13 : dom s₀ ⊆ dom r₂ := fun z hz => ib_dom_mono h11 z (ib_dom_mono h9 z hz)
    have hr₂Y := coll_mem G hr₂
    obtain ⟨h14, h15⟩ := rst_mem_coll hr₂ hkω h12
    obtain ⟨h16, h17⟩ := rst_mem_coll hr₂ hdω h13
    refine ⟨r₂, dom s₀, t, hr₂Y, hdω, hBT t htB htN, h12, coll_eq h.ne h14 hr (h15.trans hrk.symm),
      h13, ⟨p, coe_mem_coe.2 h7.mem, h.E_mono _ _ _ h8 hr₂Y fun z hz => h11 z (h10 z hz), ?_⟩, ?_⟩
    · have h18 : ((opair p (opair n t') : classSub N) : V) = opair (p : V) (opair (dom s₀) t) := by
        rw [← h.inner.emb_apply, h.inner.emb.map_opair, h.inner.emb.map_opair, ← hns, ← ht']; rfl
      rw [← h18]
      refine coe_mem_coe.2 ((hD p n t').2 ⟨⟨h7.mem, ?_, ?_⟩, h7⟩)
      · exact h.inner.emb.mem_iff.1 (by
          rw [h.inner.emb.map_omega, h.inner.emb_apply, hns]; exact hdω)
      · exact coe_mem_coe.1 (ht' ▸ hBT t htB htN)
    · rw [coll_eq h.ne h16 hs₀ h17]; exact hxt
  · obtain ⟨x, hx, rfl⟩ := G.chkEmb.mem_map.1 hz
    obtain ⟨s, n, t, hs, hn, ht, h3, h4, h5, ⟨p, hp, h6, h7⟩, rfl⟩ := mem_vlS.1 hx
    obtain ⟨n, rfl⟩ : ∃ n' : classSub N, (n' : V) = n :=
      ⟨⟨n, h.inner.trans _ _ h.inner.omega hn⟩, rfl⟩
    obtain ⟨t, rfl⟩ : ∃ t' : classSub N, (t' : V) = t :=
      ⟨⟨t, h.inner.trans _ _ T.property ht⟩, rfl⟩
    obtain ⟨p, rfl⟩ : ∃ p' : classSub N, (p' : V) = p :=
      ⟨⟨p, h.inner.trans _ _ h.mem_P hp⟩, rfl⟩
    have h8 : ((opair p (opair n t) : classSub N) : V) = opair (p : V) (opair (n : V) t) := by
      rw [← h.inner.emb_apply, h.inner.emb.map_opair, h.inner.emb.map_opair]; rfl
    rw [← h8] at h7
    obtain ⟨-, h9⟩ := (hD p n t).1 (coe_mem_coe.1 h7)
    obtain ⟨ρ, hρ, hρk, s', hs', ⟨m, hm, hms⟩, hts, h10⟩ := h.exists_perm G h6 h3 (h4 ▸ hr)
    obtain ⟨ρ, rfl⟩ := ib_exists_of_isFP h.inner.emb hρ
    have hρ₀ := (isFP_emb h.inner.emb).1 hρ
    have h11 := (mem_symG.1 (hksym ρ hρ₀ ((fixA_emb h.inner.emb).1 hρk))).2
    have h12 : ((app (acF h.notion.P ⟨A, h.mem_A⟩ ρ) p : classSub N) : V) =
        app A (opair (ρ : V) p) := by
      rw [app_acF h9.mem, ← h.inner.emb_apply, h.inner.emb.map_app, h.inner.emb.map_opair]; rfl
    have h13 := h.moved_mem G hψ hρ₀ h11 h9 ((mem_gen G).2 ⟨s', hs', by rw [h12]; exact h10⟩)
    have h14 := h.gfnM_isFunc G hρ
    have h15 : G.chkEmb (n : V) ⊆ (omega : G.Ext) := by
      rw [← G.chkEmb.map_omega]; exact G.chkEmb.subset_iff.2 (isOrd_omega.1 _ hn)
    have h16 := (mem_FinSeq_dom hs).2
    have h17 : rst (h.gfnM G ρ) (G.chkEmb (n : V)) = G.chkEmb (rst s n) := by
      refine (h14.1.isFn.rst h15).ext (G.chkEmb.isFn_iff.2 (h16.rst h5).isFn) fun i hi => ?_
      obtain ⟨i, hi', rfl⟩ := G.chkEmb.mem_map.1 hi
      rw [h14.1.isFn.app_rst h15 hi, ← G.chkEmb.map_app, h16.isFn.app_rst h5 hi']
      refine ((h14.1.opair_mem_iff (h15 _ hi)).1 ?_).symm
      rw [← G.chkEmb.map_opair]
      exact h.pm_subset_gfnM G hρ hm hs' hms _ (G.chkEmb.mem_iff.2
        (hts _ (h16.opair_app_mem (h5 i hi'))))
    rw [h17, ← map_tmY G.chkEmb] at h13
    exact h13

/-- **The class `N(Y)` is a symmetric forcing extension of `N`**, if `N` has a forcing notion of
sets with finite support for `Y`. -/
theorem isSymmExt : IsSymmExt N (adjCls N Y) := by
  classical
  obtain ⟨G, -⟩ := exists_generic (collN Y) (p := ∅) (empty_mem_FinSeq Y)
  have h1 : ∀ x : classSub (adjCls N Y), ∃ τ : classSub N, IsHSym h.notion.P
      (gmS h.notion.P ⟨A, h.mem_A⟩) (flS h.notion.P h.notion.R ⟨A, h.mem_A⟩) τ ∧
        h.genEmb G ((h.gen G).val τ) = G.chkEmb (x : V) := fun x => by
    obtain ⟨τ, ⟨hτN, hτ⟩, h2⟩ := h.exists_name x x.property G
    exact ⟨⟨τ, hτN⟩, hτ, (h.genEmb_val' G ⟨τ, hτN⟩).trans h2⟩
  choose f hf hf' using h1
  refine ⟨h.notion, _, _, h.symSys, h.gen G, fun x => (h.gen G).val (f x), fun x y => ?_,
    fun z => ⟨?_, ?_⟩, fun x hx => ⟨adjCls_of_mem h.inner hx, (h.genEmb G).inj ?_⟩⟩
  · rw [← (h.genEmb G).mem_iff, hf', hf', G.chkEmb.mem_iff]; exact coe_mem_coe
  · rintro ⟨x, rfl⟩; exact ⟨f x, hf x, rfl⟩
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨x, hx, h2⟩ := h.exists_value τ ⟨τ.property, hτ⟩ G
    exact ⟨⟨x, hx⟩, (h.genEmb G).inj ((hf' _).trans (h2.symm.trans (h.genEmb_val' G τ).symm))⟩
  · exact (hf' _).trans (h.genEmb_chk G ⟨x, hx⟩).symm

end FinSys

end Woodin2019
