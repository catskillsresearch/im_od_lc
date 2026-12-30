module

public import Woodin2019.Section1.InftyBorelPermutations
public import Woodin2019.Section1.InftyBorelTerms

/-!
# Generic filters given by a collapse (Section 1.6)

Let `N` be an inner model and `Y` a set. The proof of Theorem 1.58 takes a `V`-generic function
`G : ω → Y` for `Coll(ω, Y)` and a forcing notion `P` in `N` whose conditions are subsets of `Y^ω`
that depend on finitely many coordinates.

* `collN Y`: the forcing notion `Coll(ω, Y)` of the finite sequences of elements of `Y`.
* `gfn G`: the generic function `ω → Y`, with `gfn_isFunc`, `gfn_surj`, `mem_iff_subset_gfn`.
* `FinSys N Y P R E S A gF`: the properties of the forcing notion `(P, R)` that are used. The pair
  `(p, s)` belongs to `E` if every point that extends `s` belongs to the condition `p`.
* `FinSys.gen`: the filter `G^N` of the conditions `p` with `(p, s) ∈ E` for some `s ∈ G` is
  `N`-generic. This is the claim (2.1) in the proof of Theorem 1.58.
* `FinSys.exists_perm`: a condition that agrees with `G` on the first `k` coordinates is moved into
  `G^N` by a finite permutation of the coordinates that fixes the numbers below `k`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {Y s t k : V}

/-! ### The forcing notion `Coll(ω, Y)` -/

/-- The order of `Coll(ω, Y)`: extension of finite sequences. -/
noncomputable def cwR (Y : V) : V := sep (prod (FinSeq Y) (FinSeq Y)) fun z => psnd z ⊆ pfst z

theorem le_cwR : Le (FinSeq Y) (cwR Y) t s ↔ t ∈ FinSeq Y ∧ s ∈ FinSeq Y ∧ s ⊆ t := by
  unfold Le
  refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
  rw [cwR, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  exact and_iff_right ⟨h1, h2⟩

/-- The forcing notion `Coll(ω, Y)`: the finite sequences of elements of `Y`. -/
noncomputable def collN (Y : V) : ForcingNotion V where
  P := FinSeq Y
  R := cwR Y
  isPoset := ⟨⟨∅, empty_mem_FinSeq Y⟩, fun _ hp => le_cwR.2 ⟨hp, hp, fun _ h => h⟩,
    fun _ _ _ h1 h2 => le_cwR.2 ⟨(le_cwR.1 h1).1, (le_cwR.1 h2).2.1,
      fun z hz => (le_cwR.1 h1).2.2 z ((le_cwR.1 h2).2.2 z hz)⟩⟩

theorem ib_subset_snoc (s x : V) : s ⊆ snoc s x := fun _ hz => mem_union.2 (.inl hz)

/-- The finite sequences of elements of a nonempty set have arbitrarily long extensions. -/
theorem ib_exists_ext {y : V} (hy : y ∈ Y) (hs : s ∈ FinSeq Y) {m : V} (hm : m ∈ (omega : V)) :
    ∃ t, t ∈ FinSeq Y ∧ s ⊆ t ∧ m ⊆ dom t := by
  refine omega_induction (P := fun m => ∃ t, t ∈ FinSeq Y ∧ s ⊆ t ∧ m ⊆ dom t) (by prove_def)
    ⟨s, hs, fun _ h => h, fun _ h => (notMem_empty _ h).elim⟩ (fun m hm ih => ?_) hm
  obtain ⟨t, ht, h1, h2⟩ := ih
  refine ⟨snoc t y, snoc_mem_FinSeq ht hy, fun z hz => ib_subset_snoc t y z (h1 z hz), ?_⟩
  rw [dom_snoc ht hy]
  intro z hz
  rcases mem_succ.1 hz with hz | rfl
  · exact mem_succ.2 (.inl (h2 z hz))
  · rcases (isOrd_omega.mem hm).trichotomy (isOrd_omega.mem (mem_FinSeq_dom ht).1) with h | h | h
    · exact mem_succ.2 (.inl h)
    · exact mem_succ.2 (.inr h)
    · exact (mem_irrefl _ (h2 _ h)).elim

theorem ib_dom_mono (h : s ⊆ t) : dom s ⊆ dom t := fun i hi => by
  obtain ⟨y, hy⟩ := mem_dom.1 hi
  exact mem_dom.2 ⟨y, h _ hy⟩

theorem ib_app_eq_of_subset (hs : s ∈ FinSeq Y) (ht : t ∈ FinSeq Y) (h : s ⊆ t) {i : V}
    (hi : i ∈ dom s) : app t i = app s i := by
  have h1 := (mem_FinSeq_dom hs).2
  have h2 := (mem_FinSeq_dom ht).2
  exact ((h2.opair_mem_iff (ib_dom_mono h i hi)).1 (h _ (h1.opair_app_mem hi))).symm

theorem ib_subset_of_app (hs : s ∈ FinSeq Y) (ht : t ∈ FinSeq Y) (h : dom s ⊆ dom t)
    (h' : ∀ i, i ∈ dom s → app t i = app s i) : s ⊆ t := fun z hz => by
  obtain ⟨i, hi, rfl⟩ := (mem_FinSeq_dom hs).2.isFn.mem_iff.1 hz
  rw [← h' i hi]; exact (mem_FinSeq_dom ht).2.opair_app_mem (h i hi)

/-! ### The generic function -/

section Function

variable (G : Generic (collN Y))

/-- The generic function `ω → Y`: the union of the sequences in the filter `G`. -/
noncomputable def gfn : G.Ext := sUnion G.gen

theorem mem_gfn {z : G.Ext} : z ∈ gfn G ↔ ∃ s, s ∈ G ∧ z ∈ G.chkEmb s := by
  rw [gfn, mem_sUnion]
  constructor
  · rintro ⟨x, hx, hz⟩
    obtain ⟨s, hs, rfl⟩ := G.mem_gen.1 hx
    exact ⟨s, hs, hz⟩
  · rintro ⟨s, hs, hz⟩; exact ⟨_, G.chk_mem_gen.2 hs, hz⟩

theorem subset_gfn (hs : s ∈ G) : G.chkEmb s ⊆ gfn G := fun _ hz => (mem_gfn G).2 ⟨s, hs, hz⟩

theorem coll_mem (hs : s ∈ G) : s ∈ FinSeq Y := G.mem_P hs

theorem coll_up (hs : s ∈ G) (ht : t ∈ FinSeq Y) (h : t ⊆ s) : t ∈ G :=
  G.up hs (le_cwR.2 ⟨coll_mem G hs, ht, h⟩)

theorem coll_dir (hs : s ∈ G) (ht : t ∈ G) : ∃ r, r ∈ G ∧ s ⊆ r ∧ t ⊆ r :=
  let ⟨r, hr, h1, h2⟩ := G.dir hs ht; ⟨r, hr, (le_cwR.1 h1).2.2, (le_cwR.1 h2).2.2⟩

/-- The generic filter meets the definable sets that are dense below one of its elements. -/
theorem coll_meets {D : V → Prop} (hD : DP fun c : Fin 1 → V => D (c 0)) (hs : s ∈ G)
    (h : ∀ t, t ∈ FinSeq Y → s ⊆ t → ∃ r, r ∈ FinSeq Y ∧ t ⊆ r ∧ D r) :
    ∃ t, t ∈ G ∧ s ⊆ t ∧ D t := by
  obtain ⟨t, h1, h2, h3⟩ := G.meets_below hD hs fun q hq => by
    obtain ⟨h1, -, h2⟩ := le_cwR.1 hq
    obtain ⟨r, h3, h4, h5⟩ := h q h1 h2
    exact ⟨r, le_cwR.2 ⟨h3, h1, h4⟩, h5⟩
  exact ⟨t, h1, (le_cwR.1 h2).2.2, h3⟩

variable (hY : ∃ y, y ∈ Y)

include hY

theorem coll_long (hs : s ∈ G) {m : V} (hm : m ∈ (omega : V)) :
    ∃ t, t ∈ G ∧ s ⊆ t ∧ m ⊆ dom t :=
  coll_meets G (D := fun t => m ⊆ dom t) (by prove_def) hs fun _ ht _ =>
    ib_exists_ext hY.choose_spec ht hm

theorem gfn_isFunc : IsFunc (gfn G) omega (G.chkEmb Y) := by
  refine ⟨fun z hz => ?_, fun i hi => ?_⟩
  · obtain ⟨s, hs, hz⟩ := (mem_gfn G).1 hz
    obtain ⟨h1, h2⟩ := mem_FinSeq_dom (coll_mem G hs)
    have h3 := (G.chkEmb.isFunc_iff.2 h2).1 z hz
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 h3
    refine opair_mem_prod.2 ⟨?_, hb⟩
    rw [← G.chkEmb.map_omega]
    exact (G.chkEmb.isOrd_iff.2 isOrd_omega).1 _ (G.chkEmb.mem_iff.2 h1) a ha
  · rw [← G.chkEmb.map_omega] at hi
    obtain ⟨i, hi', rfl⟩ := G.chkEmb.mem_map.1 hi
    obtain ⟨s₀, hs₀⟩ := G.exists_mem
    obtain ⟨s, hs, -, h1⟩ := coll_long G hY hs₀ (succ_mem_omega hi')
    have h2 := (mem_FinSeq_dom (coll_mem G hs)).2
    have h3 := h2.opair_app_mem (h1 i (mem_succ.2 (.inr rfl)))
    refine ⟨G.chkEmb (app s i), (mem_gfn G).2 ⟨s, hs, by
      rw [← G.chkEmb.map_opair]; exact G.chkEmb.mem_iff.2 h3⟩, fun b' hb => ?_⟩
    obtain ⟨t, ht, hb⟩ := (mem_gfn G).1 hb
    obtain ⟨r, hr, h4, h5⟩ := coll_dir G hs ht
    obtain ⟨i', y, h6, h7, rfl⟩ := G.chkEmb.opair_mem.1 hb
    obtain rfl := G.chkEmb.inj h7
    have h8 := (mem_FinSeq_dom (coll_mem G hr)).2
    have h9 : i ∈ dom r := mem_dom.2 ⟨_, h4 _ h3⟩
    rw [(h8.opair_mem_iff h9).1 (h5 _ h6), ← (h8.opair_mem_iff h9).1 (h4 _ h3)]

theorem app_gfn (hs : s ∈ G) {i : V} (hi : i ∈ dom s) :
    app (gfn G) (G.chkEmb i) = G.chkEmb (app s i) := by
  have h1 := (mem_FinSeq_dom (coll_mem G hs))
  have h2 : G.chkEmb i ∈ (omega : G.Ext) := by
    rw [← G.chkEmb.map_omega]; exact G.chkEmb.mem_iff.2 (isOrd_omega.1 _ h1.1 i hi)
  refine (((gfn_isFunc G hY).opair_mem_iff h2).1 (subset_gfn G hs _ ?_)).symm
  rw [← G.chkEmb.map_opair]; exact G.chkEmb.mem_iff.2 (h1.2.opair_app_mem hi)

theorem mem_iff_subset_gfn (hs : s ∈ FinSeq Y) : s ∈ G ↔ G.chkEmb s ⊆ gfn G := by
  refine ⟨subset_gfn G, fun h => ?_⟩
  obtain ⟨h1, h2⟩ := mem_FinSeq_dom hs
  obtain ⟨s₀, hs₀⟩ := G.exists_mem
  obtain ⟨t, ht, -, h3⟩ := coll_long G hY hs₀ h1
  refine coll_up G ht hs (ib_subset_of_app hs (coll_mem G ht) h3 fun i hi => G.chkEmb.inj ?_)
  rw [← app_gfn G hY ht (h3 i hi)]
  have h4 : G.chkEmb i ∈ (omega : G.Ext) := by
    rw [← G.chkEmb.map_omega]; exact G.chkEmb.mem_iff.2 (isOrd_omega.1 _ h1 i hi)
  refine (((gfn_isFunc G hY).opair_mem_iff h4).1 (h _ ?_)).symm
  rw [← G.chkEmb.map_opair]; exact G.chkEmb.mem_iff.2 (h2.opair_app_mem hi)

theorem gfn_surj {y : G.Ext} (hy : y ∈ G.chkEmb Y) :
    ∃ i, i ∈ (omega : G.Ext) ∧ app (gfn G) i = y := by
  obtain ⟨y, hy', rfl⟩ := G.chkEmb.mem_map.1 hy
  obtain ⟨s₀, hs₀⟩ := G.exists_mem
  obtain ⟨t, ht, -, i, hi, rfl⟩ := coll_meets G (D := fun t => ∃ i, i ∈ dom t ∧ app t i = y)
    (by prove_def) hs₀ fun t ht _ =>
      ⟨snoc t y, snoc_mem_FinSeq ht hy', ib_subset_snoc t y, dom t, by
      rw [dom_snoc ht hy']; exact mem_succ.2 (.inr rfl), app_snoc_last (mem_FinSeq_dom ht).2 hy'⟩
  refine ⟨G.chkEmb i, ?_, app_gfn G hY ht hi⟩
  rw [← G.chkEmb.map_omega]
  exact G.chkEmb.mem_iff.2 (isOrd_omega.1 _ (mem_FinSeq_dom (coll_mem G ht)).1 i hi)

/-- The initial segments of the generic function are the elements of the filter. -/
theorem rst_gfn (hs : s ∈ G) : rst (gfn G) (G.chkEmb (dom s)) = G.chkEmb s := by
  have h1 := (mem_FinSeq_dom (coll_mem G hs))
  have h2 : G.chkEmb (dom s) ⊆ omega := by
    rw [← G.chkEmb.map_omega]
    exact G.chkEmb.subset_iff.2 fun i hi => isOrd_omega.1 _ h1.1 i hi
  refine ((gfn_isFunc G hY).isFn.rst h2).ext (G.chkEmb.isFn_iff.2 h1.2.isFn) fun i hi => ?_
  rw [(gfn_isFunc G hY).isFn.app_rst h2 hi]
  obtain ⟨i, hi', rfl⟩ := G.chkEmb.mem_map.1 hi
  rw [app_gfn G hY hs hi', G.chkEmb.map_app]

theorem coll_exists_dom {m : V} (hm : m ∈ (omega : V)) : ∃ s, s ∈ G ∧ dom s = m := by
  obtain ⟨s₀, hs₀⟩ := G.exists_mem
  obtain ⟨t, ht, -, h1⟩ := coll_long G hY hs₀ hm
  have h2 := (mem_FinSeq_dom (coll_mem G ht)).2
  have h3 := h2.rst h1
  exact ⟨rst t m, coll_up G ht (mem_FinSeq.2 ⟨m, hm, h3⟩) (fun z hz => rst_subset z hz), h3.dom_eq⟩

end Function

/-! ### Forcing notions of sets with finite support -/

/-- The set of the conditions `p ∈ P` such that `(p, s) ∈ E` for some `s ⊆ g`. -/
noncomputable def hGen (P E g : V) : V := sep P fun p => ∃ s, s ⊆ g ∧ opair p s ∈ E

@[defn] protected theorem DT.hGen {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => hGen (f c) (g c) (h c) := by unfold Woodin2019.hGen; prove_def

/-- **A forcing notion of sets with finite support.** Let `N` be an inner model and `Y ≠ ∅`. The
conditions `p ∈ P` stand for nonempty subsets of `Y^ω` that depend on finitely many coordinates. The
set `E` contains the pairs `(p, s)`, `s ∈ Y^{<ω}`, such that all points that extend `s` belong to
the set of `p`. The order is the inclusion (`E_le`), different conditions stand for different sets
(`E_inj`), and conditions that are not disjoint are compatible (`E_meet`).

For every set `D ∈ N` of conditions and every `s ∈ Y^k` that is not in the projection of the union
of the sets in `D` to the first `k` coordinates, some condition contains the points that extend `s`
and is disjoint from the sets in `D` (`E_dense`): this holds for the complement of the projection.

The function `A` gives the action of the finite permutations on the conditions (`act`), and the term
`gF` with the parameter `S ∈ N` computes a function `g : ω → Y` onto `Y` from the set of the
conditions that contain it (`gF_spec`). -/
structure FinSys (N : V → Prop) (Y P R E S A : V) (gF : ∀ B : ZModel.{u}, B → B → B) :
    Prop where
  inner : IsInnerModel N
  ne : ∃ y, y ∈ Y
  tr : ∀ y, y ∈ Y → ∀ z, z ∈ y → z ∈ Y ∨ N z
  mem_P : N P
  mem_R : N R
  mem_S : N S
  mem_A : N A
  mem_E : adjCls N Y E
  P_ne : ∃ p, p ∈ P
  E_sub : ∀ p s, opair p s ∈ E → p ∈ P ∧ s ∈ FinSeq Y
  E_mono : ∀ p s t, opair p s ∈ E → t ∈ FinSeq Y → s ⊆ t → opair p t ∈ E
  E_ne : ∀ p, p ∈ P → ∃ s, opair p s ∈ E
  E_cont : ∀ p s m, p ∈ P → s ∈ FinSeq Y → m ∈ (omega : V) →
    (∀ t, t ∈ FinSeq Y → s ⊆ t → m ⊆ dom t → opair p t ∈ E) → opair p s ∈ E
  E_le : ∀ p q, p ∈ P → q ∈ P → (opair p q ∈ R ↔ ∀ s, opair p s ∈ E → opair q s ∈ E)
  E_inj : ∀ p q, p ∈ P → q ∈ P → (∀ s, opair p s ∈ E ↔ opair q s ∈ E) → p = q
  E_meet : ∀ p q s, opair p s ∈ E → opair q s ∈ E → ∃ r, opair r s ∈ E ∧ Le P R r p ∧ Le P R r q
  E_dense : ∀ D s, N D → D ⊆ P → s ∈ FinSeq Y → (∀ d t, d ∈ D → opair d t ∈ E → ¬ s ⊆ t) →
    ∃ p, opair p s ∈ E ∧ ∀ d t, d ∈ D → opair d t ∈ E → opair p t ∉ E
  act : ∀ ρ p, IsFP ρ → p ∈ P → app A (opair ρ p) ∈ P ∧ ∀ m s, m ∈ (omega : V) → SupB m ρ →
    s ∈ FinSeq Y → m ⊆ dom s → (opair (app A (opair ρ p)) s ∈ E ↔ opair p (pm s ρ) ∈ E)
  gF_ut : UT fun B (c : Fin 2 → B) => gF B (c 0) (c 1)
  gF_map : ∀ (B C : ZModel.{u}) (e : EndEmb B C) (x y : B), e (gF B x y) = gF C (e x) (e y)
  gF_spec : ∀ (U : Type u) [L.Structure U] [IsZF U] (e : EndEmb V U) (g : U),
    IsFunc g omega (e Y) → (∀ y, y ∈ e Y → ∃ i, i ∈ (omega : U) ∧ app g i = y) →
      gF ⟨U⟩ (hGen (e P) (e E) g) (e S) = g

namespace FinSys

variable {N : V → Prop} {P R E S A p q ρ σ m : V} {gF : ∀ B : ZModel.{u}, B → B → B}
  (h : FinSys N Y P R E S A gF)

include h

theorem isPoset : IsPoset P R := by
  refine ⟨h.P_ne, fun p hp => ⟨hp, hp, (h.E_le p p hp hp).2 fun _ h => h⟩, fun p q r h1 h2 => ?_⟩
  refine ⟨h1.1, h2.2.1, (h.E_le p r h1.1 h2.2.1).2 fun s hs => ?_⟩
  exact (h.E_le q r h2.1 h2.2.1).1 h2.2.2 s ((h.E_le p q h1.1 h1.2.1).1 h1.2.2 s hs)

theorem le_of (h1 : Le P R p q) (hs : opair p s ∈ E) : opair q s ∈ E :=
  (h.E_le p q h1.1 h1.2.1).1 h1.2.2 s hs

theorem le_of_long (hp : p ∈ P) (hq : q ∈ P) (hm : m ∈ (omega : V))
    (h1 : ∀ s, s ∈ FinSeq Y → m ⊆ dom s → opair p s ∈ E → opair q s ∈ E) : Le P R p q :=
  ⟨hp, hq, (h.E_le p q hp hq).2 fun s hs => h.E_cont q s m hq (h.E_sub p s hs).2 hm
    fun t ht hst hmt => h1 t ht hmt (h.E_mono p s t hs ht hst)⟩

theorem eq_of_long (hp : p ∈ P) (hq : q ∈ P) (hm : m ∈ (omega : V))
    (h1 : ∀ s, s ∈ FinSeq Y → m ⊆ dom s → (opair p s ∈ E ↔ opair q s ∈ E)) : p = q :=
  h.E_inj p q hp hq fun _ =>
    ⟨h.le_of (h.le_of_long hp hq hm fun s hs hm => (h1 s hs hm).1),
      h.le_of (h.le_of_long hq hp hm fun s hs hm => (h1 s hs hm).2)⟩

theorem act_mem (hρ : IsFP ρ) (hp : p ∈ P) : app A (opair ρ p) ∈ P := (h.act ρ p hρ hp).1

theorem act_iff (hρ : IsFP ρ) (hp : p ∈ P) (hm : m ∈ (omega : V)) (hmρ : SupB m ρ)
    (hs : s ∈ FinSeq Y) (hms : m ⊆ dom s) :
    opair (app A (opair ρ p)) s ∈ E ↔ opair p (pm s ρ) ∈ E := (h.act ρ p hρ hp).2 m s hm hmρ hs hms

theorem act_act (hρ : IsFP ρ) (hσ : IsFP σ) (hp : p ∈ P) :
    app A (opair ρ (app A (opair σ p))) = app A (opair (SetModel.cmp ρ σ) p) := by
  obtain ⟨-, -, a, ha, h1⟩ := id hρ
  obtain ⟨-, -, b, hb, h2⟩ := id hσ
  have hab := ib_union_mem_omega ha hb
  have h3 : SupB (a ∪ b) (SetModel.cmp ρ σ) := fun i hi h3 => by
    rw [mem_union, not_or] at h3
    rw [ib_app_cmp hσ hi, h2 i hi h3.2, h1 i hi h3.1]
  refine h.eq_of_long (h.act_mem hρ (h.act_mem hσ hp)) (h.act_mem (hρ.cmp hσ) hp) hab
    fun s hs hm => ?_
  have hms : a ⊆ dom s := fun z hz => hm z (mem_union.2 (.inl hz))
  have hms' : b ⊆ dom s := fun z hz => hm z (mem_union.2 (.inr hz))
  rw [h.act_iff hρ (h.act_mem hσ hp) ha h1 hs hms,
    h.act_iff hσ hp hb h2 (pm_mem hs hρ h1 hms) (by rwa [dom_pm]),
    h.act_iff (hρ.cmp hσ) hp hab h3 hs hm, pm_pm (mem_FinSeq_dom hs).1 hσ h2 hms']

theorem act_id (hp : p ∈ P) : app A (opair (idF omega) p) = p := by
  have h1 : SupB ∅ (idF (omega : V)) := fun i hi _ => ib_app_idF hi
  refine h.eq_of_long (h.act_mem (isFP_id V) hp) hp empty_mem_omega fun s hs hm => ?_
  rw [h.act_iff (isFP_id V) hp empty_mem_omega h1 hs hm]
  have h2 : pm s (idF omega) = s :=
    (isFn_lam _).ext (mem_FinSeq_dom hs).2.isFn fun i hi => by
      rw [app_lam hi, ib_app_idF (isOrd_omega.1 _ (mem_FinSeq_dom hs).1 i hi)]
  rw [h2]

/-- The finite permutations act by automorphisms. -/
theorem isFPAct : IsFPAct P R A := by
  have hf : ∀ {ρ}, IsFP ρ → IsFunc (acF P A ρ) P P := fun {ρ} hρ =>
    (isFn_lam _).isFunc fun p hp => by
      change app (acF P A ρ) p ∈ P; rw [app_acF hp]; exact h.act_mem hρ hp
  have hle : ∀ {ρ p q}, IsFP ρ → Le P R p q → Le P R (app A (opair ρ p)) (app A (opair ρ q)) :=
    fun {ρ p q} hρ h1 => by
      obtain ⟨-, -, a, ha, h2⟩ := id hρ
      refine h.le_of_long (h.act_mem hρ h1.1) (h.act_mem hρ h1.2.1) ha fun s hs hm h3 => ?_
      rw [h.act_iff hρ h1.1 ha h2 hs hm] at h3
      rw [h.act_iff hρ h1.2.1 ha h2 hs hm]
      exact h.le_of h1 h3
  have hinv : ∀ {ρ}, IsFP ρ → ∃ σ, IsFP σ ∧ ∀ p, p ∈ P →
      app A (opair σ (app A (opair ρ p))) = p ∧ app A (opair ρ (app A (opair σ p))) = p :=
    fun {ρ} hρ => by
      obtain ⟨σ, hσ, -, h1⟩ := hρ.exists_inv
      refine ⟨σ, hσ, fun p hp => ⟨?_, ?_⟩⟩
      · rw [h.act_act hσ hρ hp, show SetModel.cmp σ ρ = idF omega from
          (hσ.cmp hρ).1.isFn.ext (isFP_id V).1.isFn fun i hi => by
            rw [ib_app_cmp hρ hi, (h1 i hi).1, ib_app_idF hi], h.act_id hp]
      · rw [h.act_act hρ hσ hp, show SetModel.cmp ρ σ = idF omega from
          (hρ.cmp hσ).1.isFn.ext (isFP_id V).1.isFn fun i hi => by
            rw [ib_app_cmp hσ hi, (h1 i hi).2, ib_app_idF hi], h.act_id hp]
  refine ⟨fun ρ hρ => ⟨⟨hf hρ, fun a b ha hb h1 => ?_⟩, fun q hq => ?_, fun p q hp hq => ?_⟩, ?_,
    fun ρ σ hρ hσ => ?_⟩
  · obtain ⟨σ, -, h2⟩ := hinv hρ
    rw [app_acF ha, app_acF hb] at h1
    rw [← (h2 a ha).1, h1, (h2 b hb).1]
  · obtain ⟨σ, hσ, h2⟩ := hinv hρ
    exact ⟨_, h.act_mem hσ hq, by rw [app_acF (h.act_mem hσ hq), (h2 q hq).2]⟩
  · obtain ⟨σ, hσ, h2⟩ := hinv hρ
    rw [app_acF hp, app_acF hq]
    refine ⟨hle hρ, fun h1 => ?_⟩
    have h3 := hle hσ h1
    rwa [(h2 p hp).1, (h2 q hq).1] at h3
  · refine (isFn_lam _).ext (isFn_lam _) fun p hp => ?_
    change app (acF P A (idF omega)) p = app (idF P) p
    rw [app_acF hp, h.act_id hp, ib_app_idF hp]
  · refine (isFn_lam _).ext (isFunc_cmp_of (hf hσ) (hf hρ)).isFn fun p hp => ?_
    change app (acF P A (SetModel.cmp ρ σ)) p = _
    rw [app_acF hp, app_cmp_of_isFunc (hf hσ) hp, app_acF hp, app_acF (h.act_mem hσ hp),
      h.act_act hρ hσ hp]

/-- **Permutations of the coordinates.** If the points that extend `t` belong to the condition `p`,
and if `t` agrees with the generic function on the first `k` coordinates, then a finite permutation
that fixes the numbers below `k` moves `p` to a condition in `G^N`, and `t` to an initial segment of
the generic function. -/
theorem exists_perm (G : Generic (collN Y)) (hp : opair p t ∈ E) (hkt : k ⊆ dom t)
    (hk : rst t k ∈ G) : ∃ ρ, IsFP ρ ∧ FixA k ρ ∧ ∃ s, s ∈ G ∧
      (∃ m, SupB m ρ ∧ m ⊆ dom s) ∧ t ⊆ pm s ρ ∧ opair (app A (opair ρ p)) s ∈ E := by
  classical
  obtain ⟨hpP, ht⟩ := h.E_sub p t hp
  obtain ⟨htd, htf⟩ := mem_FinSeq_dom ht
  obtain ⟨y₀, hy₀⟩ := h.ne
  have hrd : dom (rst t k) = k := (htf.rst hkt).dom_eq
  obtain ⟨s, hs, -, ρ, hρ, hρk, m, hm, hmρ, hms, hts⟩ := coll_meets G (D := fun s => ∃ ρ, IsFP ρ ∧
      FixA k ρ ∧ ∃ m, m ∈ (omega : V) ∧ SupB m ρ ∧ m ⊆ dom s ∧ t ⊆ pm s ρ)
      (by prove_def) hk fun s₁ hs₁ hk₁ => by
    obtain ⟨s₂, hs₂, h12, hd₂⟩ := ib_exists_ext hy₀ hs₁ htd
    have key : ∀ j, j ∈ (omega : V) → j ⊆ dom t → ∃ s, s ∈ FinSeq Y ∧ s₂ ⊆ s ∧ ∃ ρ, IsFP ρ ∧
        FixA k ρ ∧ ∃ m, m ∈ (omega : V) ∧ SupB m ρ ∧ m ⊆ dom s ∧
          ∀ i, i ∈ j → app s (app ρ i) = app t i := by
      intro j hj
      refine omega_induction (P := fun j => j ⊆ dom t → ∃ s, s ∈ FinSeq Y ∧ s₂ ⊆ s ∧ ∃ ρ, IsFP ρ ∧
        FixA k ρ ∧ ∃ m, m ∈ (omega : V) ∧ SupB m ρ ∧ m ⊆ dom s ∧
          ∀ i, i ∈ j → app s (app ρ i) = app t i) (by prove_def) (fun _ => ?_)
            (fun j hj ih hjt => ?_) hj
      · exact ⟨s₂, hs₂, fun _ h => h, _, isFP_id V, fun i hi =>
          ib_app_idF (isOrd_omega.1 _ htd i (hkt i hi)), ∅, empty_mem_omega,
          fun i hi _ => ib_app_idF hi, fun _ h => (notMem_empty _ h).elim,
          fun _ h => (notMem_empty _ h).elim⟩
      obtain ⟨s, hs, h2s, ρ, hρ, hρk, m, hm, hmρ, hms, h3⟩ :=
        ih fun z hz => hjt z (mem_succ.2 (.inl hz))
      have hjt' := hjt j (mem_succ.2 (.inr rfl))
      obtain ⟨hd, hf⟩ := mem_FinSeq_dom hs
      have hds : dom t ⊆ dom s := fun z hz => ib_dom_mono h2s z (hd₂ z hz)
      by_cases hjk : j ∈ k
      · refine ⟨s, hs, h2s, ρ, hρ, hρk, m, hm, hmρ, hms, fun i hi => ?_⟩
        rcases mem_succ.1 hi with hi | rfl
        · exact h3 i hi
        · have h4 : rst t k ⊆ s := fun z hz => h2s z (h12 z (hk₁ z hz))
          rw [hρk i hjk, ib_app_eq_of_subset (coll_mem G hk) hs h4 (by rw [hrd]; exact hjk),
            htf.isFn.app_rst hkt hjk]
      · have hy := htf.app_mem hjt'
        have hdn : dom s ∉ m := fun h5 => mem_irrefl _ (hms _ h5)
        have hρ' := hρ.cmp (isFP_swF hj hd)
        have hds' : dom (snoc s (app t j)) = succ (dom s) := dom_snoc hs hy
        refine ⟨snoc s (app t j), snoc_mem_FinSeq hs hy,
          fun z hz => ib_subset_snoc _ _ z (h2s z hz),
          _, hρ', fun i hi => ?_, succ (dom s), succ_mem_omega hd, fun i hi hin => ?_,
          fun z hz => hds' ▸ hz, fun i hi => ?_⟩
        · have hit := hkt i hi
          have hiω := isOrd_omega.1 _ htd i hit
          rw [ib_app_cmp (isFP_swF hj hd) hiω, app_swF hiω,
            ite_eq_right fun h5 : i = j => hjk (h5 ▸ hi),
            ite_eq_right fun h5 : i = dom s => mem_irrefl _ (h5 ▸ hds i hit), hρk i hi]
        · rw [mem_succ, not_or] at hin
          rw [ib_app_cmp (isFP_swF hj hd) hi, app_swF hi,
            ite_eq_right fun h5 : i = j => hin.1 (h5 ▸ hds j hjt'), ite_eq_right hin.2,
            hmρ i hi fun h5 => hin.1 (hms i h5)]
        · rcases mem_succ.1 hi with hi | rfl
          · have hiω := isOrd_omega.1 _ hj i hi
            have hid : i ∈ dom s := hds i (hjt i (mem_succ.2 (.inl hi)))
            rw [ib_app_cmp (isFP_swF hj hd) hiω, app_swF hiω,
              ite_eq_right fun h5 : i = j => mem_irrefl _ (h5 ▸ hi),
              ite_eq_right fun h5 : i = dom s => mem_irrefl _ (h5 ▸ hid),
              app_snoc_of_mem hf hy (hρ.app_mem_of_supB hmρ hd hms hid), h3 i hi]
          · rw [ib_app_cmp (isFP_swF hj hd) hj, app_swF hj, ite_eq_left rfl, hmρ _ hd hdn,
              app_snoc_last hf hy]
    obtain ⟨s, hs, h2s, ρ, hρ, hρk, m, hm, hmρ, hms, h3⟩ := key _ htd fun _ h => h
    have hds : dom t ⊆ dom s := fun z hz => ib_dom_mono h2s z (hd₂ z hz)
    refine ⟨s, hs, fun z hz => h2s z (h12 z hz), ρ, hρ, hρk, m, hm, hmρ, hms, ?_⟩
    exact ib_subset_of_app ht (pm_mem hs hρ hmρ hms) (by rwa [dom_pm]) fun i hi => by
      rw [app_pm (hds i hi), h3 i hi]
  have hsY := coll_mem G hs
  exact ⟨ρ, hρ, hρk, s, hs, ⟨m, hmρ, hms⟩, hts, (h.act_iff hρ hpP hm hmρ hsY hms).2
    (h.E_mono p t _ hp (pm_mem hsY hρ hmρ hms) hts)⟩

/-! ### The generic filter -/

variable [IsZFC (classSub N)]

/-- The forcing notion `(P, R)` in the structure `(N, ∈)`. -/
def notion : ForcingNotion (classSub N) where
  P := ⟨P, h.mem_P⟩
  R := ⟨R, h.mem_R⟩
  isPoset := (h.inner.emb.isPoset_iff (P := ⟨P, h.mem_P⟩) (R := ⟨R, h.mem_R⟩)).1 h.isPoset

variable (G : Generic (collN Y))

/-- **The claim (2.1) in the proof of Theorem 1.58.** For a `V`-generic filter `G` for `Coll(ω, Y)`,
the set `G^N` of the conditions `p` with `(p, s) ∈ E` for some `s ∈ G` is an `N`-generic filter on
`(P, R)`. Let `D ∈ N` be dense, and let `s ∈ Y^k`. If no element of `D` contains a point that
extends `s`, then there is a condition `p` that contains the points that extend `s` and that is
disjoint from all elements of `D`, but some element of `D` lies below `p`. -/
def gen : Generic h.notion where
  carrier := {p | ∃ s, s ∈ G ∧ opair (p : V) s ∈ E}
  mem_P := fun ⟨s, _, hs⟩ => coe_mem_coe.1 (h.E_sub _ s hs).1
  up := fun ⟨s, hs, h1⟩ hpq => ⟨s, hs, h.le_of (h.inner.emb.le_iff.2 hpq) h1⟩
  dir := fun {p q} ⟨s, hs, h1⟩ ⟨t, ht, h2⟩ => by
    obtain ⟨r, hr, h3, h4⟩ := coll_dir G hs ht
    have hr' := coll_mem G hr
    obtain ⟨x, h5, h6, h7⟩ := h.E_meet p q r (h.E_mono _ s r h1 hr' h3) (h.E_mono _ t r h2 hr' h4)
    exact ⟨⟨x, h.inner.trans _ _ h.mem_P h6.1⟩, ⟨r, hr, h5⟩, h.inner.emb.le_iff.1 h6,
      h.inner.emb.le_iff.1 h7⟩
  meets := fun D hD => by
    obtain ⟨s₀, hs₀⟩ := G.exists_mem
    let D' : V := (D : V) ∩ P
    have hD' : N D' := h.inner.inter D.property h.mem_P
    have key : ∀ s, s ∈ FinSeq Y → ∃ d t, d ∈ D' ∧ opair d t ∈ E ∧ s ⊆ t := fun s hs => by
      by_contra hno
      push Not at hno
      obtain ⟨p, hp, h1⟩ := h.E_dense D' s hD' (fun z hz => (mem_inter.1 hz).2) hs hno
      have hpP := (h.E_sub p s hp).1
      obtain ⟨d, hd, hdp⟩ := hD ⟨p, h.inner.trans _ _ h.mem_P hpP⟩ (coe_mem_coe.1 hpP)
      have hdp' : Le P R d p := h.inner.emb.le_iff.2 hdp
      obtain ⟨t, ht⟩ := h.E_ne d hdp'.1
      exact h1 d t (mem_inter.2 ⟨coe_mem_coe.2 hd, hdp'.1⟩) ht (h.le_of hdp' ht)
    obtain ⟨t, ht, -, d, hd, h1⟩ := coll_meets G (D := fun t => ∃ d, d ∈ D' ∧ opair d t ∈ E)
      (by prove_def) hs₀ fun s hs _ => by
        obtain ⟨d, t, h1, h2, h3⟩ := key s hs
        exact ⟨t, (h.E_sub d t h2).2, h3, d, h1, h2⟩
    have h2 := mem_inter.1 hd
    exact ⟨⟨d, h.inner.trans _ _ h.mem_P h2.2⟩, coe_mem_coe.1 h2.1, t, ht, h1⟩

omit h in
theorem mem_gen {h : FinSys N Y P R E S A gF} {p : classSub N} :
    p ∈ h.gen G ↔ ∃ s, s ∈ G ∧ opair (p : V) s ∈ E := Iff.rfl

/-- The embedding of `N` in the extension of `V` by `G`. -/
noncomputable def embV : EndEmb (classSub N) G.Ext := G.chkEmb.comp h.inner.emb

omit [IsZFC (classSub N)] in
theorem embV_apply (x : classSub N) : h.embV G x = G.chkEmb (x : V) := rfl

theorem mem_hGen (p : classSub N) :
    h.embV G p ∈ hGen (G.chkEmb P) (G.chkEmb E) (gfn G) ↔ p ∈ h.gen G := by
  rw [hGen, mem_sep, embV_apply, G.chkEmb.mem_iff]
  constructor
  · rintro ⟨-, s, h1, h2⟩
    obtain ⟨p', s', h3, h4, rfl⟩ := G.chkEmb.opair_mem.1 h2
    obtain rfl := G.chkEmb.inj h4
    exact ⟨s', (mem_iff_subset_gfn G h.ne (h.E_sub _ _ h3).2).2 h1, h3⟩
  · rintro ⟨s, hs, h1⟩
    exact ⟨(h.E_sub _ _ h1).1, _, subset_gfn G hs, by
      rw [← G.chkEmb.map_opair]; exact G.chkEmb.mem_iff.2 h1⟩

/-- The embedding of `N[G^N]` in `V[G]`. -/
noncomputable def genEmb : EndEmb (h.gen G).Ext G.Ext :=
  Generic.evEmb (G := h.gen G) (h.embV G) (h.mem_hGen G)

theorem genEmb_val (τ : classSub N) : h.genEmb G ((h.gen G).val τ) =
    ev (hGen (G.chkEmb P) (G.chkEmb E) (gfn G)) (G.chkEmb (τ : V)) := rfl

theorem genEmb_chk (x : classSub N) : h.genEmb G ((h.gen G).chkEmb x) = G.chkEmb (x : V) :=
  Generic.evEmb_chk (G := h.gen G) (h.embV G) (h.mem_hGen G) x

theorem genEmb_gen : h.genEmb G (h.gen G).gen = hGen (G.chkEmb P) (G.chkEmb E) (gfn G) := by
  refine SetModel.ext fun z => ?_
  rw [(h.genEmb G).mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (h.gen G).mem_gen.1 hw
    rw [show (h.gen G).val (chk p) = (h.gen G).chkEmb p from rfl, genEmb_chk]
    exact (h.mem_hGen G p).2 hp
  · intro hz
    obtain ⟨p, hp, rfl⟩ := G.chkEmb.mem_map.1 ((mem_sep).1 hz).1
    let p' : classSub N := ⟨p, h.inner.trans _ _ h.mem_P hp⟩
    exact ⟨(h.gen G).chkEmb p', (h.gen G).chk_mem_gen.2 ((h.mem_hGen G p').1 hz),
      (h.genEmb_chk G p').symm⟩

/-- The generic function `ω → Y` in `N[G^N]`. -/
noncomputable def fn : (h.gen G).Ext :=
  gF ⟨(h.gen G).Ext⟩ (h.gen G).gen ((h.gen G).chkEmb ⟨S, h.mem_S⟩)

theorem genEmb_fn : h.genEmb G (h.fn G) = gfn G := by
  rw [fn, h.gF_map ⟨(h.gen G).Ext⟩ ⟨G.Ext⟩, genEmb_gen, genEmb_chk]
  exact h.gF_spec G.Ext G.chkEmb _ (gfn_isFunc G h.ne) fun y hy => gfn_surj G h.ne hy

section Countable

variable [Countable V]

/-- Every condition belongs to the filter `G^N` for some `G`. -/
theorem exists_gen (hp : p ∈ P) : ∃ G : Generic (collN Y),
    (⟨p, h.inner.trans _ _ h.mem_P hp⟩ : classSub N) ∈ h.gen G := by
  obtain ⟨s, hs⟩ := h.E_ne p hp
  obtain ⟨G, hG⟩ := exists_generic (collN Y) (p := s) (h.E_sub p s hs).2
  exact ⟨G, s, hG, hs⟩

/-- A condition forces a formula if the formula is true in the extensions by the filters `G^N` that
contain the condition. -/
theorem forces_of_gen {φ : L.BoundedFormula Empty n} {p : classSub N} {v : Fin n → classSub N}
    (hp : (p : V) ∈ P) (h1 : ∀ G : Generic (collN Y), p ∈ h.gen G →
      φ.Realize Empty.elim fun i => (h.gen G).val (v i)) :
    Forces h.notion.P h.notion.R φ p v := by
  have hpos := h.notion.isPoset
  have hp' : p ∈ h.notion.P := coe_mem_coe.1 hp
  refine Forces.of_dense hpos hp' fun q hq => ?_
  obtain ⟨r, hr, h2 | h2⟩ := exists_decides hpos φ v hq.1
  · exact ⟨r, hr, h2⟩
  · obtain ⟨G, hG⟩ := h.exists_gen (p := (r : V)) (coe_mem_coe.2 hr.1)
    have h3 := h1 G ((h.gen G).up hG (hpos.trans hr hq))
    have h4 := ((h.gen G).realize_iff ∼φ v).2 ⟨r, hG, h2⟩
    exact (h4 h3).elim

end Countable

end FinSys

end Woodin2019
