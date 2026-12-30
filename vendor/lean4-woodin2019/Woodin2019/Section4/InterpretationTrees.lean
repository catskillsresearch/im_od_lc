module

public import Woodin2019.Section4.Interpretation
public import SetModel.Suslin.SuslinTrees

/-!
# Trees for operations on interpretations (Section 4)

Operations on sets of reals that are given by operations on trees of a model `V` commute with the
interpretation in an extension `W` of `V`.

* `ubDig h w`: the real whose digit `j` is the digit `h(j)` of the pair of `w` and the identity function.
  So each digit of `ubDig h w` is a digit of `w` or a constant, as `h` prescribes.
* `ubDigTree T Y h`: a tree with the projection `{w | ubDig h w ∈ p[T]}` in every extension.
* `ubRowTree T Y`: a tree with the projection `{w | every row of w is in p[T]}` in every extension.
* `ubClsTree p R`, `ubOpnTree p R`: trees for the closed set of the `x` such that
  `⟨a, x ↾ p(a)⟩ ∈ R` for all `a`, and for its complement.
* `IsInterp.mem_of_tree`: a real of `W` in the projection of a tree of `V` whose projection in `V` is
  contained in `A` belongs to the interpretation of `A`.
* `IsInterp.inter_subset`, `IsInterp.digits_iff`, `IsInterp.rows_iff`, `IsInterp.closed_iff`: the
  interpretation preserves inclusions of intersections and the operations above.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The identity function on `ω`, as a real. -/
noncomputable def ubId (V : Type u) [L.Structure V] [IsZF V] : V := lam omega fun k => k

@[defn] protected theorem DT.ubId : DT fun _ : Fin n → V => ubId V := .const _

/-- The real whose digit `j` is the digit `h(j)` of the pair of `w` and the identity function. -/
noncomputable def ubDig (h w : V) : V := lam omega fun j => app (jn w (ubId V)) (app h j)

@[defn] protected theorem DT.ubDig {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => ubDig (f c) (g c) := by unfold Woodin2019.ubDig; prove_def

theorem ubId_mem : ubId V ∈ Rl V :=
  mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact hk)

variable {h w j i a : V}

theorem app_ubDig (hj : j ∈ (omega : V)) : app (ubDig h w) j = app (jn w (ubId V)) (app h j) :=
  app_lam hj

theorem ubDig_mem (hh : h ∈ Rl V) (hw : w ∈ Rl V) : ubDig h w ∈ Rl V :=
  mem_Rl.2 ((isFn_lam _).isFunc fun j hj => by
    rw [app_lam hj]; exact (mem_Rl.1 (jn_mem hw ubId_mem)).app_mem ((mem_Rl.1 hh).app_mem hj))

theorem app_ubDig_dbl (hw : w ∈ Rl V) (hj : j ∈ (omega : V)) (hi : i ∈ (omega : V))
    (h1 : app h j = dbl i) : app (ubDig h w) j = app w i := by
  rw [app_ubDig hj, h1, app_jn_dbl hw ubId_mem hi]

theorem app_ubDig_succ (hw : w ∈ Rl V) (hj : j ∈ (omega : V)) (hi : i ∈ (omega : V))
    (h1 : app h j = succ (dbl i)) : app (ubDig h w) j = i := by
  rw [app_ubDig hj, h1, app_jn_succ_dbl hw ubId_mem hi]; exact app_lam hi

/-- The rows of `ubDig h w` are given by the rows of `h`. -/
theorem row_ubDig (hh : h ∈ Rl V) (hw : w ∈ Rl V) (ha : a ∈ (omega : V)) :
    row a (ubDig h w) = ubDig (row a h) w := by
  have hr := row_mem hh ha
  refine Rl_ext (row_mem (ubDig_mem hh hw) ha) (ubDig_mem hr hw) fun k hk => ?_
  obtain ⟨h1, h2⟩ := succ_sUnion_pr ha hk
  rw [app_row ha hk h1 h2, app_ubDig h1, app_ubDig hk, app_row ha hk h1 h2]

/-- The tree of the attempts to build a real `x` and a branch of `T` over `ubDig h x`. -/
noncomputable def ubDigTree (T Y h : V) : V := imgTree T Y fun k s r => ∀ j, j ∈ succ k →
  (∀ i, i ∈ succ k → app h j = dbl i → app r j = app s i) ∧
    ∀ i, i ∈ (omega : V) → app h j = succ (dbl i) → app r j = i

/-- The tree of the attempts to build a real `x` and branches of `T` over all the rows of `x`. -/
noncomputable def ubRowTree (T Y : V) : V := iniTree Y fun k s t => ∀ i, i ∈ (omega : V) →
  ∀ m, m ∈ (omega : V) → (∀ j, j ∈ m → sUnion (pr i j) ∈ succ k) →
    opair (lam m fun j => app s (sUnion (pr i j))) (lam m fun j => app t (sUnion (pr i j))) ∈ T

/-- The tree for the closed set of the `x` such that `⟨a, x ↾ p(a)⟩ ∈ R` for all `a`. -/
noncomputable def ubClsTree (p R : V) : V := iniTree omega fun k s _ => ∀ a, a ∈ (omega : V) →
  app p a ⊆ succ k → opair a (rst s (app p a)) ∈ R

/-- The tree for the open set of the `x` such that `⟨a, x ↾ p(a)⟩ ∉ R` for some `a`. -/
noncomputable def ubOpnTree (p R : V) : V := iniTree omega fun k s t => app p (app t ∅) ⊆ succ k →
  opair (app t ∅) (rst s (app p (app t ∅))) ∉ R

theorem isTreeOn_ubDigTree (T Y h : V) : IsTreeOn (ubDigTree T Y h) (prod omega Y) :=
  isTreeOn_imgTree (by prove_def)

theorem isTreeOn_ubRowTree (T Y : V) : IsTreeOn (ubRowTree T Y) Y := isTreeOn_iniTree (by prove_def)

theorem isTreeOn_ubClsTree (p R : V) : IsTreeOn (ubClsTree p R) omega :=
  isTreeOn_iniTree (by prove_def)

theorem isTreeOn_ubOpnTree (p R : V) : IsTreeOn (ubOpnTree p R) omega :=
  isTreeOn_iniTree (by prove_def)

/-- The row `i` of a sequence `y` of elements of an arbitrary set. -/
noncomputable def ubSeg (i y : V) : V := lam omega fun j => app y (sUnion (pr i j))

@[defn] protected theorem DT.ubSeg {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => ubSeg (f c) (g c) := by unfold Woodin2019.ubSeg; prove_def

theorem isFunc_ubSeg {y Y : V} (hy : IsFunc y omega Y) (hi : i ∈ (omega : V)) :
    IsFunc (ubSeg i y) omega Y := (isFn_lam _).isFunc fun j hj => by
  rw [app_lam hj]; exact hy.app_mem (succ_sUnion_pr hi hj).1

theorem ubSeg_eq (hw : w ∈ Rl V) (hi : i ∈ (omega : V)) : ubSeg i w = row i w :=
  Rl_ext (mem_Rl.2 (isFunc_ubSeg (mem_Rl.1 hw) hi)) (row_mem hw hi) fun j hj => by
    rw [app_row hi hj (succ_sUnion_pr hi hj).1 (succ_sUnion_pr hi hj).2]; exact app_lam hj

/-- Every sequence of sequences is the sequence of the rows of one sequence. -/
theorem ub_exists_segs {B Y : V} (hB : ∀ i, i ∈ (omega : V) → IsFunc (app B i) omega Y) :
    ∃ y, IsFunc y omega Y ∧ ∀ i, i ∈ (omega : V) → ubSeg i y = app B i := by
  have hy : IsFunc (lam omega fun k => app (app B (prl (succ k))) (prr (succ k))) omega Y :=
    (isFn_lam _).isFunc fun k hk => by
      obtain ⟨i, j, hi, hj, h1⟩ := exists_pr (succ_mem_omega hk) (succ_ne_empty k)
      rw [app_lam hk, h1, prl_pr hi hj, prr_pr hi hj]; exact (hB i hi).app_mem hj
  refine ⟨_, hy, fun i hi => (isFn_lam _).ext (hB i hi).isFn fun j hj => ?_⟩
  obtain ⟨h1, h2⟩ := succ_sUnion_pr hi hj
  rw [app_lam hj, app_lam h1, h2, prl_pr hi hj, prr_pr hi hj]

/-- Finitely many positions of digits are below one number. -/
theorem ub_exists_pos {a m : V} (ha : a ∈ (omega : V)) (hm : m ∈ (omega : V)) :
    ∃ k, k ∈ (omega : V) ∧ ∀ j, j ∈ m → sUnion (pr a j) ∈ succ k := by
  refine omega_induction (P := fun m =>
    ∃ k, k ∈ (omega : V) ∧ ∀ j, j ∈ m → sUnion (pr a j) ∈ succ k) (by prove_def)
    ⟨∅, empty_mem_omega, fun j hj => (notMem_empty j hj).elim⟩ (fun m hm ⟨k, hk, h1⟩ => ?_) hm
  obtain ⟨M, hM, h2, h3⟩ := exists_omega_max (succ_mem_omega hk) (succ_sUnion_pr ha hm).1
  refine ⟨M, hM, fun j hj => mem_succ.2 (.inl ?_)⟩
  rcases mem_succ.1 hj with hj | rfl
  · exact h2 _ (h1 _ hj)
  · exact h3

end Defs

/-! ### The projections in an extension -/

section Emb

variable {W : Type u} {U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

@[simp] theorem ub_map_ubId : e (ubId W) = ubId U := by
  rw [ubId, e.map_lam (F' := fun k => k) fun _ _ => rfl, e.map_omega]; rfl

theorem ub_map_ubDig {h w : W} (hw : w ∈ Rl W) : e (ubDig h w) = ubDig (e h) (e w) := by
  rw [ubDig, e.map_lam (F' := fun j => app (jn (e w) (ubId U)) (app (e h) j)) fun j _ => by
    rw [e.map_app, e.map_app, e.map_jn hw ubId_mem, ub_map_ubId], e.map_omega]; rfl

/-- A digit of an initial segment that belongs to the smaller model. -/
theorem ub_app_eq {x : U} {s k j : W} {Z : U} (hx : IsFunc x omega Z) (hk : k ∈ (omega : W))
    (hs : e s = rst x (e (succ k))) (hj : j ∈ succ k) : e (app s j) = app x (e j) := by
  rw [e.map_app, hs, hx.app_rst (mem_omega_subset (e.mem_omega_iff.2 (succ_mem_omega hk)))
    (e.mem_iff.2 hj)]

theorem ub_mem_digTree {T Y h : W} (hT : IsTreeOn T Y) (hh : h ∈ Rl W) {x : U} :
    x ∈ proj (e (ubDigTree T Y h)) (e (prod omega Y)) ↔
      x ∈ Rl U ∧ ubDig (e h) x ∈ proj (e T) (e Y) := by
  have hh' := mem_Rl.1 hh
  rw [ubDigTree, e.mem_proj_imgTree hT (by prove_def), mem_Rl]
  refine and_congr_right fun hx => ⟨fun ⟨w, hw, h1⟩ => ?_, fun h1 => ⟨_, h1, ?_⟩⟩
  · have hw' := mem_Rl.2 (mem_proj.1 hw).1
    have hx' := mem_Rl.2 hx
    rwa [show ubDig (e h) x = w from Rl_ext (ubDig_mem (e.mem_Rl_iff.2 hh) hx') hw' fun j hj => ?_]
    obtain ⟨j, hj', rfl⟩ := e.exists_omega hj
    obtain ⟨i, hi, h2⟩ := dbl_cases (hh'.app_mem hj')
    obtain ⟨M, hM, h3, h4⟩ := exists_omega_max hi hj'
    have h5 : i ∈ succ (succ M) := mem_succ.2 (.inl (((isOrd_of_mem_omega hi).mem_succ_iff
      (isOrd_of_mem_omega hM)).2 h3))
    have hM1 := succ_mem_omega hM
    obtain ⟨s, hs, hs'⟩ := e.exists_rst_real hx hM1
    obtain ⟨r, hr, hr'⟩ := e.exists_rst_real (mem_Rl.1 hw') hM1
    have h6 : j ∈ succ (succ M) := mem_succ.2 (.inl (mem_succ.2 (.inl h4)))
    obtain ⟨h7, h8⟩ := h1 _ s r hM1 hs hr hs' hr' j h6
    rw [← ub_app_eq e (mem_Rl.1 hw') hM1 hr' h6]
    rcases h2 with h2 | h2
    · rw [app_ubDig_dbl hx' hj (e.mem_omega_iff.2 hi) (by rw [← e.map_app, h2, e.map_dbl]),
        h7 i h5 h2, ub_app_eq e hx hM1 hs' h5]
    · rw [app_ubDig_succ hx' hj (e.mem_omega_iff.2 hi)
        (by rw [← e.map_app, h2, e.map_succ, e.map_dbl]), h8 i hi h2]
  · intro k s r hk hs hr hs' hr' j hj
    have hx' := mem_Rl.2 hx
    have hjω := mem_omega_subset (succ_mem_omega hk) j hj
    have hd := mem_Rl.1 (ubDig_mem (e.mem_Rl_iff.2 hh) hx')
    refine ⟨fun i hi h2 => e.eq_iff.1 ?_, fun i hi h2 => e.eq_iff.1 ?_⟩
    · have hiω := mem_omega_subset (succ_mem_omega hk) i hi
      rw [ub_app_eq e hd hk hr' hj, ub_app_eq e hx hk hs' hi, app_ubDig_dbl hx'
        (e.mem_omega_iff.2 hjω) (e.mem_omega_iff.2 hiω) (by rw [← e.map_app, h2, e.map_dbl])]
    · rw [ub_app_eq e hd hk hr' hj, app_ubDig_succ hx' (e.mem_omega_iff.2 hjω)
        (e.mem_omega_iff.2 hi) (by rw [← e.map_app, h2, e.map_succ, e.map_dbl])]

/-- The initial segments of a row of a sequence. -/
theorem ub_map_seg {g : U} {f Z k a m : W} (hg : IsFunc g omega (e Z)) (hk : k ∈ (omega : W))
    (hf : e f = rst g (e (succ k))) (hm : m ∈ (omega : W))
    (h : ∀ j, j ∈ m → sUnion (pr a j) ∈ succ k) :
    e (lam m fun j => app f (sUnion (pr a j))) = rst (ubSeg (e a) g) (e m) := by
  rw [ubSeg, rst_lam (by prove_def) (mem_omega_subset (e.mem_omega_iff.2 hm)),
    e.map_lam (F' := fun j => app g (sUnion (pr (e a) j))) fun j hj => ?_]
  rw [ub_app_eq e hg hk hf (h j hj), e.map_sUnion, e.map_pr]

theorem ub_mem_rowTree {U : Type u} [L.Structure U] [IsZFC U] (e : EndEmb W U) {T Y : W}
    {x : U} : x ∈ proj (e (ubRowTree T Y)) (e Y) ↔
      x ∈ Rl U ∧ ∀ a, a ∈ (omega : U) → row a x ∈ proj (e T) (e Y) := by
  rw [ubRowTree, e.mem_proj_iniTree_iff (by prove_def), mem_Rl]
  refine and_congr_right fun hx => ⟨fun ⟨y, hy, h⟩ a ha => ?_, fun h => ?_⟩
  · rw [← ubSeg_eq (mem_Rl.2 hx) ha]
    refine mem_proj.2 ⟨isFunc_ubSeg hx ha, ubSeg a y, isFunc_ubSeg hy ha, fun m hm => ?_⟩
    obtain ⟨a, ha', rfl⟩ := e.exists_omega ha
    obtain ⟨m, hm', rfl⟩ := e.exists_omega hm
    obtain ⟨k, hk, h1⟩ := ub_exists_pos ha' hm'
    obtain ⟨s, hs, hs'⟩ := e.exists_rst_real hx hk
    obtain ⟨t, ht, ht'⟩ := e.exists_rst hy hk
    have h2 := e.mem_iff.2 (h k s t hk hs ht hs' ht' a ha' m hm' h1)
    rwa [e.map_opair, ub_map_seg e (Z := omega) (by rwa [e.map_omega]) hk hs' hm' h1,
      ub_map_seg e hy hk ht' hm' h1] at h2
  · obtain ⟨B, hB, h1⟩ := exists_fn (R := fun a b => IsFunc b omega (e Y) ∧ ∀ m, m ∈ (omega : U) →
        opair (rst (row a x) m) (rst b m) ∈ e T) (omega : U) fun a ha =>
      let ⟨_, b, hb, h2⟩ := mem_proj.1 (h a ha); ⟨b, hb, h2⟩
    obtain ⟨y, hy, h2⟩ := ub_exists_segs (B := B) fun a ha => (h1 a ha).1
    refine ⟨y, hy, fun k s t hk hs ht hs' ht' a ha m hm hj => ?_⟩
    have ha' := e.mem_omega_iff.2 ha
    rw [← e.mem_iff, e.map_opair, ub_map_seg e (Z := omega) (by rwa [e.map_omega]) hk hs' hm hj,
      ub_map_seg e hy hk ht' hm hj, h2 _ ha', ubSeg_eq (mem_Rl.2 hx) ha']
    exact (h1 _ ha').2 _ (e.mem_omega_iff.2 hm)

variable {p R : W} (hp : IsFunc p omega omega)

include hp in
/-- The initial segment `x ↾ p(a)` is read from a longer initial segment. -/
theorem ub_seg_iff {x : U} {a k s : W} (ha : a ∈ (omega : W)) (hs : e s = rst x (e (succ k))) (h : app p a ⊆ succ k) :
    opair a (rst s (app p a)) ∈ R ↔ opair (e a) (rst x (e (app p a))) ∈ e R := by
  have := hp.app_mem ha
  rw [← e.mem_iff, e.map_opair, e.map_rst, hs, rst_rst (e.subset_iff.2 h)]

include hp in
theorem ub_mem_clsTree {x : U} : x ∈ proj (e (ubClsTree p R)) (e omega) ↔
    x ∈ Rl U ∧ ∀ a, a ∈ (omega : W) → opair (e a) (rst x (e (app p a))) ∈ e R := by
  rw [ubClsTree, e.mem_proj_iniTree_iff (by prove_def), mem_Rl]
  refine and_congr_right fun hx => ⟨fun ⟨y, hy, h⟩ a ha => ?_, fun h => ⟨x, by rwa [e.map_omega],
    fun k s t hk hs ht hs' ht' a ha h1 => (ub_seg_iff e hp ha hs' h1).2 (h a ha)⟩⟩
  have hk := hp.app_mem ha
  obtain ⟨s, hs, hs'⟩ := e.exists_rst_real hx hk
  obtain ⟨t, ht, ht'⟩ := e.exists_rst hy hk
  have h1 : app p a ⊆ succ (app p a) := fun z hz => mem_succ.2 (.inl hz)
  exact (ub_seg_iff e hp ha hs' h1).1 (h _ s t hk hs ht hs' ht' a ha h1)

include hp in
theorem ub_mem_opnTree {x : U} : x ∈ proj (e (ubOpnTree p R)) (e omega) ↔
    x ∈ Rl U ∧ ∃ a, a ∈ (omega : W) ∧ opair (e a) (rst x (e (app p a))) ∉ e R := by
  have h0 : ∀ {y : U} {k t : W}, IsFunc y omega (e omega) → k ∈ (omega : W) →
      e t = rst y (e (succ k)) → e (app t ∅) = app y ∅ := fun hy hk ht => by
    rw [ub_app_eq e hy hk ht (empty_mem_succ hk), e.map_empty]
  rw [ubOpnTree, e.mem_proj_iniTree_iff (by prove_def), mem_Rl]
  refine and_congr_right fun hx => ⟨fun ⟨y, hy, h⟩ => ?_, fun ⟨a, ha, h⟩ => ⟨cstR (e a), ?_, ?_⟩⟩
  · obtain ⟨a, ha, h1⟩ := e.mem_map.1 (hy.app_mem empty_mem_omega)
    have hk := hp.app_mem ha
    obtain ⟨s, hs, hs'⟩ := e.exists_rst_real hx hk
    obtain ⟨t, ht, ht'⟩ := e.exists_rst hy hk
    have h2 : app t ∅ = a := e.eq_iff.1 ((h0 hy hk ht').trans h1)
    have h3 := h _ s t hk hs ht hs' ht'
    rw [h2] at h3
    have h4 : app p a ⊆ succ (app p a) := fun z hz => mem_succ.2 (.inl hz)
    exact ⟨a, ha, fun h5 => h3 h4 ((ub_seg_iff e hp ha hs' h4).2 h5)⟩
  · rw [e.map_omega]; exact mem_Rl.1 (cstR_mem (e.mem_omega_iff.2 ha))
  · intro k s t hk hs ht hs' ht'
    have hy : IsFunc (cstR (e a)) omega (e omega) := by
      rw [e.map_omega]; exact mem_Rl.1 (cstR_mem (e.mem_omega_iff.2 ha))
    have h2 : app t ∅ = a := e.eq_iff.1 ((h0 hy hk ht').trans (app_cstR empty_mem_omega))
    rw [h2]
    exact fun h3 h4 => h ((ub_seg_iff e hp ha hs' h3).1 h4)

end Emb

/-! ### Properties of the interpretation -/

section Interp

variable {V W : Type u} [L.Structure V] [L.Structure W] [IsZFC V] [IsZFC W] {E : EndEmb V W}

namespace IsInterp

variable {A A₁ A₂ A₃ : V} {B B₁ B₂ B₃ : W}

theorem sub (h : IsInterp E A B) : B ⊆ Rl W := by
  obtain ⟨lam, S, T, -, -, -, -, -, -, rfl⟩ := h
  exact fun x hx => mem_Rl.2 (mem_proj.1 hx).1

theorem sub_left (h : IsInterp E A B) : A ⊆ Rl V := by
  obtain ⟨lam, S, T, -, -, -, rfl, -⟩ := h
  exact fun x hx => mem_Rl.2 (mem_proj.1 hx).1

theorem compl (h : IsInterp E A B) : IsInterp E (Rl V \ A) (Rl W \ B) := by
  have hA := h.sub_left
  obtain ⟨lam, S, T, h1, hS, hT, h2, h3, h4, rfl⟩ := h
  have h5 : proj (E T) (E lam) ⊆ Rl W := fun x hx => mem_Rl.2 (mem_proj.1 hx).1
  refine ⟨lam, T, S, h1, hT, hS, h3, ?_, ?_, ?_⟩
  · rw [sdiff_sdiff_Rl hA, h2]
  · rw [h4, sdiff_sdiff_Rl h5]
  · rw [h4, sdiff_sdiff_Rl h5]

theorem exists_tree (h : IsInterp E A B) : ∃ S Y, IsTreeOn S Y ∧ proj S Y = A ∧
    proj (E S) (E Y) = B := by
  obtain ⟨lam, S, T, -, hS, -, h2, -, -, h4⟩ := h
  exact ⟨S, lam, hS, h2.symm, h4.symm⟩

/-- **Trees of `V` compute the interpretation from below.** -/
theorem mem_of_tree (h : IsInterp E A B) {S Y : V} (hS : IsTreeOn S Y) (hA : proj S Y ⊆ A) {x : W}
    (hx : x ∈ proj (E S) (E Y)) : x ∈ B := by
  obtain ⟨lam, S', T, -, -, hT, -, h2, h3, rfl⟩ := h
  rw [h3, mem_sdiff]
  refine ⟨mem_Rl.2 (mem_proj.1 hx).1, ubDisj_up E hS hT (fun y hy hy' => ?_) hx⟩
  rw [← h2] at hy'
  exact (mem_sdiff.1 hy').2 (hA y hy)

/-- The interpretation preserves the inclusion of an intersection in a set. -/
theorem inter_subset (h₁ : IsInterp E A₁ B₁) (h₂ : IsInterp E A₂ B₂) (h₃ : IsInterp E A₃ B₃)
    (h : ∀ x, x ∈ Rl V → x ∈ A₁ → x ∈ A₂ → x ∈ A₃) {x : W} (hx₁ : x ∈ B₁) (hx₂ : x ∈ B₂) :
    x ∈ B₃ := by
  obtain ⟨S, Y, hS, h1, rfl⟩ := h₁.exists_tree
  obtain ⟨T, Z, hT, h2, rfl⟩ := h₂.exists_tree
  refine h₃.mem_of_tree (isTreeOn_interTree S T Y Z) (fun y hy => ?_)
    (by rw [E.proj_interTree hS hT]; exact mem_inter.2 ⟨hx₁, hx₂⟩)
  have h3 : proj (interTree S T Y Z) (prod Y Z) = proj S Y ∩ proj T Z :=
    (EndEmb.id V).proj_interTree hS hT
  have h4 : y ∈ proj S Y ∩ proj T Z := by rw [← h3]; exact hy
  rw [mem_inter, h1, h2] at h4
  exact h y (h₁.sub_left _ h4.1) h4.1 h4.2

theorem mono (h₁ : IsInterp E A₁ B₁) (h₂ : IsInterp E A₂ B₂) (h : ∀ x, x ∈ Rl V → x ∈ A₁ → x ∈ A₂)
    {x : W} (hx : x ∈ B₁) : x ∈ B₂ := h₁.inter_subset h₁ h₂ (fun x hx h1 _ => h x hx h1) hx hx

/-- The interpretation commutes with the preimage under `ubDig h`. -/
theorem digits_iff {h : V} (hh : h ∈ Rl V) (h₁ : IsInterp E A₁ B₁) (h₂ : IsInterp E A₂ B₂)
    (h3 : ∀ w, w ∈ Rl V → (w ∈ A₁ ↔ ubDig h w ∈ A₂)) {x : W} (hx : x ∈ Rl W) :
    x ∈ B₁ ↔ ubDig (E h) x ∈ B₂ := by
  have key : ∀ {A₁ A₂ : V} {B₁ B₂ : W}, IsInterp E A₁ B₁ → IsInterp E A₂ B₂ →
      (∀ w, w ∈ Rl V → ubDig h w ∈ A₂ → w ∈ A₁) → ubDig (E h) x ∈ B₂ → x ∈ B₁ := by
    intro A₁ A₂ B₁ B₂ h₁ h₂ h3 h4
    obtain ⟨S, Y, hS, h1, rfl⟩ := h₂.exists_tree
    refine h₁.mem_of_tree (isTreeOn_ubDigTree S Y h) (fun y hy => ?_)
      ((ub_mem_digTree E hS hh).2 ⟨hx, h4⟩)
    obtain ⟨h5, h6⟩ := (ub_mem_digTree (EndEmb.id V) hS hh).1 hy
    exact h3 y h5 (h1 ▸ h6)
  refine ⟨fun h4 => ?_, key h₁ h₂ fun w hw => (h3 w hw).2⟩
  by_contra h5
  have h6 := key h₁.compl h₂.compl (fun w hw h7 => mem_sdiff.2 ⟨hw, fun h8 =>
    (mem_sdiff.1 h7).2 ((h3 w hw).1 h8)⟩) (mem_sdiff.2 ⟨ubDig_mem (E.mem_Rl_iff.2 hh) hx, h5⟩)
  exact (mem_sdiff.1 h6).2 h4

/-- The interpretation commutes with the operation `{w | every row of ubDig h w is in A}`. -/
theorem rows_iff {h : V} (hh : h ∈ Rl V) (h₁ : IsInterp E A₁ B₁) (h₂ : IsInterp E A₂ B₂)
    (h3 : ∀ w, w ∈ Rl V → (w ∈ A₁ ↔ ∀ a, a ∈ (omega : V) → ubDig (row a h) w ∈ A₂)) {x : W}
    (hx : x ∈ Rl W) : x ∈ B₁ ↔ ∀ a, a ∈ (omega : W) → ubDig (row a (E h)) x ∈ B₂ := by
  have hh' := E.mem_Rl_iff.2 hh
  constructor
  · intro h4 a ha
    obtain ⟨a, ha', rfl⟩ := E.exists_omega ha
    by_contra h5
    obtain ⟨S, Y, hS, h1, h6⟩ := h₂.compl.exists_tree
    have hr := row_mem hh ha'
    have h7 := h₁.compl.mem_of_tree (x := x) (isTreeOn_ubDigTree S Y (row a h)) (fun y hy => ?_)
      ((ub_mem_digTree E hS hr).2 ⟨hx, by
        rw [h6, E.map_row]; exact mem_sdiff.2 ⟨ubDig_mem (row_mem hh' ha) hx, h5⟩⟩)
    · exact (mem_sdiff.1 h7).2 h4
    · obtain ⟨h8, h9⟩ := (ub_mem_digTree (EndEmb.id V) hS hr).1 hy
      have h10 : ubDig (row a h) y ∈ Rl V \ A₂ := h1 ▸ h9
      exact mem_sdiff.2 ⟨h8, fun h11 => (mem_sdiff.1 h10).2 ((h3 y h8).1 h11 a ha')⟩
  · intro h4
    obtain ⟨S, Y, hS, h1, rfl⟩ := h₂.exists_tree
    refine h₁.mem_of_tree (isTreeOn_ubDigTree (ubRowTree S Y) Y h) (fun y hy => ?_)
      ((ub_mem_digTree E (isTreeOn_ubRowTree S Y) hh).2 ⟨hx, (ub_mem_rowTree E).2
        ⟨ubDig_mem hh' hx, fun a ha => by rw [row_ubDig hh' hx ha]; exact h4 a ha⟩⟩)
    obtain ⟨h5, h6⟩ := (ub_mem_digTree (EndEmb.id V) (isTreeOn_ubRowTree S Y) hh).1 hy
    refine (h3 y h5).2 fun a ha => ?_
    have h7 := ((ub_mem_rowTree (EndEmb.id V)).1 h6).2 a ha
    have h8 : row a (ubDig h y) ∈ proj S Y := h7
    rwa [row_ubDig hh h5 ha, h1] at h8

/-- The interpretation of a closed set is the closed set with the same definition. -/
theorem closed_iff {p R : V} (hp : IsFunc p omega omega) (h₁ : IsInterp E A B)
    (h : ∀ w, w ∈ Rl V → (w ∈ A ↔ ∀ a, a ∈ (omega : V) → opair a (rst w (app p a)) ∈ R)) {x : W}
    (hx : x ∈ Rl W) :
    x ∈ B ↔ ∀ a, a ∈ (omega : V) → opair (E a) (rst x (E (app p a))) ∈ E R := by
  constructor
  · intro h2 a ha
    by_contra h3
    have h4 := h₁.compl.mem_of_tree (isTreeOn_ubOpnTree p R) (fun y hy => ?_)
      ((ub_mem_opnTree E hp).2 ⟨hx, a, ha, h3⟩)
    · exact (mem_sdiff.1 h4).2 h2
    · obtain ⟨h5, b, hb, h6⟩ := (ub_mem_opnTree (EndEmb.id V) hp).1 hy
      exact mem_sdiff.2 ⟨h5, fun h7 => h6 ((h y h5).1 h7 b hb)⟩
  · intro h2
    refine h₁.mem_of_tree (isTreeOn_ubClsTree p R) (fun y hy => ?_) ((ub_mem_clsTree E hp).2 ⟨hx, h2⟩)
    obtain ⟨h5, h6⟩ := (ub_mem_clsTree (EndEmb.id V) hp).1 hy
    exact (h y h5).2 h6

end IsInterp

end Interp

end Woodin2019
