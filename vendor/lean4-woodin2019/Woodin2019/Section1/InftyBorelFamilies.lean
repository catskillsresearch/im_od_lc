module

public import Woodin2019.Section1.InftyBorelPairs

/-!
# Families of sets of reals with codes in an inner model (Section 1.6)

* `IsRep N I R`: the family of the sets `{x ∈ ω^ω | R(i, x)}`, `i ∈ I`, has a sequence of codes in
  the inner model `N`.
* `isRep_of_rel`: a set of pairs `(i, w) ∈ N` gives such a sequence of codes, for the unions.
* `isRep_of_forces`, `isRep_of_abs`: the properties of `x` that are expressed by the truth of a
  formula in `N[x]`, with parameters from `N`, are given by codes in `N`.
* `IsRep.proj`: if `N` is strongly closed, then these families are closed under projections.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {N : V → Prop} {I : V} {R S : V → V → Prop}

/-- The family of the sets `{x ∈ ω^ω | R(i, x)}`, `i ∈ I`, has a sequence of codes in `N`. -/
def IsRep (N : V → Prop) (I : V) (R : V → V → Prop) : Prop :=
  ∃ F, N F ∧ IsFn F I ∧ (∀ i, i ∈ I → IsBC (app F i)) ∧
    ∀ i, i ∈ I → ∀ x, x ∈ Rl V → (x ∈ bSet (app F i) ↔ R i x)

theorem IsRep.congr (h : IsRep N I R) (h' : ∀ i, i ∈ I → ∀ x, x ∈ Rl V → (R i x ↔ S i x)) :
    IsRep N I S :=
  let ⟨F, h1, h2, h3, h4⟩ := h
  ⟨F, h1, h2, h3, fun i hi x hx => (h4 i hi x hx).trans (h' i hi x hx)⟩

open Classical in
/-- The code of the union of the sets with the codes `w` such that `(i, w) ∈ T`, for an enumeration
`f` of these codes on the ordinal `α`. -/
noncomputable def unC (T f α i : V) : V :=
  cUn (lam (succ α) fun β => if β ∈ α ∧ opair i (app f β) ∈ T then app f β else falC)

open Classical in
@[defn] protected theorem DT.unC {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DT fun c => unC (f c) (g c) (h c) (k c) := by unfold Woodin2019.unC; prove_def

open Classical in
theorem map_unC {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (T f α i : W) : e (unC T f α i) = unC (e T) (e f) (e α) (e i) := by
  rw [unC, map_cUn, e.map_lam (F' := fun β => if β ∈ e α ∧ opair (e i) (app (e f) β) ∈ e T then
    app (e f) β else falC) fun β _ => ?_, e.map_succ]
  · rfl
  rw [apply_ite e, map_falC, e.map_app]
  refine if_congr (and_congr e.mem_iff.symm ?_) rfl rfl
  rw [← e.map_app, ← e.map_opair, e.mem_iff]

/-- A set `T ∈ N` of pairs `(i, w)` with codes `w` gives a sequence of codes in `N` for the unions
of the sets with the codes `w` with `(i, w) ∈ T`. -/
theorem isRep_of_rel (hN : IsInnerModel N) {T : V} (hI : N I) (hT : N T)
    (hB : ∀ i, i ∈ I → ∀ w, opair i w ∈ T → IsBC w) :
    IsRep N I fun i x => ∃ w, opair i w ∈ T ∧ x ∈ bSet w := by
  classical
  have := hN.zfc
  let e := hN.emb
  obtain ⟨T, rfl⟩ : ∃ T' : classSub N, (T' : V) = T := ⟨⟨T, hT⟩, rfl⟩
  obtain ⟨I, rfl⟩ : ∃ I' : classSub N, (I' : V) = I := ⟨⟨I, hI⟩, rfl⟩
  obtain ⟨α, f, hα, hf, hr, -⟩ := exists_ordinal_enum (ran T)
  have hf' : IsFn (f : V) (α : V) := e.isFn_iff.2 hf
  have hα' : IsOrd (α : V) := e.isOrd_iff.2 hα
  have hr' : ran (f : V) = ran (T : V) := by
    have h1 := congrArg e hr
    rwa [e.map_ran, e.map_ran] at h1
  have h1 : ∀ i, i ∈ (I : V) → IsFn (lam (succ (α : V)) fun β =>
      if β ∈ (α : V) ∧ opair i (app (f : V) β) ∈ (T : V) then app (f : V) β else falC)
        (succ (α : V)) :=
    fun i _ => isFn_lam _
  have h2 : e (lam I (unC T f α)) = lam (I : V) (unC (T : V) (f : V) (α : V)) :=
    e.map_lam fun i _ => map_unC e T f α i
  refine ⟨lam (I : V) (unC (T : V) (f : V) (α : V)), h2 ▸ Subtype.property _, isFn_lam _,
    fun i hi => ?_, fun i hi x hx => ?_⟩
  · rw [app_lam hi, unC, isBC_cUn]
    refine ⟨_, hα'.succ, succ_ne_empty _, h1 i hi, fun β hβ => ?_⟩
    rw [app_lam hβ]
    split_ifs with h
    · exact hB i hi _ h.2
    · exact isBC_cNg.2 (isBC_cAt.2 (empty_mem_FinSeq _))
  · rw [app_lam hi, unC, bSet_cUn (h1 i hi), mem_sep, and_iff_right hx]
    constructor
    · rintro ⟨β, hβ, h⟩
      rw [app_lam hβ] at h
      split_ifs at h with h3
      · exact ⟨_, h3.2, h⟩
      · rw [mem_bSet_iff hx] at h
        exact (not_trC_falC h).elim
    · rintro ⟨w, hw, h⟩
      have h3 : w ∈ ran (f : V) := hr' ▸ mem_ran.2 ⟨i, hw⟩
      obtain ⟨β, h4⟩ := mem_ran.1 h3
      have h5 := (opair_mem_prod.1 (hf'.1 _ h4)).1
      have h6 := (hf'.opair_mem_iff h5).1 h4
      subst h6
      refine ⟨β, mem_succ.2 (.inl h5), ?_⟩
      rw [app_lam (mem_succ.2 (.inl h5)), ite_eq_left ⟨h5, hw⟩]; exact h

/-! ### The truth lemma for the extensions by reals -/

section Truth

variable {Φ : ∀ A : ZModel.{u}, A → A → A → Prop} {a : V}

/-- **Properties of `N[x]` are given by codes in `N`.** Let `Φ` be defined by one formula in all
models. If `R(i, x)` holds exactly if `N[x] ⊨ Φ(x, i, a)`, then the sets `{x | R(i, x)}`, `i ∈ I`,
have a sequence of codes in `N`: the union of the sets of the codes of the conditions that force
`Φ`. -/
theorem isRep_of_forces (hΦ : UP fun A (c : Fin 3 → A) => Φ A (c 0) (c 1) (c 2))
    (hN : IsInnerModel N) [IsZFC (classSub N)] (hc : IsSimClosed N) (hI : N I) (ha : N a)
    (hR : ∀ i (_ : i ∈ I) (hi : N i) x (hx : x ∈ Rl V) (y : (genData_bGen hN hc hx).filter.Ext),
      (genData_bGen hN hc hx).emb y = x → (R i x ↔ Φ ⟨(genData_bGen hN hc hx).filter.Ext⟩ y
        ((genData_bGen hN hc hx).filter.chkEmb ⟨i, hi⟩)
          ((genData_bGen hN hc hx).filter.chkEmb ⟨a, ha⟩))) : IsRep N I R := by
  have hNd := hN.definable
  obtain ⟨l, hl, hBl, -⟩ := exists_add_omega (isOrd_rk (bAlg N ∪ repl (FinSeq omega) cAt))
  have hS := simS_mem hc hl.1
  -- the property `Φ` for the real that is given by the filter
  have hΨ : UP fun A (c : Fin 4 → A) => Φ A (rlOf (c 0) (c 1)) (c 2) (c 3) :=
    hΦ.subst (t := ![fun A c => rlOf (c 0) (c 1), fun A c => c 2, fun A c => c 3]) fun i => by
      fin_cases i
      · exact (by prove_up : UT fun A (c : Fin 4 → A) => rlOf (c 0) (c 1))
      · exact UT.var 2
      · exact UT.var 3
  obtain ⟨φ, hφ⟩ := hΨ
  let P : classSub N := ⟨_, bPos_mem hN hc⟩
  let Q : classSub N := ⟨_, bLe_mem hN hc⟩
  let B : classSub N := ⟨_, bAlg_mem hN hc⟩
  let v : classSub N → Fin 4 → classSub N := fun i => ![genN P, chk ⟨_, hS⟩, chk i, chk ⟨a, ha⟩]
  have hd : DP fun c : Fin 1 → classSub N =>
      ∃ b, b ∈ P ∧ psnd (c 0) ∈ b ∧ Forces P Q φ b (v (pfst (c 0))) := by
    refine DP.ex (DP.and (by prove_def) (DP.and (by prove_def) (DP.forces φ (.const _) (.const _)
      (.var _) fun i => ?_)))
    fin_cases i
    · exact .const _
    · exact .const _
    · exact (by prove_def : DT fun c : Fin 2 → classSub N => chk (pfst (c 0)))
    · exact .const _
  let T : classSub N := sep (prod ⟨I, hI⟩ (sUnion B)) fun p =>
    ∃ b, b ∈ P ∧ psnd p ∈ b ∧ Forces P Q φ b (v (pfst p))
  have hT : ∀ i w : classSub N, opair (i : V) (w : V) ∈ (T : V) ↔
      (i : V) ∈ I ∧ ∃ b, b ∈ P ∧ w ∈ b ∧ Forces P Q φ b (v i) := fun i w => by
    have h1 : opair (i : V) (w : V) = hN.emb (opair i w) := (hN.emb.map_opair i w).symm
    rw [h1]
    refine hN.emb.mem_iff.trans (((mem_sep hd).trans (and_congr opair_mem_prod Iff.rfl)).trans ?_)
    rw [pfst_opair, psnd_opair]
    refine ⟨fun h => ⟨hN.emb.mem_iff.2 h.1.1, h.2⟩, fun ⟨h1, b, hb, hw, h⟩ =>
      ⟨⟨hN.emb.mem_iff.1 h1, mem_sUnion.2 ⟨b, ?_, hw⟩⟩, b, hb, hw, h⟩⟩
    have h2 : (b : V) ∈ bPos N := hN.emb.mem_iff.2 hb
    rw [bPos, mem_sep] at h2
    exact hN.emb.mem_iff.1 h2.1
  have hval : ∀ b w : V, b ∈ bPos N → w ∈ b → IsBC w ∧ N w := fun b w hb hw => by
    obtain ⟨w0, h1, h2, rfl⟩ := (mem_bAlg hNd).1 ((mem_sep).1 hb).1
    have h3 := (mem_bCls hNd).1 hw
    exact ⟨h3.2.2.1, h3.2.1⟩
  have hTp : ∀ i, i ∈ I → ∀ w, opair i w ∈ (T : V) → N i ∧ N w := fun i _ w h =>
    hN.of_opair (hN.trans _ _ T.property h)
  refine (isRep_of_rel hN hI T.property fun i hi w h => ?_).congr fun i hi x hx => ?_
  · obtain ⟨hi', hw'⟩ := hTp i hi w h
    obtain ⟨-, b, hb, hw, -⟩ := (hT ⟨i, hi'⟩ ⟨w, hw'⟩).1 h
    exact (hval b w (hN.emb.mem_iff.2 hb) (hN.emb.mem_iff.2 hw)).1
  · have hi' : N i := hN.trans _ _ hI hi
    let D := genData_bGen hN hc hx
    let H := D.filter
    have h1 : D.emb (rlOf H.gen (H.chkEmb ⟨_, hS⟩)) = x := by
      rw [map_rlOf, D.emb_gen, D.emb_chk]; exact rlOf_bGen hN hl hBl hx
    rw [hR i hi hi' x hx _ h1]
    have h2 := hφ ⟨H.Ext⟩ fun j => H.val (v ⟨i, hi'⟩ j)
    refine Iff.symm ((show _ ↔ _ from h2).trans ((H.realize_iff φ _).trans ?_))
    constructor
    · rintro ⟨b, hb, hf⟩
      have hb' : (b : V) ∈ bGen N x := hb
      obtain ⟨-, w, hw, hxw⟩ := (mem_sep).1 hb'
      have hbP : (b : V) ∈ bPos N := D.generic.subset _ hb'
      have hwN := (hval _ _ hbP hw).2
      exact ⟨w, (hT ⟨i, hi'⟩ ⟨w, hwN⟩).2
        ⟨hi, b, hN.emb.mem_iff.1 hbP, hN.emb.mem_iff.1 hw, hf⟩, hxw⟩
    · rintro ⟨w, hw, hxw⟩
      obtain ⟨-, b, hb, hwb, hf⟩ := (hT ⟨i, hi'⟩ ⟨w, (hTp i hi w hw).2⟩).1 hw
      have hbP : (b : V) ∈ bPos N := hN.emb.mem_iff.2 hb
      exact ⟨b, (mem_sep).2 ⟨((mem_sep).1 hbP).1, w, hN.emb.mem_iff.2 hwb, hxw⟩, hf⟩

/-- The truth lemma for an absolute property `Φ`. -/
theorem isRep_of_abs (hΦ : UP fun A (c : Fin 3 → A) => Φ A (c 0) (c 1) (c 2))
    (hN : IsInnerModel N) (hc : IsSimClosed N) (hI : N I) (ha : N a)
    (habs : ∀ (A B : ZModel.{u}) (e : EndEmb A B) (x y z : A), Φ B (e x) (e y) (e z) ↔ Φ A x y z) :
    IsRep N I fun i x => Φ ⟨V⟩ x i a := by
  have := hN.zfc
  refine isRep_of_forces hΦ hN hc hI ha fun i _ hi x hx y hy => ?_
  rw [← habs ⟨(genData_bGen hN hc hx).filter.Ext⟩ ⟨V⟩ (genData_bGen hN hc hx).emb, hy,
    GenData.emb_chk, GenData.emb_chk]

end Truth

/-! ### Projections -/

theorem map_orC {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (a b : W) : e (orC a b) = orC (e a) (e b) := by
  rw [orC, map_cUn, e.map_upair, e.map_opair, e.map_opair, e.map_succ, e.map_empty]; rfl

theorem ib_orC_mem_Vs {l a b : V} (hl : IsLim l) (ha : a ∈ Vs l) (hb : b ∈ Vs l) :
    orC a b ∈ Vs l := by
  have h0 : (∅ : V) ∈ Vs l := ord_mem_Vs hl (omega_subset_of_isLim hl _ empty_mem_omega)
  have h1 : (succ ∅ : V) ∈ Vs l :=
    ord_mem_Vs hl (omega_subset_of_isLim hl _ (succ_mem_omega empty_mem_omega))
  exact opair_mem_Vs hl h1 (upair_mem_Vs hl (opair_mem_Vs hl h0 ha) (opair_mem_Vs hl h1 hb))

/-- The set `A_a` is a subset of `A_b` exactly if the union has the same value as `b`. -/
theorem simBk_orC {k a b : V} (ha : IsBCk k a) (hb : IsBCk k b) :
    SimBk k (orC a b) b ↔ bSetk k a ⊆ bSetk k b := by
  have h0 : IsBCk k (orC a b) := isCodeOn_orC.2 ⟨ha, hb⟩
  rw [SimBk, and_iff_right h0, and_iff_right hb]
  constructor
  · intro h x hx
    have h1 : x ∈ bSetk k (orC a b) := by
      rw [mem_bSetk] at hx ⊢
      exact ⟨hx.1, trC_orC.2 (.inl hx.2)⟩
    rwa [h] at h1
  · refine fun h => SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [mem_bSetk, trC_orC] at hx
      rcases hx with ⟨h1, h2 | h2⟩
      · exact h x (mem_bSetk.2 ⟨h1, h2⟩)
      · exact mem_bSetk.2 ⟨h1, h2⟩
    · rw [mem_bSetk] at hx
      rw [mem_bSetk, trC_orC]; exact ⟨hx.1, .inr hx.2⟩

/-- **Projections.** If `N` is strongly closed and the sets `{x | S(i, x)}`, `i ∈ I`, have a
sequence of codes in `N`, then so do their projections `{x | S(i, vjn x y) for some y ∈ ω^ω}`. In
`N`, the projection of `A_w` is the least `A_v` such that `A_v × ω^ω` contains the set of the pairs
in `A_w`. -/
theorem IsRep.proj (hN : IsInnerModel N) (hs : IsStrongSimClosed N) (hI : N I)
    (h : IsRep N I S) : IsRep N I fun i x => ∃ y, y ∈ Rl V ∧ S i (vjn x y) := by
  have := hN.zfc
  have hNd := hN.definable
  have hNd' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  let e := hN.emb
  obtain ⟨F, hFN, hF, hFB, hFS⟩ := h
  have h2 : (num 2 : V) ≠ ∅ := succ_ne_empty _
  have hc := (lemma1_54 hN).1 hs.1 _ (num_mem_omega 2) h2
  obtain ⟨F, rfl⟩ : ∃ F' : classSub N, (F' : V) = F := ⟨⟨F, hFN⟩, rfl⟩
  obtain ⟨I, rfl⟩ : ∃ I' : classSub N, (I' : V) = I := ⟨⟨I, hI⟩, rfl⟩
  -- the codes of the projections belong to `V_l`
  have h3 : ∀ i, i ∈ (I : V) → ∃ w, N w ∧ IsBC w ∧
      ∀ x, x ∈ Rl V → (x ∈ bSet w ↔ ∃ y, y ∈ Rl V ∧ vjn x y ∈ bSet (app (F : V) i)) :=
    fun i hi => by
    have h4 := hFB i hi
    have hiN := hN.trans _ _ I.property hi
    have h5 : N (twC (app (F : V) i)) := by
      have h6 : e (twC (app F ⟨i, hiN⟩)) = twC (app (F : V) i) := by rw [map_twC, e.map_app]; rfl
      exact h6 ▸ Subtype.property _
    obtain ⟨w, hw, hwB, h7⟩ := hs.2 _ h5 (isBCk_twC h4)
    refine ⟨w, hw, hwB, fun x hx => ?_⟩
    rw [h7, mem_sep, and_iff_right hx]
    exact exists_congr fun y => and_congr_right fun hy => mem_twC h4 hx hy
  obtain ⟨b, hb⟩ := exists_collection _ h3
  obtain ⟨l, hl, hbl, -⟩ := exists_add_omega (isOrd_rk b)
  obtain ⟨m, hm, hml, -⟩ := exists_add_omega (isOrd_rk
    (repl (Vs l) cyC ∪ repl (I : V) fun i => twC (app (F : V) i)))
  let S₂ : classSub N := ⟨_, hc m hm.1⟩
  let Vl : classSub N := ⟨_, hN.Vs_mem hl.1⟩
  -- the inclusion for the codes in `V_m`
  have hL : ∀ a b : classSub N, (a : V) ∈ Vs m → (b : V) ∈ Vs m → IsBCk (num 2) (a : V) →
      IsBCk (num 2) (b : V) →
        (opair (orC a b) b ∈ S₂ ↔ bSetk (num 2) (a : V) ⊆ bSetk (num 2) (b : V)) :=
    fun a b ha hb ha' hb' => by
      have h4 : e (opair (orC a b) b) = opair (orC (a : V) (b : V)) (b : V) := by
        rw [e.map_opair, map_orC]; rfl
      have h5 : N (opair (orC (a : V) (b : V)) (b : V)) := h4 ▸ Subtype.property _
      rw [← e.mem_iff, h4]
      have hS₂ : e S₂ = sep (Vs m) fun p => N p ∧ ∃ w v, p = opair w v ∧ SimBk (num 2) w v := rfl
      rw [hS₂, mem_sep, and_iff_right (opair_mem_Vs hm (ib_orC_mem_Vs hm ha hb) hb),
        and_iff_right h5,
        ← simBk_orC ha' hb']
      constructor
      · rintro ⟨w, v, h5, h6⟩
        obtain ⟨rfl, rfl⟩ := opair_inj.1 h5; exact h6
      · exact fun h5 => ⟨_, _, rfl, h5⟩
  have hsub : ∀ a b : V, bSetk (num 2) a ⊆ bSetk (num 2) b ↔ ∀ x, x ∈ Rl V → ∀ y, y ∈ Rl V →
      sq ![x, y] ∈ bSetk (num 2) a → sq ![x, y] ∈ bSetk (num 2) b := fun a b => by
    refine ⟨fun h4 x _ y _ h5 => h4 _ h5, fun h4 p hp => ?_⟩
    obtain ⟨x, y, hx, hy, rfl⟩ := mem_rlPow_two.1 (mem_bSetk.1 hp).1
    exact h4 x hx y hy hp
  have hmem : ∀ z : V, z ∈ repl (Vs l) cyC ∪ repl (I : V) (fun i => twC (app (F : V) i)) →
      z ∈ Vs m := fun z hz => (mem_Vs hm.1).2 (hm.1.trans (rk_mem hz) hml)
  have hcyV : ∀ w : V, w ∈ Vs l → cyC w ∈ Vs m := fun w hw =>
    hmem _ (mem_union.2 (.inl (mem_repl_of_mem hw)))
  have hVl : ∀ w : classSub N, w ∈ Vl ↔ (w : V) ∈ Vs l := fun w => by
    rw [← e.mem_iff]
    exact (mem_sep).trans (and_iff_left w.property)
  -- the inclusion between `A_{F(i)}` and `A_w × ω^ω`
  let Lr : classSub N → classSub N → Prop := fun a b => opair (orC a b) b ∈ S₂
  have hL₁ : ∀ i w : classSub N, i ∈ I → w ∈ Vl → IsBC w → (Lr (twC (app F i)) (cyC w) ↔
      ∀ x, x ∈ Rl V → ∀ y, y ∈ Rl V → vjn x y ∈ bSet (app (F : V) (i : V)) → x ∈ bSet (w : V)) :=
    fun i w hi hw hwB => by
      have hi' : (i : V) ∈ (I : V) := e.mem_iff.2 hi
      have hwB' : IsBC (w : V) := (isBC_emb e).2 hwB
      have h4 : (twC (app F i) : classSub N) = twC (app (F : V) (i : V)) := by
        have h5 := map_twC e (app F i)
        rwa [e.map_app] at h5
      have h5 : (cyC w : classSub N) = cyC (w : V) := map_cyC e w
      refine (hL _ _ ?_ ?_ ?_ ?_).trans ?_
      · rw [h4]; exact hmem _ (mem_union.2 (.inr
          (mem_repl_of_mem (F := fun i => twC (app (F : V) i)) hi')))
      · rw [h5]; exact hcyV _ ((hVl w).1 hw)
      · rw [h4]; exact isBCk_twC (hFB _ hi')
      · rw [h5]; exact isBCk_cyC hwB'
      · rw [h4, h5, hsub]
        exact forall₂_congr fun x hx => forall₂_congr fun y hy => by
          rw [mem_twC (hFB _ hi') hx hy, mem_cyC hwB' hx hy]
  have hL₂ : ∀ w v : classSub N, w ∈ Vl → v ∈ Vl → IsBC w → IsBC v → (Lr (cyC w) (cyC v) ↔
      bSet (w : V) ⊆ bSet (v : V)) := fun w v hw hv hwB hvB => by
    have h4 : (cyC w : classSub N) = cyC (w : V) := map_cyC e w
    have h5 : (cyC v : classSub N) = cyC (v : V) := map_cyC e v
    have hwB' : IsBC (w : V) := (isBC_emb e).2 hwB
    have hvB' : IsBC (v : V) := (isBC_emb e).2 hvB
    refine (hL _ _ ?_ ?_ ?_ ?_).trans ?_
    · rw [h4]; exact hcyV _ ((hVl w).1 hw)
    · rw [h5]; exact hcyV _ ((hVl v).1 hv)
    · rw [h4]; exact isBCk_cyC hwB'
    · rw [h5]; exact isBCk_cyC hvB'
    · rw [h4, h5, hsub]
      constructor
      · intro h6 x hx
        have hxR := bSet_subset x hx
        exact (mem_cyC hvB' hxR hxR).1 (h6 x hxR x hxR ((mem_cyC hwB' hxR hxR).2 hx))
      · exact fun h6 x hx y hy h7 => (mem_cyC hvB' hx hy).2 (h6 x ((mem_cyC hwB' hx hy).1 h7))
  have hdef : DP fun c : Fin 1 → classSub N => IsBC (psnd (c 0)) ∧
      opair (orC (twC (app F (pfst (c 0)))) (cyC (psnd (c 0)))) (cyC (psnd (c 0))) ∈ S₂ ∧
      ∀ v, v ∈ Vl → IsBC v → opair (orC (twC (app F (pfst (c 0)))) (cyC v)) (cyC v) ∈ S₂ →
        opair (orC (cyC (psnd (c 0))) (cyC v)) (cyC v) ∈ S₂ := by
    prove_def
  let T : classSub N := sep (prod I Vl) fun p => IsBC (psnd p) ∧
      Lr (twC (app F (pfst p))) (cyC (psnd p)) ∧
      ∀ v, v ∈ Vl → IsBC v → Lr (twC (app F (pfst p))) (cyC v) → Lr (cyC (psnd p)) (cyC v)
  have hT : ∀ i w : classSub N, opair (i : V) (w : V) ∈ (T : V) ↔ (i ∈ I ∧ w ∈ Vl) ∧ IsBC w ∧
      Lr (twC (app F i)) (cyC w) ∧
      ∀ v, v ∈ Vl → IsBC v → Lr (twC (app F i)) (cyC v) → Lr (cyC w) (cyC v) := fun i w => by
    have h1 : opair (i : V) (w : V) = e (opair i w) := (e.map_opair i w).symm
    rw [h1]
    refine e.mem_iff.trans ((mem_sep hdef).trans ?_)
    rw [opair_mem_prod, pfst_opair, psnd_opair]
  have hTp : ∀ i w, opair i w ∈ (T : V) → N i ∧ N w := fun i w h =>
    hN.of_opair (hN.trans _ _ T.property h)
  refine (isRep_of_rel hN hI T.property fun i hi w h => ?_).congr fun i hi x hx => ?_
  · obtain ⟨hi', hw'⟩ := hTp i w h
    exact (isBC_emb e).2 ((hT ⟨i, hi'⟩ ⟨w, hw'⟩).1 h).2.1
  · have hiN := hN.trans _ _ I.property hi
    let i' : classSub N := ⟨i, hiN⟩
    have hi' : i' ∈ I := e.mem_iff.1 hi
    have hpr : (∃ y, y ∈ Rl V ∧ S i (vjn x y)) ↔
        ∃ y, y ∈ Rl V ∧ vjn x y ∈ bSet (app (F : V) i) :=
      exists_congr fun y => and_congr_right fun hy => (hFS i hi _ (vjn_mem hx hy)).symm
    rw [hpr]
    obtain ⟨w₀, hw₀b, hw₀N, hw₀B, hw₀⟩ := hb i hi
    let w₁ : classSub N := ⟨w₀, hw₀N⟩
    have hw₁ : w₁ ∈ Vl := (hVl w₁).2 ((mem_Vs hl.1).2 (hl.1.trans (rk_mem hw₀b) hbl))
    have hw₁B : IsBC w₁ := (isBC_emb e).1 hw₀B
    have h4 : Lr (twC (app F i')) (cyC w₁) := (hL₁ i' w₁ hi' hw₁ hw₁B).2 fun x hx y hy h =>
      (hw₀ x hx).2 ⟨y, hy, h⟩
    rw [← hw₀ x hx]
    constructor
    · rintro ⟨w, hw, hxw⟩
      obtain ⟨⟨-, h5⟩, h6, h7, h8⟩ := (hT i' ⟨w, (hTp i w hw).2⟩).1 hw
      exact (hL₂ _ w₁ h5 hw₁ h6 hw₁B).1 (h8 w₁ hw₁ hw₁B h4) x hxw
    · refine fun hxw => ⟨w₀, (hT i' w₁).2 ⟨⟨hi', hw₁⟩, hw₁B, h4, fun v hv hvB h5 => ?_⟩, hxw⟩
      refine (hL₂ w₁ v hw₁ hv hw₁B hvB).2 fun z hz => ?_
      have hzR := bSet_subset z hz
      obtain ⟨y, hy, h6⟩ := (hw₀ z hzR).1 hz
      exact (hL₁ i' v hi' hv hvB).1 h5 z hzR y hy h6

end Woodin2019
