module

public import Woodin2019.Section1.InftyBorelWitness
public import SetModel.UniversallyBaire.Absoluteness

/-!
# Moved filters and hereditarily symmetric names (Section 1.6)

Let `(P, R)` be a forcing notion of sets with finite support in the inner model `N` (`FinSys`), and
let `G : ω → Y` be `V`-generic for `Coll(ω, Y)`.

* `FinSys.symSys`: the symmetric system in `N` that is given by the finite permutations.
* `FinSys.genEmb_moved`: the image of the name of the generic filter under a finite permutation `ρ`
  is a name of the filter that is given by the function `G ∘ ρ`.
* `tmG`, `FinSys.genEmb_tmG`: the value of a code of `N` for the first `n` values of the generic
  function, computed in `N[G^N]` for the moved filter.
* `DP.ib_relP`, `UP.isHSym`: the class of the hereditarily symmetric names of `N` is definable.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Definability -/

section Uniform

variable {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}

open Classical in
@[defnu] protected theorem UT.actStep (hf : UT f) (hg : UT g) (hh : UT h) :
    UT fun A c => actStep (f A c) (g A c) (h A c) := by
  unfold Woodin2019.actStep; prove_up

@[defnu] protected theorem UT.actN (hf : UT f) (hg : UT g) :
    UT fun A c => actN (f A c) (g A c) := by unfold Woodin2019.actN; prove_up

@[defnu] protected theorem UP.isHSym (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) :
    UP fun A c => IsHSym (f A c) (g A c) (h A c) (k A c) := by
  unfold Woodin2019.IsHSym NClosed; prove_up

@[defnu] protected theorem UT.hGen (hf : UT f) (hg : UT g) (hh : UT h) :
    UT fun A c => hGen (f A c) (g A c) (h A c) := by unfold Woodin2019.hGen; prove_up

end Uniform

omit [IsZF V] in
theorem DP.ib_forall_fin : ∀ {k : ℕ} {P : Fin k → (Fin n → V) → Prop}, (∀ i, DP (P i)) →
    DP fun c => ∀ i, P i c
  | 0, _, _ => (DP.const True).congr fun _ => iff_of_true (fun i => i.elim0) trivial
  | _ + 1, _, h => ((h 0).and (DP.ib_forall_fin fun i => h i.succ)).congr fun _ =>
      Fin.forall_fin_succ

omit [IsZF V] in
/-- Notions of an inner model are definable in `V`. -/
theorem DP.ib_relP {N : V → Prop} (hN : DP fun c : Fin 1 → V => N (c 0)) [IsZF (classSub N)]
    {k m : ℕ} {Φ : ∀ A : ZModel.{u}, (Fin k → A) → Prop} (hΦ : UP Φ)
    {w : Fin k → (Fin m → V) → V} (hw : ∀ i, DT (w i)) : DP fun c => relP N Φ fun i => w i c := by
  obtain ⟨φ, h⟩ := hΦ
  have h1 : DP fun c : Fin m → V => ∀ i, N (w i c) := DP.ib_forall_fin fun i => DP.comp₁ hN (hw i)
  refine (h1.and (DP.rC hN φ hw)).congr fun c => ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (rC_iff φ fun i => (⟨w i c, h1 i⟩ : classSub N)).2 ((h _ _).1 h2)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (h _ _).2 ((rC_iff φ fun i => (⟨w i c, h1 i⟩ : classSub N)).1 h2)⟩

omit [IsZF V] in
theorem ib_relP_iff {k : ℕ} {N : V → Prop} [IsZF (classSub N)]
    {Φ : ∀ A : ZModel.{u}, (Fin k → A) → Prop} {c : Fin k → V} (c' : Fin k → classSub N)
    (h : ∀ i, c i = c' i) : relP N Φ c ↔ Φ ⟨classSub N⟩ c' := by
  obtain rfl : c = fun i => (c' i : V) := funext h
  exact relP_coe c'

/-! ### Absoluteness of the symmetric system -/

section Absolute

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

theorem isAutP_emb {P R π : W} : IsAutP (e P) (e R) (e π) ↔ IsAutP P R π := by
  unfold IsAutP
  refine and_congr e.isInj_iff (and_congr ?_ ?_)
  · rw [e.forall_mem]
    refine forall₂_congr fun q _ => ?_
    rw [e.exists_mem]
    refine exists_congr fun p => and_congr_right fun _ => ?_
    rw [← e.map_app, e.eq_iff]
  · constructor
    · intro h p q hp hq
      have h1 := h (e p) (e q) (e.mem_iff.2 hp) (e.mem_iff.2 hq)
      rwa [← e.map_app, ← e.map_app, e.le_iff, e.le_iff] at h1
    · intro h p q hp hq
      obtain ⟨p, hp', rfl⟩ := e.mem_map.1 hp
      obtain ⟨q, hq', rfl⟩ := e.mem_map.1 hq
      rw [← e.map_app, ← e.map_app, e.le_iff, e.le_iff]
      exact h p q hp' hq'

theorem map_idF (P : W) : e (idF P) = idF (e P) := e.map_lam (F' := fun p => p) fun _ _ => rfl

theorem isFPAct_of_emb {P R A : W} (h : IsFPAct (e P) (e R) (e A)) : IsFPAct P R A := by
  refine ⟨fun ρ hρ => (isAutP_emb e).1 ?_, e.inj ?_, fun ρ σ hρ hσ => e.inj ?_⟩
  · rw [map_acF]; exact h.1 _ ((isFP_emb e).2 hρ)
  · rw [map_acF, map_idF, map_idF, e.map_omega]; exact h.2.1
  · rw [map_acF, e.map_cmp, e.map_cmp, map_acF, map_acF]
    exact h.2.2 _ _ ((isFP_emb e).2 hρ) ((isFP_emb e).2 hσ)

end Absolute

/-- The value of the image of the canonical name of the generic filter under an automorphism. -/
theorem val_actN_genN {ℙ : ForcingNotion V} {G : Generic ℙ} {π : V} (h : IsAutP ℙ.P ℙ.R π)
    {z : G.Ext} : z ∈ G.val (actN π (genN ℙ.P)) ↔ ∃ q, q ∈ ℙ.P ∧ app π q ∈ G ∧ z = G.chkEmb q := by
  rw [genN, selN, actN_nm, G.mem_val]
  constructor
  · rintro ⟨c, s, h1, hs, rfl⟩
    obtain ⟨c', s', h2, h3, h4⟩ := mem_actP.1 (NE_nm.1 h1).2
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h4
    obtain ⟨w, hw, h5⟩ := (mem_repl).1 h2
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h5
    obtain ⟨q, hq, rfl⟩ := (mem_repl).1 ((mem_sep).1 hw).1
    rw [psnd_opair] at hs
    exact ⟨q, hq, hs, by rw [actN_chk, pfst_opair]; rfl⟩
  · rintro ⟨q, hq, h1, rfl⟩
    refine ⟨chk q, app π q, NE_nm.2 ⟨G.mem_P h1, mem_actP.2 ⟨chk q, q, ?_, h.dom_eq ▸ hq, by
      rw [actN_chk]⟩⟩, h1, rfl⟩
    exact (mem_repl).2 ⟨opair q q, (mem_sep).2 ⟨mem_repl_of_mem (F := fun p => opair p p) hq,
      q, q, rfl⟩, by simp⟩

/-- The value of the code `t` for the first `n` values and the range of the function that the term
`gF` computes. -/
noncomputable def tmG (gF : ∀ B : ZModel.{u}, B → B → B) (B : ZModel.{u}) (g S n t : B) : B :=
  tmY (rst (gF B g S) n) (ran (gF B g S)) t

theorem UT.tmG {gF : ∀ B : ZModel.{u}, B → B → B}
    (hgF : UT fun B (c : Fin 2 → B) => gF B (c 0) (c 1)) {m : ℕ}
    {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin m → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃)
    (h₄ : UT f₄) : UT fun A c => tmG gF A (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  have h1 : UT fun A c => gF A (f₁ A c) (f₂ A c) :=
    hgF.subst (t := ![f₁, f₂]) fun i => by fin_cases i <;> [exact h₁; exact h₂]
  unfold Woodin2019.tmG; prove_up

namespace FinSys

variable {N : V → Prop} {Y P R E S A p q ρ s t k m : V} {gF : ∀ B : ZModel.{u}, B → B → B}
  (h : FinSys N Y P R E S A gF)

omit h in
theorem genFun {U : Type u} [L.Structure U] [IsZF U] {e : EndEmb V U} {g : U}
    (hg : IsFunc g omega (e Y)) (hg' : ∀ y, y ∈ e Y → ∃ i, i ∈ (omega : U) ∧ app g i = y)
    (hρ : IsFP ρ) : IsFunc (SetModel.cmp g (e ρ)) omega (e Y) ∧
      ∀ y, y ∈ e Y → ∃ i, i ∈ (omega : U) ∧ app (SetModel.cmp g (e ρ)) i = y := by
  have hρ' := (isFP_emb e).2 hρ
  refine ⟨isFunc_cmp_of hρ'.1 hg, fun y hy => ?_⟩
  obtain ⟨i, hi, rfl⟩ := hg' y hy
  obtain ⟨σ, hσ, -, h1⟩ := hρ'.exists_inv
  exact ⟨app σ i, hσ.app_mem hi, by
    rw [app_cmp_of_isFunc hρ'.1 (hσ.app_mem hi), (h1 i hi).2]⟩

include h

variable [IsZFC (classSub N)]

theorem isFPActN : IsFPAct h.notion.P h.notion.R ⟨A, h.mem_A⟩ :=
  isFPAct_of_emb (P := h.notion.P) (R := h.notion.R) (A := ⟨A, h.mem_A⟩) h.inner.emb h.isFPAct

/-- The symmetric system in `N` that is given by the finite permutations of the coordinates. -/
theorem symSys : IsSymSys h.notion.P h.notion.R (gmS h.notion.P ⟨A, h.mem_A⟩)
    (flS h.notion.P h.notion.R ⟨A, h.mem_A⟩) :=
  isSymSys_act h.notion.isPoset (h.isFPActN)

theorem isAutP (ρ : classSub N) (hρ : IsFP ρ) :
    IsAutP h.notion.P h.notion.R (acF h.notion.P ⟨A, h.mem_A⟩ ρ) :=
  h.isFPActN.1 ρ hρ

variable (G : Generic (collN Y))

/-- The function `g ∘ ρ`, for the generic function `g`. -/
noncomputable def gfnM (_ : FinSys N Y P R E S A gF) (ρ : V) : G.Ext :=
  SetModel.cmp (gfn G) (G.chkEmb ρ)

omit [IsZFC (classSub N)] in
theorem gfnM_isFunc (hρ : IsFP ρ) : IsFunc (h.gfnM G ρ) omega (G.chkEmb Y) ∧
    ∀ y, y ∈ G.chkEmb Y → ∃ i, i ∈ (omega : G.Ext) ∧ app (h.gfnM G ρ) i = y :=
  genFun (gfn_isFunc G h.ne) (fun _ hy => gfn_surj G h.ne hy) hρ

omit [IsZFC (classSub N)] in
theorem app_gfnM (hρ : IsFP ρ) {i : G.Ext} (hi : i ∈ (omega : G.Ext)) :
    app (h.gfnM G ρ) i = app (gfn G) (app (G.chkEmb ρ) i) :=
  app_cmp_of_isFunc ((isFP_emb G.chkEmb).2 hρ).1 hi

omit [IsZFC (classSub N)] in
/-- The initial segments of `g ∘ ρ` are the sequences `s ∘ ρ`, for the long initial segments `s` of
`g`. -/
theorem pm_subset_gfnM (hρ : IsFP ρ) (hm : SupB m ρ) (hs : s ∈ G) (hms : m ⊆ dom s) :
    G.chkEmb (pm s ρ) ⊆ h.gfnM G ρ := fun z hz => by
  obtain ⟨hd, -⟩ := mem_FinSeq_dom (coll_mem G hs)
  obtain ⟨z, hz', rfl⟩ := G.chkEmb.mem_map.1 hz
  obtain ⟨i, hi, rfl⟩ := (isFn_lam _).mem_iff.1 hz'
  have hiω := isOrd_omega.1 _ hd i hi
  have hiω' : G.chkEmb i ∈ (omega : G.Ext) := by
    rw [← G.chkEmb.map_omega]; exact G.chkEmb.mem_iff.2 hiω
  change G.chkEmb (opair i (app (pm s ρ) i)) ∈ _
  rw [G.chkEmb.map_opair, app_pm hi, ← app_gfn G h.ne hs (hρ.app_mem_of_supB hm hd hms hi),
    G.chkEmb.map_app, ← h.app_gfnM G hρ hiω']
  exact (h.gfnM_isFunc G hρ).1.opair_app_mem hiω'

omit [IsZFC (classSub N)] in
/-- The condition `ρ(q)` contains `g` if and only if the condition `q` contains `g ∘ ρ`. -/
theorem act_mem_hGen (hρ : IsFP ρ) (hq : q ∈ P) :
    (∃ s, s ∈ G ∧ opair (app A (opair ρ q)) s ∈ E) ↔
      G.chkEmb q ∈ hGen (G.chkEmb P) (G.chkEmb E) (h.gfnM G ρ) := by
  obtain ⟨-, -, m, hm, hmρ⟩ := id hρ
  rw [hGen, mem_sep, G.chkEmb.mem_iff, and_iff_right hq]
  constructor
  · rintro ⟨s, hs, h1⟩
    obtain ⟨r, hr, h2, h3⟩ := coll_long G h.ne hs hm
    have h4 := (h.act_iff hρ hq hm hmρ (coll_mem G hr) h3).1 (h.E_mono _ s r h1 (coll_mem G hr) h2)
    exact ⟨_, h.pm_subset_gfnM G hρ hmρ hr h3, by
      rw [← G.chkEmb.map_opair]; exact G.chkEmb.mem_iff.2 h4⟩
  · rintro ⟨s', h1, h2⟩
    obtain ⟨q', s, h3, h4, rfl⟩ := G.chkEmb.opair_mem.1 h2
    obtain rfl := G.chkEmb.inj h4
    have hs := (h.E_sub _ _ h3).2
    obtain ⟨hd, hf⟩ := mem_FinSeq_dom hs
    obtain ⟨s₀, hs₀⟩ := G.exists_mem
    obtain ⟨r, hr, -, h5⟩ := coll_long G h.ne hs₀ (ib_union_mem_omega hm hd)
    have h6 : m ⊆ dom r := fun z hz => h5 z (mem_union.2 (.inl hz))
    have h7 : dom s ⊆ dom r := fun z hz => h5 z (mem_union.2 (.inr hz))
    have hrY := coll_mem G hr
    refine ⟨r, hr, (h.act_iff hρ hq hm hmρ hrY h6).2 (h.E_mono _ s _ h3 (pm_mem hrY hρ hmρ h6)
      (G.chkEmb.subset_iff.1 fun z hz => ?_))⟩
    obtain ⟨z, hz', rfl⟩ := G.chkEmb.mem_map.1 hz
    obtain ⟨i, hi, rfl⟩ := hf.isFn.mem_iff.1 hz'
    have h8 := h1 _ hz
    have h9 := h.pm_subset_gfnM G hρ hmρ hr h6 (G.chkEmb (opair i (app (pm r ρ) i)))
      (G.chkEmb.mem_iff.2 ((mem_FinSeq_dom (pm_mem hrY hρ hmρ h6)).2.opair_app_mem
        (by rw [dom_pm]; exact h7 i hi)))
    have hiω' : G.chkEmb i ∈ (omega : G.Ext) := by
      rw [← G.chkEmb.map_omega]; exact G.chkEmb.mem_iff.2 (isOrd_omega.1 _ hd i hi)
    rw [G.chkEmb.map_opair] at h8 h9
    have h10 := ((h.gfnM_isFunc G hρ).1.opair_mem_iff hiω').1 h8
    rw [← ((h.gfnM_isFunc G hρ).1.opair_mem_iff hiω').1 h9] at h10
    rw [G.chkEmb.inj h10]
    exact G.chkEmb.mem_iff.2 ((mem_FinSeq_dom (pm_mem hrY hρ hmρ h6)).2.opair_app_mem
      (by rw [dom_pm]; exact h7 i hi))

/-- **The moved filter.** The image of the name of the generic filter under the finite permutation
`ρ` is a name of the filter that is given by the function `g ∘ ρ`. -/
theorem genEmb_moved (ρ : classSub N) (hρ : IsFP ρ) :
    h.genEmb G ((h.gen G).val (actN (acF h.notion.P ⟨A, h.mem_A⟩ ρ) (genN h.notion.P))) =
      hGen (G.chkEmb P) (G.chkEmb E) (h.gfnM G ρ) := by
  have hρ' : IsFP (ρ : V) := (isFP_emb h.inner.emb).2 hρ
  have h1 : ∀ q : classSub N, (q : V) ∈ P → (app (acF h.notion.P ⟨A, h.mem_A⟩ ρ) q ∈ h.gen G ↔
      G.chkEmb (q : V) ∈ hGen (G.chkEmb P) (G.chkEmb E) (h.gfnM G ρ)) := fun q hq => by
    rw [← h.act_mem_hGen G hρ' hq, mem_gen, app_acF (coe_mem_coe.1 hq)]
    have h2 : ((app ⟨A, h.mem_A⟩ (opair ρ q) : classSub N) : V) = app A (opair (ρ : V) q) := by
      rw [← h.inner.emb_apply, h.inner.emb.map_app, h.inner.emb.map_opair]; rfl
    rw [h2]
  refine (h.genEmb G).eq_of fun z => ?_
  constructor
  · intro hz
    obtain ⟨q, hq, rfl⟩ := G.chkEmb.mem_map.1 ((mem_sep).1 hz).1
    let q' : classSub N := ⟨q, h.inner.trans _ _ h.mem_P hq⟩
    exact ⟨(h.gen G).chkEmb q', (val_actN_genN (h.isAutP ρ hρ)).2 ⟨q', coe_mem_coe.1 hq,
      (h1 q' hq).2 hz, rfl⟩, (h.genEmb_chk G q').symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨q, hq, h2, rfl⟩ := (val_actN_genN (h.isAutP ρ hρ)).1 hw
    rw [h.genEmb_chk]
    exact (h1 q (coe_mem_coe.2 hq)).1 h2

omit [IsZFC (classSub N)] in
theorem ran_gfnM (hρ : IsFP ρ) : ran (h.gfnM G ρ) = G.chkEmb Y := by
  obtain ⟨h1, h2⟩ := h.gfnM_isFunc G hρ
  refine SetModel.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨i, hi⟩ := mem_ran.1 hy; exact (opair_mem_prod.1 (h1.1 _ hi)).2
  · obtain ⟨i, hi, rfl⟩ := h2 y hy; exact mem_ran.2 ⟨i, h1.opair_app_mem hi⟩

/-- The value of a code for the moved filter. -/
theorem genEmb_tmG (ρ n t : classSub N) (hρ : IsFP ρ) :
    h.genEmb G (tmG gF ⟨(h.gen G).Ext⟩
      ((h.gen G).val (actN (acF h.notion.P ⟨A, h.mem_A⟩ ρ) (genN h.notion.P)))
      ((h.gen G).val (chk ⟨S, h.mem_S⟩)) ((h.gen G).val (chk n)) ((h.gen G).val (chk t))) =
        tmY (rst (h.gfnM G ρ) (G.chkEmb (n : V))) (G.chkEmb Y) (G.chkEmb (t : V)) := by
  have hρ' : IsFP (ρ : V) := (isFP_emb h.inner.emb).2 hρ
  have h1 : h.genEmb G (gF ⟨(h.gen G).Ext⟩
      ((h.gen G).val (actN (acF h.notion.P ⟨A, h.mem_A⟩ ρ) (genN h.notion.P)))
      ((h.gen G).val (chk ⟨S, h.mem_S⟩))) = h.gfnM G ρ := by
    rw [h.gF_map ⟨(h.gen G).Ext⟩ ⟨G.Ext⟩, genEmb_moved _ _ _ hρ,
      show h.genEmb G ((h.gen G).val (chk ⟨S, h.mem_S⟩)) = G.chkEmb S from h.genEmb_chk G _]
    exact h.gF_spec G.Ext G.chkEmb _ (h.gfnM_isFunc G hρ').1 (h.gfnM_isFunc G hρ').2
  rw [tmG, map_tmY, EndEmb.map_rst, EndEmb.map_ran, h1, h.ran_gfnM G hρ']
  exact congrArg₂ (fun a b => tmY (rst (h.gfnM G ρ) a) (G.chkEmb Y) b) (h.genEmb_chk G n)
    (h.genEmb_chk G t)

end FinSys

end Woodin2019
