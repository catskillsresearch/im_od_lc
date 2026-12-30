module

public import Woodin2019.Section1.InftyBorelProductForcing
public import Woodin2019.Section1.InftyBorelSymmetricValues
public import Woodin2019.Section1.InftyBorelReflection
public import Woodin2019.Section1.InftyBorelTransfer

/-!
# Definable sets of reals over strongly closed inner models (Section 1.6)

Let `N` be a strongly `(∼_∞)`-closed inner model, and let `V` be countable.

* `ran_gfn'`: the generic function lists `ω^ω`.
* `hasC_of_forces`: a set of reals `{x | Θ(x, ω^ω, a)}` has a code in `N` if `a ∈ N` and `Θ` is
  absolute for end embeddings. A real `x` belongs to the set if and only if some condition of
  `P_∞^N` that forces `Θ(G(0), ω^ω, a)` contains a point with the coordinate `x` at `0`.
* `lvS`, `exists_lvS`: the sets `N(Y) ∩ V_Θ` as an absolute term.
* `hasC_of_truth`: a set of reals of `N(ω^ω)` has a code in `N` if it is definable in the structure
  `(N(ω^ω), N, ∈)` with parameters in `N`.
* `exists_code_of_adjCls`: all sets of reals of `N(ω^ω)` have a code in `N(ω^ω)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {N : V → Prop}

theorem ran_gfn' {Y : V} (G : Generic (collN Y)) (hY : ∃ y, y ∈ Y) :
    ran (gfn G) = G.chkEmb Y := by
  have h := gfn_isFunc G hY
  refine SetModel.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · obtain ⟨i, hi⟩ := mem_ran.1 hy
    have h1 : i ∈ (omega : G.Ext) := h.dom_eq ▸ mem_dom.2 ⟨y, hi⟩
    rw [(h.opair_mem_iff h1).1 hi]; exact h.app_mem h1
  · obtain ⟨i, hi, rfl⟩ := gfn_surj G hY hy
    exact mem_ran.2 ⟨i, h.opair_app_mem hi⟩

/-- The value of a formula at the first value of the generic function. -/
theorem FinSys.realize_fst {P R E S A Y : V} {gF : ∀ B : ZModel.{u}, B → B → B}
    (h : FinSys N Y P R E S A gF) [IsZFC (classSub N)]
    {Θ : ∀ B : ZModel.{u}, B → B → B → Prop} {φ : L.BoundedFormula Empty 3}
    (hφ : ∀ (B : ZModel.{u}) (c : Fin 3 → B), Θ B (app (gF B (c 0) (c 1)) ∅)
      (ran (gF B (c 0) (c 1))) (c 2) ↔ φ.Realize Empty.elim c)
    (habs : ∀ (B C : ZModel.{u}) (e : EndEmb B C) (x y z : B),
      Θ C (e x) (e y) (e z) ↔ Θ B x y z) (a : classSub N) (G : Generic (collN Y)) {s : V}
    (hs : s ∈ G) (h0 : ∅ ∈ dom s) :
    Θ ⟨V⟩ (app s ∅) Y a ↔ ∃ p, p ∈ h.gen G ∧ Forces h.notion.P h.notion.R φ p
      ![genN h.notion.P, chk ⟨S, h.mem_S⟩, chk a] := by
  rw [← (h.gen G).realize_iff φ ![genN h.notion.P, chk ⟨S, h.mem_S⟩, chk a] ]
  refine Iff.trans ?_ (hφ ⟨(h.gen G).Ext⟩
    fun i => (h.gen G).val ((![genN h.notion.P, chk ⟨S, h.mem_S⟩, chk a] : Fin 3 → _) i))
  change _ ↔ Θ ⟨(h.gen G).Ext⟩ (app (h.fn G) ∅) (ran (h.fn G)) ((h.gen G).chkEmb a)
  rw [← habs ⟨(h.gen G).Ext⟩ ⟨G.Ext⟩ (h.genEmb G), (h.genEmb G).map_app, (h.genEmb G).map_ran,
    h.genEmb_fn, h.genEmb_chk, (h.genEmb G).map_empty, ran_gfn' G h.ne]
  have h1 := app_gfn G h.ne hs h0
  rw [G.chkEmb.map_empty] at h1
  rw [h1]
  exact (habs ⟨V⟩ ⟨G.Ext⟩ G.chkEmb _ _ _).symm

/-- **Codes for definable sets of reals.** Let `N` be strongly `(∼_∞)`-closed, let `a ∈ N`, and let
`Θ` be a property that is absolute for end embeddings. Then the set of the reals `x` with
`Θ(x, ω^ω, a)` has a code in `N`. -/
theorem hasC_of_forces [Countable V] (hN : IsInnerModel N) (hs : IsStrongSimClosed N)
    {Θ : ∀ B : ZModel.{u}, B → B → B → Prop}
    (hΘ : UP fun B (c : Fin 3 → B) => Θ B (c 0) (c 1) (c 2))
    (habs : ∀ (B C : ZModel.{u}) (e : EndEmb B C) (x y z : B),
      Θ C (e x) (e y) (e z) ↔ Θ B x y z) {a B : V} (ha : N a)
    (hB : ∀ x, x ∈ B ↔ x ∈ Rl V ∧ Θ ⟨V⟩ x (Rl V) a) : HasC N B := by
  have := hN.zfc
  obtain ⟨S, A, h⟩ := exists_finSys hN hs
  obtain ⟨φ, hφ⟩ : UP fun B (c : Fin 3 → B) => Θ B (app (gfT B (c 0) (c 1)) ∅)
      (ran (gfT B (c 0) (c 1))) (c 2) := by
    have h1 : UT fun B (c : Fin 3 → B) => gfT B (c 0) (c 1) :=
      ut_gfT.subst (t := ![fun _ c => c 0, fun _ c => c 1]) fun i => by
        fin_cases i <;> [exact .var 0; exact .var 1]
    refine hΘ.subst (t := ![fun B c => app (gfT B (c 0) (c 1)) ∅,
      fun B c => ran (gfT B (c 0) (c 1)), fun _ c => c 2]) fun i => ?_
    fin_cases i
    · exact (by prove_up : UT fun B (c : Fin 3 → B) => app (gfT B (c 0) (c 1)) ∅)
    · exact (by prove_up : UT fun B (c : Fin 3 → B) => ran (gfT B (c 0) (c 1)))
    · exact .var 2
  let a' : classSub N := ⟨a, ha⟩
  let v : Fin 3 → classSub N := ![genN h.notion.P, chk ⟨S, h.mem_S⟩, chk a']
  have key := fun (G : Generic (collN (Rl V))) (s : V) (hs : s ∈ G) (h0 : ∅ ∈ dom s) =>
    h.realize_fst hφ habs a' G hs h0
  -- the conditions that force the property
  obtain ⟨D, hDN, hD⟩ : ∃ D : V, N D ∧ ∀ p : classSub N, (p : V) ∈ D ↔
      Forces h.notion.P h.notion.R φ p v := by
    refine ⟨(sep h.notion.P fun p => Forces h.notion.P h.notion.R φ p v : classSub N),
      Subtype.property _, fun p => ?_⟩
    rw [coe_mem_coe, mem_sep (DP.forces φ (.const _) (.const _) (.var 0)
      (v := fun i _ => v i) fun i => .const _)]
    exact and_iff_right_of_imp fun h1 => h1.mem
  have hDP : ∀ p, p ∈ D → N p ∧ p ∈ pfP N := fun p hp => by
    have h1 := hN.trans _ _ hDN hp
    exact ⟨h1, coe_mem_coe.2 ((hD ⟨p, h1⟩).1 hp).mem⟩
  obtain ⟨w, hwN, hwB, hw⟩ := ib_exists_sup hN hDN fun p hp => (mem_pfP hN).1 (hDP p hp).2 |>.1
  have hR := zrR_mem (V := V)
  -- the projection
  have hmain : ∀ x, x ∈ Rl V → (Θ ⟨V⟩ x (Rl V) a ↔ ∃ z, z ∈ Rl V ∧ rwR z ∅ = x ∧ z ∈ bSet w) :=
      fun x hx => by
    constructor
    · intro hΘx
      have hs₀ : snoc ∅ x ∈ FinSeq (Rl V) := snoc_mem_FinSeq (empty_mem_FinSeq _) hx
      have hd₀ : (∅ : V) ∈ dom (snoc ∅ x) := by
        rw [dom_snoc (empty_mem_FinSeq _) hx, dom_empty]; exact mem_succ.2 (.inr rfl)
      have hx₀ : app (snoc ∅ x) ∅ = x := by
        have h1 := app_snoc_last (mem_FinSeq_dom (empty_mem_FinSeq (Rl V))).2 hx
        rwa [dom_empty] at h1
      obtain ⟨G, hG⟩ := exists_generic (collN (Rl V)) (p := snoc ∅ x) hs₀
      obtain ⟨p, ⟨s, hs, hps⟩, hp⟩ := (key G _ hG hd₀).1 (by rw [hx₀]; exact hΘx)
      obtain ⟨r, hr, h1, h2⟩ := coll_dir G hG hs
      have hrY := coll_mem G hr
      obtain ⟨z, hz, hzr⟩ := exists_exd hrY
      refine ⟨z, hz, ?_, (hw z).2 ⟨p, (hD p).2 hp, mem_aS'.1
        ((mem_eP'.1 hps).2 z hz (hzr.mono (coll_mem G hs) hrY h2))⟩⟩
      rw [(hzr.mono hs₀ hrY h1) ∅ hd₀, hx₀]
    · rintro ⟨z, hz, rfl, hzw⟩
      obtain ⟨p, hp, h1⟩ := (hw z).1 hzw
      obtain ⟨hpN, hpP⟩ := hDP p hp
      obtain ⟨-, -, k, hk, hdep⟩ := (mem_pfP hN).1 hpP
      have hk' := succ_mem_omega hk
      obtain ⟨h2, h3, h4⟩ := sect_mem_FinSeq hk' hz
      have h0 : (∅ : V) ∈ dom (sect (succ k) z) := by
        rw [h3]; exact empty_mem_succ hk
      obtain ⟨G, hG⟩ := exists_generic (collN (Rl V)) (p := sect (succ k) z) h2
      have h5 : opair p (sect (succ k) z) ∈ eP (pfP N) (Rl V) :=
        mem_eP'.2 ⟨⟨hpP, h2⟩, fun z' hz' hzz => ((hdep.mono fun i hi => mem_succ.2 (.inl hi)).iff
          hz hz' fun i hi => h4.eq hzz i (by rw [h3]; exact hi)).1 (mem_aS'.2 h1)⟩
      have h6 := (key G _ hG h0).2 ⟨⟨p, hpN⟩, ⟨_, hG, h5⟩, (hD ⟨p, hpN⟩).1 hp⟩
      rwa [← h4 ∅ h0] at h6
  refine HasC.proj hN hs (Φ := fun _ v w => rwR (vj1 v) ∅ = vj0 v ∧ TrC (atR (vj1 v)) w)
    (by prove_up) hwN (fun B C e x z => ?_) fun x => ?_
  · rw [← map_vj1, ← map_vj0, ← e.map_empty, ← map_rwR, e.eq_iff, ← map_atR, trC_emb]
  · rw [hB]
    refine and_congr_right fun hx => (hmain x hx).trans (exists_congr fun z =>
      and_congr_right fun hz => ?_)
    rw [vj0_vjn hx hz, vj1_vjn hx hz, mem_bSet_iff hz]

/-! ### Sets that are definable in `(N(ω^ω), N, ∈)` -/

/-- The set of the elements of `L_β(a, Y)` with rank below `Θ`. -/
noncomputable def lvS (Y a β Θ : V) : V := sep (Lv (opair a Y) β) fun y => rk y ∈ Θ

theorem map_lvS {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)
    (Y a β Θ : W) : e (lvS Y a β Θ) = lvS (e Y) (e a) (e β) (e Θ) := by
  rw [lvS, e.map_sep (P' := fun y => rk y ∈ e Θ) fun y _ => by rw [← e.map_rk, e.mem_iff],
    e.map_Lv, e.map_opair]; rfl

@[defnu] theorem UT.lvS {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g)
    (hh : UT h) (hk : UT k) : UT fun A c => lvS (f A c) (g A c) (h A c) (k A c) := by
  unfold Woodin2019.lvS; prove_up

/-- The set `N(Y) ∩ V_Θ` is a set of elements of a level of `L(a, Y)` for some `a ∈ N`. -/
theorem exists_lvS (hN : IsInnerModel N) (Y : V) {Θ : V} (hΘ : IsOrd Θ) :
    ∃ a β, N a ∧ IsOrd β ∧ sep (Vs Θ) (adjCls N Y) = lvS Y a β Θ := by
  have hNd' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  have hM : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => adjCls N Y (f c) :=
    fun hf => DP.ib_adjCls hN (.const Y) hf
  obtain ⟨b, hb⟩ := exists_collection (F := fun y α => adjCls N Y y →
    IsOrd α ∧ InL (opair (sep (Vs α) N) Y) y) (Vs Θ) (fun y _ => by
      by_cases h : adjCls N Y y
      · obtain ⟨α, hα, h⟩ := h; exact ⟨α, fun _ => ⟨hα, h⟩⟩
      · exact ⟨∅, fun h' => (h h').elim⟩) (by prove_def)
  have hα : IsOrd (sUnion (sep b IsOrd)) := isOrd_sUnion fun α hα => ((mem_sep).1 hα).2
  obtain ⟨β, hβ, h1⟩ := InL.exists_bound (X := opair (sep (Vs (sUnion (sep b IsOrd))) N) Y) (Vs Θ)
  refine ⟨_, β, hN.Vs_mem hα, hβ, SetModel.ext fun y => ?_⟩
  rw [mem_sep (hM (.var 0)), lvS, mem_sep, mem_Vs hΘ]
  constructor
  · rintro ⟨h2, h3⟩
    obtain ⟨α, h4, h5⟩ := hb y ((mem_Vs hΘ).2 h2)
    obtain ⟨h6, h7⟩ := h5 h3
    exact ⟨h1 y ((mem_Vs hΘ).2 h2) (ib_inL_mono hN h6 hα
      (fun z hz => mem_sUnion.2 ⟨α, (mem_sep).2 ⟨h4, h6⟩, hz⟩) h7), h2⟩
  · rintro ⟨h2, h3⟩
    exact ⟨h3, _, hα, β, hβ, h2⟩

theorem map_lsti {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) : ∀ (i : ℕ) (p : W), e (lsti i p) = lsti i (e p)
  | 0, p => by rw [lsti, lsti, e.map_pfst]
  | i + 1, p => by rw [lsti, lsti, map_lsti e i, e.map_psnd]

/-- **Codes for the sets that are definable in `(N(ω^ω), N, ∈)`.** Let `N` be strongly
`(∼_∞)`-closed, and let the set of reals `A` be the only element of `N(ω^ω)` with a property that a
formula with parameters in `N` expresses in the structure `(N(ω^ω), N, ∈)`. Then `A` has a code in
`N`. By reflection, the property is expressed in a structure `(m, b, ∈)` with `b ∈ N`, where `m` is
given by an absolute term with the parameter `ω^ω` and parameters in `N`. -/
theorem hasC_of_truth [Countable V] (hN : IsInnerModel N) (hs : IsStrongSimClosed N) {A : V}
    (hA : A ⊆ Rl V) (hM : adjCls N (Rl V) A) (φ : PForm (n + 1)) {c : Fin n → V}
    (hc : ∀ i, N (c i))
    (h : ∀ y, adjCls N (Rl V) y → (φ.Truth N (adjCls N (Rl V)) (Fin.snoc c y) ↔ y = A)) :
    HasC N A := by
  have hzf := hN.zfc
  have hMd : DP fun c : Fin 1 → V => adjCls N (Rl V) (c 0) := DP.ib_adjCls hN (.const _) (.var 0)
  obtain ⟨α₀, hα₀, h1⟩ := exists_Vs_bound (Fin.snoc c A : Fin (n + 1) → V)
  obtain ⟨Θ, hΘ, h2, h3⟩ := exists_truth_reflecting hN.definable hMd φ hα₀
  obtain ⟨a, β, ha, hβ, h4⟩ := exists_lvS hN (Rl V) hΘ.1
  have hmV : ∀ i, (Fin.snoc c A : Fin (n + 1) → V) i ∈ Vs Θ := fun i =>
    Vs_mono hα₀ hΘ.1 (hΘ.1.1 _ h2) _ (h1 i)
  have hmem : ∀ y, y ∈ sep (Vs Θ) (adjCls N (Rl V)) ↔ y ∈ Vs Θ ∧ adjCls N (Rl V) y :=
    fun y => mem_sep hMd
  -- the parameters
  obtain ⟨p, hp⟩ := exists_lsti fun i => (⟨c i, hc i⟩ : classSub N)
  have hp' : ∀ i : Fin n, lsti (i : ℕ) (p : V) = c i := fun i => by
    have := congrArg hN.emb (hp i)
    rwa [map_lsti] at this
  have hNq : N (opair (opair a β) (opair (opair Θ (sep (Vs Θ) N)) (p : V))) :=
    hN.opair (hN.opair ha (hN.ord _ hβ)) (hN.opair (hN.opair (hN.ord _ hΘ.1) (hN.Vs_mem hΘ.1))
      p.property)
  refine hasC_of_forces hN hs (Θ := fun _ x Y q =>
    ∀ y, y ∈ lvS Y (pfst (pfst q)) (psnd (pfst q)) (pfst (pfst (psnd q))) →
      φ.Truth (· ∈ psnd (pfst (psnd q)))
        (· ∈ lvS Y (pfst (pfst q)) (psnd (pfst q)) (pfst (pfst (psnd q))))
        (Fin.snoc (fun i : Fin n => lsti (i : ℕ) (psnd (psnd q))) y) → x ∈ y)
      ?_ (fun B C e x Y q => ?_) hNq fun x => ?_
  · refine UP.all (P := fun _ c y => y ∈ lvS (c 1) (pfst (pfst (c 2))) (psnd (pfst (c 2)))
      (pfst (pfst (psnd (c 2)))) → φ.Truth (· ∈ psnd (pfst (psnd (c 2))))
        (· ∈ lvS (c 1) (pfst (pfst (c 2))) (psnd (pfst (c 2))) (pfst (pfst (psnd (c 2)))))
        (Fin.snoc (fun i : Fin n => lsti (i : ℕ) (psnd (psnd (c 2)))) y) → c 0 ∈ y)
      (UP.imp (by prove_up) (UP.imp ?_ (by prove_up)))
    refine (UP.truthIn (m := 4) φ (p := fun _ d => psnd (pfst (psnd (d 2))))
      (q := fun _ d => lvS (d 1) (pfst (pfst (d 2))) (psnd (pfst (d 2)))
        (pfst (pfst (psnd (d 2)))))
      (w := Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin 4 → A) → A)
        (fun i _ d => lsti (i : ℕ) (psnd (psnd (d 2)))) fun _ d => d 3)
      (by prove_up) (by prove_up) fun i => ?_).congr fun B d => ?_
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using UT.var _
      · simpa using UT.lsti (i : ℕ) (by prove_up : UT fun A (d : Fin 4 → A) => psnd (psnd (d 2)))
    · refine iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp; rfl
  · rw [← e.map_pfst, ← e.map_psnd, ← e.map_pfst, ← e.map_psnd, ← e.map_pfst, ← e.map_pfst,
      ← e.map_psnd, ← e.map_psnd, ← map_lvS, e.forall_mem]
    refine forall_congr' fun y => imp_congr Iff.rfl (imp_congr ?_ e.mem_iff)
    rw [← truth_emb e]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · simp [map_lsti]
  · simp only [pfst_opair, psnd_opair, hp', ← h4]
    have hsn : ∀ y, y ∈ sep (Vs Θ) (adjCls N (Rl V)) →
        (φ.Truth (· ∈ sep (Vs Θ) N) (· ∈ sep (Vs Θ) (adjCls N (Rl V))) (Fin.snoc c y) ↔ y = A) :=
        fun y hy => by
      refine (h3 _ fun i => ?_).trans (h y ((hmem y).1 hy).2)
      refine Fin.lastCases (by simpa using hy) (fun i => ?_) i
      have h5 := hmV i.castSucc
      rw [Fin.snoc_castSucc] at h5 ⊢
      exact (hmem _).2 ⟨h5, adjCls_of_mem hN (hc i)⟩
    have hAm : A ∈ sep (Vs Θ) (adjCls N (Rl V)) :=
      (hmem A).2 ⟨by simpa using hmV (Fin.last n), hM⟩
    constructor
    · exact fun hx => ⟨hA x hx, fun y hy h5 => (hsn y hy).1 h5 ▸ hx⟩
    · exact fun ⟨_, h5⟩ => h5 A hAm ((hsn A hAm).2 rfl)

/-! ### Codes in `N(ω^ω)` -/

theorem map_sect {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (k x : W) : e (sect k x) = sect (e k) (e x) := by
  rw [sect, e.map_lam (F' := fun i => lam omega fun n => app (e x) (pr i n))]
  · rfl
  · intro i _
    rw [e.map_lam (F' := fun n => app (e x) (pr (e i) n)), e.map_omega]
    intro m _
    rw [e.map_app, e.map_pr]

@[defnu] protected theorem UT.sect {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) : UT fun A c => sect (f A c) (g A c) := by unfold Woodin2019.sect; prove_up

/-- **Codes for the sets of reals of `N(ω^ω)`.** Let `N` be strongly `(∼_∞)`-closed. Every set of
reals `A ∈ N(ω^ω)` is the value of a term `t ∈ N` at finitely many reals. These reals are rows of
one real `r`, and the set of the pairs `(r', x)` such that `x` belongs to the value of `t` at the
rows of `r'` has a code `w ∈ N`. The section of `A_w` at `r` is `A`, and it has a code that is given
by `r` and `w`. -/
theorem exists_code_of_adjCls [Countable V] (hN : IsInnerModel N) (hs : IsStrongSimClosed N)
    {A : V} (hA : A ⊆ Rl V) (hM : adjCls N (Rl V) A) :
    ∃ w, adjCls N (Rl V) w ∧ IsBC w ∧ A = bSet w := by
  obtain ⟨a, ha, hat⟩ := exists_tmY hN (fun y hy z hz => .inr (by
    obtain ⟨i, m, hi, hm, rfl⟩ := mem_prod.1 ((mem_Rl.1 hy).1 z hz)
    exact hN.opair (hN.trans _ _ hN.omega hi) (hN.trans _ _ hN.omega hm))) hM
  obtain ⟨s, hs', rfl⟩ := exists_ran_eq ha
  obtain ⟨r, hr, hsr⟩ := exists_exd hs'
  have hk := (mem_FinSeq_dom hs').1
  obtain ⟨h1, h2, h3⟩ := sect_mem_FinSeq hk hr
  obtain ⟨t, ht, hAt⟩ := hat _ h1 fun y hy => by
    obtain ⟨i, hi⟩ := mem_ran.1 hy
    exact mem_ran.2 ⟨i, hsr.subset_sect hs' (Subset.refl _) _ hi⟩
  obtain ⟨w, hwN, hwB, hw⟩ : HasC N (sep (Rl V) fun v =>
      vj1 v ∈ tmY (sect (dom s) (vj0 v)) (Rl V) t) :=
    hasC_of_forces hN hs
      (Θ := fun _ v Y q => vj1 v ∈ tmY (sect (pfst q) (vj0 v)) Y (psnd q)) (by prove_up)
        (fun B C e x y z => by
          rw [← e.map_pfst, ← e.map_psnd, ← map_vj0, ← map_vj1, ← map_sect, ← map_tmY, e.mem_iff])
        (hN.opair (hN.trans _ _ hN.omega hk) ht) fun v => by
          rw [mem_sep, pfst_opair, psnd_opair]
  refine ⟨scC r w, ?_, isBC_scC hwB, SetModel.ext fun x => ?_⟩
  · have h4 := adjCls.ib_apply (N := N) (Y := Rl V) (f := fun _ p => scC (pfst p) (psnd p))
      (fun B C e p => by rw [map_scC, e.map_pfst, e.map_psnd])
      (adjCls.ib_opair hN ((adjCls_self N (Rl V)).mem hr) (adjCls_of_mem hN hwN))
    simpa using h4
  · constructor
    · intro hx
      have hx' := hA x hx
      rw [mem_scC hwB hr hx', hw, mem_sep, vj0_vjn hr hx', vj1_vjn hr hx', ← hAt]
      exact ⟨vjn_mem hr hx', hx⟩
    · intro hx
      have hx' : x ∈ Rl V := ((mem_sep).1 hx).1
      rw [mem_scC hwB hr hx', hw, mem_sep, vj0_vjn hr hx', vj1_vjn hr hx', ← hAt] at hx
      exact hx.2

/-! ### Uncountable models -/

theorem UP.ib_adjCls (θ : L.BoundedFormula Empty 2) {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => adjCls (inCls θ A (f A c)) (g A c) (h A c) := by
  unfold Woodin2019.adjCls; prove_up

/-- The theorem `hasC_of_truth` for all models of ZF. -/
theorem hasC_of_truth' (hN : IsInnerModel N) (hs : IsStrongSimClosed N) {A : V}
    (hA : A ⊆ Rl V) (hM : adjCls N (Rl V) A) (φ : PForm (n + 1)) {c : Fin n → V}
    (hc : ∀ i, N (c i))
    (h : ∀ y, adjCls N (Rl V) y → (φ.Truth N (adjCls N (Rl V)) (Fin.snoc c y) ↔ y = A)) :
    HasC N A := by
  obtain ⟨θ, p, hθ⟩ := exists_inCls hN.definable
  obtain rfl : N = inCls θ ⟨V⟩ p := funext fun x => propext (hθ x)
  obtain ⟨S, _, _, _, e, d, hd⟩ := ib_exists_countable (Fin.append ![p, A] c)
  obtain ⟨p, A, c, rfl, rfl, rfl⟩ : ∃ (p' A' : S) (c' : Fin n → S), p = e p' ∧ A = e A' ∧
      c = fun i => e (c' i) := by
    refine ⟨d (Fin.castAdd n 0), d (Fin.castAdd n 1), fun i => d (Fin.natAdd 2 i), ?_, ?_, ?_⟩
    · rw [hd, Fin.append_left]; rfl
    · rw [hd, Fin.append_left]; rfl
    · funext i; rw [hd, Fin.append_right]
  have h1 := isInnerModel_inCls e hN
  have h2 := ((UP.isStrongSimClosed θ).map_iff e ![p]).1 hs
  have h3 := (UP.map_iff (P := fun A (c : Fin 1 → A) => c 0 ⊆ Rl A) (by prove_up) e ![A]).1 hA
  have h4 := (UP.map_iff (P := fun A (c : Fin 2 → A) => adjCls (inCls θ A (c 0)) (Rl A) (c 1))
    (UP.ib_adjCls θ (.var 0) (by prove_up) (.var 1)) e ![p, A]).1 hM
  have h5 : ∀ i, inCls θ ⟨S⟩ p (c i) := fun i =>
    (UP.map_iff (P := fun A (c : Fin 2 → A) => inCls θ A (c 0) (c 1)) (by prove_up) e
      ![p, c i]).1 (hc i)
  have h6 : UP.{u} fun B (d : Fin (2 + n) → B) =>
      ∀ y, adjCls (inCls θ B (d (Fin.castAdd n 0))) (Rl B) y →
        (φ.Truth (inCls θ B (d (Fin.castAdd n 0)))
          (adjCls (inCls θ B (d (Fin.castAdd n 0))) (Rl B))
          (Fin.snoc (fun i => d (Fin.natAdd 2 i)) y) ↔ y = d (Fin.castAdd n 1)) := by
    refine UP.all (P := fun B (d : Fin (2 + n) → B) y =>
      adjCls (inCls θ B (d (Fin.castAdd n 0))) (Rl B) y →
        (φ.Truth (inCls θ B (d (Fin.castAdd n 0)))
          (adjCls (inCls θ B (d (Fin.castAdd n 0))) (Rl B))
          (Fin.snoc (fun i => d (Fin.natAdd 2 i)) y) ↔ y = d (Fin.castAdd n 1)))
      (UP.imp (UP.ib_adjCls θ (by prove_up) (by prove_up) (by prove_up)) (UP.iff ?_ (by prove_up)))
    refine (UP.truth (N := fun A p x => inCls θ A p x)
      (M := fun A p x => adjCls (inCls θ A p) (Rl A) x) (by prove_up)
      (UP.ib_adjCls θ (.var 0) (by prove_up) (.var 1)) φ
      (p := fun _ d => Fin.init d (Fin.castAdd n 0)) (q := fun _ d => Fin.init d (Fin.castAdd n 0))
      (w := Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin (2 + n + 1) → A) → A)
        (fun i _ d => Fin.init d (Fin.natAdd 2 i)) fun _ d => d (Fin.last _))
      (by prove_up) (by prove_up) fun i => ?_).congr fun B d => ?_
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using UT.var _
      · simpa using (UT.var _).comp_init
    · refine iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  have h7 := (h6.map_iff e (Fin.append ![p, A] c)).1 (by
    simp only [Fin.append_left, Fin.append_right]; exact h)
  simp only [Fin.append_left, Fin.append_right] at h7
  have h8 := hasC_of_truth h1 h2 h3 h4 φ h5 h7
  exact (UP.map_iff (P := fun A (c : Fin 2 → A) => HasC (inCls θ A (c 0)) (c 1))
    (by unfold Woodin2019.HasC; prove_up) e ![p, A]).2 h8

/-- The theorem `exists_code_of_adjCls` for all models of ZF. -/
theorem exists_code_of_adjCls' (hN : IsInnerModel N) (hs : IsStrongSimClosed N)
    {A : V} (hA : A ⊆ Rl V) (hM : adjCls N (Rl V) A) :
    ∃ w, adjCls N (Rl V) w ∧ IsBC w ∧ A = bSet w := by
  obtain ⟨θ, p, hθ⟩ := exists_inCls hN.definable
  obtain rfl : N = inCls θ ⟨V⟩ p := funext fun x => propext (hθ x)
  obtain ⟨S, _, _, _, e, d, hd⟩ := ib_exists_countable ![p, A]
  obtain ⟨p, A, rfl, rfl⟩ : ∃ (p' A' : S), p = e p' ∧ A = e A' :=
    ⟨d 0, d 1, (hd 0).symm, (hd 1).symm⟩
  have h1 := isInnerModel_inCls e hN
  have h2 := ((UP.isStrongSimClosed θ).map_iff e ![p]).1 hs
  have h3 := (UP.map_iff (P := fun A (c : Fin 1 → A) => c 0 ⊆ Rl A) (by prove_up) e ![A]).1 hA
  have hMu : ∀ {m : ℕ} {f g : ∀ A : ZModel.{u}, (Fin m → A) → A}, UT f → UT g →
      UP fun A c => adjCls (inCls θ A (f A c)) (Rl A) (g A c) :=
    fun hf hg => UP.ib_adjCls θ hf (by prove_up) hg
  have h4 := (UP.map_iff (P := fun A (c : Fin 2 → A) => adjCls (inCls θ A (c 0)) (Rl A) (c 1))
    (hMu (.var 0) (.var 1)) e ![p, A]).1 hM
  exact (UP.map_iff (P := fun A (c : Fin 2 → A) => ∃ w, adjCls (inCls θ A (c 0)) (Rl A) w ∧
    IsBC w ∧ c 1 = bSet w) (UP.ex (UP.and (hMu (by prove_up) (by prove_up)) (by prove_up)))
      e ![p, A]).2 (exists_code_of_adjCls h1 h2 h3 h4)

end Woodin2019
