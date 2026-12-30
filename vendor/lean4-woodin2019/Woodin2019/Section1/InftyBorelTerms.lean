module

public import Woodin2019.Section1.InftyBorelRealExtensions
public import SetModel.Determinacy.HullsInV

/-!
# Codes for the elements of `N(Y)` (Section 1.6)

Let `N` be an inner model and `Y` a set. Every element of `N(Y)` is constructed from finitely many
elements of `Y`, from `Y` and from an element of `N` that describes the construction.

* `tmY y Y t`: the value of the code `t`, for a sequence `y` of elements of `Y`.
* `map_tmY`, `DT.tmY`, `UT.tmY`: the value is absolute and definable.
* `exists_tmY`: every element of `N(Y)` is the value of a code in `N`, for every finite sequence `y`
  that lists a certain finite subset of `Y`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {y Y t a β c s h : V}

/-- The subset of `L_β(a, Y)` that the formula `c` defines with the parameters `h(s(i))`. -/
noncomputable def tmDef (Y a β c s h : V) : V :=
  sep (Lv (opair a Y) β) fun x =>
    snoc (lam (dom s) fun i => app h (app s i)) x ∈ Sat (Lv (opair a Y) β) c

open Classical in
/-- One step of the evaluation of a code, from the values on the transitive closure. -/
noncomputable def tmStep (y Y t h : V) : V :=
  if pfst t = ∅ then psnd t else if pfst t = num 1 then app y (psnd t) else if pfst t = num 2 then Y
  else if pfst t = num 3 then upair (app h (pfst (psnd t))) (app h (psnd (psnd t)))
  else tmDef Y (pfst (pfst (psnd t))) (psnd (pfst (psnd t))) (pfst (psnd (psnd t)))
    (psnd (psnd (psnd t))) h

/-- The value of the code `t`, for the set `Y` and the sequence `y` of elements of `Y`. The codes
with the first component `0, 1, 2, 3, 4` stand for a given set, the element `y(i)`, the set `Y`, a
pair of values, and a subset of a level `L_β(a, Y)` that is definable from values. -/
noncomputable def tmY (y Y t : V) : V := recT (tmStep y Y) t

section Def

variable {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V}

@[defn] protected theorem DT.tmDef (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄)
    (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => tmDef (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by
  unfold Woodin2019.tmDef; prove_def

open Classical in
@[defn] protected theorem DT.tmStep (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => tmStep (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold Woodin2019.tmStep; prove_def

@[defn] protected theorem DT.tmY (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DT fun c => tmY (f₁ c) (f₂ c) (f₃ c) := by unfold Woodin2019.tmY; prove_def

end Def

section Uniform

variable {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.tmDef (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) (h₆ : UT f₆) :
    UT fun A c => tmDef (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  unfold Woodin2019.tmDef; prove_up

open Classical in
@[defnu] protected theorem UT.tmStep (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => tmStep (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold Woodin2019.tmStep; prove_up

@[defnu] protected theorem UT.tmY (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UT fun A c => tmY (f₁ A c) (f₂ A c) (f₃ A c) := by unfold Woodin2019.tmY; prove_up

end Uniform

theorem map_tmDef {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (Y a β c s h : W) :
    e (tmDef Y a β c s h) = tmDef (e Y) (e a) (e β) (e c) (e s) (e h) := by
  have h1 : e (Lv (opair a Y) β) = Lv (opair (e a) (e Y)) (e β) := by
    rw [e.map_Lv, e.map_opair]
  have h2 : e (lam (dom s) fun i => app h (app s i)) =
      lam (dom (e s)) fun i => app (e h) (app (e s) i) := by
    rw [e.map_lam (F' := fun i => app (e h) (app (e s) i)) fun w _ => by simp, e.map_dom]
  rw [tmDef, e.map_sep (P' := fun x => snoc (lam (dom (e s)) fun i => app (e h) (app (e s) i)) x ∈
    Sat (Lv (opair (e a) (e Y)) (e β)) (e c)) fun x _ => ?_, h1]
  · rfl
  · rw [← h2, ← h1, ← e.map_snoc, ← e.map_Sat, e.mem_iff]

open Classical in
theorem map_tmY {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (y Y t : W) : e (tmY y Y t) = tmY (e y) (e Y) (e t) := by
  refine e.map_recT (fun x g => ?_) t
  have h : ∀ {a b : W} {b' : U}, e b = b' → (a = b ↔ e a = b') := fun h => by rw [← h, e.eq_iff]
  unfold tmStep
  rw [apply_ite e, apply_ite e, apply_ite e, apply_ite e, map_tmDef]
  simp only [e.map_app, e.map_upair, e.map_pfst, e.map_psnd, h (e.map_empty), h (e.map_num _)]

/-! ### The values -/

theorem tmY_eq (y Y t : V) : tmY y Y t = tmStep y Y t (lam (tc t) (tmY y Y)) := by
  rw [tmY, recT_eq]; rfl

@[simp] theorem tmY_base (x : V) : tmY y Y (opair ∅ x) = x := by
  rw [tmY_eq, tmStep, pfst_opair, ite_eq_left rfl, psnd_opair]

theorem ib_num_ne_empty (i : ℕ) : (num (i + 1) : V) ≠ ∅ := succ_ne_empty _

@[simp] theorem tmY_var (i : V) : tmY y Y (opair (num 1) i) = app y i := by
  rw [tmY_eq, tmStep, pfst_opair, ite_eq_right (ib_num_ne_empty 0), ite_eq_left rfl, psnd_opair]

@[simp] theorem tmY_set (x : V) : tmY y Y (opair (num 2) x) = Y := by
  rw [tmY_eq, tmStep, pfst_opair, ite_eq_right (ib_num_ne_empty 1),
    ite_eq_right (num_ne (by decide)), ite_eq_left rfl]

@[simp] theorem tmY_pair (s t : V) :
    tmY y Y (opair (num 3) (opair s t)) = upair (tmY y Y s) (tmY y Y t) := by
  have h1 : opair s t ∈ tc (opair (num 3) (opair s t)) := mem_tc_opair
  have h2 : s ∈ tc (opair (num 3) (opair s t)) :=
    isTrans_tc _ _ (isTrans_tc _ _ h1 (upair s s) (by simp [opair])) _ (by simp)
  have h3 : t ∈ tc (opair (num 3) (opair s t)) :=
    isTrans_tc _ _ (isTrans_tc _ _ h1 (upair s t) (by simp [opair])) _ (by simp)
  rw [tmY_eq, tmStep, pfst_opair, ite_eq_right (ib_num_ne_empty 2),
    ite_eq_right (num_ne (by decide)), ite_eq_right (num_ne (by decide)), ite_eq_left rfl,
    psnd_opair, pfst_opair, psnd_opair, app_lam h2, app_lam h3]

theorem tmY_def {k : V} (hs : IsFn s k) :
    tmY y Y (opair (num 4) (opair (opair a β) (opair c s))) =
      sep (Lv (opair a Y) β) fun x =>
        snoc (lam k fun i => tmY y Y (app s i)) x ∈ Sat (Lv (opair a Y) β) c := by
  have h1 : s ∈ tc (opair (num 4) (opair (opair a β) (opair c s))) :=
    tc_mono mem_tc_opair s (tc_mono mem_tc_opair s mem_tc_opair)
  rw [tmY_eq, tmStep, pfst_opair, ite_eq_right (ib_num_ne_empty 3),
    ite_eq_right (num_ne (by decide)), ite_eq_right (num_ne (by decide)),
    ite_eq_right (num_ne (by decide)), psnd_opair, pfst_opair, pfst_opair, psnd_opair, psnd_opair,
    pfst_opair, psnd_opair, tmDef, hs.dom_eq]
  rw [lam_congr fun i hi => app_lam (tc_mono h1 _ (mem_tc_of_mem_dom hs hi))]

/-! ### Every element of `N(Y)` has a code -/

/-- The set `u` is the value of a code in `N`, for every finite sequence of elements of `Y` that
lists a certain finite subset of `Y`. -/
def HasTm (N : V → Prop) (Y u : V) : Prop :=
  ∃ a, a ∈ fins Y ∧ ∀ y, y ∈ FinSeq Y → a ⊆ ran y → ∃ t, N t ∧ u = tmY y Y t

section Codes

variable {N : V → Prop} {u v M : V}

theorem ib_num_mem (hN : IsInnerModel N) (i : ℕ) : N (num i) :=
  hN.trans _ _ hN.omega (num_mem_omega i)

theorem HasTm.of_mem (hN : IsInnerModel N) (hu : N u) : HasTm N Y u :=
  ⟨∅, empty_mem_fins Y, fun _ _ _ => ⟨opair ∅ u, hN.opair hN.empty hu, (tmY_base u).symm⟩⟩

theorem HasTm.self (hN : IsInnerModel N) : HasTm N Y Y :=
  ⟨∅, empty_mem_fins Y, fun _ _ _ =>
    ⟨opair (num 2) ∅, hN.opair (ib_num_mem hN 2) hN.empty, (tmY_set ∅).symm⟩⟩

theorem HasTm.var (hN : IsInnerModel N) (hu : u ∈ Y) : HasTm N Y u := by
  refine ⟨upair u u, singleton_mem_fins hu, fun y hy h => ?_⟩
  obtain ⟨i, hi⟩ := mem_ran.1 (h u (by simp))
  obtain ⟨hd, hf⟩ := mem_FinSeq_dom hy
  have hi' : i ∈ dom y := mem_dom.2 ⟨u, hi⟩
  exact ⟨opair (num 1) i, hN.opair (ib_num_mem hN 1)
    (hN.trans _ _ hN.omega (isOrd_omega.1 _ hd i hi')), by
      rw [tmY_var]; exact (hf.opair_mem_iff hi').1 hi⟩

theorem HasTm.upair (hN : IsInnerModel N) (hu : HasTm N Y u) (hv : HasTm N Y v) :
    HasTm N Y (upair u v) := by
  obtain ⟨a, ha, h1⟩ := hu
  obtain ⟨b, hb, h2⟩ := hv
  refine ⟨a ∪ b, union_mem_fins ha hb, fun y hy h => ?_⟩
  obtain ⟨s, hs, rfl⟩ := h1 y hy fun z hz => h z (mem_union.2 (.inl hz))
  obtain ⟨t, ht, rfl⟩ := h2 y hy fun z hz => h z (mem_union.2 (.inr hz))
  exact ⟨opair (num 3) (opair s t), hN.opair (ib_num_mem hN 3) (hN.opair hs ht),
    (tmY_pair s t).symm⟩

theorem DP.ib_hasTm (hN : IsInnerModel N) {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => HasTm N (f c) (g c) := by
  have hNd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  unfold HasTm; prove_def

/-- The finite sequences of sets with codes have codes. -/
theorem ib_exists_tmSeq (hN : IsInnerModel N) (hM : ∀ u, u ∈ M → HasTm N Y u)
    (hs : s ∈ FinSeq M) : ∃ a, a ∈ fins Y ∧ ∀ y, y ∈ FinSeq Y → a ⊆ ran y →
      ∃ T, N T ∧ IsFn T (dom s) ∧ ∀ i, i ∈ dom s → app s i = tmY y Y (app T i) := by
  have := hN.zfc
  have hNd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  refine (FinSeq_induction (Q := fun s => s ∈ FinSeq M ∧ ∃ a, a ∈ fins Y ∧
    ∀ y, y ∈ FinSeq Y → a ⊆ ran y → ∃ T, N T ∧ IsFn T (dom s) ∧
      ∀ i, i ∈ dom s → app s i = tmY y Y (app T i)) ?_ (fun s x hx ih => ?_) hs).2
  · refine ⟨empty_mem_FinSeq M, ∅, empty_mem_fins Y, fun y _ _ => ⟨∅, hN.empty, ?_, ?_⟩⟩
    · rw [dom_empty]
      exact ⟨fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩
    · rw [dom_empty]; exact fun i hi => (notMem_empty i hi).elim
  · obtain ⟨hs, a, ha, h1⟩ := ih
    obtain ⟨b, hb, h2⟩ := hM x hx
    obtain ⟨hd, hf⟩ := mem_FinSeq_dom hs
    refine ⟨snoc_mem_FinSeq hs hx, a ∪ b, union_mem_fins ha hb, fun y hy h => ?_⟩
    obtain ⟨T, hT, hTf, h3⟩ := h1 y hy fun z hz => h z (mem_union.2 (.inl hz))
    obtain ⟨t, ht, h4⟩ := h2 y hy fun z hz => h z (mem_union.2 (.inr hz))
    have hTf' : IsFunc T (dom s) (ran T ∪ upair t t) :=
      hTf.isFunc fun i hi => mem_union.2 (.inl (IsFunc.app_mem hTf hi))
    have htm : t ∈ ran T ∪ upair t t := mem_union.2 (.inr (by simp))
    refine ⟨snoc T t, ?_, ?_, fun i hi => ?_⟩
    · exact (hN.emb.map_snoc ⟨T, hT⟩ ⟨t, ht⟩) ▸ Subtype.property _
    · rw [dom_snoc hs hx]; exact (isFunc_snoc hTf' htm).isFn
    · rw [dom_snoc hs hx] at hi
      rcases mem_succ.1 hi with hi | rfl
      · rw [app_snoc_of_mem hf hx hi, app_snoc_of_mem hTf' htm hi, h3 i hi]
      · rw [app_snoc_last hf hx, app_snoc_last hTf' htm, h4]

theorem ib_isTrans_sep (hN : IsInnerModel N) {α : V} (hα : IsOrd α) : IsTrans (sep (Vs α) N) :=
  fun x hx z hz => by
    have h := (mem_sep hN.definable).1 hx
    exact (mem_sep hN.definable).2 ⟨isTrans_Vs hα x h.1 z hz, hN.trans _ _ h.2 hz⟩

/-- **Codes for the elements of `N(Y)`**, if the elements of the elements of `Y` belong to `Y` or to
`N`. -/
theorem exists_tmY (hN : IsInnerModel N) (hY : ∀ y, y ∈ Y → ∀ z, z ∈ y → z ∈ Y ∨ N z)
    (hu : adjCls N Y u) : HasTm N Y u := by
  have hNd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  have hTd : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DP fun c => HasTm N (f c) (g c) :=
    fun hf hg => DP.ib_hasTm hN hf hg
  obtain ⟨α, hα, β₀, hβ₀, hu⟩ := hu
  obtain ⟨a, ha⟩ : ∃ a, a = sep (Vs α) N := ⟨_, rfl⟩
  rw [← ha] at hu
  have haN : N a := ha ▸ hN.Vs_mem hα
  have hat : IsTrans a := ha ▸ ib_isTrans_sep hN hα
  have hA : HasTm N Y a := .of_mem hN haN
  have hY' : HasTm N Y Y := .self hN
  -- the transitive closure of the pair
  have hbase : ∀ z, z ∈ tc (upair (opair a Y) (opair a Y)) → HasTm N Y z := fun z hz => by
    let T : V := upair (opair a Y) (opair a Y) ∪ (opair a Y ∪ (upair a Y ∪
      (a ∪ sep (Y ∪ tc Y) fun z => z ∈ Y ∨ N z)))
    have hT : ∀ z, z ∈ T ↔ z = opair a Y ∨ (z = upair a a ∨ z = upair a Y) ∨ (z = a ∨ z = Y) ∨
        z ∈ a ∨ (z ∈ Y ∨ z ∈ tc Y) ∧ (z ∈ Y ∨ N z) := fun z => by
      have h1 : z ∈ (sep (Y ∪ tc Y) fun z => z ∈ Y ∨ N z) ↔ (z ∈ Y ∨ z ∈ tc Y) ∧ (z ∈ Y ∨ N z) :=
        (mem_sep).trans (and_congr mem_union Iff.rfl)
      simp only [T, mem_union, mem_upair, or_self, opair, h1]
    have h1 : z ∈ T := tc_subset (fun y hy w hw => ?_)
      (fun w hw => (hT w).2 (.inl (by simpa using hw))) z hz
    · rcases (hT z).1 h1 with rfl | (rfl | rfl) | (rfl | rfl) | h | ⟨-, h | h⟩
      · exact .upair hN (.upair hN hA hA) (.upair hN hA hY')
      · exact .upair hN hA hA
      · exact .upair hN hA hY'
      · exact hA
      · exact hY'
      · exact .of_mem hN (hN.trans _ _ haN h)
      · exact .var hN h
      · exact .of_mem hN h
    · rw [hT] at hy ⊢
      rcases hy with rfl | (rfl | rfl) | (rfl | rfl) | hy | ⟨h2, h3⟩
      · unfold opair at hw; rw [mem_upair] at hw; tauto
      · rw [mem_upair, or_self] at hw; tauto
      · rw [mem_upair] at hw; tauto
      · exact .inr (.inr (.inr (.inl hw)))
      · exact .inr (.inr (.inr (.inr ⟨.inl hw, .inl hw⟩)))
      · exact .inr (.inr (.inr (.inl (hat y hy w hw))))
      · refine .inr (.inr (.inr (.inr ⟨.inr ?_, ?_⟩)))
        · rcases h2 with h2 | h2
          · exact isTrans_tc Y y (subset_tc Y y h2) w hw
          · exact isTrans_tc Y y h2 w hw
        · rcases h3 with h3 | h3
          · exact hY y h3 w hw
          · exact .inr (hN.trans _ _ h3 hw)
  refine IsOrd.induction (P := fun β => ∀ z, z ∈ Lv (opair a Y) β → HasTm N Y z)
    (fun β hβ ih z hz => ?_) hβ₀ (by prove_def) u hu
  rcases mem_Lv.1 hz with hz | ⟨γ, hγ, hz⟩
  · exact hbase z hz
  · obtain ⟨hzM, c, hc, s, hs, h1⟩ := mem_PDef.1 hz
    obtain ⟨b, hb, h2⟩ := ib_exists_tmSeq hN (ih γ hγ) hs
    refine ⟨b, hb, fun y hy h => ?_⟩
    obtain ⟨S, hS, hSf, h3⟩ := h2 y hy h
    obtain ⟨hd, hf⟩ := mem_FinSeq_dom hs
    have hcN : N c := by
      have := hN.zfc
      have h4 : hN.emb (Vs omega) = Vs omega := by rw [hN.emb.map_Vs_omega]
      exact hN.trans _ _ (h4 ▸ Subtype.property _) hc
    refine ⟨opair (num 4) (opair (opair a γ) (opair c S)), hN.opair (ib_num_mem hN 4)
      (hN.opair (hN.opair haN (hN.ord _ (hβ.mem hγ))) (hN.opair hcN hS)), ?_⟩
    have h5 : (lam (dom s) fun i => tmY y Y (app S i)) = s :=
      (isFn_lam _).ext hf.isFn fun i hi => by rw [app_lam hi, h3 i hi]
    rw [tmY_def hSf, h5]
    refine SetModel.ext fun x => ?_
    rw [mem_sep]
    exact ⟨fun hx => ⟨hzM x hx, (h1 x (hzM x hx)).1 hx⟩, fun hx => (h1 x hx.1).2 hx.2⟩

end Codes

end Woodin2019
