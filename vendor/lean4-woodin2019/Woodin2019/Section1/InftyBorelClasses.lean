module

public import Woodin2019.Section1.InftyBorelFamilies

/-!
# The sets of the elements of `B_∞^N` (Section 1.6)

Let `N` be a `(∼_∞)`-closed inner model.

* `HasC N A`: the set `A ⊆ ω^ω` has a code in `N`. `HasC.of_abs`, `HasC.proj`: such sets are given
  by absolute properties and by projections.
* `aS b`: the set `A_w` for the element `b = [w]` of the algebra `B_∞^N`.
* `exists_clsFun`: a family of sets with a sequence of codes in `N` gives a function in `N` with
  values in the algebra.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {N : V → Prop}

/-! ### Sets with codes in `N` -/

/-- The set `A` of reals has a code in `N`. -/
def HasC (N : V → Prop) (A : V) : Prop := ∃ w, N w ∧ IsBC w ∧ bSet w = A

/-- The set `A_w` for the class `b` of the code `w`. -/
noncomputable def aS (b : V) : V := sep (Rl V) fun x => ∃ u, u ∈ b ∧ TrC (atR x) u

@[defn] protected theorem DT.aS {f : (Fin n → V) → V} (hf : DT f) : DT fun c => aS (f c) := by
  unfold Woodin2019.aS; prove_def

section Codes

variable {A B b x w I : V}

theorem mem_aS : x ∈ aS b ↔ x ∈ Rl V ∧ ∃ u, u ∈ b ∧ TrC (atR x) u := mem_sep

theorem mem_aS' : x ∈ aS b ↔ ∃ u, u ∈ b ∧ x ∈ bSet u := by
  rw [mem_aS]
  constructor
  · rintro ⟨h1, u, hu, h2⟩; exact ⟨u, hu, (mem_bSet_iff h1).2 h2⟩
  · rintro ⟨u, hu, h1⟩; exact ⟨bSet_subset _ h1, u, hu, (mem_bSet_iff (bSet_subset _ h1)).1 h1⟩

theorem HasC.subset (h : HasC N A) : A ⊆ Rl V := by
  obtain ⟨w, -, -, rfl⟩ := h; exact bSet_subset

variable (hN : IsInnerModel N)

include hN

theorem aS_bCls (h : HasC N A) : aS (bCls N A) = A := by
  obtain ⟨w, h1, h2, rfl⟩ := h
  exact SetModel.ext fun x => mem_aS'.trans (mem_val_bCls hN.definable h1 h2)

theorem mem_bAlg' : b ∈ bAlg N ↔ ∃ A, HasC N A ∧ b = bCls N A := by
  rw [mem_bAlg hN.definable]
  constructor
  · rintro ⟨w, h1, h2, rfl⟩; exact ⟨_, ⟨w, h1, h2, rfl⟩, rfl⟩
  · rintro ⟨A, ⟨w, h1, h2, rfl⟩, rfl⟩; exact ⟨w, h1, h2, rfl⟩

theorem hasC_aS (hb : b ∈ bAlg N) : HasC N (aS b) := by
  obtain ⟨A, hA, rfl⟩ := (mem_bAlg' hN).1 hb
  rwa [aS_bCls hN hA]

theorem bCls_aS (hb : b ∈ bAlg N) : bCls N (aS b) = b := by
  obtain ⟨A, hA, rfl⟩ := (mem_bAlg' hN).1 hb
  rw [aS_bCls hN hA]

/-- The elements of the algebra are given by their sets. -/
theorem aS_inj {c : V} (hb : b ∈ bAlg N) (hc : c ∈ bAlg N) (h : aS b = aS c) : b = c := by
  rw [← bCls_aS hN hb, h, bCls_aS hN hc]

theorem mem_bLe' {c : V} (hb : b ∈ bAlg N) (hc : c ∈ bAlg N) :
    opair b c ∈ bLe N ↔ aS b ⊆ aS c := by
  obtain ⟨A, ⟨w, h1, h2, rfl⟩, rfl⟩ := (mem_bAlg' hN).1 hb
  obtain ⟨B, ⟨v, h3, h4, rfl⟩, rfl⟩ := (mem_bAlg' hN).1 hc
  rw [mem_bLe hN.definable h1 h2 h3 h4, aS_bCls hN ⟨w, h1, h2, rfl⟩, aS_bCls hN ⟨v, h3, h4, rfl⟩]

theorem mem_bPos' : b ∈ bPos N ↔ b ∈ bAlg N ∧ ∃ x, x ∈ aS b := by
  constructor
  · intro h
    have hb := ((mem_sep).1 h).1
    refine ⟨hb, ?_⟩
    obtain ⟨A, ⟨w, h1, h2, rfl⟩, rfl⟩ := (mem_bAlg' hN).1 hb
    rw [aS_bCls hN ⟨w, h1, h2, rfl⟩]; exact (mem_bPos hN h1 h2).1 h
  · rintro ⟨hb, h⟩
    obtain ⟨A, ⟨w, h1, h2, rfl⟩, rfl⟩ := (mem_bAlg' hN).1 hb
    rw [aS_bCls hN ⟨w, h1, h2, rfl⟩] at h; exact (mem_bPos hN h1 h2).2 h

/-! ### Closure of the sets with codes -/

theorem HasC.compl (h : HasC N A) : HasC N (Rl V \ A) := by
  obtain ⟨w, h1, h2, rfl⟩ := h
  exact ⟨cNg w, ib_neg_mem hN h1, isBC_cNg.2 h2, bSet_cNg⟩

theorem HasC.inter (h : HasC N A) (h' : HasC N B) : HasC N (A ∩ B) := by
  obtain ⟨w, h1, h2, rfl⟩ := h
  obtain ⟨v, h3, h4, rfl⟩ := h'
  refine ⟨andC w v, ib_neg_mem hN (ib_orC_mem hN (ib_neg_mem hN h1) (ib_neg_mem hN h3)),
    isCodeOn_andC.2 ⟨h2, h4⟩, SetModel.ext fun x => ?_⟩
  rw [mem_inter, mem_bSet, mem_bSet, mem_bSet, trC_andC]; tauto

theorem IsRep.hasC {R : V → V → Prop} (h : IsRep N I R) (hI : N I) {i : V} (hi : i ∈ I)
    (hA : ∀ x, x ∈ A ↔ x ∈ Rl V ∧ R i x) : HasC N A := by
  obtain ⟨F, h1, h2, h3, h4⟩ := h
  refine ⟨app F i, hN.app h1 (hN.trans _ _ hI hi), h3 i hi, SetModel.ext fun x => ?_⟩
  rw [hA]
  exact ⟨fun hx => ⟨bSet_subset _ hx, (h4 i hi x (bSet_subset _ hx)).1 hx⟩,
    fun hx => (h4 i hi x hx.1).2 hx.2⟩

/-- The sets that are given by absolute properties with parameters in `N` have codes in `N`. -/
theorem HasC.of_abs (hc : IsSimClosed N) {Φ : ∀ A : ZModel.{u}, A → A → Prop}
    (hΦ : UP fun A (c : Fin 2 → A) => Φ A (c 0) (c 1)) {a : V} (ha : N a)
    (habs : ∀ (A B : ZModel.{u}) (e : EndEmb A B) (x z : A), Φ B (e x) (e z) ↔ Φ A x z)
    (hA : ∀ x, x ∈ A ↔ x ∈ Rl V ∧ Φ ⟨V⟩ x a) : HasC N A :=
  (isRep_of_abs (Φ := fun A x _ z => Φ A x z) (hΦ.subst (t := ![fun _ c => c 0, fun _ c => c 2])
    fun i => by fin_cases i <;> [exact .var 0; exact .var 2]) hN hc (hN.upair hN.empty hN.empty) ha
      fun A B e x _ z => habs A B e x z).hasC hN (hN.upair hN.empty hN.empty) (i := ∅) (by simp) hA

/-- **Projections.** If `N` is strongly closed, then the sets `{x | Φ(vjn x y, a) for some y}` for
an absolute property `Φ` and `a ∈ N` have codes in `N`. -/
theorem HasC.proj (hs : IsStrongSimClosed N) {Φ : ∀ A : ZModel.{u}, A → A → Prop}
    (hΦ : UP fun A (c : Fin 2 → A) => Φ A (c 0) (c 1)) {a : V} (ha : N a)
    (habs : ∀ (A B : ZModel.{u}) (e : EndEmb A B) (x z : A), Φ B (e x) (e z) ↔ Φ A x z)
    (hA : ∀ x, x ∈ A ↔ x ∈ Rl V ∧ ∃ y, y ∈ Rl V ∧ Φ ⟨V⟩ (vjn x y) a) : HasC N A := by
  have hI := hN.upair hN.empty hN.empty
  exact (IsRep.proj hN hs hI (isRep_of_abs (Φ := fun A x _ z => Φ A x z)
    (hΦ.subst (t := ![fun _ c => c 0, fun _ c => c 2])
      fun i => by fin_cases i <;> [exact .var 0; exact .var 2]) hN hs.1 hI ha
        fun A B e x _ z => habs A B e x z)).hasC hN hI (i := ∅) (by simp) hA

/-- **Families of elements of the algebra.** If the sets `{x | R(i, x)}`, `i ∈ I`, have a sequence
of codes in `N`, then `N` contains the function that sends `i` to the element of the algebra that is
given by `{x | R(i, x)}`. -/
theorem exists_clsFun (hc : IsSimClosed N) {R : V → V → Prop} (hI : N I) (h : IsRep N I R) :
    ∃ f, N f ∧ IsFunc f I (bAlg N) ∧
      ∀ i, i ∈ I → ∀ x, x ∈ aS (app f i) ↔ x ∈ Rl V ∧ R i x := by
  have := hN.zfc
  have hNd := hN.definable
  have hNd' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  obtain ⟨F, hFN, hF, hFB, hFR⟩ := h
  have hB := bAlg_mem hN hc
  obtain ⟨l, hl, hl₁, -⟩ := exists_add_omega (isOrd_rk (bAlg N ∪ ran F))
  have hS := simS_mem hc hl.1
  have hFi : ∀ i, i ∈ I → N (app F i) := fun i hi => hN.app hFN (hN.trans _ _ hI hi)
  have hFl : ∀ i, i ∈ I → app F i ∈ Vs l := fun i hi => (mem_Vs hl.1).2 (hl.1.trans (rk_mem
    (mem_union.2 (.inr (mem_ran.2 ⟨i, IsFunc.opair_app_mem hF hi⟩)))) hl₁)
  -- the value of the function
  have hval : ∀ i, i ∈ I → ∀ b, b ∈ bAlg N → ((∃ u, u ∈ b ∧ opair u (app F i) ∈ simS N l) ↔
      b = bCls N (bSet (app F i))) := fun i hi b hb => by
    obtain ⟨w, h1, h2, rfl⟩ := (mem_bAlg hNd).1 hb
    constructor
    · rintro ⟨u, hu, h3⟩
      have h4 := (mem_simS' hN hl.1 h3).2.2.2.2.2.2
      rw [((mem_bCls hNd).1 hu).2.2.2] at h4; rw [h4]
    · intro h3
      obtain ⟨u, hu⟩ := exists_mem_bCls hNd h1 h2
      have h4 := (mem_bCls hNd).1 hu
      have h5 : u ∈ Vs l := isTrans_Vs hl.1 _ ((mem_Vs hl.1).2
        (hl.1.trans (rk_mem (mem_union.2 (.inl hb))) hl₁)) _ hu
      refine ⟨u, hu, (mem_simS hN hl h5 (hFl i hi) h4.2.1 (hFi i hi)).2
        ⟨h4.2.2.1, hFB i hi, h4.2.2.2.trans (bCls_inj hNd h1 h2 h3)⟩⟩
  let e := hN.emb
  let I' : classSub N := ⟨I, hI⟩
  let B' : classSub N := ⟨_, hB⟩
  let F' : classSub N := ⟨F, hFN⟩
  let S' : classSub N := ⟨_, hS⟩
  obtain ⟨f, hfm⟩ : ∃ f : classSub N, ∀ z : V, z ∈ (f : V) ↔ z ∈ prod I (bAlg N) ∧
      ∃ u, u ∈ psnd z ∧ opair u (app F (pfst z)) ∈ simS N l := by
    refine ⟨sep (prod I' B') fun p => ∃ u, u ∈ psnd p ∧ opair u (app F' (pfst p)) ∈ S',
      fun z => ?_⟩
    have h1 : e (sep (prod I' B') fun p => ∃ u, u ∈ psnd p ∧ opair u (app F' (pfst p)) ∈ S') =
        sep (prod I (bAlg N)) fun p => ∃ u, u ∈ psnd p ∧ opair u (app F (pfst p)) ∈ simS N l := by
      rw [e.map_sep (P' := fun p => ∃ u, u ∈ psnd p ∧ opair u (app F (pfst p)) ∈ simS N l)
        fun p _ => ?_, e.map_prod]
      · rfl
      · rw [← e.map_psnd, e.exists_mem]
        refine exists_congr fun u => and_congr_right fun _ => ?_
        rw [← e.map_pfst, show F = e F' from rfl, show simS N l = e S' from rfl, ← e.map_app,
          ← e.map_opair, e.mem_iff]
    change z ∈ e _ ↔ _
    rw [h1, mem_sep]
  have hf : ∀ i b : V, opair i b ∈ (f : V) ↔ (i ∈ I ∧ b ∈ bAlg N) ∧
      ∃ u, u ∈ b ∧ opair u (app F i) ∈ simS N l := fun i b => by
    rw [hfm, opair_mem_prod, pfst_opair, psnd_opair]
  have hfF : IsFunc (f : V) I (bAlg N) := by
    refine ⟨fun z hz => ((hfm z).1 hz).1, fun i hi => ⟨bCls N (bSet (app F i)), ?_, ?_⟩⟩
    · have h1 := (mem_bAlg hNd).2 ⟨app F i, hFi i hi, hFB i hi, rfl⟩
      exact (hf i _).2 ⟨⟨hi, h1⟩, (hval i hi _ h1).2 rfl⟩
    · intro b hb
      obtain ⟨h1, h2⟩ := (hf i b).1 hb
      exact (hval i hi b h1.2).1 h2
  refine ⟨f, f.property, hfF, fun i hi x => ?_⟩
  have h1 := (hf i _).1 (hfF.opair_app_mem hi)
  rw [(hval i hi _ h1.1.2).1 h1.2, aS_bCls hN ⟨_, hFi i hi, hFB i hi, rfl⟩]
  exact ⟨fun hx => ⟨bSet_subset _ hx, (hFR i hi x (bSet_subset _ hx)).1 hx⟩,
    fun hx => (hFR i hi x hx.1).2 hx.2⟩

end Codes

end Woodin2019
