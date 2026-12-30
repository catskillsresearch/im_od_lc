module

public import Woodin2019.Section1.InftyBorelExtensions

/-!
# The Boolean algebra `B_∞^N` and the genericity of the reals (Section 1.6)

* `bCls N A`: the equivalence class of the codes `w ∈ N` with `A_w = A`, represented by the set of
  its elements of least rank.
* `bAlg N`, `bLe N`: the Boolean algebra `B_∞^N = (B_∞ ∩ N)/(∼_∞ ∩ N)` and its order. If `N` is the
  universe, this is the algebra `B_∞` of Definition 1.47.
* `bGen N x`: the set `G_x` of the `[w] ∈ B_∞^N` with `x ∈ A_w`.
* `rlOf G S`: the real that is given by a filter `G` on `B_∞^N`. The term is absolute, and
  `rlOf G_x S = x` for a set `S ∈ N` (`rlOf_bGen`).
* `lemma1_52_1`, `lemma1_52_2` (Lemma 1.52): if `N` is `(∼_∞)`-closed, then `B_∞^N` is a complete
  Boolean algebra in `N`, and for every `x ∈ ω^ω` the set `G_x` is an `N`-generic ultrafilter on
  `B_∞^N` with `N[x] = N[G_x]`.
* `text1_47_complete`, `text1_47_choice`, `remark1_48`: the algebra `B_∞`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The class `[w]_∞ ∩ N` of the codes `u ∈ N` with `A_u = A`, for `A = A_w`, represented by the set
of its elements of least rank. -/
noncomputable def bCls (N : V → Prop) (A : V) : V :=
  sep (Vs (succ (lst fun ρ => ∃ u, N u ∧ IsBC u ∧ bSet u = A ∧ rk u = ρ))) fun u =>
    N u ∧ IsBC u ∧ bSet u = A

/-- The Boolean algebra `B_∞^N = (B_∞ ∩ N)/(∼_∞ ∩ N)`: the set of the classes `bCls N A_w` with
`w ∈ B_∞ ∩ N`. -/
noncomputable def bAlg (N : V → Prop) : V :=
  repl (sep (power (Rl V)) fun A => ∃ w, N w ∧ IsBC w ∧ bSet w = A) (bCls N)

/-- The order of `B_∞^N`: `[w] ≤ [v]` if `A_w ⊆ A_v`. -/
noncomputable def bLe (N : V → Prop) : V :=
  sep (prod (bAlg N) (bAlg N)) fun p =>
    ∃ w v, w ∈ pfst p ∧ v ∈ psnd p ∧ bSet w ⊆ bSet v

/-- The set `G_x` of the `[w] ∈ B_∞^N` with `x ∈ A_w`. -/
noncomputable def bGen (N : V → Prop) (x : V) : V :=
  sep (bAlg N) fun b => ∃ w, w ∈ b ∧ x ∈ bSet w

/-! ### Unions of sets of codes -/

section Codes

variable {N : V → Prop} {T D w v u A b x : V}

/-- A nonempty set `D ∈ N` of codes has a code in `N` for the union of the sets that its elements
define. -/
theorem ib_exists_union (hN : IsInnerModel N) (hD : N D) (h0 : ∃ u, u ∈ D)
    (hT : ∀ u, u ∈ D → IsCodeOn T u) :
    ∃ w, N w ∧ IsCodeOn T w ∧ ∀ E, TrC E w ↔ ∃ u, u ∈ D ∧ TrC E u := by
  have := hN.zfc
  obtain ⟨α, f, hα, hf, hr, -⟩ := exists_ordinal_enum (⟨D, hD⟩ : classSub N)
  have hf' : IsFn (f : V) (α : V) := hN.emb.isFn_iff.2 hf
  have hr' : ran (f : V) = D := by
    have h1 := congrArg hN.emb hr
    rwa [hN.emb.map_ran] at h1
  have h1 : ∀ u, u ∈ D ↔ ∃ i, i ∈ (α : V) ∧ app (f : V) i = u := fun u => by
    rw [← hr', mem_ran]
    constructor
    · rintro ⟨i, h2⟩
      have h3 := (opair_mem_prod.1 (hf'.1 _ h2)).1
      exact ⟨i, h3, ((hf'.opair_mem_iff h3).1 h2).symm⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hf'.opair_app_mem hi⟩
  refine ⟨cUn f, (map_cUn hN.emb f) ▸ Subtype.property _, isCodeOn_cUn.2 ⟨α, hN.emb.isOrd_iff.2 hα,
    ?_, hf', fun i hi => hT _ ((h1 _).2 ⟨i, hi, rfl⟩)⟩, fun E => ?_⟩
  · obtain ⟨u, hu⟩ := h0
    obtain ⟨i, hi, -⟩ := (h1 u).1 hu
    exact nonempty_iff.2 ⟨i, hi⟩
  · rw [trC_cUn hf']
    constructor
    · rintro ⟨i, hi, h2⟩; exact ⟨_, (h1 _).2 ⟨i, hi, rfl⟩, h2⟩
    · rintro ⟨u, hu, h2⟩
      obtain ⟨i, hi, rfl⟩ := (h1 u).1 hu
      exact ⟨i, hi, h2⟩

/-! ### The classes of codes -/

section Classes

variable (hNd : DP fun c : Fin 1 → V => N (c 0))

include hNd

theorem mem_bCls : u ∈ bCls N A ↔
    u ∈ Vs (succ (lst fun ρ => ∃ u, N u ∧ IsBC u ∧ bSet u = A ∧ rk u = ρ)) ∧
      N u ∧ IsBC u ∧ bSet u = A := by
  have hNd' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := DP.comp₁ hNd
  rw [bCls, mem_sep]

theorem exists_mem_bCls (hw : N w) (hB : IsBC w) : ∃ u, u ∈ bCls N (bSet w) := by
  have hNd' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := DP.comp₁ hNd
  obtain ⟨h1, ⟨u, h2, h3, h4, h5⟩, -⟩ := lst_spec
    (P := fun ρ => ∃ u, N u ∧ IsBC u ∧ bSet u = bSet w ∧ rk u = ρ) (isOrd_rk w)
      ⟨w, hw, hB, rfl, rfl⟩
  exact ⟨u, (mem_bCls hNd).2 ⟨(mem_Vs h1.succ).2 (mem_succ.2 (.inr h5)), h2, h3, h4⟩⟩

theorem mem_bAlg : b ∈ bAlg N ↔ ∃ w, N w ∧ IsBC w ∧ b = bCls N (bSet w) := by
  have hNd' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := DP.comp₁ hNd
  have hd : DT fun c : Fin 1 → V => bCls N (c 0) := by unfold bCls; prove_def
  rw [bAlg, mem_repl hd]
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨-, w, h1, h2, rfl⟩ := (mem_sep).1 hA
    exact ⟨w, h1, h2, rfl⟩
  · rintro ⟨w, h1, h2, rfl⟩
    exact ⟨_, (mem_sep).2 ⟨mem_power.2 bSet_subset, w, h1, h2, rfl⟩, rfl⟩

/-- The set of the reals that belong to `A_u` for some element `u` of the class `b`. -/
theorem mem_val_bCls (hw : N w) (hB : IsBC w) :
    (∃ u, u ∈ bCls N (bSet w) ∧ x ∈ bSet u) ↔ x ∈ bSet w := by
  constructor
  · rintro ⟨u, hu, hx⟩; rwa [((mem_bCls hNd).1 hu).2.2.2] at hx
  · intro hx
    obtain ⟨u, hu⟩ := exists_mem_bCls hNd hw hB
    exact ⟨u, hu, by rwa [((mem_bCls hNd).1 hu).2.2.2]⟩

theorem bCls_inj (hw : N w) (hB : IsBC w) (h : bCls N (bSet w) = bCls N (bSet v)) :
    bSet w = bSet v := by
  obtain ⟨u, hu⟩ := exists_mem_bCls hNd hw hB
  rw [← ((mem_bCls hNd).1 hu).2.2.2, ((mem_bCls hNd).1 (h ▸ hu)).2.2.2]

theorem mem_bLe (hw : N w) (hB : IsBC w) (hv : N v) (hB' : IsBC v) :
    opair (bCls N (bSet w)) (bCls N (bSet v)) ∈ bLe N ↔ bSet w ⊆ bSet v := by
  rw [bLe, mem_sep, pfst_opair, psnd_opair, opair_mem_prod, mem_bAlg hNd, mem_bAlg hNd]
  constructor
  · rintro ⟨-, u, u', hu, hu', h⟩
    rwa [((mem_bCls hNd).1 hu).2.2.2, ((mem_bCls hNd).1 hu').2.2.2] at h
  · intro h
    obtain ⟨u, hu⟩ := exists_mem_bCls hNd hw hB
    obtain ⟨u', hu'⟩ := exists_mem_bCls hNd hv hB'
    refine ⟨⟨⟨w, hw, hB, rfl⟩, v, hv, hB', rfl⟩, u, u', hu, hu', ?_⟩
    rwa [((mem_bCls hNd).1 hu).2.2.2, ((mem_bCls hNd).1 hu').2.2.2]

/-- The algebra `B_∞^N` is a complete Boolean algebra in a structure `W` with an end embedding `e`
in `V`, if `W` contains the algebra and its order, and if every subset of the algebra in `W` has a
code in `N` of the union of the sets given by its elements. -/
theorem isCompleteBA_bAlg {W : Type*} [L.Structure W] [IsZF W] (e : EndEmb W V)
    (hNg : ∀ w, N w → N (cNg w)) {B R : W} (hB : e B = bAlg N) (hR : e R = bLe N)
    (hsup : ∀ X, X ⊆ B → ∃ w, N w ∧ IsBC w ∧
      ∀ x, x ∈ bSet w ↔ ∃ b, b ∈ e X ∧ ∃ u, u ∈ b ∧ x ∈ bSet u) :
    IsCompleteBA B R := by
  have hmem : ∀ b : W, b ∈ B ↔ ∃ w, N w ∧ IsBC w ∧ e b = bCls N (bSet w) := fun b => by
    rw [← mem_bAlg hNd, ← hB, e.mem_iff]
  have hin : ∀ {w : V}, N w → IsBC w → ∃ b : W, e b = bCls N (bSet w) := fun {w} h1 h2 => by
    obtain ⟨b, hb⟩ := e.exists_eq' B (bCls N (bSet w)) (hB ▸ (mem_bAlg hNd).2 ⟨w, h1, h2, rfl⟩)
    exact ⟨b, hb.symm⟩
  refine isCompleteBA_of_val (S := {x | x ∈ Rl V})
    (fun b : W => {x | ∃ u, u ∈ e b ∧ x ∈ bSet u}) ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨lam omega fun _ => ∅, mem_Rl.2 ((isFn_lam _).isFunc fun n hn => by
      rw [app_lam hn]; exact empty_mem_omega)⟩
  · intro b c hb hc
    obtain ⟨w, h1, h2, h3⟩ := (hmem b).1 hb
    obtain ⟨v, h4, h5, h6⟩ := (hmem c).1 hc
    rw [← e.mem_iff, e.map_opair, hR, h3, h6, mem_bLe hNd h1 h2 h4 h5]
    simp only [mem_val_bCls hNd h1 h2, mem_val_bCls hNd h4 h5]; rfl
  · intro b c hb hc h
    obtain ⟨w, h1, h2, h3⟩ := (hmem b).1 hb
    obtain ⟨v, h4, h5, h6⟩ := (hmem c).1 hc
    refine e.inj ?_
    simp only [h3, h6, mem_val_bCls hNd h1 h2, mem_val_bCls hNd h4 h5] at h
    rw [h3, h6, show bSet w = bSet v from SetModel.ext fun x => Set.ext_iff.1 h x]
  · rintro b hb x ⟨u, -, hx⟩; exact bSet_subset _ hx
  · intro X hX
    obtain ⟨w, h1, h2, h3⟩ := hsup X hX
    obtain ⟨c, hc⟩ := hin h1 h2
    refine ⟨c, (hmem c).2 ⟨w, h1, h2, hc⟩, Set.ext fun x => ?_⟩
    simp only [hc]
    refine (mem_val_bCls hNd h1 h2).trans ((h3 x).trans ⟨?_, ?_⟩)
    · rintro ⟨b, hb, hu⟩
      obtain ⟨b, rfl⟩ := e.exists_eq' _ _ hb
      exact ⟨b, e.mem_iff.1 hb, hu⟩
    · rintro ⟨b, hb, hu⟩; exact ⟨e b, e.mem_iff.2 hb, hu⟩
  · intro b hb
    obtain ⟨w, h1, h2, h3⟩ := (hmem b).1 hb
    have h4 : N (cNg w) ∧ IsBC (cNg w) := ⟨hNg w h1, isBC_cNg.2 h2⟩
    obtain ⟨c, hc⟩ := hin h4.1 h4.2
    refine ⟨c, (hmem c).2 ⟨_, h4.1, h4.2, hc⟩, Set.ext fun x => ?_⟩
    simp only [hc]
    refine (mem_val_bCls hNd h4.1 h4.2).trans ?_
    rw [bSet_cNg, mem_sdiff, h3]
    exact and_congr_right fun _ => not_congr (mem_val_bCls hNd h1 h2).symm

/-- The class of `w` consists of the codes that are equivalent to `w` and have the least rank. -/
theorem mem_bCls_iff (hw : N w) (hB : IsBC w) : u ∈ bCls N (bSet w) ↔ N u ∧ IsBC u ∧
    bSet u = bSet w ∧ ∀ v, N v → IsBC v → bSet v = bSet w → rk u ⊆ rk v := by
  have hNd' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := DP.comp₁ hNd
  obtain ⟨h1, ⟨u₀, h2, h3, h4, h5⟩, h6⟩ := lst_spec
    (P := fun ρ => ∃ u, N u ∧ IsBC u ∧ bSet u = bSet w ∧ rk u = ρ) (isOrd_rk w)
      ⟨w, hw, hB, rfl, rfl⟩
  rw [mem_bCls hNd, mem_Vs h1.succ, (isOrd_rk u).mem_succ_iff h1]
  constructor
  · rintro ⟨h7, h8, h9, h10⟩
    refine ⟨h8, h9, h10, fun v hv hvB hvw => ?_⟩
    exact Subset.trans h7 (lst_subset (isOrd_rk v) ⟨v, hv, hvB, hvw, rfl⟩)
  · rintro ⟨h7, h8, h9, h10⟩
    exact ⟨h5 ▸ h10 u₀ h2 h3 h4, h7, h8, h9⟩

end Classes

/-! ### The algebra of a closed inner model -/

section Closed

variable (hN : IsInnerModel N) (hc : IsSimClosed N)

/-- The set `{(w, v) | w ∼_∞ v} ∩ V_l ∩ N`. -/
noncomputable def simS (N : V → Prop) (l : V) : V :=
  sep (Vs l) fun p => N p ∧ ∃ w v, p = opair w v ∧ SimB w v

include hN

theorem mem_simS {l : V} (hl : IsLim l) (hu : u ∈ Vs l) (hv : v ∈ Vs l) (hu' : N u) (hv' : N v) :
    opair u v ∈ simS N l ↔ SimB u v := by
  have hNd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  rw [simS, mem_sep, and_iff_right (opair_mem_Vs hl hu hv), and_iff_right (hN.opair hu' hv')]
  constructor
  · rintro ⟨u', v', h, h'⟩
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h; exact h'
  · exact fun h => ⟨u, v, rfl, h⟩

theorem mem_simS' {l : V} (hl : IsOrd l) (h : opair u v ∈ simS N l) :
    u ∈ Vs l ∧ v ∈ Vs l ∧ N u ∧ N v ∧ SimB u v := by
  have hNd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  rw [simS, mem_sep] at h
  obtain ⟨h1, h2, u', v', h3, h4⟩ := h
  obtain ⟨rfl, rfl⟩ := opair_inj.1 h3
  have h5 := isTrans_Vs hl _ h1 _ (mem_upair.2 (.inr rfl) : upair u v ∈ opair u v)
  exact ⟨isTrans_Vs hl _ h5 _ (by simp), isTrans_Vs hl _ h5 _ (by simp), (hN.of_opair h2).1,
    (hN.of_opair h2).2, h4⟩

/-- The class of `w` in terms of the set `simS N l`. -/
theorem mem_bCls_simS {l : V} (hl : IsLim l) (hwl : w ∈ Vs l) (hw : N w) (hB : IsBC w) :
    u ∈ bCls N (bSet w) ↔ opair u w ∈ simS N l ∧ ∀ v, opair v w ∈ simS N l → rk u ⊆ rk v := by
  rw [mem_bCls_iff hN.definable hw hB]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h5 : u ∈ Vs l := (mem_Vs hl.1).2
      ((isOrd_rk u).mem_of_subset_of_mem hl.1 (h4 w hw hB rfl) ((mem_Vs hl.1).1 hwl))
    refine ⟨(mem_simS hN hl h5 hwl h1 hw).2 ⟨h2, hB, h3⟩, fun v hv => ?_⟩
    obtain ⟨-, -, h6, -, h7⟩ := mem_simS' hN hl.1 hv
    exact h4 v h6 h7.1 h7.2.2
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, -, h4, -, h5⟩ := mem_simS' hN hl.1 h1
    refine ⟨h4, h5.1, h5.2.2, fun v hv hvB hvw => ?_⟩
    by_cases h6 : v ∈ Vs l
    · exact h2 v ((mem_simS hN hl h6 hwl hv hw).2 ⟨hvB, hB, hvw⟩)
    · rw [mem_Vs hl.1] at h6 h3
      rcases (isOrd_rk v).trichotomy hl.1 with h7 | h7 | h7
      · exact (h6 h7).elim
      · rw [h7]; exact hl.1.1 _ h3
      · exact (isOrd_rk v).1 _ ((isOrd_rk v).trans h3 h7)

include hc

omit hN in
theorem simS_mem {l : V} (hl : IsOrd l) : N (simS N l) := hc l hl

theorem bCls_mem (hw : N w) (hB : IsBC w) : N (bCls N (bSet w)) := by
  have := hN.zfc
  obtain ⟨l, hl, hwl, -⟩ := exists_add_omega (isOrd_rk w)
  have hwl := (mem_Vs hl.1).2 hwl
  have hS := simS_mem hc hl.1
  have h1 : bCls N (bSet w) = sep (dom (simS N l)) fun u =>
      opair u w ∈ simS N l ∧ ∀ v, opair v w ∈ simS N l → rk u ⊆ rk v := SetModel.ext fun u => by
    rw [mem_sep, mem_bCls_simS hN hl hwl hw hB]
    exact ⟨fun h => ⟨mem_dom.2 ⟨w, h.1⟩, h⟩, fun h => h.2⟩
  rw [h1]
  refine hN.sep_mem (hN.dom hS) ((by prove_def : DP fun d : Fin 1 → classSub N =>
    opair (d 0) ⟨w, hw⟩ ∈ (⟨_, hS⟩ : classSub N) ∧
      ∀ v, opair v ⟨w, hw⟩ ∈ (⟨_, hS⟩ : classSub N) → rk (d 0) ⊆ rk v).congr fun d => ?_)
  have h2 : ∀ v : classSub N, opair (v : V) w ∈ simS N l ↔
      opair v ⟨w, hw⟩ ∈ (⟨_, hS⟩ : classSub N) := fun v => by
    rw [← hN.emb.mem_iff, hN.emb.map_opair]; rfl
  have h3 : ∀ v : classSub N, rk ((d 0 : classSub N) : V) ⊆ rk (v : V) ↔ rk (d 0) ⊆ rk v :=
    fun v => by rw [← hN.emb.subset_iff, hN.emb.map_rk, hN.emb.map_rk]; rfl
  rw [h2]
  refine and_congr_right fun _ => ⟨fun h v hv => (h3 v).1 (h v ((h2 v).2 hv)), fun h v hv => ?_⟩
  have h4 := (mem_simS' hN hl.1 hv).2.2.1
  exact (h3 ⟨v, h4⟩).2 (h ⟨v, h4⟩ ((h2 ⟨v, h4⟩).1 hv))

theorem bAlg_mem : N (bAlg N) := by
  have := hN.zfc
  have hNd' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  obtain ⟨l, hl, hBl, -⟩ := exists_add_omega (isOrd_rk (bAlg N))
  have hS := simS_mem hc hl.1
  have hBV : ∀ b, b ∈ bAlg N → b ∈ Vs l := fun b hb =>
    (mem_Vs hl.1).2 (hl.1.trans (rk_mem hb) hBl)
  have h1 : bAlg N = sep (sep (Vs l) N) fun b => ∃ w, w ∈ b ∧ ∀ u, u ∈ b ↔
      opair u w ∈ simS N l ∧ ∀ v, opair v w ∈ simS N l → rk u ⊆ rk v := by
    refine SetModel.ext fun b => ?_
    rw [mem_sep, mem_sep]
    constructor
    · intro hb
      obtain ⟨w, h1, h2, rfl⟩ := (mem_bAlg hN.definable).1 hb
      refine ⟨⟨hBV _ hb, bCls_mem hN hc h1 h2⟩, ?_⟩
      obtain ⟨u, hu⟩ := exists_mem_bCls hN.definable h1 h2
      have hu' := (mem_bCls hN.definable).1 hu
      refine ⟨u, hu, fun v => ?_⟩
      rw [← hu'.2.2.2]
      exact mem_bCls_simS hN hl (isTrans_Vs hl.1 _ (hBV _ hb) _ hu) hu'.2.1 hu'.2.2.1
    · rintro ⟨⟨h2, h3⟩, w, hw, h4⟩
      have hwN := hN.trans _ _ h3 hw
      have hwl := isTrans_Vs hl.1 _ h2 _ hw
      have hB : IsBC w := (mem_simS' hN hl.1 ((h4 w).1 hw).1).2.2.2.2.1
      refine (mem_bAlg hN.definable).2 ⟨w, hwN, hB, SetModel.ext fun u => ?_⟩
      rw [h4, mem_bCls_simS hN hl hwl hwN hB]
  rw [h1]
  refine hN.sep_mem (hN.Vs_mem hl.1) ((by prove_def : DP fun d : Fin 1 → classSub N =>
    ∃ w, w ∈ d 0 ∧ ∀ u, u ∈ d 0 ↔ opair u w ∈ (⟨_, hS⟩ : classSub N) ∧
      ∀ v, opair v w ∈ (⟨_, hS⟩ : classSub N) → rk u ⊆ rk v).congr fun d => ?_)
  have h2 : ∀ v w : classSub N, opair (v : V) (w : V) ∈ simS N l ↔
      opair v w ∈ (⟨_, hS⟩ : classSub N) := fun v w => by
    rw [← hN.emb.mem_iff, hN.emb.map_opair]; rfl
  have h3 : ∀ u v : classSub N, rk (u : V) ⊆ rk (v : V) ↔ rk u ⊆ rk v :=
    fun u v => by rw [← hN.emb.subset_iff, hN.emb.map_rk, hN.emb.map_rk]; rfl
  have h4 : ∀ u w : classSub N, ((opair (u : V) (w : V) ∈ simS N l ∧
      ∀ v, opair v (w : V) ∈ simS N l → rk (u : V) ⊆ rk v) ↔
      (opair u w ∈ (⟨_, hS⟩ : classSub N) ∧
        ∀ v, opair v w ∈ (⟨_, hS⟩ : classSub N) → rk u ⊆ rk v)) := fun u w => by
    rw [h2]
    refine and_congr_right fun _ => ⟨fun h v hv => (h3 u v).1 (h v ((h2 v w).2 hv)),
      fun h v hv => ?_⟩
    have h5 := (mem_simS' hN hl.1 hv).2.2.1
    exact (h3 u ⟨v, h5⟩).2 (h ⟨v, h5⟩ ((h2 ⟨v, h5⟩ w).1 hv))
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨w, rfl⟩ : ∃ w' : classSub N, (w' : V) = w := ⟨⟨w, hN.trans _ _ (d 0).property hw⟩, rfl⟩
    refine ⟨w, hN.emb.mem_iff.1 hw, fun u => ?_⟩
    rw [← h4, ← h, ← hN.emb.mem_iff]; rfl
  · rintro ⟨w, hw, h⟩
    refine ⟨w, hN.emb.mem_iff.2 hw, fun u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
    · exact (h4 ⟨u, hN.trans _ _ (d 0).property hu⟩ w).2 ((h _).1 (hN.emb.mem_iff.1 hu))
    · have h5 := (mem_simS' hN hl.1 hu.1).2.2.1
      exact hN.emb.mem_iff.2 ((h ⟨u, h5⟩).2 ((h4 ⟨u, h5⟩ w).1 hu))

theorem bLe_mem : N (bLe N) := by
  have := hN.zfc
  have hB := bAlg_mem hN hc
  obtain ⟨l, hl, hBl, -⟩ := exists_add_omega (isOrd_rk (bAlg N))
  have hS := simS_mem hc hl.1
  have hV : ∀ b, b ∈ bAlg N → ∀ w, w ∈ b → w ∈ Vs l ∧ N w ∧ IsBC w := fun b hb w hw => by
    refine ⟨isTrans_Vs hl.1 _ ((mem_Vs hl.1).2 (hl.1.trans (rk_mem hb) hBl)) _ hw, ?_⟩
    obtain ⟨v, -, -, rfl⟩ := (mem_bAlg hN.definable).1 hb
    exact ⟨((mem_bCls hN.definable).1 hw).2.1, ((mem_bCls hN.definable).1 hw).2.2.1⟩
  have h0 : ∀ {i : V}, i ∈ (omega : V) → i ∈ Vs l := fun hi =>
    ord_mem_Vs hl (omega_subset_of_isLim hl _ hi)
  have hor : ∀ {a b : V}, a ∈ Vs l → b ∈ Vs l → orC a b ∈ Vs l := fun ha hb =>
    opair_mem_Vs hl (h0 (succ_mem_omega empty_mem_omega)) (upair_mem_Vs hl
      (opair_mem_Vs hl (h0 empty_mem_omega) ha)
      (opair_mem_Vs hl (h0 (succ_mem_omega empty_mem_omega)) hb))
  have horN : ∀ w v : classSub N, orC (w : V) (v : V) = hN.emb (orC w v) := fun w v => by
    rw [orC, orC, map_cUn, hN.emb.map_upair, hN.emb.map_opair, hN.emb.map_opair, hN.emb.map_succ,
      hN.emb.map_empty]; rfl
  have h1 : bLe N = sep (prod (bAlg N) (bAlg N)) fun p =>
      ∃ w v, w ∈ pfst p ∧ v ∈ psnd p ∧ opair (orC w v) v ∈ simS N l := by
    refine SetModel.ext fun p => ?_
    rw [bLe, mem_sep, mem_sep]
    refine and_congr_right fun hp => exists_congr fun w => exists_congr fun v =>
      and_congr_right fun hw => and_congr_right fun hv => ?_
    obtain ⟨b, c, hb, hc', rfl⟩ := mem_prod.1 hp
    rw [pfst_opair] at hw
    rw [psnd_opair] at hv
    obtain ⟨h2, h3, h4⟩ := hV b hb w hw
    obtain ⟨h5, h6, h7⟩ := hV c hc' v hv
    have h8 : N (orC w v) := (horN ⟨w, h3⟩ ⟨v, h6⟩) ▸ Subtype.property _
    rw [mem_simS hN hl (hor h2 h5) h5 h8 h6]
    have h9 : ∀ x, x ∈ bSet (orC w v) ↔ x ∈ bSet w ∨ x ∈ bSet v := fun x => by
      rw [mem_bSet, mem_bSet, mem_bSet, trC_orC]; tauto
    constructor
    · refine fun h => ⟨isCodeOn_orC.2 ⟨h4, h7⟩, h7, SetModel.ext fun x => ?_⟩
      rw [h9]; exact or_iff_right_of_imp (h x)
    · exact fun h x hx => h.2.2 ▸ (h9 x).2 (.inl hx)
  rw [h1]
  refine hN.sep_mem (hN.prod hB hB) ((by prove_def : DP fun d : Fin 1 → classSub N =>
    ∃ w v, w ∈ pfst (d 0) ∧ v ∈ psnd (d 0) ∧
      opair (orC w v) v ∈ (⟨_, hS⟩ : classSub N)).congr fun d => ?_)
  have h2 : ∀ v w : classSub N, opair (orC (w : V) (v : V)) (v : V) ∈ simS N l ↔
      opair (orC w v) v ∈ (⟨_, hS⟩ : classSub N) := fun v w => by
    rw [← hN.emb.mem_iff, hN.emb.map_opair, horN]; rfl
  have h3 : ∀ w : classSub N, ((w : V) ∈ pfst ((d 0 : classSub N) : V) ↔ w ∈ pfst (d 0)) ∧
      ((w : V) ∈ psnd ((d 0 : classSub N) : V) ↔ w ∈ psnd (d 0)) := fun w => by
    rw [← hN.emb.mem_iff, ← hN.emb.mem_iff, hN.emb.map_pfst, hN.emb.map_psnd]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have h4 : N (pfst ((d 0 : classSub N) : V)) ∧ N (psnd ((d 0 : classSub N) : V)) :=
    ⟨(hN.emb.map_pfst (d 0)) ▸ Subtype.property _, (hN.emb.map_psnd (d 0)) ▸ Subtype.property _⟩
  constructor
  · rintro ⟨w, v, hw, hv, h⟩
    obtain ⟨w, rfl⟩ : ∃ w' : classSub N, (w' : V) = w := ⟨⟨w, hN.trans _ _ h4.1 hw⟩, rfl⟩
    obtain ⟨v, rfl⟩ : ∃ v' : classSub N, (v' : V) = v := ⟨⟨v, hN.trans _ _ h4.2 hv⟩, rfl⟩
    exact ⟨w, v, (h3 w).1.1 hw, (h3 v).2.1 hv, (h2 v w).1 h⟩
  · rintro ⟨w, v, hw, hv, h⟩
    exact ⟨w, v, (h3 w).1.2 hw, (h3 v).2.2 hv, (h2 v w).2 h⟩

omit hc in
/-- Every subset `X ∈ N` of `B_∞^N` has a code in `N` of the union of the sets given by its
elements. -/
theorem ib_exists_sup {X : V} (hX : N X) (hXB : X ⊆ bAlg N) : ∃ w, N w ∧ IsBC w ∧
    ∀ x, x ∈ bSet w ↔ ∃ b, b ∈ X ∧ ∃ u, u ∈ b ∧ x ∈ bSet u := by
  have hu : ∀ u, u ∈ sUnion X → IsBC u := fun u hu => by
    obtain ⟨b, hb, hu⟩ := mem_sUnion.1 hu
    obtain ⟨v, -, -, rfl⟩ := (mem_bAlg hN.definable).1 (hXB b hb)
    exact ((mem_bCls hN.definable).1 hu).2.2.1
  have key : ∀ x, (∃ u, u ∈ sUnion X ∧ x ∈ bSet u) ↔ ∃ b, b ∈ X ∧ ∃ u, u ∈ b ∧ x ∈ bSet u :=
    fun x => by
      constructor
      · rintro ⟨u, hu, hx⟩
        obtain ⟨b, hb, hu⟩ := mem_sUnion.1 hu
        exact ⟨b, hb, u, hu, hx⟩
      · rintro ⟨b, hb, u, hu, hx⟩; exact ⟨u, mem_sUnion.2 ⟨b, hb, hu⟩, hx⟩
  by_cases h0 : ∃ u, u ∈ sUnion X
  · obtain ⟨w, h1, h2, h3⟩ := ib_exists_union hN (hN.sUnion hX) h0 hu
    refine ⟨w, h1, h2, fun x => ?_⟩
    rw [← key, mem_bSet, h3]
    exact ⟨fun ⟨hx, u, hu, h⟩ => ⟨u, hu, mem_bSet.2 ⟨hx, h⟩⟩, fun ⟨u, hu, h⟩ =>
      ⟨(mem_bSet.1 h).1, u, hu, (mem_bSet.1 h).2⟩⟩
  · refine ⟨cNg (cAt ∅), hN.opair (hN.ord _ isOrd_empty.succ.succ) (hN.opair hN.empty hN.empty),
      isBC_cNg.2 (isBC_cAt.2 (empty_mem_FinSeq _)), fun x => iff_of_false (fun hx => ?_) ?_⟩
    · exact not_trC_falC (mem_bSet.1 hx).2
    · rw [← key]; exact fun ⟨u, hu, _⟩ => h0 ⟨u, hu⟩

end Closed

end Codes

/-! ### The genericity of the reals -/

section Genericity

variable {N : V → Prop} {b w v x u : V} (hN : IsInnerModel N) (hc : IsSimClosed N)

/-- The set of the elements of `B_∞^N` that are not the least element. -/
noncomputable def bPos (N : V → Prop) : V :=
  sep (bAlg N) fun b => ∃ c, c ∈ bAlg N ∧ ¬ Le (bAlg N) (bLe N) b c

include hN

theorem ib_neg_mem (hw : N w) : N (cNg w) := by
  have := hN.zfc
  exact (map_cNg hN.emb ⟨w, hw⟩) ▸ Subtype.property _

theorem ib_orC_mem (hw : N w) (hv : N v) : N (orC w v) := by
  have := hN.zfc
  have h1 : hN.emb (orC ⟨w, hw⟩ ⟨v, hv⟩) = orC w v := by
    rw [orC, map_cUn, hN.emb.map_upair, hN.emb.map_opair, hN.emb.map_opair, hN.emb.map_succ,
      hN.emb.map_empty]; rfl
  exact h1 ▸ Subtype.property _

theorem ib_cAt_mem {s : V} (hs : s ∈ FinSeq (omega : V)) : N (cAt s) :=
  hN.opair hN.empty ((ib_finSeq_mem hN hN.omega).2 s hs)

theorem le_bCls (hw : N w) (hB : IsBC w) (hv : N v) (hB' : IsBC v) :
    Le (bAlg N) (bLe N) (bCls N (bSet w)) (bCls N (bSet v)) ↔ bSet w ⊆ bSet v := by
  have hNd := hN.definable
  rw [Le, mem_bLe hNd hw hB hv hB', and_iff_right ((mem_bAlg hNd).2 ⟨w, hw, hB, rfl⟩),
    and_iff_right ((mem_bAlg hNd).2 ⟨v, hv, hB', rfl⟩)]

/-- An element of the algebra is not the least element exactly if its codes have nonempty values. -/
theorem mem_bPos (hw : N w) (hB : IsBC w) :
    bCls N (bSet w) ∈ bPos N ↔ ∃ x, x ∈ bSet w := by
  have hNd := hN.definable
  rw [bPos, mem_sep, and_iff_right ((mem_bAlg hNd).2 ⟨w, hw, hB, rfl⟩)]
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨v, h1, h2, rfl⟩ := (mem_bAlg hNd).1 hc
    rw [le_bCls hN hw hB h1 h2] at h
    by_contra h3
    exact h fun x hx => (h3 ⟨x, hx⟩).elim
  · rintro ⟨x, hx⟩
    have h1 := ib_neg_mem hN hw
    have h2 : IsBC (cNg w) := isBC_cNg.2 hB
    refine ⟨_, (mem_bAlg hNd).2 ⟨_, h1, h2, rfl⟩, fun h => ?_⟩
    rw [le_bCls hN hw hB h1 h2, bSet_cNg] at h
    exact (mem_sdiff.1 (h x hx)).2 hx

theorem mem_bGen (hw : N w) (hB : IsBC w) : bCls N (bSet w) ∈ bGen N x ↔ x ∈ bSet w := by
  have hNd := hN.definable
  rw [bGen, mem_sep, and_iff_right ((mem_bAlg hNd).2 ⟨w, hw, hB, rfl⟩), mem_val_bCls hNd hw hB]

omit hN in
theorem le_bPos {b c : V} : Le (bPos N) (bLe N) b c ↔
    b ∈ bPos N ∧ c ∈ bPos N ∧ Le (bAlg N) (bLe N) b c := by
  have h : ∀ b, b ∈ bPos N → b ∈ bAlg N := fun b hb => ((mem_sep).1 hb).1
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h b h1, h c h2, h3⟩, fun ⟨h1, h2, _, _, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem isPoset_bPos : IsPoset (bPos N) (bLe N) := by
  have hNd := hN.definable
  have h : ∀ b, b ∈ bPos N → ∃ w, N w ∧ IsBC w ∧ b = bCls N (bSet w) := fun b hb =>
    (mem_bAlg hNd).1 ((mem_sep).1 hb).1
  refine ⟨?_, fun p hp => ?_, fun p q r h1 h2 => ?_⟩
  · have h1 := ib_cAt_mem hN (empty_mem_FinSeq (omega : V))
    have h2 : IsBC (cAt (∅ : V)) := isBC_cAt.2 (empty_mem_FinSeq _)
    refine ⟨_, (mem_bPos hN h1 h2).2 ⟨lam omega fun _ => ∅, ?_⟩⟩
    rw [bSet_cAt (empty_mem_FinSeq _), mem_sep]
    exact ⟨mem_Rl.2 ((isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact empty_mem_omega),
      fun _ h => (notMem_empty _ h).elim⟩
  · obtain ⟨w, h1, h2, rfl⟩ := h p hp
    exact le_bPos.2 ⟨hp, hp, (le_bCls hN h1 h2 h1 h2).2 (Subset.refl _)⟩
  · rw [le_bPos] at h1 h2 ⊢
    refine ⟨h1.1, h2.2.1, ?_⟩
    obtain ⟨w, h3, h4, rfl⟩ := h p h1.1
    obtain ⟨v, h5, h6, rfl⟩ := h q h1.2.1
    obtain ⟨u, h7, h8, rfl⟩ := h r h2.2.1
    rw [le_bCls hN h3 h4 h7 h8]
    exact Subset.trans ((le_bCls hN h3 h4 h5 h6).1 h1.2.2) ((le_bCls hN h5 h6 h7 h8).1 h2.2.2)

/-- The set `G_x` is an `N`-generic filter on the algebra. -/
theorem isGenericOver_bGen (hx : x ∈ Rl V) : IsGenericOver N (bPos N) (bLe N) (bGen N x) := by
  have hNd := hN.definable
  have hG : ∀ b, b ∈ bGen N x → ∃ w, N w ∧ IsBC w ∧ b = bCls N (bSet w) ∧ x ∈ bSet w :=
    fun b hb => by
      obtain ⟨w, h1, h2, rfl⟩ := (mem_bAlg hNd).1 ((mem_sep).1 hb).1
      exact ⟨w, h1, h2, rfl, (mem_bGen hN h1 h2).1 hb⟩
  have hP : ∀ b, b ∈ bPos N → ∃ w, N w ∧ IsBC w ∧ b = bCls N (bSet w) := fun b hb =>
    (mem_bAlg hNd).1 ((mem_sep).1 hb).1
  refine ⟨fun b hb => ?_, fun p q hp hpq => ?_, fun p q hp hq => ?_, fun D hD hDP hDd => ?_⟩
  · obtain ⟨w, h1, h2, rfl, h3⟩ := hG b hb
    exact (mem_bPos hN h1 h2).2 ⟨x, h3⟩
  · obtain ⟨w, h1, h2, rfl, h3⟩ := hG p hp
    obtain ⟨v, h4, h5, rfl⟩ := hP q hpq.2.1
    exact (mem_bGen hN h4 h5).2 ((le_bCls hN h1 h2 h4 h5).1 (le_bPos.1 hpq).2.2 x h3)
  · obtain ⟨w, h1, h2, rfl, h3⟩ := hG p hp
    obtain ⟨v, h4, h5, rfl, h6⟩ := hG q hq
    have h7 : N (andC w v) :=
      ib_neg_mem hN (ib_orC_mem hN (ib_neg_mem hN h1) (ib_neg_mem hN h4))
    have h8 : IsBC (andC w v) := isCodeOn_andC.2 ⟨h2, h5⟩
    have h9 : ∀ y, y ∈ bSet (andC w v) ↔ y ∈ bSet w ∧ y ∈ bSet v := fun y => by
      rw [mem_bSet, mem_bSet, mem_bSet, trC_andC]; tauto
    have h10 := (mem_bPos hN h7 h8).2 ⟨x, (h9 x).2 ⟨h3, h6⟩⟩
    exact ⟨_, (mem_bGen hN h7 h8).2 ((h9 x).2 ⟨h3, h6⟩),
      le_bPos.2 ⟨h10, (mem_bPos hN h1 h2).2 ⟨x, h3⟩,
        (le_bCls hN h7 h8 h1 h2).2 fun y hy => ((h9 y).1 hy).1⟩,
      le_bPos.2 ⟨h10, (mem_bPos hN h4 h5).2 ⟨x, h6⟩,
        (le_bCls hN h7 h8 h4 h5).2 fun y hy => ((h9 y).1 hy).2⟩⟩
  · -- the union of the elements of `D` is `ω^ω`
    obtain ⟨w, h1, h2, h3⟩ := ib_exists_sup hN hD fun b hb => ((mem_sep).1 (hDP b hb)).1
    by_cases h4 : x ∈ bSet w
    · obtain ⟨b, hb, u, hu, hxu⟩ := (h3 x).1 h4
      exact ⟨b, (mem_sep).2 ⟨((mem_sep).1 (hDP b hb)).1, u, hu, hxu⟩, hb⟩
    · have h5 := ib_neg_mem hN h1
      have h6 : IsBC (cNg w) := isBC_cNg.2 h2
      obtain ⟨q, hq, hle⟩ := hDd _ ((mem_bPos hN h5 h6).2
        ⟨x, by rw [bSet_cNg, mem_sdiff]; exact ⟨hx, h4⟩⟩)
      obtain ⟨v, h7, h8, rfl⟩ := hP q (hDP q hq)
      obtain ⟨y, hy⟩ := (mem_bPos hN h7 h8).1 (hDP _ hq)
      have h9 := (le_bCls hN h7 h8 h5 h6).1 (le_bPos.1 hle).2.2 y hy
      rw [bSet_cNg, mem_sdiff] at h9
      exact (h9.2 ((h3 y).2 ⟨_, hq, (mem_val_bCls hNd h7 h8).2 hy⟩)).elim

/-- The set `G_x` contains one of two complements. -/
theorem bGen_ultra (hx : x ∈ Rl V) {b c : V} (h : IsComplB (bAlg N) (bLe N) b c) :
    b ∈ bGen N x ∨ c ∈ bGen N x := by
  have hNd := hN.definable
  obtain ⟨hb, hc, -, h⟩ := h
  obtain ⟨w, h1, h2, rfl⟩ := (mem_bAlg hNd).1 hb
  obtain ⟨v, h3, h4, rfl⟩ := (mem_bAlg hNd).1 hc
  rw [mem_bGen hN h1 h2, mem_bGen hN h3 h4]
  have h5 := ib_orC_mem hN h1 h3
  have h6 : IsBC (orC w v) := isCodeOn_orC.2 ⟨h2, h4⟩
  have h7 : ∀ y, y ∈ bSet (orC w v) ↔ y ∈ bSet w ∨ y ∈ bSet v := fun y => by
    rw [mem_bSet, mem_bSet, mem_bSet, trC_orC]; tauto
  have h8 := ib_cAt_mem hN (empty_mem_FinSeq (omega : V))
  have h9 : IsBC (cAt (∅ : V)) := isBC_cAt.2 (empty_mem_FinSeq _)
  have h10 := h _ ((le_bCls hN h1 h2 h5 h6).2 fun y hy => (h7 y).2 (.inl hy))
    ((le_bCls hN h3 h4 h5 h6).2 fun y hy => (h7 y).2 (.inr hy)) _
      ((mem_bAlg hNd).2 ⟨_, h8, h9, rfl⟩)
  refine (h7 x).1 ((le_bCls hN h8 h9 h5 h6).1 h10 x ?_)
  rw [bSet_cAt (empty_mem_FinSeq _), mem_sep]
  exact ⟨hx, fun _ h => (notMem_empty _ h).elim⟩

include hc

theorem bPos_mem : N (bPos N) := by
  have := hN.zfc
  have hB := bAlg_mem hN hc
  have hR := bLe_mem hN hc
  refine hN.sep_mem hB ((by prove_def : DP fun d : Fin 1 → classSub N =>
    ∃ c, c ∈ (⟨_, hB⟩ : classSub N) ∧
      ¬ Le (⟨_, hB⟩ : classSub N) ⟨_, hR⟩ (d 0) c).congr fun d => ?_)
  have h1 : ∀ c : classSub N, Le (bAlg N) (bLe N) ((d 0 : classSub N) : V) c ↔
      Le (⟨_, hB⟩ : classSub N) ⟨_, hR⟩ (d 0) c := fun c =>
    hN.emb.le_iff (P := ⟨_, hB⟩) (R := ⟨_, hR⟩)
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨⟨c, hN.trans _ _ hB hc⟩, hN.emb.mem_iff.1 hc, fun h2 => h ((h1 ⟨c, _⟩).2 h2)⟩
  · rintro ⟨c, hc, h⟩; exact ⟨c, hN.emb.mem_iff.2 hc, fun h2 => h ((h1 c).1 h2)⟩

theorem genData_bGen (hx : x ∈ Rl V) : GenData N (bPos N) (bLe N) (bGen N x) :=
  ⟨hN, bPos_mem hN hc, bLe_mem hN hc, isPoset_bPos hN, isGenericOver_bGen hN hx⟩

end Genericity

/-! ### The real given by a filter -/

/-- The real that is given by the filter `G`, for a set `S` of pairs of equivalent codes: the union
of the `s ∈ ω^{<ω}` such that some `b ∈ G` has an element `u` with `(u, (0, s)) ∈ S`. -/
noncomputable def rlOf (G S : V) : V :=
  sep (prod omega omega) fun p => ∃ s b u, s ∈ FinSeq (omega : V) ∧ p ∈ s ∧ b ∈ G ∧ u ∈ b ∧
    opair u (cAt s) ∈ S

@[defn] protected theorem DT.rlOf {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => rlOf (f c) (g c) := by unfold Woodin2019.rlOf; prove_def

@[defnu] protected theorem UT.rlOf {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (hg : UT g) : UT fun A c => rlOf (f A c) (g A c) := by unfold Woodin2019.rlOf; prove_up

theorem map_rlOf {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (G S : W) : e (rlOf G S) = rlOf (e G) (e S) := by
  rw [rlOf, e.map_sep (P' := fun p => ∃ s b u, s ∈ FinSeq (omega : U) ∧ p ∈ s ∧ b ∈ e G ∧
    u ∈ b ∧ opair u (cAt s) ∈ e S) fun p _ => ?_, e.map_prod, e.map_omega]
  · rfl
  have h4 : e (FinSeq omega) = FinSeq omega := by rw [e.map_FinSeq, e.map_omega]
  constructor
  · rintro ⟨s, b, u, h5, h6, h7, h8, h9⟩
    rw [← h4] at h5
    obtain ⟨s, k5, rfl⟩ := e.mem_map.1 h5
    obtain ⟨b, k7, rfl⟩ := e.mem_map.1 h7
    obtain ⟨u, k8, rfl⟩ := e.mem_map.1 h8
    refine ⟨s, b, u, k5, e.mem_iff.1 h6, k7, k8, e.mem_iff.1 ?_⟩
    rw [e.map_opair, map_cAt]; exact h9
  · rintro ⟨s, b, u, h5, h6, h7, h8, h9⟩
    refine ⟨e s, e b, e u, h4 ▸ e.mem_iff.2 h5, e.mem_iff.2 h6, e.mem_iff.2 h7,
      e.mem_iff.2 h8, ?_⟩
    rw [← map_cAt, ← e.map_opair]; exact e.mem_iff.2 h9

/-- The real `x` is given by its filter `G_x`: it is the union of the `s` with `[(0, s)] ∈ G_x`. -/
theorem rlOf_bGen {N : V → Prop} (hN : IsInnerModel N) {l x : V} (hl : IsLim l)
    (hBl : rk (bAlg N ∪ repl (FinSeq omega) cAt) ∈ l) (hx : x ∈ Rl V) :
    rlOf (bGen N x) (simS N l) = x := by
  have hNd := hN.definable
  have hNd' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  have hVb : ∀ b, b ∈ bAlg N → ∀ u, u ∈ b → u ∈ Vs l := fun b hb u hu =>
    isTrans_Vs hl.1 _ ((mem_Vs hl.1).2 (hl.1.trans (rk_mem (mem_union.2 (.inl hb))) hBl)) _ hu
  have hVs : ∀ s, s ∈ FinSeq (omega : V) → cAt s ∈ Vs l := fun s hs => (mem_Vs hl.1).2
    (hl.1.trans (rk_mem (mem_union.2 (.inr (mem_repl_of_mem hs)))) hBl)
  refine Eq.symm ?_
  refine SetModel.ext fun p => ?_
  rw [rlOf, mem_sep]
  constructor
  · intro hp
    have hxf := mem_Rl.1 hx
    refine ⟨hxf.1 p hp, ?_⟩
    obtain ⟨n, j, hn, -, rfl⟩ := mem_prod.1 (hxf.1 p hp)
    have hsn := succ_mem_omega hn
    have h2 := hxf.rst_mem_FinSeq hsn
    have h3 := ib_cAt_mem hN h2
    have h4 : IsBC (cAt (rst x (succ n))) := isBC_cAt.2 h2
    have h5 : bCls N (bSet (cAt (rst x (succ n)))) ∈ bGen N x := by
      rw [mem_bGen hN h3 h4, bSet_cAt h2, mem_sep]
      exact ⟨hx, rst_subset⟩
    obtain ⟨u, hu⟩ := exists_mem_bCls hNd h3 h4
    have hu' := (mem_bCls hNd).1 hu
    refine ⟨_, _, u, h2, ?_, h5, hu, ?_⟩
    · have h6 := (hxf.rst (mem_omega_subset hsn)).opair_app_mem (mem_succ.2 (.inr rfl))
      rwa [hxf.app_rst (mem_omega_subset hsn) (mem_succ.2 (.inr rfl)),
        ← (hxf.opair_mem_iff hn).1 hp] at h6
    · exact (mem_simS hN hl (hVb _ ((mem_sep).1 h5).1 u hu) (hVs _ h2) hu'.2.1 h3).2
        ⟨hu'.2.2.1, h4, hu'.2.2.2⟩
  · rintro ⟨-, s, b, u, hs, hps, hb, hu, h2⟩
    obtain ⟨-, -, -, -, h3⟩ := mem_simS' hN hl.1 h2
    obtain ⟨hb, u', hu', hxu⟩ := (mem_sep).1 hb
    obtain ⟨w, h4, h5, rfl⟩ := (mem_bAlg hNd).1 hb
    rw [((mem_bCls hNd).1 hu').2.2.2, ← ((mem_bCls hNd).1 hu).2.2.2, h3.2.2, bSet_cAt hs,
      mem_sep] at hxu
    exact hxu.2 p hps

/-! ### The algebra `B_∞` -/

/-- **Remark 1.48** (`rem:1.48`). The elements of the algebra `B_∞` are the equivalence classes
`[w]_∞`, and two codes have the same class if and only if `w ∼_∞ v`. The algebra is that of
Definition 1.47(3) (`def:1.47`), and the class `[w]_∞` that of Definition 1.47(4). -/
theorem remark1_48 : (∀ b : V, b ∈ bAlg (fun _ : V => True) ↔
      ∃ w, IsBC w ∧ b = bCls (fun _ => True) (bSet w)) ∧
    ∀ w v : V, IsBC w → IsBC v →
      (bCls (fun _ => True) (bSet w) = bCls (fun _ => True) (bSet v) ↔ SimB w v) := by
  have hd : DP fun _ : Fin 1 → V => True := .const _
  refine ⟨fun b => (mem_bAlg hd).trans (by simp), fun w v hw hv => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact ⟨hw, hv, bCls_inj hd trivial hw h⟩
  · rw [h.2.2]

/-- **Definition 1.47(3)** (`txt:1.47-complete`), the claim that `B_∞` is a complete Boolean
algebra. In ZF it is equivalent to the statement that every set `A ⊆ ω^ω` is `∞`-Borel: the least
upper bound of the classes of the codes for the sets `{x}` with `x ∈ A` can only be the class of a
code for `A`. So the claim needs a part of the axiom of choice. -/
theorem text1_47_complete :
    IsCompleteBA (bAlg fun _ : V => True) (bLe fun _ => True) ↔
      ∀ A : V, A ⊆ Rl V → IsInftyBorel A := by
  have hd : DP fun _ : Fin 1 → V => True := .const _
  constructor
  · intro h A hA
    have hd' : DT fun c : Fin 1 → V => bCls (fun _ => True) (bSet (sgC (c 0))) := by
      unfold bCls; prove_def
    have hB : ∀ {w : V}, IsBC w → bCls (fun _ => True) (bSet w) ∈ bAlg fun _ : V => True :=
      fun hw => (mem_bAlg hd).2 ⟨_, trivial, hw, rfl⟩
    have hle : ∀ {w v : V}, IsBC w → IsBC v → (Le (bAlg fun _ => True) (bLe fun _ => True)
        (bCls (fun _ => True) (bSet w)) (bCls (fun _ => True) (bSet v)) ↔ bSet w ⊆ bSet v) :=
      fun hw hv => ⟨fun h => (mem_bLe hd trivial hw trivial hv).1 h.2.2,
        fun h => ⟨hB hw, hB hv, (mem_bLe hd trivial hw trivial hv).2 h⟩⟩
    obtain ⟨s, hs, h1, h2⟩ := h.2.2.2.1 (repl A fun x => bCls (fun _ => True) (bSet (sgC x)))
      fun b hb => by
        obtain ⟨x, hx, rfl⟩ := (mem_repl hd').1 hb
        exact hB (isBC_sgC (hA x hx))
    obtain ⟨w, -, hw, rfl⟩ := (mem_bAlg hd).1 hs
    refine ⟨w, hw, SetModel.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · exact (hle (isBC_sgC (hA y hy)) hw).1 (h1 _ ((mem_repl hd').2 ⟨y, hy, rfl⟩)) y
        ((mem_bSet_sgC (hA y hy)).2 rfl)
    · -- otherwise the complement of `{y}` is an upper bound that does not contain `y`
      by_contra hyA
      have hyR := bSet_subset y hy
      have h3 := (hle hw (isBC_cNg.2 (isBC_sgC hyR))).1 (h2 _ (hB (isBC_cNg.2 (isBC_sgC hyR)))
        fun b hb => by
          obtain ⟨x, hx, rfl⟩ := (mem_repl hd').1 hb
          refine (hle (isBC_sgC (hA x hx)) (isBC_cNg.2 (isBC_sgC hyR))).2 fun z hz => ?_
          obtain rfl := (mem_bSet_sgC (hA x hx)).1 hz
          rw [bSet_cNg, mem_sdiff, mem_bSet_sgC hyR]
          exact ⟨hA z hx, fun h => hyA (h ▸ hx)⟩) y hy
      rw [bSet_cNg, mem_sdiff, mem_bSet_sgC hyR] at h3
      exact h3.2 rfl
  · intro h
    let e : EndEmb V V := ⟨id, fun _ _ => .rfl, Function.injective_id, fun _ u _ => ⟨u, rfl⟩⟩
    refine isCompleteBA_bAlg hd e (fun _ _ => trivial) rfl rfl fun X _ => ?_
    obtain ⟨w, hw, hw'⟩ := h (sep (Rl V) fun x => ∃ b, b ∈ X ∧ ∃ u, u ∈ b ∧ x ∈ bSet u)
      fun _ hx => ((mem_sep).1 hx).1
    refine ⟨w, trivial, hw, fun x => ?_⟩
    rw [← hw', mem_sep]
    exact and_iff_right_of_imp fun ⟨_, _, _, _, hx⟩ => bSet_subset _ hx

/-- **Definition 1.47(3)** (`txt:1.47-choice`): if `ω^ω` can be wellordered, then `B_∞` is a
complete Boolean algebra. -/
theorem text1_47_choice {R : V} (hR : IsWellOn R (Rl V)) :
    IsCompleteBA (bAlg fun _ : V => True) (bLe fun _ => True) :=
  text1_47_complete.2 fun _ hA => remark1_46 hR hA

/-! ### The genericity lemma -/

variable {N : V → Prop}

/-- **Lemma 1.52(1)** (`lem:1.52(1)`). If the inner model `N` of ZFC is `(∼_∞)`-closed, then
`B_∞^N` is an element of `N`, and it is a complete Boolean algebra in `N`. -/
theorem lemma1_52_1 (hN : IsInnerModel N) (hc : IsSimClosed N) :
    haveI := hN.zfc
    ∃ (hB : N (bAlg N)) (hR : N (bLe N)),
      IsCompleteBA (V := classSub N) ⟨bAlg N, hB⟩ ⟨bLe N, hR⟩ := by
  have := hN.zfc
  exact ⟨bAlg_mem hN hc, bLe_mem hN hc, isCompleteBA_bAlg hN.definable hN.emb
    (fun w hw => (map_cNg hN.emb ⟨w, hw⟩) ▸ Subtype.property _) rfl rfl
      fun X hXB => ib_exists_sup hN X.property (hN.emb.subset_iff.2 hXB)⟩

/-- **Lemma 1.52(2)** (`lem:1.52(2)`, the `∞`-Borel genericity lemma). If the inner model `N` of ZFC
is `(∼_∞)`-closed and `x ∈ ω^ω`, then the set `G_x` of the `[w] ∈ B_∞^N` with `x ∈ A_w` is an
`N`-generic ultrafilter on `B_∞^N`, and `N[x] = N[G_x]`.

As in part (1), a sequence of codes in `N` has a code in `N` for the union of its sets. This union
is `ω^ω` for a set of codes that is dense in the algebra, so that `x` belongs to one of its sets.

A filter is generic when it meets the dense sets of the model. The notes argue with maximal antichains,
and their argument applies to a dense set. -/
theorem lemma1_52_2 (hN : IsInnerModel N) (hc : IsSimClosed N) {x : V} (hx : x ∈ Rl V) :
    IsGenUltra N (bAlg N) (bLe N) (bGen N x) ∧ ∀ y, adjCls N x y ↔ extCls N (bGen N x) y := by
  have hzfc := hN.zfc
  have hNd := hN.definable
  have hNd' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := hN.dp
  have hG := genData_bGen hN hc hx
  have hB := bAlg_mem hN hc
  refine ⟨⟨isGenericOver_bGen hN hx, fun b c h => bGen_ultra hN hx h⟩, ?_⟩
  refine adjCls_iff_extCls hG ?_ (isOrd_rk (bAlg N)).succ ?_
  · have hM := hG.isInnerModel
    have := hM.zfc
    obtain ⟨l, hl, hBl, -⟩ := exists_add_omega (isOrd_rk (bAlg N ∪ repl (FinSeq omega) cAt))
    have h1 := map_rlOf hM.emb ⟨_, hG.extCls_filter⟩ ⟨_, hG.extCls_of_mem (simS_mem hc hl.1)⟩
    have h2 : _ = x := h1.trans (rlOf_bGen hN hl hBl hx)
    exact (congrArg (extCls N (bGen N x)) h2).mp (Subtype.property _)
  · -- `G_x` is the set of the `b ∈ B_∞^N` with `x ∈ A_w` for some `w ∈ b`
    let K := InL (opair (sep (Vs (succ (rk (bAlg N)))) N) x)
    let e := InL.emb (opair (sep (Vs (succ (rk (bAlg N)))) N) x)
    have h1 : K (bAlg N) := (inL_left _ _).mem ((mem_sep).2 ⟨mem_Vs_succ_rk _, hB⟩)
    have h2 : K x := inL_right _ _
    have h3 : e (sep (⟨_, h1⟩ : classSub K) fun b => ∃ w, w ∈ b ∧
        (⟨x, h2⟩ : classSub K) ∈ bSet w) = bGen N x :=
      e.map_sep (P' := fun b => ∃ w, w ∈ b ∧ x ∈ bSet w) fun b _ => by
        rw [e.exists_mem]
        exact exists_congr fun w => and_congr_right fun _ => mem_bSet_emb e (x := ⟨x, h2⟩)
    exact h3 ▸ Subtype.property _

end Woodin2019
