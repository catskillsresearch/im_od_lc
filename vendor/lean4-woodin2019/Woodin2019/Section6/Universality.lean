module

public import Woodin2019.Section6.ClassMaps
public import Woodin2019.Section6.Uniqueness
public import Woodin2019.Section1.LargeCardinals
public import SetModel.Reflection.SectionTrees

/-!
# The universality theorems

Theorems 6.17 and 6.18 of the notes.

* `theorem6_17`: an inner model `N` with the `δ`-approximation property contains `U ∩ N`, for every
  `δ`-complete ultrafilter `U` on `λ ≥ δ`.
* `imF N j η`: the function `F(A) = j(A) ∩ η^{<ω}` on `P(η^{<ω}) ∩ N`.
* `derExt_mem_of`, `inter_mem_of_derExt_mem`: the `N`-extender of length `η` defined by `j` and the
  function `imF N j η` are computed from each other in `N`.
* `theorem6_18`: the Universality Theorem.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Main

variable {V : Type u} [L.Structure V] [IsZFC V] {N M : V → Prop} {j : V → V} {δ η κ : V}

/-- **Theorem 6.17, the Weak Universality Theorem** (`thm:6.17`). Let `δ` be an uncountable regular
cardinal and let `N` be an inner model with the `δ`-approximation property. If `λ ≥ δ` is an ordinal
and `U` is a `δ`-complete ultrafilter on `λ`, then `U ∩ N ∈ N`. -/
theorem theorem6_17 (hN : IsInnerModel N) (hδ : IsReg δ) (hω : omega ∈ δ) (ha : HasApprox N δ)
    {lam U : V} (hl : IsOrd lam) (_ : δ ⊆ lam) (hU : IsUF U lam) (hc : IsCompl U lam δ) :
    N (sep U N) := by
  have hS := hδ.smallCard hω
  have hUN : ∀ A, A ∈ sep U N ↔ A ∈ U ∧ N A := fun A => mem_sep hN.definable
  have hlN := hN.ord _ hl
  refine ha _ (fun A hA => ((hUN A).1 hA).2) fun σ hσ hσδ => ?_
  -- the elements of `U` that `σ` determines
  let Z := sep (σ ∪ repl σ fun A => lam \ A) fun A => A ∈ U
  have hZ : ∀ A, A ∈ Z ↔ A ∈ σ ∪ repl σ (fun A => lam \ A) ∧ A ∈ U := fun A => mem_sep
  have h1 : interIn lam Z ∈ U := hc Z (fun A hA => ((hZ A).1 hA).2)
    (SmallCard.subset (fun A hA => ((hZ A).1 hA).1) (hS.union hσδ (SmallCard.repl (by prove_def) hσδ)))
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ ∈ interIn lam Z := by
    by_contra h
    exact hU.empty_notMem ((eq_empty_iff.2 fun z hz => h ⟨z, hz⟩) ▸ h1)
  obtain ⟨hξl, hξ⟩ := mem_interIn.1 hξ
  have h2 : sep U N ∩ σ = sep σ fun A => A ⊆ lam ∧ ξ ∈ A := SetModel.ext fun A => by
    rw [mem_inter, hUN, mem_sep]
    constructor
    · rintro ⟨⟨hA, -⟩, hAσ⟩
      exact ⟨hAσ, hU.subset A hA, hξ A ((hZ A).2 ⟨mem_union.2 (.inl hAσ), hA⟩)⟩
    · rintro ⟨hAσ, hAl, hξA⟩
      refine ⟨⟨(hU.ultra A hAl).resolve_right fun h => ?_, hN.trans _ _ hσ hAσ⟩, hAσ⟩
      exact (mem_sdiff.1 (hξ _ ((hZ _).2 ⟨mem_union.2 (.inr (mem_repl_of_mem hAσ)), h⟩))).2 hξA
  rw [h2]
  exact hN.s1T_mem (f := fun A (c : Fin 3 → A) => sep (c 0) fun A => A ⊆ c 1 ∧ c 2 ∈ A)
    (by prove_s1) ![σ, lam, ξ] fun i => by
      fin_cases i
      exacts [hσ, hlN, hN.trans _ _ hlN hξl]

end Main

/-! ### The function `F` of the Universality Theorem -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The function `F(A) = j(A) ∩ η^{<ω}` on the set `P(η^{<ω}) ∩ N`. -/
noncomputable def imF (N : V → Prop) (j : V → V) (η : V) : V :=
  lam (sep (power (FinSeq η)) N) fun A => j A ∩ FinSeq η

/-- The set of the pairs `(i, k)` with `t(i) ∈ t(k)`, for a finite sequence `t`. -/
noncomputable def ordPat (t : V) : V :=
  sep (prod (dom t) (dom t)) fun p => ∃ i, i ∈ dom t ∧ ∃ k, k ∈ dom t ∧ p = opair i k ∧
    app t i ∈ app t k

theorem S1T.ordPat {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) :
    S1T fun A c => ordPat (f A c) := by
  have hf1 := hf.comp_init
  have hf2 := hf1.comp_init
  have hf3 := hf2.comp_init
  unfold Woodin2019.ordPat; prove_s1

/-- The set of the ranges of the sequences in `A ∩ l^{<ω}` with length `n` and order pattern `p`. -/
noncomputable def patSet (l A n p : V) : V := sep (fins l) fun z => ∃ t, t ∈ FinSeq l ∧ t ∈ A ∧
  dom t = n ∧ ran t = z ∧ ordPat t = p

@[defn] protected theorem DT.ordPat {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => ordPat (f c) := by unfold Woodin2019.ordPat; prove_def

@[defn] protected theorem DT.patSet {n : ℕ} {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DT fun c => patSet (f c) (g c) (h c) (k c) := by
  unfold Woodin2019.patSet; prove_def

theorem S1T.patSet {n : ℕ} {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) (hg : S1T g)
    (hh : S1T h) (hk : S1T k) : S1T fun A c => patSet (f A c) (g A c) (h A c) (k A c) := by
  have hf1 := hf.comp_init
  have hg1 := hg.comp_init.comp_init
  have hh1 := hh.comp_init.comp_init
  have hk1 := hk.comp_init.comp_init
  unfold Woodin2019.patSet
  refine S1T.sep (by prove_s1) (D1.bex (by prove_s1) ?_)
  exact D1.and (by prove_s1) (D1.and (by prove_s1) (D1.and (by prove_s1)
    (D1.eq (S1T.ordPat (.var _)) hk1)))

theorem mem_patSet {l A n p z : V} : z ∈ patSet l A n p ↔ z ∈ fins l ∧ ∃ t, t ∈ FinSeq l ∧ t ∈ A ∧
    dom t = n ∧ ran t = z ∧ ordPat t = p := mem_sep

theorem opair_mem_ordPat {t i k : V} :
    opair i k ∈ ordPat t ↔ (i ∈ dom t ∧ k ∈ dom t) ∧ app t i ∈ app t k := by
  refine (mem_sep).trans ?_
  rw [opair_mem_prod]
  constructor
  · rintro ⟨h, i', -, k', -, h1, h2⟩
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    exact ⟨h, h2⟩
  · rintro ⟨h, h2⟩
    exact ⟨h, i, h.1, k, h.2, rfl, h2⟩

/-- A finite sequence of ordinals is determined by its length, its range and its order pattern. -/
theorem eq_of_ordPat {t t' n X Y : V} (hX : IsOrd X)
    (hY : IsOrd Y) (ht : IsFunc t n X) (ht' : IsFunc t' n Y) (hr : ran t' = ran t)
    (hp : ordPat t' = ordPat t) : t' = t := by
  have hiff : ∀ i k, i ∈ n → k ∈ n → (app t' i ∈ app t' k ↔ app t i ∈ app t k) := by
    intro i k hi hk
    have h := opair_mem_ordPat (t := t) (i := i) (k := k)
    rw [← hp, opair_mem_ordPat, ht.dom_eq, ht'.dom_eq] at h
    exact ⟨fun h1 => (h.1 ⟨⟨hi, hk⟩, h1⟩).2, fun h1 => (h.2 ⟨⟨hi, hk⟩, h1⟩).2⟩
  have hran : ∀ {s Z : V}, IsFunc s n Z → ∀ i, i ∈ n → app s i ∈ ran s := fun hs i hi =>
    mem_ran.2 ⟨i, hs.opair_app_mem hi⟩
  have hran' : ∀ {s Z : V}, IsFunc s n Z → ∀ y, y ∈ ran s → ∃ i, i ∈ n ∧ y = app s i := by
    intro s Z hs y hy
    obtain ⟨i, hi⟩ := mem_ran.1 hy
    have h1 := (opair_mem_prod.1 (hs.1 _ hi)).1
    exact ⟨i, h1, (hs.opair_mem_iff h1).1 hi⟩
  have key : ∀ a i, i ∈ n → app t i = a → app t' i = a := by
    refine mem_induction (P := fun a => ∀ i, i ∈ n → app t i = a → app t' i = a) (by prove_def)
      fun a ih i hi hia => ?_
    have h1 : IsOrd (app t i) := hX.mem (ht.app_mem hi)
    have h2 : IsOrd (app t' i) := hY.mem (ht'.app_mem hi)
    rcases h2.trichotomy h1 with h | h | h
    · obtain ⟨k, hk, h3⟩ := hran' ht _ (hr ▸ hran ht' i hi)
      rw [h3] at h
      have h4 := ih _ (hia ▸ h) k hk rfl
      have h5 := (hiff k i hk hi).2 h
      rw [h4, h3] at h5
      exact (mem_irrefl _ h5).elim
    · exact h.trans hia
    · obtain ⟨k, hk, h3⟩ := hran' ht' _ (hr ▸ hran ht i hi)
      rw [h3] at h
      have h4 := (hiff k i hk hi).1 h
      have h5 := ih _ (hia ▸ h4) k hk rfl
      rw [← h5, h3] at h4
      exact (mem_irrefl _ h4).elim
  exact IsFn.ext (x := n) ht'.isFn ht.isFn fun i hi => key _ i hi rfl

/-- The order pattern of a finite sequence is a hereditarily finite set. -/
theorem ordPat_mem_Vs {t n X : V} (hn : n ∈ (omega : V)) (ht : IsFunc t n X) :
    ordPat t ∈ Vs (omega : V) := by
  have h1 := ord_mem_Vs (isLim_omega (V := V)) hn
  refine isTrans_mem_Vs isLim_omega (fun p hp => ?_) (prod_mem_Vs isLim_omega h1 h1)
  have h2 := ((mem_sep).1 hp).1
  rwa [ht.dom_eq] at h2

end Defs

section Main

variable {V : Type u} [L.Structure V] [IsZFC V] {N M : V → Prop} {j : V → V} {δ η κ : V}

omit [IsZFC V] in
theorem IsClassEmb.dt_app (h : IsClassEmb j N M) {m : ℕ} {f : (Fin m → V) → V} (hf : DT f) :
    DT fun c => j (f c) := h.def_j.subst (t := fun _ => _) fun _ => hf

theorem FinSeq_mem (hN : IsInnerModel N) {x : V} (hx : N x) : N (FinSeq x) :=
  hN.s1T_mem (f := fun A (c : Fin 1 → A) => FinSeq (c 0)) (by prove_s1) ![x]
    fun i => by fin_cases i; exact hx

theorem app_imF (h : IsClassEmb j N M) {A : V} (hA : A ∈ sep (power (FinSeq η)) N) :
    app (imF N j η) A = j A ∩ FinSeq η :=
  app_lam hA (DT.inter (h.dt_app (.var 0)) (.const _))

theorem mem_dom_imF (hN : IsInnerModel N) {A : V} :
    A ∈ sep (power (FinSeq η)) N ↔ A ⊆ FinSeq η ∧ N A := by
  rw [mem_sep hN.definable, mem_power]

/-- The main step of the proof of Theorem 6.18: if `F(A) = j(A) ∩ η^{<ω}` belongs to `N` for all `A`
in `P(η^{<ω}) ∩ N`, then the function `F` belongs to `N`, by the `δ`-approximation property. For a small
set `σ ∈ N` of sets `A`, one set of sequences codes the elements of `σ`. -/
theorem imF_mem (h : IsClassEmb j N M) (hN : IsInnerModel N) (hM : IsInnerModel M) (hδ : IsReg δ)
    (ha : HasApprox N δ) (hη : IsOrd η) (hκ : ∀ ξ, ξ ∈ κ → j ξ = ξ) (hδκ : δ ⊆ κ) (hκη : κ ∈ η)
    (h1 : ∀ A, N A → A ⊆ FinSeq η → N (j A ∩ FinSeq η)) : N (imF N j η) := by
  have hηN := hN.ord _ hη
  have hFN := FinSeq_mem hN hηN
  have hjd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => j (f c) := fun hf => h.dt_app hf
  have hD := fun A => mem_dom_imF hN (η := η) (A := A)
  have hjF : DT fun c : Fin 1 → V => j (c 0) ∩ FinSeq η := DT.inter (hjd (.var 0)) (.const _)
  have hjη : FinSeq η ⊆ FinSeq (j η) := FinSeq_mono (h.subset_map hN hM hη)
  -- the restrictions of the function to small sets
  have key : ∀ σ, N σ → SizeLt σ δ → σ ⊆ sep (power (FinSeq η)) N →
      N (lam σ fun A => j A ∩ FinSeq η) := by
    intro σ hσ hσδ hσD
    obtain ⟨ζ, g, hζ, hg, ⟨⟨hg1, -⟩, hg2⟩, h2⟩ := hN.exists_enum hσ
    have hζδ := h2 δ hδ.isCard hσδ
    have hζκ : ζ ⊆ κ := fun ξ hξ => hδκ ξ (hδ.1.1.trans hξ hζδ)
    have hζη : ζ ⊆ η := fun ξ hξ => hη.trans (hζκ ξ hξ) hκη
    have hζN := hN.ord _ hζ
    -- the set of sequences that codes `σ`
    let A := sep (FinSeq η) fun t => ∃ ξ, ξ ∈ ζ ∧ ∃ s, s ∈ FinSeq η ∧ t = snoc s ξ ∧ s ∈ app g ξ
    have hAN : N A := hN.s1T_mem (f := fun A (c : Fin 3 → A) => sep (FinSeq (c 0)) fun t =>
      ∃ ξ, ξ ∈ c 1 ∧ ∃ s, s ∈ FinSeq (c 0) ∧ t = snoc s ξ ∧ s ∈ app (c 2) ξ) (by prove_s1)
      ![η, ζ, g] fun i => by fin_cases i <;> assumption
    have hA : ∀ t, t ∈ A ↔ t ∈ FinSeq η ∧ ∃ ξ, ξ ∈ ζ ∧ ∃ s, s ∈ FinSeq η ∧ t = snoc s ξ ∧
      s ∈ app g ξ := fun t => mem_sep
    have hAs : ∀ ξ, ξ ∈ ζ → ∀ s, s ∈ FinSeq η → (s ∈ app g ξ ↔ snoc s ξ ∈ A) := by
      intro ξ hξ s hs
      rw [hA]
      constructor
      · exact fun h3 => ⟨snoc_mem_FinSeq hs (hζη ξ hξ), ξ, hξ, s, hs, rfl, h3⟩
      · rintro ⟨-, ξ', hξ', s', hs', h3, h4⟩
        obtain ⟨rfl, rfl⟩ := snoc_inj hs hs' (hζη ξ hξ) (hζη ξ' hξ') h3
        exact h4
    have hAj : ∀ ξ, ξ ∈ ζ → ∀ s, s ∈ FinSeq (j η) → (s ∈ j (app g ξ) ↔ snoc s ξ ∈ j A) := by
      intro ξ hξ
      have hξN := hN.trans _ _ hζN hξ
      have h3 := (h.d1_iff hN hM (P := fun A (c : Fin 4 → A) => ∀ s, s ∈ FinSeq (c 0) →
        (s ∈ app (c 1) (c 2) ↔ snoc s (c 2) ∈ c 3)) (by prove_s1) ![η, g, ξ, A]
        fun i => by fin_cases i <;> assumption).2 (hAs ξ hξ)
      have h4 : ∀ s, s ∈ FinSeq (j η) → (s ∈ app (j g) (j ξ) ↔ snoc s (j ξ) ∈ j A) := h3
      rwa [← h.map_app hN hM hg hξN, hκ ξ (hζκ ξ hξ)] at h4
    have hB := h1 A hAN fun t ht => ((hA t).1 ht).1
    have h5 : (lam σ fun A => j A ∩ FinSeq η) = lam σ fun y => sep (FinSeq η) fun s =>
        ∀ ξ, ξ ∈ ζ → app g ξ = y → snoc s ξ ∈ j A ∩ FinSeq η := by
      refine IsFn.ext (x := σ) (isFn_lam _ hjF) (isFn_lam _)
        fun y hy => ?_
      rw [app_lam hy hjF, app_lam hy]
      refine SetModel.ext fun s => ?_
      rw [mem_inter, mem_sep]
      constructor
      · rintro ⟨h6, h7⟩
        refine ⟨h7, fun ξ hξ h8 => mem_inter.2 ⟨?_, snoc_mem_FinSeq h7 (hζη ξ hξ)⟩⟩
        exact (hAj ξ hξ s (hjη s h7)).1 (h8.symm ▸ h6)
      · rintro ⟨h6, h7⟩
        obtain ⟨ξ, hξ, rfl⟩ := hg2 y hy
        exact ⟨(hAj ξ hξ s (hjη s h6)).2 (mem_inter.1 (h7 ξ hξ rfl)).1, h6⟩
    rw [h5]
    exact hN.s1T_mem (f := fun A (c : Fin 5 → A) => lam (c 0) fun y => sep (FinSeq (c 1)) fun s =>
      ∀ ξ, ξ ∈ c 2 → app (c 3) ξ = y → snoc s ξ ∈ c 4) (by prove_s1)
      ![σ, η, ζ, g, j A ∩ FinSeq η] fun i => by fin_cases i <;> assumption
  refine ha _ (fun p hp => ?_) fun τ hτ hτδ => ?_
  · obtain ⟨A, hA, rfl⟩ := (mem_lam hjF).1 hp
    exact hN.opair ((hD A).1 hA).2 (h1 A ((hD A).1 hA).2 ((hD A).1 hA).1)
  · have hσ : N (sep (power (FinSeq η)) N ∩ dom τ) := hN.inter (hN.power_mem hFN) (hN.dom hτ)
    have hd : SizeLt (dom τ) δ := by
      refine .mono (leC_of_subset fun a ha => ?_) (SmallCard.repl (F := pfst) (by prove_def) hτδ)
      obtain ⟨b, hb⟩ := mem_dom.1 ha
      exact (mem_repl).2 ⟨_, hb, by simp⟩
    have hs1 : sep (power (FinSeq η)) N ∩ dom τ ⊆ dom τ := fun a ha => (mem_inter.1 ha).2
    have hs2 : sep (power (FinSeq η)) N ∩ dom τ ⊆ sep (power (FinSeq η)) N :=
      fun a ha => (mem_inter.1 ha).1
    have h2 := key _ hσ (SmallCard.subset hs1 hd) hs2
    have h3 : imF N j η ∩ τ = (lam (sep (power (FinSeq η)) N ∩ dom τ) fun A => j A ∩ FinSeq η) ∩ τ :=
      SetModel.ext fun p => by
        rw [mem_inter, mem_inter, imF, mem_lam hjF,
          mem_lam hjF]
        constructor
        · rintro ⟨⟨A, hA, rfl⟩, h4⟩
          exact ⟨⟨A, mem_inter.2 ⟨hA, mem_dom.2 ⟨_, h4⟩⟩, rfl⟩, h4⟩
        · rintro ⟨⟨A, hA, rfl⟩, h4⟩
          exact ⟨⟨A, (mem_inter.1 hA).1, rfl⟩, h4⟩
    exact h3 ▸ hN.inter h2 hτ

/-- The least ordinal `α` with `η ≤ j(α)` is at most `η`. -/
theorem lenBase_spec (h : IsClassEmb j N M) (hN : IsInnerModel N) (hM : IsInnerModel M)
    (hη : IsOrd η) : IsOrd (lenBase j η) ∧ η ⊆ j (lenBase j η) ∧ lenBase j η ⊆ η := by
  obtain ⟨h1, h2, h3⟩ := lst_spec (P := fun α => η ⊆ j α) hη (h.subset_map hN hM hη)
    (DP.subset (.const _) (h.dt_app (.var 0)))
  refine ⟨h1, h2, fun ξ hξ => ?_⟩
  refine ((h1.mem hξ).mem_or_subset hη).resolve_right fun h4 => ?_
  exact h3 η (((hη.mem_or_subset h1).resolve_right fun h5 =>
    mem_irrefl ξ (h4 ξ (h5 ξ hξ)))) (h.subset_map hN hM hη)

theorem dt_derExt_body (h : IsClassEmb j N M) (hN : IsInnerModel N) (X : V) :
    DT fun c : Fin 1 → V => sep X fun Z => N Z ∧ c 0 ∈ j Z :=
  DT.sep (.const _) ((hN.dp (.var _)).and (DP.mem (.var _) (h.dt_app (.var _))))

theorem app_derExt (h : IsClassEmb j N M) (hN : IsInnerModel N) {s : V} (hs : s ∈ fins η) {Z : V} :
    Z ∈ app (derExt N j η) s ↔ Z ⊆ fins (lenBase j η) ∧ N Z ∧ s ∈ j Z := by
  rw [derExt, app_lam hs (dt_derExt_body h hN _),
    mem_sep ((hN.dp (.var _)).and (DP.mem (.const _) (h.dt_app (.var _)))), mem_power]

/-- The `N`-extender of length `η` defined by `j` is computed in `N` from the function
`F(A) = j(A) ∩ η^{<ω}`: for a finite sequence `t` with range `s`, the set `Z` belongs to `E_s` exactly
if `t` belongs to `F({t' : ran(t') ∈ Z})`. -/
theorem derExt_mem_of (h : IsClassEmb j N M) (hN : IsInnerModel N) (hM : IsInnerModel M)
    (hη : IsOrd η) (hF : N (imF N j η)) : N (derExt N j η) := by
  obtain ⟨hl, hl1, hl2⟩ := lenBase_spec h hN hM hη
  set l := lenBase j η with hle
  have hηN := hN.ord _ hη
  have hlN := hN.ord _ hl
  have hD : N (sep (power (fins l)) N) := hN.power_mem (hN.fins hlN)
  have h1 : derExt N j η = lam (fins η) fun s => sep (sep (power (fins l)) N) fun Z =>
      ∀ t, t ∈ FinSeq η → ran t = s → t ∈ app (imF N j η) (sep (FinSeq l) fun t => ran t ∈ Z) := by
    refine IsFn.ext (x := fins η) (isFn_lam _ (dt_derExt_body h hN _)) (isFn_lam _) fun s hs => ?_
    refine SetModel.ext fun Z => ?_
    rw [app_derExt h hN hs, app_lam hs, mem_sep, mem_sep hN.definable, mem_power, ← hle, and_assoc]
    refine and_congr_right fun hZl => and_congr_right fun hZ => ?_
    -- the set of the sequences with range in `Z`, and its image
    have h2 : N (sep (FinSeq l) fun t => ran t ∈ Z) := hN.s1T_mem
      (f := fun A (c : Fin 2 → A) => sep (FinSeq (c 0)) fun t => ran t ∈ c 1) (by prove_s1) ![l, Z]
      fun i => by fin_cases i <;> assumption
    have h3 : j (sep (FinSeq l) fun t => ran t ∈ Z) = sep (FinSeq (j l)) fun t => ran t ∈ j Z :=
      h.map_s1T hN hM (f := fun A (c : Fin 2 → A) => sep (FinSeq (c 0)) fun t => ran t ∈ c 1)
        (by prove_s1) ![l, Z] fun i => by fin_cases i <;> assumption
    have h4 : sep (FinSeq l) (fun t => ran t ∈ Z) ∈ sep (power (FinSeq η)) N :=
      (mem_dom_imF hN).2 ⟨fun t ht => FinSeq_mono hl2 t ((mem_sep).1 ht).1, h2⟩
    rw [app_imF h h4, h3]
    constructor
    · rintro h5 t ht rfl
      exact mem_inter.2 ⟨(mem_sep).2 ⟨FinSeq_mono hl1 t ht, h5⟩, ht⟩
    · intro h5
      obtain ⟨t, ht, rfl⟩ := exists_ran_eq hs
      exact ((mem_sep).1 (mem_inter.1 (h5 t ht rfl)).1).2
  rw [h1]
  exact hN.s1T_mem (f := fun A (c : Fin 5 → A) => lam (c 0) fun s => sep (c 1) fun Z =>
    ∀ t, t ∈ FinSeq (c 2) → ran t = s → t ∈ app (c 3) (sep (FinSeq (c 4)) fun t => ran t ∈ Z))
    (by prove_s1) ![fins η, sep (power (fins l)) N, η, imF N j η, l] fun i => by
      fin_cases i
      exacts [hN.fins hηN, hD, hηN, hF, hlN]

theorem IsClassEmb.map_patSet (h : IsClassEmb j N M) (hN : IsInnerModel N) (hM : IsInnerModel M)
    {l A n p : V} (hl : N l) (hA : N A) (hn : N n) (hp : N p) :
    N (patSet l A n p) ∧ j (patSet l A n p) = patSet (j l) (j A) (j n) (j p) := by
  have hf : S1T.{u} fun A (c : Fin 4 → A) => patSet (c 0) (c 1) (c 2) (c 3) :=
    S1T.patSet (.var _) (.var _) (.var _) (.var _)
  exact ⟨hN.s1T_mem₄ (F := fun _ a b c d => patSet a b c d) hf hl hA hn hp,
    h.map_s1T₄ hN hM (F := fun _ a b c d => patSet a b c d) hf hl hA hn hp⟩

/-- The set `j(A) ∩ η^{<ω}` is computed in `N` from the `N`-extender of length `η` defined by `j`. A
finite sequence of ordinals is coded by its range and its order pattern. -/
theorem inter_mem_of_derExt_mem (h : IsClassEmb j N M) (hN : IsInnerModel N) (hM : IsInnerModel M)
    (hη : IsOrd η) (hE : N (derExt N j η)) {A : V} (hA : N A) : N (j A ∩ FinSeq η) := by
  obtain ⟨hl, hl1, hl2⟩ := lenBase_spec h hN hM hη
  set l := lenBase j η with hle
  have hηN := hN.ord _ hη
  have hlN := hN.ord _ hl
  have h1 : j A ∩ FinSeq η = sep (FinSeq η) fun t => patSet l A (dom t) (ordPat t) ∈
      app (derExt N j η) (ran t) := SetModel.ext fun t => by
    rw [mem_inter, mem_sep, and_comm]
    refine and_congr_right fun ht => ?_
    obtain ⟨hn, htf⟩ := mem_FinSeq_dom ht
    obtain ⟨hnN, hnj⟩ := ld_emb_Vs_omega hN hM h (ord_mem_Vs isLim_omega hn)
    obtain ⟨hpN, hpj⟩ := ld_emb_Vs_omega hN hM h (ordPat_mem_Vs hn htf)
    obtain ⟨hZ, hjZ⟩ := h.map_patSet hN hM hlN hA hnN hpN
    rw [app_derExt h hN (ran_mem_fins_of_mem_FinSeq ht), hjZ, hnj, hpj, mem_patSet]
    have ht' := FinSeq_mono hl1 t ht
    constructor
    · intro htA
      exact ⟨fun z hz => (mem_patSet.1 hz).1, hZ, ran_mem_fins_of_mem_FinSeq ht', t, ht', htA, rfl,
        rfl, rfl⟩
    · rintro ⟨-, -, -, t', h2, h3, h4, h5, h6⟩
      have h7 := (mem_FinSeq_dom h2).2
      rw [h4] at h7
      exact eq_of_ordPat hη ((h.isOrd_iff hN hM hlN).2 hl) htf h7 h5 h6 ▸ h3
  have h2 : S1T.{u} fun B (c : Fin 4 → B) => sep (FinSeq (c 0)) fun t =>
      patSet (c 1) (c 2) (dom t) (ordPat t) ∈ app (c 3) (ran t) :=
    S1T.sep (by prove_s1) (D1.mem (S1T.patSet (.var _) (.var _) (by prove_s1) (S1T.ordPat (.var _)))
      (by prove_s1))
  rw [h1]
  exact hN.s1T_mem₄ (F := fun _ a b c d => sep (FinSeq a) fun t =>
    patSet b c (dom t) (ordPat t) ∈ app d (ran t)) h2 hηN hlN hA hE

/-- **The Universality Theorem for the extender of an embedding** (`thm:6.18`). Let `E` be the
`N`-extender of length `η` defined by an elementary embedding `j : N → M`, which need not be the
ultrapower embedding by `E`, and let `j` fix the ordinals less than `κ`, where `δ ≤ κ < η`. Then
`j(A) ∩ η^{<ω} ∈ N` for all `A ∈ P(η^{<ω}) ∩ N` if and only if `E ∈ N`. This is Theorem 6.18, since
`j(A) ∩ η^{<ω} = π(A) ∩ η^{<ω}` for the ultrapower embedding `π` by `E`. -/
theorem derExt_mem_iff (h : IsClassEmb j N M) (hN : IsInnerModel N) (hM : IsInnerModel M)
    (hδ : IsReg δ) (ha : HasApprox N δ) (hη : IsOrd η) (hκ : ∀ ξ, ξ ∈ κ → j ξ = ξ) (hδκ : δ ⊆ κ)
    (hκη : κ ∈ η) : (∀ A, N A → A ⊆ FinSeq η → N (j A ∩ FinSeq η)) ↔ N (derExt N j η) :=
  ⟨fun h1 => derExt_mem_of h hN hM hη (imF_mem h hN hM hδ ha hη hκ hδκ hκη h1),
    fun hE _ hA _ => inter_mem_of_derExt_mem h hN hM hη hE hA⟩

/-- **Theorem 6.18, the Universality Theorem** (`thm:6.18`). Let `δ` be an uncountable regular
cardinal, and let `N` be an inner model with the `δ`-cover and the `δ`-approximation property. Let `E`
be an `N`-extender of length `η` with ultrapower embedding `π : N → M` and critical point `κ` with
`δ ≤ κ < η`. Then the following are equivalent:

1. `π(A) ∩ η^{<ω} ∈ N` for all `A ∈ P(η^{<ω}) ∩ N`;
2. `E ∈ N`.

The notes print `A ⊂ P(η^{<ω}) ∩ N` in condition 1. The proof takes `A ∈ P(η^{<ω}) ∩ N`, the domain of the
function `F(A) = π(A) ∩ η^{<ω}`.

The critical point of an extender of length `η` is less than `η` by the definition of an extender. The
`δ`-cover property is not used. -/
theorem theorem6_18 (hN : IsInnerModel N) (hδ : IsReg δ) (_ : omega ∈ δ) (_ : HasCover N δ)
    (ha : HasApprox N δ) {E : V} (h : IsUltExt N E η j M) (hκ : IsCritP j κ) (hκη : κ ∈ η)
    (hδκ : δ ⊆ κ) : (∀ A, N A → A ⊆ FinSeq η → N (j A ∩ FinSeq η)) ↔ N E := by
  rw [h.eq]
  exact derExt_mem_iff h.emb hN (h.emb.isInnerModel hN h.def_M h.trans) hδ ha h.isOrd hκ.2.1 hδκ hκη

end Main

end Woodin2019
