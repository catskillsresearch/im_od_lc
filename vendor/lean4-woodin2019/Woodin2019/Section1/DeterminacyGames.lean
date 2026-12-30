module

public import Woodin2019.Defs
public import SetModel.Determinacy.Theta
public import SetModel.Determinacy.ConeMeasure

/-!
# Games on an arbitrary set

* `ld_exists_against`, `ld_follows_unique`: a strategy and the moves of the other player determine
  exactly one play.
* `ld_isDet_of_subset`: if all games on `M` are determined, then all games on a nonempty subset of `M`
  are determined.
* `isOmega1_cardSucc`: in ZF, the ordinal `ω⁺` is the first uncountable ordinal.
* `ld_isImR_omega1`: in ZF, the ordinal `ω₁` is an image of the reals.
* `ld_exists_not_isDet`: in ZF, some game on `ω₁` is not determined.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {M σ E : V}

/-! ### Plays -/

/-- For a strategy `σ` for the moves of `E`, and for a function `x`, there is a play that follows `σ` in
which the other moves are those of `x`. -/
theorem ld_exists_against {x : V} (hσ : IsFunc σ (FinSeq M) M) (hx : IsFunc x omega M) :
    ∃ w, IsFunc w omega M ∧ Follows σ E w ∧
      ∀ n, n ∈ (omega : V) → n ∉ E → app w n = app x n := by
  classical
  obtain ⟨w, hw, h⟩ :=
    exists_play (M := M) (fun s => if dom s ∈ E then app σ s else app x (dom s))
      (.ite (by prove_def) (by prove_def) (by prove_def)) fun s hs => by
      split
      · exact hσ.app_mem hs
      · obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
        exact hx.app_mem (hs.dom_eq.symm ▸ hk)
  have h1 : ∀ n, n ∈ (omega : V) → dom (rst w n) = n := fun n hn =>
    (hw.rst (mem_omega_subset hn)).dom_eq
  refine ⟨w, hw, fun n hn hnE => ?_, fun n hn hnE => ?_⟩
  · rw [h n hn, ite_eq_left (by rwa [h1 n hn])]
  · rw [h n hn, ite_eq_right (by rwa [h1 n hn]), h1 n hn]

/-- Two plays that follow `σ` at the moves of `E` are equal if the other moves are equal. -/
theorem ld_follows_unique {w w' : V} (hw : IsFunc w omega M) (hw' : IsFunc w' omega M)
    (h : Follows σ E w) (h' : Follows σ E w')
    (hag : ∀ n, n ∈ (omega : V) → n ∉ E → app w n = app w' n) : w = w' := by
  refine hw.eq_of_rst hw' fun N hN => ?_
  refine omega_induction (P := fun N => rst w N = rst w' N) (by prove_def)
    (by rw [rst_empty, rst_empty]) (fun K hK ih => ?_) hN
  rw [← hw.snoc_rst hK, ← hw'.snoc_rst hK, ih]
  congr 1
  by_cases hKE : K ∈ E
  · rw [h K hK hKE, h' K hK hKE, ih]
  · exact hag K hK hKE

/-! ### Games on a subset -/

/-- A winning strategy in a game on `M`, for the player who moves at `E`, gives a winning strategy in
the game on `M' ⊆ M`, if the payoff set in `M` gives a win to the player only if he is not the first
player to leave `M'`. -/
theorem ld_wins_of_subset {M' A B : V} (hM : M' ⊆ M) (h0 : ∃ a, a ∈ M') (h : Wins M σ E B)
    (hB : ∀ w, w ∈ B → IsFunc w omega M → (∀ n, n ∈ (omega : V) → n ∉ E → app w n ∈ M') →
      w ∈ A ∧ IsFunc w omega M') : ∃ τ, Wins M' τ E A := by
  classical
  obtain ⟨a, ha⟩ := h0
  have hτ : DT fun c : Fin 1 → V => if app σ (c 0) ∈ M' then app σ (c 0) else a := by prove_def
  have h1 : ∀ s, s ∈ FinSeq M' → app (lam (FinSeq M') fun s => if app σ s ∈ M' then app σ s else a) s =
      if app σ s ∈ M' then app σ s else a := fun s hs => app_lam hs hτ
  refine ⟨lam (FinSeq M') fun s => if app σ s ∈ M' then app σ s else a, (isFn_lam _ hτ).isFunc
    fun s hs => ?_, fun x hx hxf => ?_⟩
  · rw [h1 s hs]; split <;> assumption
  · have hxM : IsFunc x omega M := hx.isFn.isFunc fun i hi => hM _ (hx.app_mem hi)
    obtain ⟨w, hw, h2, h3⟩ := ld_exists_against (E := E) h.1 hxM
    obtain ⟨h4, h5⟩ := hB w (h.2 w hw h2) hw fun n hn hnE => h3 n hn hnE ▸ hx.app_mem hn
    suffices h6 : x = w from h6 ▸ h4
    refine ld_follows_unique hx h5 hxf (fun n hn hnE => ?_) fun n hn hnE => (h3 n hn hnE).symm
    rw [h1 _ (h5.rst_mem_FinSeq hn), h2 n hn hnE, ite_eq_left]
    exact h2 n hn hnE ▸ h5.app_mem hn

/-- If all games on `M` are determined, then all games on a nonempty subset `M'` of `M` are determined.
In the game on `M`, the first player who leaves `M'` loses. -/
theorem ld_isDet_of_subset {M' : V} (hM : M' ⊆ M) (h0 : ∃ a, a ∈ M')
    (h : ∀ A, A ⊆ funcs omega M → IsDet M E A) (A : V) : IsDet M' E A := by
  -- the first move outside `M'` exists and it is a move of the other player, or the play is in `A`
  let P : V → Prop := fun w => (∃ n, n ∈ (omega : V) ∧ n ∉ E ∧ app w n ∉ M' ∧
    ∀ m, m ∈ n → app w m ∈ M') ∨ (w ∈ A ∧ ∀ n, n ∈ (omega : V) → app w n ∈ M')
  have hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def
  have hm : ∀ w, w ∈ sep (funcs omega M) P ↔ IsFunc w omega M ∧ P w := fun w => by
    rw [mem_sep hP, mem_funcs]
  rcases h (sep (funcs omega M) P) fun w hw => ((mem_sep hP).1 hw).1 with ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · refine .inl (ld_wins_of_subset hM h0 hσ fun w hw hwM h1 => ?_)
    rcases ((hm w).1 hw).2 with ⟨n, hn, hnE, h2, -⟩ | ⟨h2, h3⟩
    · exact (h2 (h1 n hn hnE)).elim
    · exact ⟨h2, hwM.isFn.isFunc h3⟩
  · refine .inr (ld_wins_of_subset hM h0 hσ fun w hw hwM h1 => ?_)
    have h2 : ¬ P w := fun h2 => (mem_sdiff.1 hw).2 ((hm w).2 ⟨hwM, h2⟩)
    have h3 : ∀ n, n ∈ (omega : V) → app w n ∈ M' := by
      by_contra hcon
      push Not at hcon
      obtain ⟨n, hn, h3⟩ := hcon
      obtain ⟨m, hmo, ⟨hm1, hm2⟩, hm3⟩ := (isOrd_of_mem_omega hn).exists_least
        (P := fun n => n ∈ (omega : V) ∧ app w n ∉ M') ⟨hn, h3⟩
      refine h2 (.inl ⟨m, hm1, fun hmE => hm2 (h1 m hm1 fun h4 => (mem_sdiff.1 h4).2 hmE), hm2,
        fun k hk => ?_⟩)
      by_contra h4
      exact hm3 k hk ⟨isOrd_omega.trans hk hm1, h4⟩
    have h4 : IsFunc w omega M' := hwM.isFn.isFunc h3
    exact ⟨mem_sdiff.2 ⟨mem_funcs.2 h4, fun h5 => h2 (.inr ⟨h5, h3⟩)⟩, h4⟩

/-! ### The first uncountable ordinal -/

/-- In ZF, the least ordinal that does not inject into `ω` is the set of the countable ordinals. -/
theorem isOmega1_cardSucc : IsOmega1 (cardSucc omega : V) := by
  obtain ⟨κ, hκ⟩ := exists_omega1 (V := V)
  have h1 : ¬ κ ≼ᶜ omega := fun h => mem_irrefl κ ((hκ.2 κ).2 ⟨hκ.1, h⟩)
  obtain ⟨h2, h3, h4⟩ := lst_spec (P := fun μ : V => ¬ μ ≼ᶜ omega) hκ.1 h1
  refine ⟨h2, fun α => ⟨fun hα => ⟨h2.mem hα, not_not.1 (h4 α hα)⟩, fun ⟨h5, h6⟩ => ?_⟩⟩
  exact (h5.mem_or_subset h2).resolve_right fun h7 => h3 ((leC_of_subset h7).trans h6)

/-- The power set of `ω` is an image of the reals. -/
theorem ld_isImR_power_omega : IsImR (power (omega : V)) := by
  classical
  refine isImR_of (F := fun x => sep omega fun k => app x k = ∅)
    (fun x _ => mem_power.2 fun k hk => ((mem_sep).1 hk).1) fun s hs => ?_
  have hF : DT fun c : Fin 1 → V => if c 0 ∈ s then (∅ : V) else succ ∅ := by prove_def
  refine ⟨lam omega fun k => if k ∈ s then ∅ else succ ∅, mem_Rl.2 ((isFn_lam _ hF).isFunc
    fun k hk => ?_), ext fun k => ?_⟩
  · rw [app_lam hk hF]
    split
    · exact empty_mem_omega
    · exact succ_mem_omega empty_mem_omega
  · rw [mem_sep]
    constructor
    · rintro ⟨hk, h⟩
      rw [app_lam hk hF] at h
      by_contra hks
      rw [ite_eq_right hks] at h
      exact succ_ne_empty _ h
    · intro hk
      have hkω := mem_power.1 hs k hk
      exact ⟨hkω, by rw [app_lam hkω hF, ite_eq_left hk]⟩

/-- In ZF, the ordinal `ω₁` is an image of the reals: a countable ordinal is the length of a wellordering
of a subset of `ω`. -/
theorem ld_isImR_omega1 {κ : V} (hκ : IsOmega1 κ) : IsImR κ := by
  have h1 : IsImR (power (prod (omega : V) omega)) :=
    ld_isImR_power_omega.power_of_leC (square_leC_ord isOrd_omega (Subset.refl _))
  refine (h1.prod ld_isImR_power_omega).of_cover ⟨omega,
    (hκ.2 _).2 ⟨isOrd_omega, .refl _⟩⟩ (F := fun p => ran (wrk (pfst p) (psnd p))) fun α hα => ?_
  obtain ⟨hα, i, hi⟩ := (hκ.2 α).1 hα
  refine ⟨opair (sep (prod omega omega) fun p => ∃ ξ η, ξ ∈ η ∧ η ∈ α ∧
    p = opair (app i ξ) (app i η)) (repl α (app i)), opair_mem_prod.2
      ⟨mem_power.2 fun p hp => ((mem_sep).1 hp).1, mem_power.2 fun z hz => ?_⟩, by
        rw [pfst_opair, psnd_opair]; exact (hi.isWellOn hα).2⟩
  obtain ⟨ξ, hξ, rfl⟩ := (mem_repl).1 hz
  exact hi.1.app_mem hξ

/-- **Some game on `ω₁` is not determined**, in ZF. If all games on `ω₁` are determined, then AD holds, so
that `ω₁` does not inject into the reals. Let `g` be a function from the reals onto `ω₁`. In the game in
which Player I plays an ordinal `α < ω₁` with his first move, and Player II plays the digits of a real `x`
with `g(x) = α`, Player I has no winning strategy, and a winning strategy for Player II gives an
injective function from `ω₁` to the reals. -/
theorem ld_exists_not_isDet {κ : V} (hκ : IsOmega1 κ) :
    ∃ A : V, A ⊆ funcs omega κ ∧ ¬ IsDet κ evs A := by
  by_contra hcon
  push Not at hcon
  have hω : (omega : V) ⊆ κ := fun n hn => (hκ.2 n).2
    ⟨isOrd_of_mem_omega hn, leC_of_subset (mem_omega_subset hn)⟩
  have hAD : AD V := fun A _ => ld_isDet_of_subset hω ⟨∅, empty_mem_omega⟩ hcon A
  have h0 : ∅ ∈ κ := hω _ empty_mem_omega
  obtain ⟨g, hg, hgs⟩ := ld_isImR_omega1 hκ
  have hm : ∀ w, w ∈ sep (funcs omega κ) (fun w => ¬ (odd w ∈ Rl V ∧ app g (odd w) = app w ∅)) ↔
      IsFunc w omega κ ∧ ¬ (odd w ∈ Rl V ∧ app g (odd w) = app w ∅) := fun w => by
    rw [mem_sep, mem_funcs]
  have hE0 : ∅ ∈ (evs : V) := by
    have h : dbl ∅ ∈ (evs : V) := dbl_mem_evs empty_mem_omega
    rwa [dbl_empty] at h
  rcases hcon (sep (funcs omega κ) fun w => ¬ (odd w ∈ Rl V ∧ app g (odd w) = app w ∅))
    fun w hw => ((mem_sep).1 hw).1 with ⟨σ, hσ, h1⟩ | ⟨σ, hσ, h1⟩
  · -- Player II plays a code of the first move
    have hα := hσ.app_mem (empty_mem_FinSeq κ)
    obtain ⟨x, hx, h2⟩ := hgs _ hα
    obtain ⟨y, hy, -, hyo⟩ := exists_join hx hx
    obtain ⟨w, hw, h3, h4⟩ := ld_exists_against (E := evs) hσ
      ((mem_Rl.1 hy).isFn.isFunc fun i hi => hω _ ((mem_Rl.1 hy).app_mem hi))
    have h5 : odd w = x := by
      rw [← hyo]
      refine (isFn_lam _).ext (isFn_lam _) fun k hk => ?_
      exact (app_odd hk).trans ((h4 _ (succ_mem_omega (dbl_mem hk)) (succ_dbl_notMem_evs hk)).trans
        (app_odd hk).symm)
    refine ((hm w).1 (h1 w hw h3)).2 ⟨h5.symm ▸ hx, ?_⟩
    rw [h5, h2, h3 ∅ empty_mem_omega hE0, rst_empty]
  · refine hAD.not_omega1_leC hκ ?_
    -- the play in which Player I plays `α` and then `0`
    let S : V → V → Prop := fun α w => Follows σ (omega \ evs) w ∧ app w ∅ = α ∧
      ∀ n, n ∈ (evs : V) → n ≠ ∅ → app w n = ∅
    have hS : ∀ α, α ∈ κ → ∃ w, IsFunc w omega κ ∧ S α w := fun α hα => by
      classical
      have hF : DT fun c : Fin 1 → V => if c 0 = ∅ then α else ∅ := by prove_def
      obtain ⟨w, hw, h3, h4⟩ := ld_exists_against (E := omega \ evs)
        (x := lam omega fun n => if n = ∅ then α else ∅) hσ ((isFn_lam _ hF).isFunc fun n hn => by
          rw [app_lam hn hF]; split <;> assumption)
      refine ⟨w, hw, h3, ?_, fun n hn hn0 => ?_⟩
      · rw [h4 ∅ empty_mem_omega fun h => (mem_sdiff.1 h).2 hE0, app_lam empty_mem_omega hF,
          ite_eq_left rfl]
      · have hn' := (mem_evs.1 hn).1
        rw [h4 n hn' fun h => (mem_sdiff.1 h).2 hn, app_lam hn' hF, ite_eq_right hn0]
    have hF : ∀ α w, IsFunc w omega κ → S α w → sUnion (sep (funcs omega κ) (S α)) = w :=
      fun α w hw h3 => ext fun z => by
        rw [mem_sUnion]
        constructor
        · rintro ⟨w', h4, hz⟩
          obtain ⟨h4, h5, h6, h7⟩ := (mem_sep (by prove_def)).1 h4
          rwa [ld_follows_unique hw (mem_funcs.1 h4) h3.1 h5 fun n hn hnE => ?_]
          have hnE : n ∈ evs := by_contra fun h => hnE (mem_sdiff.2 ⟨hn, h⟩)
          by_cases hn0 : n = ∅
          · rw [hn0, h3.2.1, h6]
          · rw [h3.2.2 n hnE hn0, h7 n hnE hn0]
        · exact fun hz => ⟨w, (mem_sep (by prove_def)).2 ⟨mem_funcs.2 hw, h3⟩, hz⟩
    have h2 : ∀ α, α ∈ κ → odd (sUnion (sep (funcs omega κ) (S α))) ∈ Rl V ∧
        app g (odd (sUnion (sep (funcs omega κ) (S α)))) = α := fun α hα => by
      obtain ⟨w, hw, h3⟩ := hS α hα
      rw [hF α w hw h3]
      have h4 := not_not.1 fun h4 => (mem_sdiff.1 (h1 w hw h3.1)).2 ((hm w).2 ⟨hw, h4⟩)
      exact ⟨h4.1, h4.2.trans h3.2.1⟩
    refine leC_of (F := fun α => odd (sUnion (sep (funcs omega κ) (S α)))) (fun α hα => (h2 α hα).1)
      (fun α β hα hβ h => ?_) (by prove_def)
    rw [← (h2 α hα).2, h, (h2 β hβ).2]

end Woodin2019
