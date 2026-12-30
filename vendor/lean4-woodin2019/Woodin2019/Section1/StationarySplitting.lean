module

public import Woodin2019.Section1.Stationary

/-!
# The Solovay splitting theorem (Section 1.5)

* `theorem1_40`: every stationary subset of an uncountable regular cardinal `κ` is the disjoint union
  of `κ` many stationary sets.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-! ### Closed cofinal sets that avoid a stationary set -/

/-- If the limit ordinal `α` has a countable cofinal subset, then it has a closed cofinal subset
without limit ordinals: the range of an increasing sequence of successor ordinals. -/
theorem lc_exists_isClub_succ {α a : V} (hα : IsLim α) (ha : a ≼ᶜ omega) (haα : a ⊆ α)
    (hcof : ∀ β, β ∈ α → ∃ η, η ∈ a ∧ β ⊆ η) :
    ∃ c, IsClubIn c α ∧ ∀ x, x ∈ c → ¬ IsLim x := by
  have hO := hα.1
  obtain ⟨e, he, hinj⟩ := ha
  -- a function from `ω` whose range contains `a`
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun k y => y ∈ α ∧ ∀ x, x ∈ a → app e x = k → y = x) omega
    fun k _ => by
      by_cases h : ∃ x, x ∈ a ∧ app e x = k
      · obtain ⟨x, hx, h1⟩ := h
        exact ⟨x, haα x hx, fun x' hx' h2 => hinj _ _ hx hx' (h1.trans h2.symm)⟩
      · exact ⟨_, hα.2.1.choose_spec, fun x hx h1 => (h ⟨x, hx, h1⟩).elim⟩
  let c : V → V := natRec (succ ∅) fun k y => succ (y ∪ app g k)
  have hcd : DT fun x : Fin 1 → V => c (x 0) := by
    change DT fun x : Fin 1 → V => natRec (succ ∅) (fun k y => succ (y ∪ app g k)) (x 0)
    prove_def
  have hc0 : c ∅ = succ ∅ := natRec_empty (by prove_def)
  have hc : ∀ n, n ∈ (omega : V) → c (succ n) = succ (c n ∪ app g n) := fun n hn =>
    natRec_succ (by prove_def) hn
  have hcα : ∀ n, n ∈ (omega : V) → c n ∈ α := fun n hn => by
    refine omega_induction (P := fun n => c n ∈ α) (by prove_def) ?_ (fun n hn ih => ?_) hn
    · rw [hc0]
      exact hα.2.2 _ (hO.lc_empty_mem hα.2.1.choose_spec)
    · rw [hc n hn]
      exact hα.2.2 _ (hO.union_mem ih (hg n hn).1)
  have hstep : ∀ n, n ∈ (omega : V) → c n ⊆ c (succ n) := fun n hn z hz => by
    rw [hc n hn]
    exact mem_succ.2 (.inl (mem_union.2 (.inl hz)))
  have hmono : ∀ m, m ∈ (omega : V) → ∀ n, n ∈ succ m → c n ⊆ c m := fun m hm => by
    refine omega_induction (P := fun m => ∀ n, n ∈ succ m → c n ⊆ c m) (by prove_def) ?_
      (fun m hm ih n hn => ?_) hm
    · intro n hn
      rcases mem_succ.1 hn with h | rfl
      · exact (notMem_empty _ h).elim
      · exact fun z hz => hz
    · rcases mem_succ.1 hn with h | rfl
      · exact fun z hz => hstep m hm z (ih n h z hz)
      · exact fun z hz => hz
  have hmem : ∀ x : V, x ∈ repl omega c ↔ ∃ n, n ∈ (omega : V) ∧ x = c n := fun x => mem_repl hcd
  have hunb : ∀ β, β ∈ α → ∃ n, n ∈ (omega : V) ∧ β ∈ c n := fun β hβ => by
    obtain ⟨x, hx, h1⟩ := hcof β hβ
    have hk := he.app_mem hx
    refine ⟨_, succ_mem_omega hk, ?_⟩
    rw [hc _ hk, (hg _ hk).2 x hx rfl]
    exact (hO.mem hβ).mem_succ_iff (hO.mem (hO.union_mem (hcα _ hk) (haα x hx))) |>.2
      fun z hz => mem_union.2 (.inr (h1 z hz))
  refine ⟨repl omega c, ⟨fun x hx => ?_, fun β hβ => ?_, fun γ hγ h0 h => ?_⟩, fun x hx hl => ?_⟩
  · obtain ⟨n, hn, rfl⟩ := (hmem x).1 hx
    exact hcα n hn
  · obtain ⟨n, hn, h1⟩ := hunb β hβ
    exact ⟨_, (hmem _).2 ⟨n, hn, rfl⟩, h1⟩
  · -- the sequence has no limit point below `α`
    have hγO := hO.mem hγ
    obtain ⟨m, hm, h1⟩ := hunb γ hγ
    obtain ⟨-, ⟨hn₀, h2⟩, h3⟩ := lst_spec (P := fun n => n ∈ (omega : V) ∧ γ ⊆ c n)
      (isOrd_of_mem_omega hm) ⟨hm, (hO.mem (hcα m hm)).1 γ h1⟩
    generalize lst (fun n : V => n ∈ (omega : V) ∧ γ ⊆ c n) = n₀ at hn₀ h2 h3
    -- an element of the sequence below `γ` has its index below `n₀`
    have h4 : ∀ n, n ∈ (omega : V) → c n ∈ γ → n ∈ n₀ := fun n hn h5 => by
      rcases (isOrd_of_mem_omega hn).mem_or_subset (isOrd_of_mem_omega hn₀) with h6 | h6
      · exact h6
      · have h7 := hmono n hn n₀ ((isOrd_of_mem_omega hn₀).mem_succ_iff (isOrd_of_mem_omega hn)
          |>.2 h6)
        exact (mem_irrefl _ (h7 _ (h2 _ h5))).elim
    obtain ⟨x, hx, hxγ, -⟩ := h ∅ h0
    obtain ⟨n, hn, rfl⟩ := (hmem x).1 hx
    rcases omega_cases hn₀ with rfl | ⟨k, hkω, rfl⟩
    · exact (notMem_empty _ (h4 n hn hxγ)).elim
    · have h6 : c k ∈ γ := by
        rcases (hO.mem (hcα k hkω)).mem_or_subset hγO with h7 | h7
        · exact h7
        · exact (h3 k (mem_succ.2 (.inr rfl)) ⟨hkω, h7⟩).elim
      obtain ⟨y, hy, hyγ, h7⟩ := h _ h6
      obtain ⟨n', hn', rfl⟩ := (hmem y).1 hy
      exact (mem_irrefl _ (hmono k hkω n' (h4 n' hn' hyγ) _ h7)).elim
  · obtain ⟨n, hn, rfl⟩ := (hmem x).1 hx
    have h1 : ∃ y, c n = succ y := by
      rcases omega_cases hn with rfl | ⟨k, hk, rfl⟩
      · exact ⟨_, hc0⟩
      · exact ⟨_, hc k hk⟩
    obtain ⟨y, h2⟩ := h1
    exact mem_irrefl _ (h2 ▸ hl.2.2 y (h2 ▸ mem_succ.2 (.inr rfl)))

/-- For stationarily many elements `α` of a stationary set `S`, some closed cofinal subset of `α`
contains no limit ordinals in `S`. The least element of `S` that is a limit point of a given closed
cofinal set `C` is such an `α`: either `α` has a countable cofinal subset, or the limit points of `C`
below `α` avoid `S`. -/
theorem lc_isStationary_avoid {κ S : V} (hκ : IsReg κ) (hω : omega ∈ κ) (hS : IsStationary S κ) :
    IsStationary (sep S fun α => IsLim α ∧
      ∃ c, IsClubIn c α ∧ ∀ x, x ∈ c → ¬ (x ∈ S ∧ IsLim x)) κ := by
  have hs := hκ.smallCard hω
  have hO := hκ.1.1
  intro C hC
  obtain ⟨α₀, h1, h2⟩ := hS _ (hs.uncountableCof.isClubIn_limPts hC.1 hC.2.1)
  obtain ⟨hαO, ⟨h3, h4⟩, h5⟩ := lst_spec (P := fun α => α ∈ S ∧ α ∈ limPts C κ)
    (hO.mem (mem_limPts.1 h2).1) ⟨h1, h2⟩
  generalize lst (fun α : V => α ∈ S ∧ α ∈ limPts C κ) = α at hαO h3 h4 h5
  obtain ⟨hακ, h0, h6⟩ := mem_limPts.1 h4
  have hlim : IsLim α := ⟨hαO, ⟨∅, h0⟩, fun β hβ => by
    obtain ⟨x, -, h7, h8⟩ := h6 β hβ
    exact hαO.lc_succ_mem h8 h7⟩
  refine ⟨α, (mem_sep).2 ⟨h3, hlim, ?_⟩, hC.2.2 α hακ h0 h6⟩
  by_cases hu : UncountableCof α
  · refine ⟨_, hu.isClubIn_limPts (a := C ∩ α) (fun x hx => (mem_inter.1 hx).2) fun β hβ => ?_,
      fun x hx hxS => ?_⟩
    · obtain ⟨x, hx, h7, h8⟩ := h6 β hβ
      exact ⟨x, mem_inter.2 ⟨hx, h7⟩, h8⟩
    · obtain ⟨hxα, hx0, h7⟩ := mem_limPts.1 hx
      refine h5 x hxα ⟨hxS.1, mem_limPts.2 ⟨hO.trans hxα hακ, hx0, fun β hβ => ?_⟩⟩
      obtain ⟨y, hy, h8, h9⟩ := h7 β hβ
      exact ⟨y, (mem_inter.1 hy).1, h8, h9⟩
  · unfold UncountableCof at hu
    push Not at hu
    obtain ⟨a, haα, ha, h7⟩ := hu hαO h0
    obtain ⟨c, hc, h8⟩ := lc_exists_isClub_succ hlim ha haα fun β hβ => by
      obtain ⟨η, hη, h9⟩ := h7 β hβ
      exact ⟨η, hη, ((hαO.mem (haα η hη)).not_mem_iff (hαO.mem hβ)).1 h9⟩
    exact ⟨c, hc, fun x hx h9 => h8 x hx h9.2⟩

/-- **Theorem 1.40, the Solovay Splitting Theorem** (`thm:1.40`). Let `κ` be an uncountable regular
cardinal and let `S ⊆ κ` be stationary. Then there is a partition `⟨S_α | α < κ⟩` of `S` into `κ`
many stationary subsets.

The notes do not give a proof. This is the standard proof (Jech, *Set Theory*, Theorem 8.10), with
the functions "least element of `c_α` above `β`" for the functions "element number `ξ` of `c_α`". Let
`W` be the stationary set of the limit ordinals `α ∈ S` that have a closed cofinal subset `c_α`
without limit ordinals in `S`. For some `β < κ` the values above any given `η < κ` of the regressive
function `g(α) = min {δ ∈ c_α | β < δ}` are taken on a stationary subset of `W`: otherwise some
`γ < α` in `W` satisfy `γ ∈ c_α`. By Fodor's lemma `κ` many fibers of `g` are stationary. -/
theorem theorem1_40 {κ S : V} (hκ : IsReg κ) (hω : omega ∈ κ) (hS : S ⊆ κ)
    (h : IsStationary S κ) : ∃ P, IsStatPartition P κ S := by
  have hs := hκ.smallCard hω
  have hO := hκ.1.1
  let W := sep S fun α => IsLim α ∧ ∃ c, IsClubIn c α ∧ ∀ x, x ∈ c → ¬ (x ∈ S ∧ IsLim x)
  have hWm : ∀ α, α ∈ W ↔ α ∈ S ∧ IsLim α ∧ ∃ c, IsClubIn c α ∧ ∀ x, x ∈ c → ¬ (x ∈ S ∧ IsLim x) :=
    fun α => mem_sep
  have hW : IsStationary W κ := lc_isStationary_avoid hκ hω h
  have hWκ : ∀ α, α ∈ W → α ∈ κ := fun α hα => hS α ((hWm α).1 hα).1
  obtain ⟨c, -, hc⟩ := exists_fn (R := fun α c => IsClubIn c α ∧ ∀ x, x ∈ c → ¬ (x ∈ S ∧ IsLim x)) W
    fun α hα => ((hWm α).1 hα).2.2
  -- the least element of `c_α` above `β`
  let g : V → V → V := fun β α => lst fun δ => δ ∈ app c α ∧ β ∈ δ
  have hgd : ∀ {m : ℕ} {f f' : (Fin m → V) → V}, DT f → DT f' → DT fun x => g (f x) (f' x) :=
    fun hf hf' => by
      change DT fun x => lst fun δ => δ ∈ app c _ ∧ _ ∈ δ
      prove_def
  have hg : ∀ α, α ∈ W → ∀ β, β ∈ α → g β α ∈ app c α ∧ β ∈ g β α := fun α hα β hβ => by
    obtain ⟨δ, h1, h2⟩ := (hc α hα).1.2.1 β hβ
    exact (lst_spec (P := fun δ => δ ∈ app c α ∧ β ∈ δ)
      ((hO.mem (hWκ α hα)).mem ((hc α hα).1.1 δ h1)) ⟨h1, h2⟩).2.1
  -- some `β` gives large values on stationary sets
  have key : ∃ β, β ∈ κ ∧ ∀ η, η ∈ κ →
      IsStationary (sep W fun α => β ∈ α ∧ η ⊆ g β α) κ := by
    by_contra hne
    push Not at hne
    obtain ⟨e, -, he⟩ := exists_fn (R := fun β η => η ∈ κ ∧
      ¬ IsStationary (sep W fun α => β ∈ α ∧ η ⊆ g β α) κ) κ hne
    -- the set of the `α ∈ W` such that `g(β, α) < e(β) < α` for all `β < α`
    let W' := sep W fun α => ∀ β, β ∈ α → app e β ∈ α ∧ ¬ app e β ⊆ g β α
    have hW'm : ∀ α, α ∈ W' ↔ α ∈ W ∧ ∀ β, β ∈ α → app e β ∈ α ∧ ¬ app e β ⊆ g β α :=
      fun α => mem_sep
    have hW' : IsStationary W' κ := by
      obtain ⟨i, hi, h1⟩ := hW.lc_split hs (I := succ (succ ∅))
        (R := fun i α => (i = ∅ ∧ α ∈ W') ∨ (i = succ ∅ ∧ α ∉ W'))
        ⟨_, hκ.1.2.2 _ (hκ.1.2.2 _ (hO.lc_empty_mem hω)), .refl _⟩ fun α _ => by
          by_cases h1 : α ∈ W'
          · exact ⟨∅, mem_succ.2 (.inl (mem_succ.2 (.inr rfl))), .inl ⟨rfl, h1⟩⟩
          · exact ⟨succ ∅, mem_succ.2 (.inr rfl), .inr ⟨rfl, h1⟩⟩
      have hm1 : ∀ α, α ∈ sep W (fun α => (i = ∅ ∧ α ∈ W') ∨ (i = succ ∅ ∧ α ∉ W')) ↔
          α ∈ W ∧ ((i = ∅ ∧ α ∈ W') ∨ (i = succ ∅ ∧ α ∉ W')) := fun α => mem_sep
      by_cases hi0 : i = ∅
      · refine h1.mono fun α hα => ?_
        rcases ((hm1 α).1 hα).2 with h2 | h2
        · exact h2.2
        · have h3 : (∅ : V) ∈ succ ∅ := mem_succ.2 (.inr rfl)
          rw [h2.1.symm.trans hi0] at h3
          exact (notMem_empty _ h3).elim
      · obtain ⟨β, hβ, h2⟩ := h1.lc_diag hs (R := fun β α => β ∈ α ∧ ¬ (app e β ∈ α ∧
          ¬ app e β ⊆ g β α)) fun α hα => by
            obtain ⟨h2, h3⟩ := (hm1 α).1 hα
            have h4 : α ∉ W' := by
              rcases h3 with h3 | h3
              · exact (hi0 h3.1).elim
              · exact h3.2
            rw [hW'm] at h4
            push Not at h4
            obtain ⟨β, hβ, h5⟩ := h4 h2
            exact ⟨β, hβ, hβ, fun h6 => h6.2 (h5 h6.1)⟩
        refine ((he β hβ).2 ((h2.tail hs (he β hβ).1).mono fun α hα => ?_)).elim
        obtain ⟨h3, h4⟩ := (mem_sep (P := fun α => app e β ∈ α)).1 hα
        obtain ⟨h5, h6, h7⟩ := (mem_sep (by prove_def)).1 h3
        exact (mem_sep (by prove_def)).2 ⟨((hm1 α).1 h5).1, h6, by_contra fun h8 => h7 ⟨h4, h8⟩⟩
    obtain ⟨γ, hγ, hγκ, -⟩ := hW'.exists_mem hs hω
    obtain ⟨α, hα, hακ, hγα⟩ := hW'.exists_mem hs hγκ
    obtain ⟨h1, h2⟩ := (hW'm γ).1 hγ
    obtain ⟨h3, h4⟩ := (hW'm α).1 hα
    obtain ⟨h5, h6, -⟩ := (hWm γ).1 h1
    refine (hc α h3).2 γ ((hc α h3).1.2.2 γ hγα (h6.1.lc_empty_mem h6.2.1.choose_spec)
      fun β hβ => ?_) ⟨h5, h6⟩
    have hαO := hO.mem hακ
    obtain ⟨h7, h8⟩ := hg α h3 β (hαO.trans hβ hγα)
    have h9 : g β α ∈ app e β := by
      rcases (hαO.mem ((hc α h3).1.1 _ h7)).mem_or_subset (hO.mem (he β (hO.trans hβ hγκ)).1)
        with h | h
      · exact h
      · exact ((h4 β (hαO.trans hβ hγα)).2 h).elim
    exact ⟨_, h7, h6.1.trans h9 (h2 β hβ).1, h8⟩
  obtain ⟨β, hβ, hβ'⟩ := key
  -- the values of `g(β, ·)` with stationary fibers
  let A := sep κ fun γ => IsStationary (sep W fun α => β ∈ α ∧ g β α = γ) κ
  have hAm : ∀ γ, γ ∈ A ↔ γ ∈ κ ∧ IsStationary (sep W fun α => β ∈ α ∧ g β α = γ) κ :=
    fun γ => mem_sep (by prove_def)
  have hAκ : A ⊆ κ := fun γ hγ => ((hAm γ).1 hγ).1
  have hAcof : ∀ η, η ∈ κ → ∃ γ, γ ∈ A ∧ η ∈ γ := fun η hη => by
    have h1 := hβ' _ (hκ.1.2.2 η hη)
    have hm : ∀ α, α ∈ sep W (fun α => β ∈ α ∧ succ η ⊆ g β α) ↔
        α ∈ W ∧ β ∈ α ∧ succ η ⊆ g β α := fun α => mem_sep (by prove_def)
    obtain ⟨γ, hγ, h2⟩ := h1.fodor hs hω (h := fun α => g β α) (fun α hα => by
      obtain ⟨h3, h4, -⟩ := (hm α).1 hα
      exact .inl ((hc α h3).1.1 _ (hg α h3 β h4).1)) (by prove_def)
    have hm' : ∀ α, α ∈ sep (sep W fun α => β ∈ α ∧ succ η ⊆ g β α) (fun α => g β α = γ) ↔
        α ∈ sep W (fun α => β ∈ α ∧ succ η ⊆ g β α) ∧ g β α = γ := fun α => mem_sep (by prove_def)
    refine ⟨γ, (hAm γ).2 ⟨hγ, h2.mono fun α hα => ?_⟩, ?_⟩
    · obtain ⟨h3, h4⟩ := (hm' α).1 hα
      obtain ⟨h5, h6, -⟩ := (hm α).1 h3
      exact (mem_sep (by prove_def)).2 ⟨h5, h6, h4⟩
    · obtain ⟨α, hα, -⟩ := h2.exists_mem hs hω
      obtain ⟨h3, h4⟩ := (hm' α).1 hα
      exact h4 ▸ ((hm α).1 h3).2.2 η (mem_succ.2 (.inr rfl))
  have hAO : ∀ γ, γ ∈ A → IsOrd γ := fun γ hγ => hO.mem (hAκ γ hγ)
  have hot := otp_eq_of_cofinal hκ hω hAκ hAcof
  -- the piece number `i` is the fiber over the element number `i`; the rest of `S` is added to the
  -- piece number `∅`
  let R : V → V → Prop := fun i α => (α ∈ W ∧ β ∈ α ∧ g β α ∈ A ∧ col A (g β α) = i) ∨
    (i = ∅ ∧ ¬ (α ∈ W ∧ β ∈ α ∧ g β α ∈ A))
  have hPm : ∀ i, i ∈ κ → ∀ α, α ∈ app (lam κ fun i => sep S (R i)) i ↔ α ∈ S ∧ R i α :=
    fun i hi α => by
      rw [app_lam hi (by prove_def)]
      exact mem_sep (by prove_def)
  refine ⟨lam κ fun i => sep S (R i), isFn_lam _ (by prove_def), fun i hi α hα => ((hPm i hi α).1 hα).1,
    fun i hi => ?_, fun i i' hi hi' hne => ?_, fun α hα => ?_⟩
  · obtain ⟨γ, hγ, -, h1⟩ := mem_col.1 (hot.symm ▸ hi : i ∈ col A A)
    refine ((hAm γ).1 hγ).2.mono fun α hα => (hPm i hi α).2 ?_
    obtain ⟨h2, h3, h4⟩ := (mem_sep (by prove_def)).1 hα
    exact ⟨((hWm α).1 h2).1, .inl ⟨h2, h3, h4 ▸ hγ, by rw [h4, h1]⟩⟩
  · refine SetModel.ext fun α => ⟨fun hα => ?_, fun hα => (notMem_empty _ hα).elim⟩
    obtain ⟨h1, h2⟩ := mem_inter.1 hα
    rcases ((hPm i hi α).1 h1).2 with h3 | h3 <;> rcases ((hPm i' hi' α).1 h2).2 with h4 | h4
    · exact (hne (h3.2.2.2.symm.trans h4.2.2.2)).elim
    · exact (h4.2 ⟨h3.1, h3.2.1, h3.2.2.1⟩).elim
    · exact (h3.2 ⟨h4.1, h4.2.1, h4.2.2.1⟩).elim
    · exact (hne (h3.1.trans h4.1.symm)).elim
  · by_cases h1 : α ∈ W ∧ β ∈ α ∧ g β α ∈ A
    · have h2 : col A (g β α) ∈ κ := hot ▸ col_mem_col h1.2.2 h1.2.2
      exact ⟨_, h2, (hPm _ h2 α).2 ⟨hα, .inl ⟨h1.1, h1.2.1, h1.2.2, rfl⟩⟩⟩
    · have h2 := hO.lc_empty_mem hω
      exact ⟨∅, h2, (hPm _ h2 α).2 ⟨hα, .inr ⟨rfl, h1⟩⟩⟩

end Woodin2019
