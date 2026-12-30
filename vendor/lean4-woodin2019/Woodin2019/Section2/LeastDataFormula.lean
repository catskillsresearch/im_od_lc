module

public import Woodin2019.Section2.LeastData

/-!
# A `Σ₁` definition of the wellordering by least data (Section 2)

The relation `UbBefore E x y` of `Woodin2019.Section2.LeastData` speaks of the set `ℝ`, which has no `Σ₁`
definition. With `ℝ` as a parameter `r` the relation is `Σ₁`: a code `T` of the initial segments of reals gives
the family `Fam E` as an image of `r`, the real formulas are bounded formulas in `r` and `ω`, and the quantifier
over all data of `y` is bounded, because data with an ordinal above `β` are after the data of `x`.

* `ubFamR r T E`, `ubCodedFamR r E p`: the families `Fam E` and `codedFam E p` with a parameter `r` for `ℝ`.
* `UbBeforeR x y r E`: the relation `UbBefore E x y` with a parameter `r` for `ℝ` (`ubBeforeR_iff`).
* `S1.ubBeforeR`: one `Σ₁` formula defines this relation in all models of ZF.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

/-! ### Real formulas with a parameter for the set of the reals -/

/-- The bounded form of the truth of a real formula is `Δ₁` in its parameters. -/
theorem D1.realV {k n : ℕ} (φ : RF k) {f g : ∀ A : ZModel.{u}, (Fin n → A) → A}
    {t : Fin k → ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) (hg : S1T g) (ht : ∀ i, S1T (t i)) :
    D1 fun A c => φ.realV (f A c) omega (g A c) fun i => t i A c := by
  have h : D1 fun (A : ZModel.{u}) (c : Fin (k + 3) → A) =>
      φ.realV (c 0) (c 1) (c 2) fun i => c i.succ.succ.succ :=
    .of_d0 (D0.realV φ ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩
      fun i => ⟨i.succ.succ.succ, fun _ _ => rfl⟩)
  refine (h.comp (θ := Fin.cons f (Fin.cons (fun _ _ => omega) (Fin.cons g t))) fun i => ?_).congr
    fun _ _ => Iff.rfl
  refine Fin.cases hf (fun i => ?_) i
  refine Fin.cases .omega (fun i => ?_) i
  exact Fin.cases hg ht i

theorem D1.realV₁ {n : ℕ} (φ : RF 1) {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f)
    (hg : S1T g) (hh : S1T h) : D1 fun A c => φ.realV (f A c) omega (g A c) ![h A c] :=
  (D1.realV φ (t := ![h]) hf hg fun i => by fin_cases i; exact hh).congr fun A c =>
    iff_of_eq (congrArg _ (funext fun i => by fin_cases i; rfl))

theorem D1.realV₂ {n : ℕ} (φ : RF 2) {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f)
    (hg : S1T g) (hh : S1T h) (hk : S1T k) :
    D1 fun A c => φ.realV (f A c) omega (g A c) ![h A c, k A c] :=
  (D1.realV φ (t := ![h, k]) hf hg fun i => by fin_cases i <;> assumption).congr fun A c =>
    iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine Woodin2019.D1.realV₁ _ ?_ ?_ ?_)
macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine Woodin2019.D1.realV₂ _ ?_ ?_ ?_ ?_)

/-- One real formula says that `jn x y ∈ E`. -/
theorem ub_exists_jnF : ∃ φ : RF 2, ∀ (A : ZModel.{u}) (E : A) (c : Fin 2 → A), (∀ i, c i ∈ Rl A) →
    (jn (c 0) (c 1) ∈ E ↔ φ.Real E c) :=
  (by prove_ur : UR fun (A : ZModel.{u}) E (c : Fin 2 → A) => jn (c 0) (c 1) ∈ E)

/-- One real formula says that `jn (crl x) y ∈ E`. -/
theorem ub_exists_crlF : ∃ φ : RF 2, ∀ (A : ZModel.{u}) (E : A) (c : Fin 2 → A), (∀ i, c i ∈ Rl A) →
    (jn (crl (c 0)) (c 1) ∈ E ↔ φ.Real E c) :=
  (by prove_ur : UR fun (A : ZModel.{u}) E (c : Fin 2 → A) => jn (crl (c 0)) (c 1) ∈ E)

/-- A real formula for `jn x y ∈ E`. -/
noncomputable def ubJnF : RF 2 := ub_exists_jnF.{u}.choose

/-- A real formula for `jn (crl x) y ∈ E`. -/
noncomputable def ubCrlF : RF 2 := ub_exists_crlF.{u}.choose

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {E p x y T : V}

@[defn] theorem DP.realV₁ (φ : RF 1) {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => φ.realV (f c) omega (g c) ![h c] :=
  ((D1.realV₁.{u} φ (.var (0 : Fin 3)) (.var 1) (.var 2)).pos.up.dp ⟨V⟩).subst (t := ![f, g, h])
    fun i => by fin_cases i <;> assumption

@[defn] theorem DP.realV₂ (φ : RF 2) {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h)
    (hk : DT k) : DP fun c => φ.realV (f c) omega (g c) ![h c, k c] :=
  ((D1.realV₂.{u} φ (.var (0 : Fin 4)) (.var 1) (.var 2) (.var 3)).pos.up.dp ⟨V⟩).subst
    (t := ![f, g, h, k]) fun i => by fin_cases i <;> assumption

theorem ub_realV₁ (φ : RF 1) (hx : x ∈ Rl V) : φ.realV (Rl V) omega E ![x] ↔ φ.Real E ![x] :=
  φ.realV_iff (fun _ h => h) fun i => by fin_cases i; exact hx

theorem ub_jnF (hx : x ∈ Rl V) (hy : y ∈ Rl V) :
    ubJnF.{u}.realV (Rl V) omega E ![x, y] ↔ jn x y ∈ E := by
  have h : ∀ i, (![x, y] : Fin 2 → V) i ∈ Rl V := fun i => by fin_cases i <;> assumption
  exact (ubJnF.{u}.realV_iff (fun _ h => h) h).trans (ub_exists_jnF.{u}.choose_spec ⟨V⟩ E _ h).symm

theorem ub_crlF (hx : x ∈ Rl V) (hy : y ∈ Rl V) :
    ubCrlF.{u}.realV (Rl V) omega E ![x, y] ↔ jn (crl x) y ∈ E := by
  have h : ∀ i, (![x, y] : Fin 2 → V) i ∈ Rl V := fun i => by fin_cases i <;> assumption
  exact (ubCrlF.{u}.realV_iff (fun _ h => h) h).trans (ub_exists_crlF.{u}.choose_spec ⟨V⟩ E _ h).symm

/-! ### The families with a parameter for the set of the reals -/

/-- The family `Fam E`, with a set `r` in place of `ℝ` and a code `T` of the initial segments. -/
noncomputable def ubFamR (r T E : V) : V :=
  repl r (fun t => sep r fun z => lip T t z ∈ E) ∪ repl r fun t => sep r fun z => lip T t z ∉ E

/-- The family `codedFam E p`, with a set `r` in place of `ℝ`. -/
noncomputable def ubCodedFamR (r E p : V) : V :=
  repl (sep r fun b => ubJnF.{u}.realV r omega E ![b, p]) fun b =>
    sep r fun y => ubCrlF.{u}.realV r omega E ![y, b]

theorem ubFamR_eq (hT : IsSegC T) : ubFamR (Rl V) T E = Fam E := by
  refine SetModel.ext fun C => ?_
  rw [ubFamR, mem_union, mem_repl, mem_repl, mem_Fam]
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨_, hT.isLip ht, .inl (SetModel.ext fun z => ?_)⟩
      rw [mem_sep, mem_pre]
      exact and_congr_right fun hz => by rw [app_lam hz]
    · refine ⟨_, hT.isLip ht, .inr (SetModel.ext fun z => ?_)⟩
      rw [mem_sep, mem_pre]
      exact and_congr_right fun hz => by
        rw [app_lam hz, mem_sdiff, and_iff_right (hT.lip_mem ht hz)]
  · rintro ⟨f, hf, rfl | rfl⟩
    · obtain ⟨t, ht, h⟩ := hT.exists_lip hf
      refine .inl ⟨t, ht, SetModel.ext fun z => ?_⟩
      rw [mem_sep, mem_pre]
      exact and_congr_right fun hz => by rw [h z hz]
    · obtain ⟨t, ht, h⟩ := hT.exists_lip hf
      refine .inr ⟨t, ht, SetModel.ext fun z => ?_⟩
      rw [mem_sep, mem_pre]
      exact and_congr_right fun hz => by rw [h z hz, mem_sdiff, and_iff_right (hf.1.app_mem hz)]

theorem ubCodedFamR_eq (hp : p ∈ Rl V) : ubCodedFamR (Rl V) E p = codedFam E p := by
  refine SetModel.ext fun C => ?_
  rw [ubCodedFamR, codedFam, mem_repl, mem_repl]
  refine exists_congr fun b => ?_
  rw [mem_sep, mem_sep]
  refine and_congr (and_congr_right fun hb => ub_jnF hb hp) Iff.rfl |>.trans
    (and_congr_right fun h => ?_)
  rw [show (sep (Rl V) fun y => ubCrlF.{u}.realV (Rl V) omega E ![y, b]) =
    sep (Rl V) fun y => jn (crl y) b ∈ E from SetModel.ext fun y => by
      rw [mem_sep, mem_sep]; exact and_congr_right fun hy => ub_crlF hy h.1]

/-- The relation `UbBefore E x y`, with a set `r` in place of `ℝ`. -/
def UbBeforeR (x y r E : V) : Prop :=
  ∃ T E₁ p β α ξ m,
    (E₁ ∈ ubFamR r T E ∧ p ∈ r ∧ LvDatIn r T (ubCodedFamR r E₁ p) β α ξ m x) ∧
    codedFormula.{u}.realV r omega E ![x] ∧
    (∀ E', E' ∈ ubFamR r T E → codedFormula.{u}.realV r omega E' ![x] → E ∈ ubFamR r T E') ∧
    (∀ E', E' ∈ ubFamR r T E → codedFormula.{u}.realV r omega E' ![y] → E ∈ ubFamR r T E') ∧
    ((∀ E', E' ∈ ubFamR r T E → ¬ codedFormula.{u}.realV r omega E' ![y]) ∨
      ∀ β', β' ∈ succ β → ∀ E', E' ∈ ubFamR r T E → ∀ p', p' ∈ r → ∀ α', α' ∈ β' → ∀ ξ', ξ' ∈ β' →
        ∀ m', m' ∈ (omega : V) → LvDatIn r T (ubCodedFamR r E' p') β' α' ξ' m' y →
          UbLex β (ubCodedFamR r E₁ p) α ξ m β' (ubCodedFamR r E' p') α' ξ' m')

/-- With `ℝ` for the parameter, the relation is `UbBefore E x y`. -/
theorem ubBeforeR_iff (hx : x ∈ Rl V) (hy : y ∈ Rl V) :
    UbBeforeR x y (Rl V) E ↔ UbBefore E x y := by
  have hc : ∀ {E z : V}, z ∈ Rl V → (codedFormula.{u}.realV (Rl V) omega E ![z] ↔ UbCodes E z) :=
    fun hz => ub_realV₁ _ hz
  constructor
  · rintro ⟨T, E₁, p, β, α, ξ, m, ⟨h1, hp, h2⟩, h3, h4, h5, h6⟩
    obtain ⟨hT, h2⟩ := lvDatIn_iff.1 h2
    rw [ubFamR_eq hT] at h1 h4 h5 h6
    rw [ubCodedFamR_eq hp] at h2 h6
    refine ⟨(hc hx).1 h3, fun E' h h' => ?_, fun E' h h' => ?_, β, _, α, ξ, m,
      ⟨⟨E₁, h1, p, hp, rfl⟩, h2⟩, ?_⟩
    · have := h4 E' h ((hc hx).2 h'); rwa [ubFamR_eq hT] at this
    · have := h5 E' h ((hc hy).2 h'); rwa [ubFamR_eq hT] at this
    · refine h6.imp (fun h E' h7 h8 => h E' h7 ((hc hy).2 h8)) ?_
      rintro h β' P' α' ξ' m' ⟨⟨E', hE', p', hp', rfl⟩, h7⟩
      by_cases h8 : β' ∈ succ β
      · have h9 := h β' h8 E' hE' p' hp' α' h7.2.2.1 ξ' h7.2.2.2.1 m' h7.2.2.2.2.1
        rw [ubCodedFamR_eq hp'] at h9
        exact h9 (lvDatIn_iff.2 ⟨hT, h7⟩)
      · refine .inl ((h2.2.1.mem_or_subset h7.2.1).resolve_right fun h9 => h8 (mem_succ.2 ?_))
        exact (h7.2.1.mem_or_subset h2.2.1).imp id fun h10 => Subset.antisymm h9 h10
  · rintro ⟨h3, h4, h5, β, P, α, ξ, m, ⟨⟨E₁, h1, p, hp, rfl⟩, h2⟩, h6⟩
    have hT := isSegC_sgc (V := V)
    refine ⟨sgc V, E₁, p, β, α, ξ, m, ⟨?_, hp, ?_⟩, (hc hx).2 h3, fun E' h h' => ?_, fun E' h h' => ?_, ?_⟩
    · rwa [ubFamR_eq hT]
    · rw [ubCodedFamR_eq hp]; exact lvDatIn_iff.2 ⟨hT, h2⟩
    · rw [ubFamR_eq hT] at h ⊢; exact h4 E' h ((hc hx).1 h')
    · rw [ubFamR_eq hT] at h ⊢; exact h5 E' h ((hc hy).1 h')
    · rw [ubFamR_eq hT, ubCodedFamR_eq hp]
      refine h6.imp (fun h E' h7 h8 => h E' h7 ((hc hy).1 h8)) ?_
      intro h β' _ E' hE' p' hp' α' _ ξ' _ m' _ h7
      rw [ubCodedFamR_eq hp'] at h7 ⊢
      exact h _ _ _ _ _ ⟨⟨E', hE', p', hp', rfl⟩, (lvDatIn_iff.1 h7).2⟩

end Defs

/-! ### The `Σ₁` definition -/

section Uniform

variable {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem S1T.ubFamR (hf : S1T f) (hg : S1T g) (hh : S1T h) :
    S1T fun A c => ubFamR (f A c) (g A c) (h A c) := by
  have hf1 := hf.comp_init
  have hg1 := hg.comp_init
  have hh1 := hh.comp_init
  have hg2 := hg1.comp_init
  have hh2 := hh1.comp_init
  unfold Woodin2019.ubFamR; prove_s1

theorem S1T.ubCodedFamR (hf : S1T f) (hg : S1T g) (hh : S1T h) :
    S1T fun A c => ubCodedFamR (f A c) (g A c) (h A c) := by
  have hf1 := hf.comp_init
  have hg1 := hg.comp_init
  have hh1 := hh.comp_init
  have hf2 := hf1.comp_init
  have hg2 := hg1.comp_init
  unfold Woodin2019.ubCodedFamR; prove_s1

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine Woodin2019.S1T.ubFamR ?_ ?_ ?_)
macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine Woodin2019.S1T.ubCodedFamR ?_ ?_ ?_)

theorem D1.lvDatIn {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : S1T t₀)
    (h₁ : S1T t₁) (h₂ : S1T t₂) (h₃ : S1T t₃) (h₄ : S1T t₄) (h₅ : S1T t₅) (h₆ : S1T t₆) (h₇ : S1T t₇) :
    D1 fun A c => LvDatIn (t₀ A c) (t₁ A c) (t₂ A c) (t₃ A c) (t₄ A c) (t₅ A c) (t₆ A c) (t₇ A c) :=
  SetModel.D1.datIn.comp (θ := ![t₀, t₁, t₂, t₃, t₄, t₅, t₆, t₇]) fun i => by
    fin_cases i <;> assumption

macro_rules
  | `(tactic| s1_step) =>
    `(tactic| with_reducible refine Woodin2019.D1.lvDatIn ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)

/-- **One `Σ₁` formula defines the relation `UbBeforeR x y r E`** in all models of ZF. -/
theorem S1.ubBeforeR : S1 fun (A : ZModel.{u}) (c : Fin 4 → A) => UbBeforeR (c 0) (c 1) (c 2) (c 3) := by
  unfold UbBeforeR UbLex
  exact .ex (.ex (.ex (.ex (.ex (.ex (.ex (D1.pos (by prove_s1))))))))

end Uniform

end Woodin2019
