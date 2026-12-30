module

public import Woodin2019.Basic.Cardinals
public import Woodin2019.Section1.ConstructibleReals

/-!
# The canonical wellordering of the reals of `L` (Section 1.1)

Assume `V = L`. Every set `x ⊆ ω` is definable without parameters in a level `L_γ` with `γ` countable
(`exists_ldDef`): otherwise the first counterexample, in the order of the ordinal definable sets, is definable
without parameters in `V`, so by condensation it is definable without parameters in a countable level. So a
real is given by the least pair of a countable ordinal and a natural number that defines it, and the
lexicographic order of the pairs gives a wellordering of `P(ω)` with countable initial segments. The order is
a `Σ₁` relation, so it is definable over `(V_{ω+1}, ∈)`.

* `theorem1_5_2`, `theorem1_5_3`: CH, and a definable wellordering of `P(ω)` of length `ω₁`, from `V = L`.
* `exists_bij_omega1`: an uncountable set with a wellordering whose proper initial segments are countable
  is in an order preserving bijection with `ω₁`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-! ### Definable reals -/

section Defs

variable [IsZF V]

/-- The formula coded by `a` defines `x` without parameters in the level `Lv ∅ γ`. -/
def LdDef (γ a x : V) : Prop :=
  x ∈ Lv ∅ γ ∧ ∀ y, y ∈ Lv ∅ γ → (y = x ↔ snoc ∅ y ∈ Sat (Lv ∅ γ) a)

@[defn] protected theorem DP.ldDef {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => LdDef (f c) (g c) (h c) := by unfold LdDef; prove_def

@[defnu] protected theorem UP.ldDef {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g)
    (hh : UT h) : UP fun A c => LdDef (f A c) (g A c) (h A c) := by unfold LdDef; prove_up

theorem LdDef.unique {γ a x x' : V} (h : LdDef γ a x) (h' : LdDef γ a x') : x = x' :=
  (h'.2 x h.1).2 ((h.2 x h.1).1 rfl)

/-- The real `x` has a definition in a level `Lv ∅ γ` that comes before all the definitions of `y`. The set
`e` is an enumeration of the codes of the formulas. -/
def LdLess (e x y : V) : Prop :=
  ∃ γ n : V, (IsOrd γ ∧ n ∈ (omega : V) ∧ LdDef γ (app e n) x) ∧
    (∀ δ, δ ∈ γ → ∀ m, m ∈ (omega : V) → ¬ LdDef δ (app e m) y) ∧
      ∀ m, m ∈ succ n → ¬ LdDef γ (app e m) y

@[defn] protected theorem DP.ldLess {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => LdLess (f c) (g c) (h c) := by unfold LdLess; prove_def

end Defs

theorem D1.ldDef {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) (hg : S1T g) (hh : S1T h) :
    D1 fun A c => LdDef (f A c) (g A c) (h A c) := by
  have hL : S1T fun A c => Lv ∅ (f A c) := .Lv .empty hf
  exact (D1.mem hh hL).and (.ball hL ((D1.eq (.var _) hh.comp_init).iff
    (.mem (.snoc .empty (.var _)) (.Sat hL.comp_init hg.comp_init))))

theorem S1.ldLess : S1 fun A (c : Fin 3 → A) => LdLess (c 0) (c 1) (c 2) := by
  have h1 : D1 fun A (c : Fin 5 → A) =>
      (IsOrd (c 3) ∧ c 4 ∈ (omega : A) ∧ LdDef (c 3) (app (c 0) (c 4)) (c 1)) ∧
      (∀ δ, δ ∈ c 3 → ∀ m, m ∈ (omega : A) → ¬ LdDef δ (app (c 0) m) (c 2)) ∧
        ∀ m, m ∈ succ (c 4) → ¬ LdDef (c 3) (app (c 0) m) (c 2) := by
    refine .and (.and (.isOrd (.var _)) (.and (.mem (.var _) .omega)
      (Woodin2019.D1.ldDef (.var _) (.app (.var _) (.var _)) (.var _)))) (.and ?_ ?_)
    · refine .ball (.var _) (.ball .omega (.not (Woodin2019.D1.ldDef (.var (Fin.last 5).castSucc)
        (.app (.var 0) (.var (Fin.last 6))) (.var 2))))
    · exact .ball (.succ (.var _)) (.not (Woodin2019.D1.ldDef (.var 3)
        (.app (.var 0) (.var (Fin.last 5))) (.var 2)))
  refine S1.ex (P := fun A c γ => ∃ n : A, (IsOrd γ ∧ n ∈ (omega : A) ∧ LdDef γ (app (c 0) n) (c 1)) ∧
    (∀ δ, δ ∈ γ → ∀ m, m ∈ (omega : A) → ¬ LdDef δ (app (c 0) m) (c 2)) ∧
      ∀ m, m ∈ succ n → ¬ LdDef γ (app (c 0) m) (c 2)) ?_
  exact S1.ex (P := fun A c n => (IsOrd (c 3) ∧ n ∈ (omega : A) ∧ LdDef (c 3) (app (c 0) n) (c 1)) ∧
    (∀ δ, δ ∈ c 3 → ∀ m, m ∈ (omega : A) → ¬ LdDef δ (app (c 0) m) (c 2)) ∧
      ∀ m, m ∈ succ n → ¬ LdDef (c 3) (app (c 0) m) (c 2)) h1.pos

private theorem ld_rIn_and {N : V} {φ ψ : L.BoundedFormula Empty n} {c : Fin n → V} :
    RIn N (φ ⊓ ψ) c ↔ RIn N φ c ∧ RIn N ψ c := by
  change ((RIn N φ c → RIn N ψ c → False) → False) ↔ _
  tauto

/-- **Reals of `L` are definable in countable levels.** If every set is constructible, then every `x ⊆ ω` is
definable without parameters in a level `L_γ` with `γ` countable. -/
theorem exists_ldDef [IsZFC V] (h : ∀ x : V, InL ∅ x) {x : V} (hx : x ⊆ omega) :
    ∃ γ, IsOrd γ ∧ γ ≼ᶜ omega ∧ ∃ a, a ∈ Vs (omega : V) ∧ LdDef γ a x := by
  by_contra hcon
  let 𝒜 : ∀ A : ZModel.{u}, A → Prop := fun A x => x ⊆ omega ∧
    ¬ ∃ γ : A, IsOrd γ ∧ γ ≼ᶜ omega ∧ ∃ a, a ∈ Vs (omega : A) ∧ LdDef γ a x
  have h𝒜 : UP fun A (c : Fin 1 → A) => 𝒜 A (c 0) := by
    change UP fun A (c : Fin 1 → A) => c 0 ⊆ omega ∧
      ¬ ∃ γ : A, IsOrd γ ∧ γ ≼ᶜ omega ∧ ∃ a, a ∈ Vs (omega : A) ∧ LdDef γ a (c 0)
    prove_up
  -- the first counterexample is definable without parameters
  obtain ⟨ψ, hψ⟩ : UT fun A (_ : Fin 0 → A) => pick ∅ (𝒜 A) := .pick .empty h𝒜
  obtain ⟨⟨h1, h2⟩, -⟩ := pick_spec (P := ∅) (𝒜 := 𝒜 ⟨V⟩)
    ⟨x, (HD.of_forall_inL h .empty x).isOD, hx, hcon⟩ (h𝒜.dp ⟨V⟩)
  have hψ' : ∀ y : V, ψ.Realize Empty.elim ![y] ↔ y = pick ∅ (𝒜 ⟨V⟩) := fun y => (hψ ⟨V⟩ ![y]).symm
  generalize pick ∅ (𝒜 ⟨V⟩) = x₀ at h1 h2 hψ'
  let χ : L.BoundedFormula Empty 1 := ∀' ((renameF ![1] ψ ⟹ (&1 =' &0)) ⊓ ((&1 =' &0) ⟹ renameF ![1] ψ))
  have h3 : ∀ y : V, (Fin.snoc ![x₀] y : Fin 2 → V) ∘ ![1] = ![y] := fun y => by
    funext i; fin_cases i; rfl
  have hχ : χ.Realize Empty.elim ![x₀] := by
    simp only [χ, BoundedFormula.realize_all, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
      realize_renameF, h3, hψ']
    intro y
    simp
  obtain ⟨γ, hγ, hc, hx₀, h4⟩ := ld_condense h χ ![x₀]
    (fun i => by fin_cases i; exact fun z hz => omega_subset_Vs z (h1 z hz)) hχ
  have hx₀ : x₀ ∈ Lv ∅ γ := hx₀ 0
  refine h2 ⟨γ, hγ.1, (leC_of_subset (ord_subset_Lv ∅ hγ.1)).trans hc, code ψ, code_mem_Vs ψ, hx₀,
    fun y hy => ?_⟩
  have h5 := h4 y hy
  rw [ld_rIn_and] at h5
  have h6 : ∀ i, (Fin.snoc ![x₀] y : Fin 2 → V) i ∈ Lv ∅ γ := fun i => by fin_cases i <;> assumption
  have h7 : RIn (Lv ∅ γ) (renameF ![1] ψ) (Fin.snoc ![x₀] y) ↔ RIn (Lv ∅ γ) ψ ![y] := by
    rw [ld_rIn_renameF _ _ h6, h3]
  have h8 : snoc ∅ y = sq ![y] := rfl
  rw [h8, sq_mem_Sat ψ fun i => by fin_cases i; exact hy, ← h7]
  exact ⟨h5.2, h5.1⟩

/-! ### Wellorderings of length `ω₁` -/

/-- An uncountable set with a wellordering whose proper initial segments are countable is in an order
preserving bijection with `ω₁`. -/
theorem exists_bij_omega1 [IsZFC V] {W S : V} (hW : IsWellOn W S)
    (hc : ∀ y, y ∈ S → sep S (fun x => opair x y ∈ W) ≼ᶜ omega) (hS : ¬ S ≼ᶜ omega) :
    ∃ f : V, IsBij f (cardSucc omega) S ∧ ∀ ξ η : V, ξ ∈ cardSucc (omega : V) →
      η ∈ cardSucc (omega : V) → (opair (app f ξ) (app f η) ∈ W ↔ ξ ∈ η) := by
  have h1 := hW.isRkOn_wrk
  have hω1 := isOmega1_cardSucc (V := V)
  have hm : ∀ {z}, z ∈ ran (wrk W S) ↔ ∃ x, x ∈ S ∧ z = app (wrk W S) x := fun {z} => by
    rw [mem_ran]
    constructor
    · rintro ⟨x, hx⟩
      have hxS := (opair_mem_prod.1 (hW.isFunc_wrk.1 _ hx)).1
      exact ⟨x, hxS, (hW.isFunc_wrk.opair_mem_iff hxS).1 hx⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hW.isFunc_wrk.opair_app_mem hx⟩
  -- the ranks are the countable ordinals
  have h2 : ran (wrk W S) ⊆ cardSucc omega := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hm.1 hz
    refine (hω1.2 _).2 ⟨hW.isOrd_wrk hx, ?_⟩
    rw [h1.2 x hx]
    exact (leC_of_surj (F := app (wrk W S)) (fun y hy => by
      obtain ⟨x', hx', h⟩ := (mem_repl).1 hy; exact ⟨x', hx', h.symm⟩) (by prove_def)).trans (hc x hx)
  have h3 : ran (wrk W S) = cardSucc omega := by
    refine SetModel.Subset.antisymm h2 ((hW.isOrd_ran_wrk.mem_or_subset hω1.1).resolve_left fun h => ?_)
    exact hS (LeC.trans ⟨_, hW.isFunc_wrk, fun _ _ => hW.wrk_inj⟩ ((hω1.2 _).1 h).2)
  obtain ⟨f, hf, h4⟩ := exists_fn (R := fun ξ x => x ∈ S ∧ ξ = app (wrk W S) x) (cardSucc (omega : V))
    fun ξ hξ => hm.1 (h3 ▸ hξ)
  refine ⟨f, ⟨⟨hf.isFunc fun ξ hξ => (h4 ξ hξ).1, fun ξ η hξ hη h => ?_⟩, fun x hx => ?_⟩,
    fun ξ η hξ hη => ?_⟩
  · rw [(h4 ξ hξ).2, (h4 η hη).2, h]
  · have h5 : app (wrk W S) x ∈ cardSucc omega := h3 ▸ hm.2 ⟨x, hx, rfl⟩
    exact ⟨_, h5, hW.wrk_inj (h4 _ h5).1 hx (h4 _ h5).2.symm⟩
  · rw [← hW.wrk_mem_iff (h4 ξ hξ).1 (h4 η hη).1, ← (h4 ξ hξ).2, ← (h4 η hη).2]

/-- The lexicographic order of a set `S` for two functions with ordinal values. -/
theorem isWellOn_lex [IsZF V] {S W : V} {F G : V → V} (hF : DT fun c : Fin 1 → V => F (c 0))
    (hG : DT fun c : Fin 1 → V => G (c 0)) (h1 : ∀ x, x ∈ S → IsOrd (F x) ∧ IsOrd (G x))
    (h2 : ∀ x y, x ∈ S → y ∈ S → F x = F y → G x = G y → x = y)
    (hW : ∀ x y, x ∈ S → y ∈ S → (opair x y ∈ W ↔ F x ∈ F y ∨ F x = F y ∧ G x ∈ G y)) : IsWellOn W S := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf =>
    hG.subst (t := fun _ => _) fun _ => hf
  refine ⟨fun x hx y hy z hz hxy hyz => ?_, fun x hx y hy => ?_, fun B hB ⟨x₀, hx₀⟩ => ?_⟩
  · rw [hW x y hx hy] at hxy
    rw [hW y z hy hz] at hyz
    rw [hW x z hx hz]
    rcases hxy with h3 | ⟨h3, h4⟩ <;> rcases hyz with h5 | ⟨h5, h6⟩
    · exact .inl ((h1 z hz).1.trans h3 h5)
    · exact .inl (h5 ▸ h3)
    · exact .inl (h3 ▸ h5)
    · exact .inr ⟨h3.trans h5, (h1 z hz).2.trans h4 h6⟩
  · rw [hW x y hx hy, hW y x hy hx]
    rcases (h1 x hx).1.trichotomy (h1 y hy).1 with h3 | h3 | h3
    · exact .inl (.inl h3)
    · rcases (h1 x hx).2.trichotomy (h1 y hy).2 with h4 | h4 | h4
      · exact .inl (.inr ⟨h3, h4⟩)
      · exact .inr (.inl (h2 x y hx hy h3 h4))
      · exact .inr (.inr (.inr ⟨h3.symm, h4⟩))
    · exact .inr (.inr (.inl h3))
  · obtain ⟨-, ⟨y, hy, h3⟩, h4⟩ := lst_spec (P := fun α => ∃ x, x ∈ B ∧ F x = α)
      (h1 x₀ (hB x₀ hx₀)).1 ⟨x₀, hx₀, rfl⟩
    rw [← h3] at h4
    obtain ⟨-, ⟨z, hz, h5, h6⟩, h7⟩ := lst_spec (P := fun α => ∃ x, x ∈ B ∧ F x = F y ∧ G x = α)
      (h1 y (hB y hy)).2 ⟨y, hy, rfl, rfl⟩
    rw [← h6] at h7
    refine ⟨z, hz, fun x hx h8 => ?_⟩
    rcases (hW x z (hB x hx) (hB z hz)).1 h8 with h8 | ⟨h8, h9⟩
    · exact h4 _ (h5 ▸ h8) ⟨x, hx, rfl⟩
    · exact h7 _ h9 ⟨x, hx, h8.trans h5, rfl⟩

/-! ### Theorem 1.5 -/

/-- **Theorem 1.5(3)** (Gödel; `thm:1.5(3)`). Assume `V = L`. Then there is a wellordering `<_L` of
`P(ω)` of length `ω₁` that is definable with parameters over `(V_{ω+1}, ∈)`: a bijection
`f : ω₁ → P(ω)` satisfies `f(ξ) <_L f(η)` exactly if `ξ < η`.

The notes state `<_L ∈ P_Def(V_{ω+1} × V_{ω+1})`. This is read as the definability of a binary relation
over the structure `(V_{ω+1}, ∈)`. For the subsets of `V_{ω+1} × V_{ω+1}` that are definable in the
structure `(V_{ω+1} × V_{ω+1}, ∈)` the statement fails, see `theorem1_5_literal`. -/
theorem theorem1_5_3 [IsZF V] (h : VeqL V) : ∃ W : V, PDefRel (Vs (succ omega)) W ∧
    W ⊆ prod (power omega) (power omega) ∧ ∃ f : V, IsBij f (cardSucc omega) (power omega) ∧
      ∀ ξ η : V, ξ ∈ cardSucc (omega : V) → η ∈ cardSucc (omega : V) →
        (opair (app f ξ) (app f η) ∈ W ↔ ξ ∈ η) := by
  have := theorem1_5_1 h
  have hL := h.inL
  -- an enumeration of the codes of formulas
  obtain ⟨e, he, hes⟩ := exists_surj (Vs_omega_leC (V := V)) ⟨∅, ord_mem_Vs isLim_omega empty_mem_omega⟩
  have heω : e ⊆ Vs omega := fun q hq => by
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (he.1 q hq)
    exact opair_mem_Vs isLim_omega (omega_subset_Vs a ha) hb
  -- the least definition of a real
  let F : V → V := fun x => lst fun γ => ∃ m, m ∈ (omega : V) ∧ LdDef γ (app e m) x
  let G : V → V := fun x => lst fun m => m ∈ (omega : V) ∧ LdDef (F x) (app e m) x
  have hF : DT fun c : Fin 1 → V => F (c 0) := by
    change DT fun c : Fin 1 → V => lst fun γ => ∃ m, m ∈ (omega : V) ∧ LdDef γ (app e m) (c 0)
    prove_def
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  have hG : DT fun c : Fin 1 → V => G (c 0) := by
    change DT fun c : Fin 1 → V => lst fun m => m ∈ (omega : V) ∧ LdDef (F (c 0)) (app e m) (c 0)
    prove_def
  have key : ∀ x, x ∈ power (omega : V) → (IsOrd (F x) ∧ F x ≼ᶜ omega) ∧
      (∀ δ, δ ∈ F x → ∀ m, m ∈ (omega : V) → ¬ LdDef δ (app e m) x) ∧ IsOrd (G x) ∧ G x ∈ (omega : V) ∧
        LdDef (F x) (app e (G x)) x ∧ ∀ m, m ∈ G x → ¬ LdDef (F x) (app e m) x := fun x hx => by
    obtain ⟨γ, hγ, hγc, a, ha, h1⟩ := exists_ldDef hL (mem_power.1 hx)
    obtain ⟨m, hm, rfl⟩ := hes a ha
    obtain ⟨h2, ⟨m', hm', h3⟩, h4⟩ := lst_spec (P := fun γ => ∃ m, m ∈ (omega : V) ∧ LdDef γ (app e m) x)
      hγ ⟨m, hm, h1⟩
    obtain ⟨h5, ⟨h6, h7⟩, h8⟩ := lst_spec (P := fun m => m ∈ (omega : V) ∧ LdDef (F x) (app e m) x)
      (isOrd_omega.mem hm') ⟨hm', h3⟩
    have h9 : F x ⊆ γ := (hγ.mem_or_subset h2).resolve_left fun h => h4 γ h ⟨m, hm, h1⟩
    exact ⟨⟨h2, (leC_of_subset h9).trans hγc⟩, fun δ hδ m hm h => h4 δ hδ ⟨m, hm, h⟩, h5, h6, h7,
      fun m hm h => h8 m hm ⟨isOrd_omega.1 _ h6 m hm, h⟩⟩
  -- the order of the reals is the lexicographic order of their least definitions
  have hless : ∀ x y, x ∈ power (omega : V) → y ∈ power (omega : V) →
      (LdLess e x y ↔ F x ∈ F y ∨ F x = F y ∧ G x ∈ G y) := fun x y hx hy => by
    obtain ⟨⟨hx1, -⟩, hx2, hx3, hx4, hx5, hx6⟩ := key x hx
    obtain ⟨⟨hy1, -⟩, hy2, hy3, hy4, hy5, hy6⟩ := key y hy
    constructor
    · rintro ⟨γ, m, ⟨hγ, hm, h1⟩, h2, h3⟩
      have hmo := isOrd_omega.mem hm
      have h4 : F x ⊆ γ := (hγ.mem_or_subset hx1).resolve_left fun h => hx2 γ h m hm h1
      have h5 : γ ⊆ F y := (hy1.mem_or_subset hγ).resolve_left fun h => h2 _ h _ hy4 hy5
      rcases (hx1.subset_iff hγ).1 h4 with h6 | h6
      · exact .inl (h5 _ h6)
      rcases (hγ.subset_iff hy1).1 h5 with h7 | h7
      · exact .inl (h6 ▸ h7)
      · subst h6
        refine .inr ⟨h7, ?_⟩
        have h8 : G x ⊆ m := (hmo.mem_or_subset hx3).resolve_left fun h => hx6 m h h1
        have h9 : succ m ⊆ G y := (hy3.mem_or_subset hmo.succ).resolve_left fun h =>
          h3 _ h (h7 ▸ hy5)
        exact hx3.mem_of_subset_of_mem hy3 h8 (h9 m (mem_succ.2 (.inr rfl)))
    · rintro (h1 | ⟨h1, h2⟩)
      · exact ⟨F x, G x, ⟨hx1, hx4, hx5⟩, fun δ hδ => hy2 δ (hy1.trans hδ h1), fun m hm =>
          hy2 _ h1 m (isOrd_omega.1 _ (succ_mem_omega hx4) m hm)⟩
      · refine ⟨F x, G x, ⟨hx1, hx4, hx5⟩, fun δ hδ => hy2 δ (h1 ▸ hδ), fun m hm => ?_⟩
        rw [h1]
        rcases mem_succ.1 hm with hm | rfl
        · exact hy6 m (hy3.trans hm h2)
        · exact hy6 _ h2
  let W : V := sep (prod (power omega) (power omega)) fun q => ∃ x y, q = opair x y ∧ LdLess e x y
  have hW : ∀ x y, opair x y ∈ W ↔ (x ∈ power (omega : V) ∧ y ∈ power (omega : V)) ∧ LdLess e x y :=
      fun x y => by
    have h1 : opair x y ∈ W ↔ opair x y ∈ prod (power omega) (power omega) ∧
      ∃ x' y', opair x y = opair x' y' ∧ LdLess e x' y' := mem_sep
    rw [h1, opair_mem_prod]
    refine and_congr_right fun _ => ⟨?_, fun h => ⟨x, y, rfl, h⟩⟩
    rintro ⟨x', y', h2, h3⟩
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
    exact h3
  have hWs : W ⊆ prod (power omega) (power omega) := fun q hq => ((mem_sep).1 hq).1
  have hwell : IsWellOn W (power omega) := isWellOn_lex hF hG
    (fun x hx => ⟨(key x hx).1.1, (key x hx).2.2.1⟩) (fun x y hx hy h1 h2 => by
      have h3 := (key x hx).2.2.2.2.1
      have h4 := (key y hy).2.2.2.2.1
      rw [h1, h2] at h3
      exact h3.unique h4) fun x y hx hy => by
      rw [hW, and_iff_right ⟨hx, hy⟩, hless x y hx hy]
  refine ⟨W, ?_, hWs, exists_bij_omega1 hwell (fun y hy => ?_) (not_power_leC omega)⟩
  · -- definability over `V_{ω+1}`
    have hsub : power (omega : V) ⊆ Vs (succ omega) := fun x hx =>
      mem_Vs_succ_omega.2 fun z hz => omega_subset_Vs z (mem_power.1 hx z hz)
    refine pDefRel_of_dp (fun q hq => ?_) ?_
    · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hWs q hq)
      exact opair_mem_prod.2 ⟨hsub a ha, hsub b hb⟩
    · have h1 : S1 fun A (c : Fin 3 → A) => (c 1 ⊆ omega ∧ c 2 ⊆ omega) ∧ LdLess (c 0) (c 1) (c 2) :=
        S1.and ((D1.subset (.var 1) .omega).and (.subset (.var 2) .omega)).pos S1.ldLess
      have h2 := ld_dp_of_s1 (V := V) h1
      let e' : setSub (Vs (succ (omega : V))) := ⟨e, mem_Vs_succ_omega.2 heω⟩
      refine (h2.subst (t := ![fun _ => e', fun c : Fin 2 → _ => c 0, fun c => c 1]) fun i => ?_).congr
        fun c => ?_
      · fin_cases i
        · exact .const e'
        · exact .var 0
        · exact .var 1
      · rw [hW, mem_power, mem_power]; rfl
  · -- the initial segments are countable
    have h1 := key y hy
    have h2 : succ (F y) ≼ᶜ omega := union_leC_omega h1.1.2 (singleton_leC_omega _)
    refine (leC_of (F := fun x => opair (F x) (G x)) (y := prod (succ (F y)) omega) (fun x hx => ?_)
      (fun x x' hx hx' h3 => ?_) (by prove_def)).trans ((prod_leC h2 (.refl _)).trans omega_prod_leC)
    · obtain ⟨hx, h3⟩ := (mem_sep).1 hx
      rw [hW, and_iff_right ⟨hx, hy⟩, hless x y hx hy] at h3
      exact opair_mem_prod.2 ⟨mem_succ.2 (h3.imp id And.left), (key x hx).2.2.2.1⟩
    · have hx := ((mem_sep).1 hx).1
      have hx' := ((mem_sep).1 hx').1
      obtain ⟨h4, h5⟩ := opair_inj.1 h3
      have h6 := (key x hx).2.2.2.2.1
      rw [h4, h5] at h6
      exact h6.unique (key x' hx').2.2.2.2.1

/-- **Theorem 1.5(2)** (Gödel; `thm:1.5(2)`). Assume `V = L`. Then CH holds: there is a bijection of
`ω₁` with `P(ω)`. -/
theorem theorem1_5_2 [IsZF V] (h : VeqL V) : ∃ f : V, IsBij f (cardSucc omega) (power omega) :=
  let ⟨_, _, _, f, hf, _⟩ := theorem1_5_3 h; ⟨f, hf⟩

end Woodin2019
