module

public import SetModel.SetTheory.Stationary
public import SetModel.SetTheory.Lift
public import SetModel.SetTheory.SmallSets
public import SetModel.SetTheory.Supercompact
public import SetModel.SetTheory.Choice
public import SetModel.SetTheory.Skolem
public import SetModel.Ultrapower.Los

/-!
# Clubs on `P_{ω₁}(X)`

The combinatorial notions preceding Definition 2.1 of the Berkeley Inner Model Theory Group,
*A canonical model of set theory* (December 28, 2026). A subset of `P_{ω₁}(X)` contains a club
when it contains every countable subset of `X` closed under some function on finite sets, in the
sense of Kueker. Stationarity and closure under finite-set functions are those of The-Anh Vu-Le's
`SetModel` library (`IsStat`, `ClosedUnder`).

The ambient theory is ZFC, matching the paper.
-/

@[expose] public section

set_option maxHeartbeats 800000

open FirstOrder FirstOrder.Language

namespace BerkeleyCanonical

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-! ### `ω₁` and `P_{ω₁}(X)` -/

/-- The first uncountable ordinal of `V`. -/
noncomputable def omega1 : V := Classical.choose (exists_omega1 (V := V))

theorem isOmega1_omega1 : IsOmega1 (omega1 : V) :=
  Classical.choose_spec exists_omega1

/-- `P_{ω₁}(X)`: the countable subsets of `X`. -/
noncomputable def Pomega1 (X : V) : V := Pk omega1 X

theorem mem_Pomega1 {X a : V} : a ∈ Pomega1 X ↔ a ⊆ X ∧ a ≼ᶜ omega := by
  rw [Pomega1, mem_Pk, isOmega1_omega1.sizeLt_iff]

theorem empty_leC_omega : (∅ : V) ≼ᶜ omega :=
  leC_of_subset fun _ hz => (notMem_empty _ hz).elim

theorem empty_mem_Pomega1 (X : V) : (∅ : V) ∈ Pomega1 X :=
  mem_Pomega1.2 ⟨fun _ hz => (notMem_empty _ hz).elim, empty_leC_omega⟩

theorem singleton_leC_omega (x : V) : upair x x ≼ᶜ omega :=
  leC_of (F := fun _ => (∅ : V)) (fun _ _ => empty_mem_omega) fun a b ha hb _ => by
    simp only [mem_upair, or_self] at ha hb; rw [ha, hb]

theorem singleton_mem_Pomega1 {X x : V} (hx : x ∈ X) : upair x x ∈ Pomega1 X :=
  mem_Pomega1.2 ⟨fun z hz => by
      rw [mem_upair, or_self] at hz; exact hz ▸ hx,
    singleton_leC_omega x⟩

theorem sUnion_Pomega1 (X : V) : sUnion (Pomega1 X) = X :=
  ext fun z => ⟨fun hz => by
      obtain ⟨a, ha, hza⟩ := mem_sUnion.1 hz
      exact (mem_Pomega1.1 ha).1 _ hza,
    fun hz => mem_sUnion.2 ⟨_, singleton_mem_Pomega1 hz, by simp⟩⟩

theorem inter_mem_Pomega1 {X Y a : V} (ha : a ∈ Pomega1 (X ∪ Y)) : a ∩ X ∈ Pomega1 X :=
  mem_Pomega1.2 ⟨fun _ hz => (mem_inter.1 hz).2,
    (leC_of_subset fun _ hz => (mem_inter.1 hz).1).trans (mem_Pomega1.1 ha).2⟩

/-! ### Countable unions and hulls -/

theorem smallCard_omega1 : SmallCard (omega1 : V) :=
  isOmega1_omega1.smallCard

theorem countable_of_sizeLt {x : V} (h : SizeLt x omega1) : x ≼ᶜ omega :=
  isOmega1_omega1.sizeLt_iff.1 h

theorem sizeLt_of_countable {x : V} (h : x ≼ᶜ omega) : SizeLt x omega1 :=
  isOmega1_omega1.sizeLt_iff.2 h

theorem countable_union {x y : V} (hx : x ≼ᶜ omega) (hy : y ≼ᶜ omega) : x ∪ y ≼ᶜ omega :=
  countable_of_sizeLt (smallCard_omega1.union (sizeLt_of_countable hx) (sizeLt_of_countable hy))

/-- A countable union of countable sets is countable. -/
theorem countable_sUnion {A : V} (hA : A ≼ᶜ omega)
    (h : ∀ x, x ∈ A → x ≼ᶜ omega) : sUnion A ≼ᶜ omega := by
  obtain ⟨e, -, -, hAe⟩ := exists_enum_omega (∅ : V) hA
  obtain ⟨E, -, hE'⟩ := exists_fn
    (R := fun x f => IsFn f omega ∧ ∀ y, y ∈ x → ∃ k, k ∈ (omega : V) ∧ app f k = y) A
    (fun x hx => by
      obtain ⟨f, hf, -, hs⟩ := exists_enum_omega (∅ : V) (h x hx)
      exact ⟨f, hf, hs⟩)
  refine (leC_of_surj (x := prod omega omega)
      (F := fun p => app (app E (app e (pfst p))) (psnd p)) ?_).trans omega_prod_leC
  intro z hz
  obtain ⟨a, ha, hza⟩ := mem_sUnion.1 hz
  obtain ⟨n, hn, heq⟩ := hAe a ha
  obtain ⟨k, hk, hkz⟩ := (hE' a ha).2 z hza
  refine ⟨opair n k, opair_mem_prod.2 ⟨hn, hk⟩, ?_⟩
  simp [heq, hkz]

theorem fins_countable {X : V} (hX : X ≼ᶜ omega) : fins X ≼ᶜ omega :=
  countable_of_sizeLt (fins_sizeLt smallCard_omega1 (sizeLt_of_countable hX))

/-- Close `a` under the finite-set function `F`. -/
noncomputable def closeUnder (F a : V) : V :=
  a ∪ bigU (fins a) (app F)

theorem mem_closeUnder {F a z : V} :
    z ∈ closeUnder F a ↔ z ∈ a ∨ ∃ s, s ∈ fins a ∧ z ∈ app F s := by
  rw [closeUnder, mem_union, mem_bigU (by prove_def)]

theorem closeUnder_subset {X F a : V} (hF : IsFunc F (fins X) (fins X))
    (ha : a ⊆ X) : closeUnder F a ⊆ X := by
  intro z hz
  rcases mem_closeUnder.1 hz with hz | ⟨s, hs, hzs⟩
  · exact ha _ hz
  · exact fins_subset (hF.app_mem (mem_fins_of_subset hs (Subset.trans (fins_subset hs) ha))) _ hzs

theorem closeUnder_countable {X F a : V} (hF : IsFunc F (fins X) (fins X))
    (haX : a ⊆ X) (ha : a ≼ᶜ omega) : closeUnder F a ≼ᶜ omega := by
  have hDT : DT fun c : Fin 1 → V => app F (c 0) := DT.app (DT.const F) (DT.var 0)
  have hrepl : repl (fins a) (app F) ≼ᶜ omega :=
    (repl_leC (fins a) hDT).trans (fins_countable ha)
  have hU : sUnion (repl (fins a) (app F)) ≼ᶜ omega := by
    refine countable_sUnion hrepl ?_
    intro x hx
    obtain ⟨s, hs, hx⟩ := (mem_repl hDT).1 hx
    subst hx
    have hsX : s ⊆ X := Subset.trans (fins_subset hs) haX
    exact fins_leC_omega (hF.app_mem (mem_fins_of_subset hs hsX))
  exact countable_union ha hU

/-- The `n`-th iterate of closing `∅` under `F`. -/
noncomputable def hullIter (F n : V) : V :=
  recV (fun n g => closeUnder F (bigU n (app g))) n

@[defn] theorem DT.hullIter {F : V} : DT fun c : Fin 1 → V => hullIter F (c 0) :=
  DT.recV (H := fun _ n g => closeUnder F (bigU n (app g)))
    (by unfold closeUnder; prove_def) (DT.var 0)

theorem hullIter_eq (F n : V) :
    hullIter F n = closeUnder F (bigU n (hullIter F)) := by
  have hH : DT fun c : Fin 2 → V => closeUnder F (bigU (c 0) (app (c 1))) := by
    unfold closeUnder; prove_def
  refine (recV_eq (H := fun n g => closeUnder F (bigU n (app g))) n hH).trans ?_
  congr 1
  refine ext fun z => ?_
  have hrec : DT fun c : Fin 1 → V =>
      recV (fun n g => closeUnder F (bigU n (app g))) (c 0) := DT.hullIter
  have happ : DT fun c : Fin 1 → V =>
      app (lam n (recV fun n g => closeUnder F (bigU n (app g)))) (c 0) :=
    DT.app (DT.const _) (DT.var 0)
  constructor
  · intro hz
    obtain ⟨k, hk, hzk⟩ := (mem_bigU happ).1 hz
    refine (mem_bigU DT.hullIter).2 ⟨k, hk, ?_⟩
    rwa [app_lam hk hrec] at hzk
  · intro hz
    obtain ⟨k, hk, hzk⟩ := (mem_bigU DT.hullIter).1 hz
    refine (mem_bigU happ).2 ⟨k, hk, ?_⟩
    rwa [app_lam hk hrec]

/-- The countable hull of `∅` under `F`. -/
noncomputable def hull (F : V) : V :=
  bigU omega (hullIter F)

theorem mem_hull {F z : V} : z ∈ hull F ↔ ∃ n, n ∈ (omega : V) ∧ z ∈ hullIter F n :=
  mem_bigU DT.hullIter

theorem hullIter_zero (F : V) : hullIter F ∅ = closeUnder F ∅ := by
  rw [hullIter_eq]
  congr 1
  exact ext fun z => ⟨fun hz => by
      obtain ⟨k, hk, -⟩ := (mem_bigU DT.hullIter).1 hz
      exact (notMem_empty k hk).elim,
    fun hz => (notMem_empty z hz).elim⟩

theorem mem_bigU_succ {n z : V} (F : V → V) (hF : DT fun c : Fin 1 → V => F (c 0)) :
    z ∈ bigU (succ n) F ↔ z ∈ bigU n F ∨ z ∈ F n := by
  constructor
  · intro hz
    obtain ⟨k, hk, hzk⟩ := (mem_bigU hF).1 hz
    rcases mem_succ.1 hk with hk | rfl
    · exact .inl ((mem_bigU hF).2 ⟨k, hk, hzk⟩)
    · exact .inr hzk
  · rintro (hz | hz)
    · obtain ⟨k, hk, hzk⟩ := (mem_bigU hF).1 hz
      exact (mem_bigU hF).2 ⟨k, mem_succ.2 (.inl hk), hzk⟩
    · exact (mem_bigU hF).2 ⟨n, mem_succ.2 (.inr rfl), hz⟩

theorem hullIter_mono {F n : V} (_hn : n ∈ (omega : V)) :
    hullIter F n ⊆ hullIter F (succ n) := by
  intro z hz
  rw [hullIter_eq]
  exact mem_closeUnder.2 (.inl ((mem_bigU_succ (hullIter F) DT.hullIter).2 (.inr hz)))

theorem hullIter_le {F k l : V} (hk : k ∈ (omega : V)) (hl : l ∈ (omega : V))
    (hkl : k ⊆ l) : hullIter F k ⊆ hullIter F l := by
  revert hkl
  refine omega_induction (P := fun l => k ⊆ l → hullIter F k ⊆ hullIter F l) (by
      prove_def) ?_ ?_ hl
  · intro hkl
    have : k = ∅ := eq_empty_iff.2 fun w hw => notMem_empty w (hkl w hw)
    subst this
    exact Subset.refl _
  · intro m hm ih hkl z hz
    have hkO := isOrd_of_mem_omega hk
    have hmO := isOrd_of_mem_omega (succ_mem_omega hm)
    rcases hkO.mem_or_subset hmO with h | h
    · -- `k ∈ succ m`, so `k ⊆ m`
      have hkm : k ⊆ m := (hkO.subset_iff (isOrd_of_mem_omega hm)).2
        ((mem_succ.1 h).imp_left id)
      exact hullIter_mono hm _ (ih hkm _ hz)
    · -- `succ m ⊆ k ⊆ succ m`
      have : k = succ m := Subset.antisymm hkl h
      exact this ▸ hz

theorem hullIter_spec {X F : V} (hF : IsFunc F (fins X) (fins X)) {n : V}
    (hn : n ∈ (omega : V)) : hullIter F n ⊆ X ∧ hullIter F n ≼ᶜ omega := by
  have hall : ∀ n, n ∈ (omega : V) →
      ∀ k, k ∈ succ n → hullIter F k ⊆ X ∧ hullIter F k ≼ᶜ omega := by
    intro n hn
    refine omega_induction
      (P := fun n => ∀ k, k ∈ succ n → hullIter F k ⊆ X ∧ hullIter F k ≼ᶜ omega)
      (by prove_def) ?_ ?_ hn
    · intro k hk
      have : k = ∅ := by
        rcases mem_succ.1 hk with hk | rfl
        · exact (notMem_empty k hk).elim
        · rfl
      subst this
      rw [hullIter_zero]
      exact ⟨closeUnder_subset hF fun _ hz => (notMem_empty _ hz).elim,
        closeUnder_countable hF (fun _ hz => (notMem_empty _ hz).elim) empty_leC_omega⟩
    · intro n hn ih k hk
      rcases mem_succ.1 hk with hk | rfl
      · exact ih k hk
      · have hUsub : bigU (succ n) (hullIter F) ⊆ X := by
          intro z hz
          obtain ⟨j, hj, hzj⟩ := (mem_bigU DT.hullIter).1 hz
          exact (ih j hj).1 _ hzj
        have hUct : bigU (succ n) (hullIter F) ≼ᶜ omega := by
          refine countable_sUnion ?_ ?_
          · exact (repl_leC (succ n) DT.hullIter).trans
              (leC_of_subset (isOrd_omega.1 _ (succ_mem_omega hn)))
          · intro x hx
            obtain ⟨j, hj, rfl⟩ := (mem_repl DT.hullIter).1 hx
            exact (ih j hj).2
        rw [hullIter_eq]
        exact ⟨closeUnder_subset hF hUsub, closeUnder_countable hF hUsub hUct⟩
  exact hall n hn n (mem_succ.2 (.inr rfl))

theorem hull_subset {X F : V} (hF : IsFunc F (fins X) (fins X)) : hull F ⊆ X := by
  intro z hz
  obtain ⟨n, hn, hzn⟩ := mem_hull.1 hz
  exact (hullIter_spec hF hn).1 _ hzn

theorem hull_countable {X F : V} (hF : IsFunc F (fins X) (fins X)) : hull F ≼ᶜ omega :=
  countable_sUnion
    ((repl_leC omega DT.hullIter).trans (.refl _))
    fun x hx => by
      obtain ⟨n, hn, rfl⟩ := (mem_repl DT.hullIter).1 hx
      exact (hullIter_spec hF hn).2

theorem hullIter_subset_hull {F n : V} (hn : n ∈ (omega : V)) : hullIter F n ⊆ hull F :=
  fun _ hz => mem_hull.2 ⟨n, hn, hz⟩

theorem exists_stage_of_fins {F s : V} (hs : s ∈ fins (hull F)) :
    ∃ n, n ∈ (omega : V) ∧ s ⊆ hullIter F n := by
  refine fins_induction (X := hull F)
    (P := fun s => ∃ n, n ∈ (omega : V) ∧ s ⊆ hullIter F n)
    ⟨∅, empty_mem_omega, fun _ hz => (notMem_empty _ hz).elim⟩ ?_ hs (by prove_def)
  intro t x _ hx ih
  obtain ⟨n, hn, htn⟩ := ih
  obtain ⟨m, hm, hxm⟩ := mem_hull.1 hx
  rcases (isOrd_of_mem_omega hn).mem_or_subset (isOrd_of_mem_omega hm) with hnm | hmn
  · refine ⟨m, hm, fun z hz => ?_⟩
    rcases mem_union.1 hz with hz | hz
    · exact hullIter_le hn hm
        (((isOrd_of_mem_omega hn).subset_iff (isOrd_of_mem_omega hm)).2 (.inl hnm)) _ (htn _ hz)
    · rw [mem_upair, or_self] at hz; exact hz ▸ hxm
  · refine ⟨n, hn, fun z hz => ?_⟩
    rcases mem_union.1 hz with hz | hz
    · exact htn _ hz
    · rw [mem_upair, or_self] at hz
      refine hz ▸ hullIter_le hm hn ?_ _ hxm
      rcases (isOrd_of_mem_omega hm).mem_or_subset (isOrd_of_mem_omega hn) with h | h
      · exact ((isOrd_of_mem_omega hm).subset_iff (isOrd_of_mem_omega hn)).2 (.inl h)
      · exact ((isOrd_of_mem_omega hm).subset_iff (isOrd_of_mem_omega hn)).2
          (.inr (Subset.antisymm hmn h))

theorem hull_closed {X F : V} (_hF : IsFunc F (fins X) (fins X)) : ClosedUnder F (hull F) := by
  intro s hs z hz
  obtain ⟨n, hn, hsn⟩ := exists_stage_of_fins hs
  have : z ∈ hullIter F (succ n) := by
    rw [hullIter_eq]
    refine mem_closeUnder.2 (.inr ⟨s, mem_fins_of_subset hs ?_, hz⟩)
    intro w hw
    exact (mem_bigU DT.hullIter).2 ⟨n, mem_succ.2 (.inr rfl), hsn w hw⟩
  exact hullIter_subset_hull (succ_mem_omega hn) _ this

/-- Every finite-set function on `X` has a countable closed set. -/
theorem exists_closed_countable {X F : V} (hF : IsFunc F (fins X) (fins X)) :
    ∃ a, a ∈ Pomega1 X ∧ ClosedUnder F a :=
  ⟨hull F, mem_Pomega1.2 ⟨hull_subset hF, hull_countable hF⟩, hull_closed hF⟩

/-! ### The club filter -/

/-- `C` contains a club in `P_{ω₁}(X)`. -/
def ClubOn (X C : V) : Prop :=
  C ⊆ Pomega1 X ∧ ∃ F, IsFunc F (fins X) (fins X) ∧
    ∀ a, a ∈ Pomega1 X → ClosedUnder F a → a ∈ C

/-- A property holds on a club in `P_{ω₁}(X)`. -/
def Club (X : V) (P : V → Prop) : Prop :=
  ∃ F, IsFunc F (fins X) (fins X) ∧
    ∀ a, a ∈ Pomega1 X → ClosedUnder F a → P a

theorem Club.of_all {X : V} {P : V → Prop} (h : ∀ a, a ∈ Pomega1 X → P a) : Club X P :=
  ⟨lam (fins X) fun _ => ∅,
    (isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact empty_mem_fins X,
    fun a ha _ => h a ha⟩

theorem Club.mono {X : V} {P Q : V → Prop} (h : Club X P)
    (k : ∀ a, a ∈ Pomega1 X → P a → Q a) : Club X Q :=
  let ⟨F, hF, h⟩ := h; ⟨F, hF, fun a ha hc => k a ha (h a ha hc)⟩

theorem Club.and {X : V} {P Q : V → Prop} (hP : Club X P) (hQ : Club X Q) :
    Club X fun a => P a ∧ Q a := by
  obtain ⟨F, hF, hP⟩ := hP
  obtain ⟨G, hG, hQ⟩ := hQ
  obtain ⟨H, hH, hHFG⟩ := exists_closedUnder_and hF hG
  exact ⟨H, hH, fun a ha hc =>
    let ⟨h1, h2⟩ := hHFG a (mem_Pomega1.1 ha).1 hc
    ⟨hP a ha h1, hQ a ha h2⟩⟩

theorem Club.nonempty {X : V} {P : V → Prop} (h : Club X P) : ∃ a, a ∈ Pomega1 X ∧ P a :=
  let ⟨_, hF, h⟩ := h
  let ⟨a, ha, hc⟩ := exists_closed_countable hF
  ⟨a, ha, h a ha hc⟩

/-- The preimage condition in Definition 2.1: `A` contains a club or is disjoint from one. -/
def Decided (X A : V) : Prop :=
  ClubOn X A ∨ ClubOn X (Pomega1 X \ A)

end BerkeleyCanonical
