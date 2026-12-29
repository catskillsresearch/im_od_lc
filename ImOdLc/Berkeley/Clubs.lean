module
public import ImOdLc.Tower.Generic
public import ImOdLc.Tower.Measure
public import ImOdLc.Poveda.SealingDefs

/-!
# Clubs on `P_{ω₁}(X)` and the Galvin–Hajnal order

The notions preceding Definition 2.1 of the Berkeley paper. Following Kueker's
characterization, a property holds on a club in `P_{ω₁}(X)` when it holds of every
countable subset of `X` closed under some finitary algebra with countable outputs.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Berkeley

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

/-- `a ∈ P_{ω₁}(X)`. -/
def Ctbl (X a : ZFSet.{u}) : Prop := a ⊆ X ∧ (a : Set ZFSet.{u}).Countable

/-- `P_{ω₁}(X)` as a set. -/
def Pw (X : ZFSet.{u}) : ZFSet.{u} := ZFSet.sep (Ctbl X) (ZFSet.powerset X)

theorem mem_Pw {X a : ZFSet.{u}} : a ∈ Pw X ↔ Ctbl X a :=
  ⟨fun h => (ZFSet.mem_sep.1 h).2, fun h => ZFSet.mem_sep.2 ⟨ZFSet.mem_powerset.2 h.1, h⟩⟩

/-- A finitary algebra with countable outputs. -/
structure Alg where
  out : List ZFSet.{u} → Set ZFSet.{u}
  ctb : ∀ l, (out l).Countable

/-- `a` is closed in `X` under `A`. -/
def Alg.Cl (A : Alg.{u}) (X a : ZFSet.{u}) : Prop :=
  ∀ l : List ZFSet.{u}, (∀ x ∈ l, x ∈ a) → ∀ y ∈ A.out l, y ∈ X → y ∈ a

/-- `P` holds for a club of `a ∈ P_{ω₁}(X)`. -/
def Club (X : ZFSet.{u}) (P : ZFSet.{u} → Prop) : Prop :=
  ∃ A : Alg.{u}, ∀ a, Ctbl X a → A.Cl X a → P a

/-- `P` holds on a stationary subset of `P_{ω₁}(X)`. -/
def Stat (X : ZFSet.{u}) (P : ZFSet.{u} → Prop) : Prop := ¬ Club X fun a => ¬ P a

/-- `P` contains a club or is disjoint from one. -/
def Decided (X : ZFSet.{u}) (P : ZFSet.{u} → Prop) : Prop := Club X P ∨ Club X fun a => ¬ P a

def Alg.nil : Alg.{u} := ⟨fun _ => ∅, fun _ => Set.countable_empty⟩

def Alg.join (A B : Alg.{u}) : Alg.{u} := ⟨fun l => A.out l ∪ B.out l, fun l => (A.ctb l).union (B.ctb l)⟩

def Alg.many (A : ℕ → Alg.{u}) : Alg.{u} :=
  ⟨fun l => ⋃ n, (A n).out l, fun l => Set.countable_iUnion fun n => (A n).ctb l⟩

/-- The diagonal intersection. -/
def Alg.diag (A : ZFSet.{u} → Alg.{u}) : Alg.{u} :=
  ⟨fun l => match l with | [] => ∅ | x :: l => (A x).out l,
    fun l => by cases l with | nil => exact Set.countable_empty | cons x l => exact (A x).ctb l⟩

theorem Club.of_all {X : ZFSet.{u}} {P : ZFSet.{u} → Prop} (h : ∀ a, Ctbl X a → P a) : Club X P :=
  ⟨Alg.nil, fun a ha _ => h a ha⟩

theorem Club.mono {X : ZFSet.{u}} {P Q : ZFSet.{u} → Prop} (h : Club X P)
    (k : ∀ a, Ctbl X a → P a → Q a) : Club X Q :=
  let ⟨A, hA⟩ := h; ⟨A, fun a ha c => k a ha (hA a ha c)⟩

theorem Club.and {X : ZFSet.{u}} {P Q : ZFSet.{u} → Prop} (h : Club X P) (k : Club X Q) :
    Club X fun a => P a ∧ Q a :=
  let ⟨A, hA⟩ := h; let ⟨B, hB⟩ := k
  ⟨A.join B, fun a ha c => ⟨hA a ha fun l hl y hy => c l hl y (Or.inl hy),
    hB a ha fun l hl y hy => c l hl y (Or.inr hy)⟩⟩

theorem Club.imp {X : ZFSet.{u}} {P Q R : ZFSet.{u} → Prop} (h : Club X P) (k : Club X Q)
    (m : ∀ a, Ctbl X a → P a → Q a → R a) : Club X R := (h.and k).mono fun a ha x => m a ha x.1 x.2

theorem Club.iInter {X : ZFSet.{u}} {P : ℕ → ZFSet.{u} → Prop} (h : ∀ n, Club X (P n)) :
    Club X fun a => ∀ n, P n a :=
  ⟨Alg.many fun n => (h n).choose, fun a ha c n =>
    (h n).choose_spec a ha fun l hl y hy => c l hl y (Set.mem_iUnion.2 ⟨n, hy⟩)⟩

theorem club_mem {X x : ZFSet.{u}} (hx : x ∈ X) : Club X fun a => x ∈ a :=
  ⟨⟨fun _ => {x}, fun _ => Set.countable_singleton x⟩, fun _ _ c => c [] (by simp) x rfl hx⟩

theorem Club.diag {X : ZFSet.{u}} {P : ZFSet.{u} → ZFSet.{u} → Prop} (h : ∀ x ∈ X, Club X (P x)) :
    Club X fun a => ∀ x ∈ a, P x a := by
  let A : ZFSet.{u} → Alg.{u} := fun x => if hx : x ∈ X then (h x hx).choose else Alg.nil
  refine ⟨Alg.diag A, fun a ha c x hx => ?_⟩
  have hX := ha.1 hx
  refine (h x hX).choose_spec a ha fun l hl y hy => c (x :: l) ?_ y ?_
  · intro z hz; rcases List.mem_cons.1 hz with rfl | hz
    exacts [hx, hl z hz]
  · simpa [Alg.diag, A, hX] using hy

/-- Fodor's lemma. -/
theorem Stat.press {X : ZFSet.{u}} {P : ZFSet.{u} → Prop} (h : Stat X P) (r : ZFSet.{u} → ZFSet.{u})
    (hr : ∀ a, Ctbl X a → P a → r a ∈ a) : ∃ x ∈ X, Stat X fun a => P a ∧ r a = x := by
  by_contra hn
  have : ∀ x ∈ X, Club X fun a => ¬ (P a ∧ r a = x) := fun x hx => by
    by_contra k; exact hn ⟨x, hx, k⟩
  exact h ((Club.diag this).mono fun a ha c p => c _ (hr a ha p) ⟨p, rfl⟩)

theorem Stat.and_club {X : ZFSet.{u}} {P Q : ZFSet.{u} → Prop} (h : Stat X P) (k : Club X Q) :
    Stat X fun a => P a ∧ Q a := fun n => h (n.imp k fun _ _ n q p => n ⟨p, q⟩)

theorem Stat.mono {X : ZFSet.{u}} {P Q : ZFSet.{u} → Prop} (h : Stat X P)
    (k : ∀ a, Ctbl X a → P a → Q a) : Stat X Q := fun n => h (n.mono fun a ha n p => n (k a ha p))

/-! ## Hulls -/

/-- One round of closure. -/
def Alg.round (A : Alg.{u}) (X : ZFSet.{u}) (S : Set ZFSet.{u}) : Set ZFSet.{u} :=
  S ∪ {y | y ∈ X ∧ ∃ l : List ZFSet.{u}, (∀ x ∈ l, x ∈ S) ∧ y ∈ A.out l}

def Alg.rounds (A : Alg.{u}) (X : ZFSet.{u}) (S : Set ZFSet.{u}) : ℕ → Set ZFSet.{u}
  | 0 => S
  | n + 1 => A.round X (A.rounds X S n)

/-- The hull of `S` in `X`. -/
def Alg.hull (A : Alg.{u}) (X : ZFSet.{u}) (S : Set ZFSet.{u}) : Set ZFSet.{u} := ⋃ n, A.rounds X S n

namespace Alg
variable (A : Alg.{u}) (X : ZFSet.{u})

theorem rounds_mono (S : Set ZFSet.{u}) {n m : ℕ} (h : n ≤ m) : A.rounds X S n ⊆ A.rounds X S m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact fun _ x => Or.inl (ih x)

theorem rounds_ctb {S : Set ZFSet.{u}} (hS : S.Countable) (n : ℕ) : (A.rounds X S n).Countable := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    have := ih.to_subtype
    refine ih.union ((Set.countable_iUnion fun l : List (A.rounds X S n) => A.ctb (l.map Subtype.val)).mono ?_)
    rintro y ⟨_, l, hl, hy⟩
    refine Set.mem_iUnion.2 ⟨l.attach.map fun x => ⟨x.1, hl x.1 x.2⟩, ?_⟩
    simpa using hy

theorem hull_ctb {S : Set ZFSet.{u}} (hS : S.Countable) : (A.hull X S).Countable :=
  Set.countable_iUnion (A.rounds_ctb X hS)

theorem sub_hull (S : Set ZFSet.{u}) : S ⊆ A.hull X S := fun _ x => Set.mem_iUnion.2 ⟨0, x⟩

theorem hull_sub {S : Set ZFSet.{u}} (hS : S ⊆ X) : A.hull X S ⊆ X := by
  intro y hy
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
  cases n with
  | zero => exact hS hn
  | succ n =>
    have : ∀ n, A.rounds X S n ⊆ X := fun n => by
      induction n with
      | zero => exact hS
      | succ n ih => rintro z (z1 | z1); exacts [ih z1, z1.1]
    exact this _ hn

theorem bound {S : Set ZFSet.{u}} (l : List ZFSet.{u}) (hl : ∀ x ∈ l, x ∈ A.hull X S) :
    ∃ n, ∀ x ∈ l, x ∈ A.rounds X S n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x l ih =>
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hl x (by simp))
    obtain ⟨m, hm⟩ := ih fun y hy => hl y (by simp [hy])
    refine ⟨max n m, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [A.rounds_mono X S (le_max_left _ _) hn, A.rounds_mono X S (le_max_right _ _) (hm y hy)]

theorem hull_cl {S : Set ZFSet.{u}} (l : List ZFSet.{u}) (hl : ∀ x ∈ l, x ∈ A.hull X S)
    {y} (hy : y ∈ A.out l) (hX : y ∈ X) : y ∈ A.hull X S :=
  let ⟨n, hn⟩ := A.bound X l hl; Set.mem_iUnion.2 ⟨n + 1, Or.inr ⟨hX, l, hn, hy⟩⟩

theorem rounds_le {S T : Set ZFSet.{u}} (hS : S ⊆ T)
    (hT : ∀ l : List ZFSet.{u}, (∀ x ∈ l, x ∈ T) → ∀ y ∈ A.out l, y ∈ X → y ∈ T) (n : ℕ) :
    A.rounds X S n ⊆ T := by
  induction n with
  | zero => exact hS
  | succ n ih => rintro y (h | ⟨hX, l, hl, hy⟩); exacts [ih h, hT l (fun x hx => ih (hl x hx)) y hy hX]

/-- Hulls are finitary. -/
theorem rounds_fin {S : Set ZFSet.{u}} (n : ℕ) : ∀ y ∈ A.rounds X S n,
    ∃ l : List ZFSet.{u}, (∀ x ∈ l, x ∈ S) ∧ y ∈ A.hull X {x | x ∈ l} := by
  induction n with
  | zero => exact fun y hy => ⟨[y], fun x hx => (List.mem_singleton.1 hx) ▸ (hy : y ∈ S), A.sub_hull X _ (by simp)⟩
  | succ n ih =>
    rintro y (h | ⟨hX, l, hl, hy⟩)
    · exact ih y h
    have key : ∀ l : List ZFSet.{u}, (∀ x ∈ l, x ∈ A.rounds X S n) →
        ∃ k : List ZFSet.{u}, (∀ x ∈ k, x ∈ S) ∧ ∀ x ∈ l, x ∈ A.hull X {x | x ∈ k} := by
      intro l
      induction l with
      | nil => exact fun _ => ⟨[], by simp, by simp⟩
      | cons x l ih' =>
        intro hl
        obtain ⟨k1, a1, b1⟩ := ih x (hl x (by simp))
        obtain ⟨k2, a2, b2⟩ := ih' fun z hz => hl z (by simp [hz])
        have mono : ∀ k : List ZFSet.{u}, (∀ z ∈ k, z ∈ k1 ++ k2) →
            A.hull X {x | x ∈ k} ⊆ A.hull X {x | x ∈ k1 ++ k2} := fun k hk z hz => by
          obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hz
          exact A.rounds_le X (fun w hw => A.sub_hull X _ (hk w hw))
            (fun l hl y hy hX => A.hull_cl X l hl hy hX) m hm
        refine ⟨k1 ++ k2, fun z hz => (List.mem_append.1 hz).elim (a1 z) (a2 z), fun z hz => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz
        exacts [mono k1 (fun w hw => List.mem_append_left _ hw) b1,
          mono k2 (fun w hw => List.mem_append_right _ hw) (b2 z hz)]
    obtain ⟨k, a, b⟩ := key l hl
    exact ⟨k, a, A.hull_cl X l b hy hX⟩

/-- The hull as a set. -/
def hset (S : Set ZFSet.{u}) : ZFSet.{u} := ZFSet.sep (· ∈ A.hull X S) X

theorem mem_hset {S : Set ZFSet.{u}} {y} : y ∈ A.hset X S ↔ y ∈ X ∧ y ∈ A.hull X S := ZFSet.mem_sep

theorem hset_ctb {S : Set ZFSet.{u}} (hS : S.Countable) : Ctbl X (A.hset X S) :=
  ⟨ZFSet.sep_subset, (A.hull_ctb X hS).mono fun _ h => ((A.mem_hset X).1 h).2⟩

theorem hset_cl (S : Set ZFSet.{u}) : A.Cl X (A.hset X S) := fun l hl _ hy hX =>
  (A.mem_hset X).2 ⟨hX, A.hull_cl X l (fun x hx => ((A.mem_hset X).1 (hl x hx)).2) hy hX⟩

end Alg

theorem Club.exists {X : ZFSet.{u}} {P : ZFSet.{u} → Prop} (h : Club X P) : ∃ a, Ctbl X a ∧ P a :=
  let ⟨A, hA⟩ := h; ⟨_, A.hset_ctb X Set.countable_empty, hA _ (A.hset_ctb X Set.countable_empty) (A.hset_cl X _)⟩

theorem Club.not_neg {X : ZFSet.{u}} {P : ZFSet.{u} → Prop} (h : Club X P) : Stat X P :=
  fun n => let ⟨_, _, p, q⟩ := (h.and n).exists; q p

theorem Stat.exists {X : ZFSet.{u}} {P : ZFSet.{u} → Prop} (h : Stat X P) : ∃ a, Ctbl X a ∧ P a := by
  by_contra n; exact h (Club.of_all fun a ha p => n ⟨a, ha, p⟩)

theorem Ctbl.inter {Y a : ZFSet.{u}} (h : Ctbl Y a) (X : ZFSet.{u}) : Ctbl X (a ∩ X) :=
  ⟨fun _ m => (ZFSet.mem_inter.1 m).2, h.2.mono fun _ m => (ZFSet.mem_inter.1 m).1⟩

theorem inter_self' {X a : ZFSet.{u}} (h : a ⊆ X) : a ∩ X = a :=
  ZFSet.ext fun _ => ⟨fun m => (ZFSet.mem_inter.1 m).1, fun m => ZFSet.mem_inter.2 ⟨m, h m⟩⟩

/-- Lifting a club to a larger support. -/
theorem Club.lift {X Y : ZFSet.{u}} {P : ZFSet.{u} → Prop} (hXY : X ⊆ Y) (h : Club X P) :
    Club Y fun a => P (a ∩ X) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A, fun a ha c => hA _ (ha.inter X) fun l hl y hy hX => ZFSet.mem_inter.2 ⟨?_, hX⟩⟩
  exact c l (fun x hx => (ZFSet.mem_inter.1 (hl x hx)).1) y hy (hXY hX)

/-- Projecting a club to a smaller support. -/
theorem Club.proj {X Y : ZFSet.{u}} {P : ZFSet.{u} → Prop} (hXY : X ⊆ Y)
    (h : Club Y fun a => P (a ∩ X)) : Club X P := by
  obtain ⟨A, hA⟩ := h
  refine ⟨⟨fun l => A.hull Y {x | x ∈ l}, fun l => A.hull_ctb Y l.finite_toSet.countable⟩,
    fun a ha c => ?_⟩
  have sub : (a : Set ZFSet.{u}) ⊆ Y := fun _ m => hXY (ha.1 m)
  have e : A.hset Y a ∩ X = a := ZFSet.ext fun y => by
    rw [ZFSet.mem_inter, A.mem_hset]
    refine ⟨fun ⟨⟨_, hy⟩, hX⟩ => ?_, fun hy => ⟨⟨sub hy, A.sub_hull Y _ hy⟩, ha.1 hy⟩⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
    obtain ⟨l, hl, k⟩ := A.rounds_fin Y n y hn
    exact c l hl y k hX
  exact e ▸ hA _ (A.hset_ctb Y ha.2) (A.hset_cl Y _)

end

end ImOdLc.Berkeley
