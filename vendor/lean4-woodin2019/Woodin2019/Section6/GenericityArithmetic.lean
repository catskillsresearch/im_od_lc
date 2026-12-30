module

public import Woodin2019.Basic.Cardinals
public import SetModel.Determinacy.InductiveSets
public import SetModel.Suslin.InfinitaryCodes
public import SetModel.SetTheory.Hessenberg
public import Mathlib.Algebra.Order.Ring.Canonical
public import Mathlib.Tactic.Ring

/-!
# The arithmetic of the natural numbers of a model

* `Nm V`: the type of the natural numbers of the model `V`, the elements of `ω`. It is an ordered
  commutative semiring, with the operations `addN` and `mulN`.
* `cnt X`: the number of elements of the finite set `X` of `V`.
* `cnt_union_add_cnt_inter`, `cnt_repl`, `cnt_le_cnt`, `eq_of_cnt_le`: the rules for finite cardinals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

section Add

theorem addN_assoc {a b k : V} (hk : k ∈ (omega : V)) : addN (addN a b) k = addN a (addN b k) :=
  omega_induction (P := fun k => addN (addN a b) k = addN a (addN b k)) (by prove_def)
    (by rw [addN_zero, addN_zero]) (fun k _ h => by rw [addN_succ, addN_succ, addN_succ, h]) hk

theorem addN_comm {a k : V} (ha : a ∈ (omega : V)) (hk : k ∈ (omega : V)) : addN a k = addN k a :=
  omega_induction (P := fun k => addN a k = addN k a) (by prove_def)
    (by rw [addN_zero, zero_addN ha]) (fun k _ h => by rw [addN_succ, succ_addN ha, h]) hk

/-- The product of the natural numbers `m` and `k`. -/
noncomputable def mulN (m k : V) : V := natRec ∅ (fun _ y => addN y m) k

@[defn] protected theorem DT.mulN {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => mulN (f c) (g c) := by
  unfold mulN; prove_def

theorem mulN_zero (m : V) : mulN m ∅ = ∅ := natRec_empty (by prove_def)

theorem mulN_succ {m k : V} (hk : k ∈ (omega : V)) : mulN m (succ k) = addN (mulN m k) m := by
  have h := natRec_succ (V := V) (a := ∅) (H := fun _ y => addN y m) (by prove_def) hk
  exact h

theorem mulN_mem {m k : V} (hm : m ∈ (omega : V)) (hk : k ∈ (omega : V)) :
    mulN m k ∈ (omega : V) :=
  omega_induction (P := fun k => mulN m k ∈ (omega : V)) (by prove_def)
    (by rw [mulN_zero]; exact empty_mem_omega)
    (fun k hk h => by rw [mulN_succ hk]; exact addN_mem h hm) hk

theorem zero_mulN {k : V} (hk : k ∈ (omega : V)) : mulN ∅ k = (∅ : V) :=
  omega_induction (P := fun k => mulN ∅ k = (∅ : V)) (by prove_def) (mulN_zero _)
    (fun k hk h => by rw [mulN_succ hk, h, addN_zero]) hk

theorem succ_mulN {m k : V} (hm : m ∈ (omega : V)) (hk : k ∈ (omega : V)) :
    mulN (succ m) k = addN (mulN m k) k := by
  refine omega_induction (P := fun k => mulN (succ m) k = addN (mulN m k) k) (by prove_def)
    (by rw [mulN_zero, mulN_zero, addN_zero]) (fun k hk h => ?_) hk
  rw [mulN_succ hk, mulN_succ hk, h, addN_succ, addN_succ, addN_assoc hm, addN_assoc hk,
    addN_comm hk hm]

theorem mulN_comm {m k : V} (hm : m ∈ (omega : V)) (hk : k ∈ (omega : V)) : mulN m k = mulN k m :=
  omega_induction (P := fun k => mulN m k = mulN k m) (by prove_def)
    (by rw [mulN_zero, zero_mulN hm]) (fun k hk h => by rw [mulN_succ hk, succ_mulN hk hm, h]) hk

theorem mulN_addN {a b k : V} (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V)) (hk : k ∈ (omega : V)) :
    mulN a (addN b k) = addN (mulN a b) (mulN a k) := by
  refine omega_induction (P := fun k => mulN a (addN b k) = addN (mulN a b) (mulN a k))
    (by prove_def) (by rw [addN_zero, mulN_zero, addN_zero]) (fun k hk h => ?_) hk
  rw [addN_succ, mulN_succ (addN_mem hb hk), mulN_succ hk, h, addN_assoc ha]

theorem mulN_assoc {a b k : V} (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V)) (hk : k ∈ (omega : V)) :
    mulN (mulN a b) k = mulN a (mulN b k) := by
  refine omega_induction (P := fun k => mulN (mulN a b) k = mulN a (mulN b k)) (by prove_def)
    (by rw [mulN_zero, mulN_zero, mulN_zero]) (fun k hk h => ?_) hk
  rw [mulN_succ hk, mulN_succ hk, h, mulN_addN ha (mulN_mem hb hk) hb]

theorem one_mulN {k : V} (hk : k ∈ (omega : V)) : mulN (succ ∅) k = k := by
  rw [succ_mulN empty_mem_omega hk, zero_mulN hk, zero_addN hk]

/-- A natural number `b ≥ a` is `a + c` for some `c`. -/
theorem exists_addN {a b : V} (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V)) (h : a ⊆ b) :
    ∃ c, c ∈ (omega : V) ∧ b = addN a c := by
  refine omega_induction (P := fun b => a ⊆ b → ∃ c, c ∈ (omega : V) ∧ b = addN a c) (by prove_def)
    (fun h => ⟨∅, empty_mem_omega, ?_⟩) (fun b hb ih h => ?_) hb h
  · rw [addN_zero]
    exact ext fun x => ⟨fun hx => absurd hx (notMem_empty x), h x⟩
  · have hao := isOrd_of_mem_omega ha
    have hbo := isOrd_of_mem_omega (succ_mem_omega hb)
    rcases hao.trichotomy hbo with h1 | h1 | h1
    · obtain ⟨c, hc, h2⟩ := ih fun x hx => (mem_succ.1 h1).elim (fun h3 => (isOrd_of_mem_omega hb).trans hx h3)
        fun h3 => h3 ▸ hx
      exact ⟨succ c, succ_mem_omega hc, by rw [addN_succ, ← h2]⟩
    · exact ⟨∅, empty_mem_omega, by rw [addN_zero, h1]⟩
    · exact absurd (h _ h1) (mem_irrefl _)

theorem subset_addN {a c : V} (hc : c ∈ (omega : V)) : a ⊆ addN a c :=
  omega_induction (P := fun c => a ⊆ addN a c) (by prove_def)
    (by rw [addN_zero]; exact fun _ h => h)
    (fun c _ h => by rw [addN_succ]; exact fun x hx => mem_succ.2 (.inl (h x hx))) hc

theorem addN_cancel {a b k : V} (hk : k ∈ (omega : V)) (h : addN a k = addN b k) : a = b :=
  omega_induction (P := fun k => addN a k = addN b k → a = b) (by prove_def)
    (fun h => by rwa [addN_zero, addN_zero] at h)
    (fun k _ ih h => ih (succ_inj (by rwa [addN_succ, addN_succ] at h))) hk h

end Add

section Numbers

variable (V) in
/-- The type of the natural numbers of the model `V`. -/
def Nm : Type u := {x : V // x ∈ (omega : V)}

namespace Nm

@[ext] theorem ext {a b : Nm V} (h : a.1 = b.1) : a = b := Subtype.ext h

noncomputable instance : Add (Nm V) := ⟨fun a b => ⟨addN a.1 b.1, addN_mem a.2 b.2⟩⟩
noncomputable instance : Mul (Nm V) := ⟨fun a b => ⟨mulN a.1 b.1, mulN_mem a.2 b.2⟩⟩
noncomputable instance : Zero (Nm V) := ⟨⟨∅, empty_mem_omega⟩⟩
noncomputable instance : One (Nm V) := ⟨⟨succ ∅, succ_mem_omega empty_mem_omega⟩⟩

theorem add_val (a b : Nm V) : (a + b).1 = addN a.1 b.1 := rfl
theorem mul_val (a b : Nm V) : (a * b).1 = mulN a.1 b.1 := rfl
theorem zero_val : (0 : Nm V).1 = ∅ := rfl
theorem one_val : (1 : Nm V).1 = succ ∅ := rfl

noncomputable instance : CommSemiring (Nm V) where
  add_assoc a b c := ext (addN_assoc c.2)
  zero_add a := ext (zero_addN a.2)
  add_zero a := ext (addN_zero a.1)
  add_comm a b := ext (addN_comm a.2 b.2)
  mul_assoc a b c := ext (mulN_assoc a.2 b.2 c.2)
  zero_mul a := ext (zero_mulN a.2)
  mul_zero a := ext (mulN_zero a.1)
  one_mul a := ext (one_mulN a.2)
  mul_one a := ext ((mulN_comm a.2 (succ_mem_omega empty_mem_omega)).trans (one_mulN a.2))
  mul_comm a b := ext (mulN_comm a.2 b.2)
  left_distrib a b c := ext (mulN_addN a.2 b.2 c.2)
  right_distrib a b c := ext ((mulN_comm (addN_mem a.2 b.2) c.2).trans
    ((mulN_addN c.2 a.2 b.2).trans (congrArg₂ addN (mulN_comm c.2 a.2) (mulN_comm c.2 b.2))))
  nsmul := nsmulRec
  npow := npowRec

open Classical in
noncomputable instance : LinearOrder (Nm V) where
  le a b := a.1 ⊆ b.1
  le_refl a := fun _ h => h
  le_trans a b c h h' := fun x hx => h' x (h x hx)
  le_antisymm a b h h' := ext (SetModel.ext fun x => ⟨h x, h' x⟩)
  le_total a b := by
    rcases (isOrd_of_mem_omega a.2).trichotomy (isOrd_of_mem_omega b.2) with h | h | h
    · exact .inl fun x hx => (isOrd_of_mem_omega b.2).trans hx h
    · exact .inl fun x hx => h ▸ hx
    · exact .inr fun x hx => (isOrd_of_mem_omega a.2).trans hx h
  toDecidableLE := Classical.decRel _

theorem le_iff {a b : Nm V} : a ≤ b ↔ a.1 ⊆ b.1 := Iff.rfl

theorem lt_iff {a b : Nm V} : a < b ↔ a.1 ∈ b.1 := by
  rw [lt_iff_not_ge, le_iff]
  constructor
  · intro h
    exact ((isOrd_of_mem_omega a.2).mem_or_subset (isOrd_of_mem_omega b.2)).resolve_right h
  · exact fun h h' => mem_irrefl _ (h' _ h)

theorem exists_add {a b : Nm V} (h : a ≤ b) : ∃ c, b = a + c :=
  let ⟨c, hc, h1⟩ := exists_addN a.2 b.2 h
  ⟨⟨c, hc⟩, ext h1⟩

theorem le_add (a c : Nm V) : a ≤ a + c := subset_addN c.2

theorem lt_add_one_iff {a b : Nm V} : a < b + 1 ↔ a ≤ b := by
  rw [lt_iff, le_iff, add_val, one_val, addN_succ, addN_zero, mem_succ]
  have hb := isOrd_of_mem_omega b.2
  constructor
  · rintro (h | h)
    · exact fun x hx => hb.trans hx h
    · exact fun x hx => h ▸ hx
  · intro h
    rcases (isOrd_of_mem_omega a.2).trichotomy hb with h1 | h1 | h1
    · exact .inl h1
    · exact .inr h1
    · exact absurd (h _ h1) (mem_irrefl _)

theorem mul_lt_mul_left_aux {a b c : Nm V} (ha : 0 < a) (h : b < c) : a * b < a * c := by
  obtain ⟨e, rfl⟩ : ∃ e, a = e + 1 := by
    have h1 : 0 + 1 ≤ a := not_lt.1 fun h1 => not_le.2 ha (lt_add_one_iff.1 h1)
    obtain ⟨e, he⟩ := exists_add h1
    exact ⟨e, by rw [he]; ring⟩
  obtain ⟨d, rfl⟩ : ∃ d, c = b + 1 + d := exists_add
    (not_lt.1 fun h1 => not_le.2 h (lt_add_one_iff.1 h1))
  have h1 : (e + 1) * (b + 1 + d) = (e + 1) * b + (e + (e + 1) * d) + 1 := by ring
  rw [h1, lt_add_one_iff]
  exact le_add _ _

instance : IsStrictOrderedRing (Nm V) where
  add_le_add_left a b h c := by
    obtain ⟨d, rfl⟩ := exists_add h
    rw [add_right_comm]; exact le_add _ _
  le_of_add_le_add_left a b c h := by
    obtain ⟨d, hd⟩ := exists_add h
    have h1 : c = b + d := ext (addN_cancel a.2 (congrArg Subtype.val
      (show c + a = b + d + a by rw [add_comm c, hd]; ring)))
    rw [h1]; exact le_add _ _
  zero_le_one := fun x hx => absurd hx (notMem_empty x)
  exists_pair_ne := ⟨0, 1, fun h => succ_ne_empty ∅ (congrArg Subtype.val h).symm⟩
  mul_lt_mul_of_pos_left _ ha _ _ h := mul_lt_mul_left_aux ha h
  mul_lt_mul_of_pos_right a ha b c h := by
    rw [mul_comm b, mul_comm c]; exact mul_lt_mul_left_aux ha h

theorem zero_le (a : Nm V) : 0 ≤ a := fun x hx => absurd hx (notMem_empty x)

end Nm

end Numbers

section Count

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The set `X` is finite. -/
def Fnt (X : V) : Prop := SizeLt X omega

@[defn] protected theorem DP.fnt {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => Fnt (f c) := by unfold Fnt; prove_def

theorem Fnt.subset {X Y : V} (hY : Fnt Y) (h : X ⊆ Y) : Fnt X := SmallCard.subset h hY

theorem Fnt.crd_mem {X : V} (hX : Fnt X) : crd X ∈ (omega : V) := (crd_mem_iff isCard_omega).2 hX

theorem fnt_of_mem_fins {X s : V} (hs : s ∈ fins X) : Fnt s := isCard_omega.sizeLt_iff.2
  (not_omega_leC_of_mem_fins hs)

open Classical in
/-- The number of elements of the finite set `X`. -/
noncomputable def cnt (X : V) : Nm V := if h : crd X ∈ (omega : V) then ⟨crd X, h⟩ else 0

theorem Fnt.cnt_val {X : V} (hX : Fnt X) : (cnt X).1 = crd X := by
  have h : cnt X = ⟨crd X, hX.crd_mem⟩ := dite_eq_left hX.crd_mem
  rw [h]

theorem cnt_le {X Y : V} (hY : Fnt Y) (h : X ≼ᶜ Y) : cnt X ≤ cnt Y := by
  have hX : Fnt X := .mono h hY
  rw [Nm.le_iff, hX.cnt_val, hY.cnt_val]
  refine ((isCard_crd Y).1.mem_or_subset (isCard_crd X).1).resolve_left fun h1 => ?_
  exact (isCard_crd X).2 _ h1 ((crd_leC X).trans (h.trans (leC_crd Y)))

theorem cnt_le_cnt {X Y : V} (hY : Fnt Y) (h : X ⊆ Y) : cnt X ≤ cnt Y := cnt_le hY (leC_of_subset h)

/-- Induction on finite sets. -/
theorem Fnt.induction {P : V → Prop} {X : V} (hX : Fnt X) (hP : DP fun c : Fin 1 → V => P (c 0))
    (h0 : P ∅) (hs : ∀ Y x, Fnt Y → x ∈ X → x ∉ Y → P Y → P (Y ∪ upair x x)) : P X :=
  fins_induction (X := X) h0 (fun Y x hY hx h => by
    by_cases hxY : x ∈ Y
    · have : Y ∪ upair x x = Y := ext fun z => by
        rw [mem_union, mem_upair, or_self]
        exact ⟨fun h => h.elim id fun h => h ▸ hxY, .inl⟩
      rwa [this]
    · exact hs Y x (fnt_of_mem_fins hY) hx hxY h) (mem_fins_of_sizeLt hX) hP

theorem mem_insert' {z a X : V} : z ∈ X ∪ upair a a ↔ z ∈ X ∨ z = a := by
  rw [mem_union, mem_upair, or_self]

open Classical in
theorem insert_leC_of_insert {s x y : V} (hy : y ∉ s) (hxy : y ≠ x)
    (h : s ∪ upair y y ∪ upair x x ≼ᶜ s ∪ upair y y) : s ∪ upair x x ≼ᶜ s := by
  obtain ⟨f, hf, hi⟩ := h
  have h1 : ∀ a, a ∈ s ∪ upair x x → a ∈ s ∪ upair y y ∪ upair x x := fun a ha => by
    rcases mem_insert'.1 ha with h | h
    · exact mem_insert'.2 (.inl (mem_insert'.2 (.inl h)))
    · exact mem_insert'.2 (.inr h)
  have hy' : y ∈ s ∪ upair y y ∪ upair x x := mem_insert'.2 (.inl (mem_insert'.2 (.inr rfl)))
  have hne : ∀ a, a ∈ s ∪ upair x x → a ≠ y := fun a ha h => by
    rcases mem_insert'.1 ha with h2 | h2
    · exact hy (h ▸ h2)
    · exact hxy (h.symm.trans h2)
  have hfs : ∀ a, a ∈ s ∪ upair y y ∪ upair x x → app f a ≠ y → app f a ∈ s := fun a ha h =>
    (mem_insert'.1 (hf.app_mem ha)).resolve_right h
  refine leC_of (F := fun a => if app f a = y then app f y else app f a) (fun a ha => ?_)
    fun a b ha hb h => ?_
  · split_ifs with h2
    · exact hfs y hy' fun h3 => hne a ha (hi _ _ (h1 a ha) hy' (h2.trans h3.symm))
    · exact hfs a (h1 a ha) h2
  · split_ifs at h with h2 h3 h3
    · exact hi _ _ (h1 a ha) (h1 b hb) (h2.trans h3.symm)
    · exact (hne b hb (hi _ _ hy' (h1 b hb) h).symm).elim
    · exact (hne a ha (hi _ _ (h1 a ha) hy' h)).elim
    · exact hi _ _ (h1 a ha) (h1 b hb) h

/-- A finite set does not contain a copy of itself with one more element. -/
theorem Fnt.not_insert_leC {X : V} (hX : Fnt X) (x : V) (hx : x ∉ X) : ¬ X ∪ upair x x ≼ᶜ X := by
  have h0 : ∀ x : V, x ∉ (∅ : V) → ¬ ∅ ∪ upair x x ≼ᶜ (∅ : V) := by
    rintro x - ⟨f, hf, -⟩
    exact notMem_empty (app f x) (hf.app_mem (mem_insert'.2 (.inr rfl)))
  let P : V → Prop := fun X => ∀ x, x ∉ X → ¬ X ∪ upair x x ≼ᶜ X
  have hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def
  have hs : ∀ s y, Fnt s → y ∈ X → y ∉ s → P s → P (s ∪ upair y y) :=
    fun s y _ _ hy ih x hx h => ih x (fun h => hx (mem_insert'.2 (.inl h)))
      (insert_leC_of_insert (s := s) (x := x) (y := y) hy
        (fun h => hx (mem_insert'.2 (.inr h.symm))) h)
  exact Fnt.induction (P := P) hX hP h0 hs x hx

theorem Fnt.insert {X : V} (hX : Fnt X) (x : V) : Fnt (X ∪ upair x x) :=
  fnt_of_mem_fins (X := X ∪ upair x x) (insert_mem_fins (fins_mono (fun _ hz => mem_union.2 (.inl hz))
    _ (mem_fins_of_sizeLt hX)) (mem_union.2 (.inr (mem_upair.2 (.inl rfl)))))

theorem fnt_empty : Fnt (∅ : V) := fnt_of_mem_fins (empty_mem_fins ∅)

theorem cnt_empty : cnt (∅ : V) = 0 := Nm.ext (by
  rw [fnt_empty.cnt_val, Nm.zero_val]
  exact crd_eq ⟨isOrd_empty, fun α hα => absurd hα (notMem_empty α)⟩ (.refl _) (.refl _))

open Classical in
theorem insert_leC_succ {X α : V} (x : V) (h : X ≼ᶜ α) : X ∪ upair x x ≼ᶜ succ α := by
  obtain ⟨f, hf, hi⟩ := h
  have hX : ∀ a, a ∈ X ∪ upair x x → a ≠ x → a ∈ X := fun a ha h =>
    (mem_insert'.1 ha).resolve_right h
  refine leC_of (F := fun a => if a = x then α else app f a) (fun a ha => ?_) fun a b ha hb h => ?_
  · split_ifs with h2
    · exact mem_succ.2 (.inr rfl)
    · exact mem_succ.2 (.inl (hf.app_mem (hX a ha h2)))
  · split_ifs at h with h2 h3 h3
    · exact h2.trans h3.symm
    · exact absurd (hf.app_mem (hX b hb h3)) (h ▸ mem_irrefl α)
    · exact absurd (hf.app_mem (hX a ha h2)) (h.symm ▸ mem_irrefl α)
    · exact hi _ _ (hX a ha h2) (hX b hb h3) h

theorem cnt_insert {X x : V} (hX : Fnt X) (hx : x ∉ X) : cnt (X ∪ upair x x) = cnt X + 1 := by
  refine le_antisymm ?_ ?_
  · rw [Nm.le_iff, (hX.insert x).cnt_val, Nm.add_val, hX.cnt_val, Nm.one_val, addN_succ, addN_zero]
    exact lst_subset (isCard_crd X).1.succ (insert_leC_succ x (leC_crd X)) (by prove_def)
  · refine not_lt.1 fun h => hX.not_insert_leC x hx ?_
    rw [Nm.lt_add_one_iff, Nm.le_iff, (hX.insert x).cnt_val, hX.cnt_val] at h
    exact (leC_crd _).trans ((leC_of_subset h).trans (crd_leC X))

theorem cnt_union_add_cnt_inter {A B : V} (hA : Fnt A) (hB : Fnt B) :
    cnt (A ∪ B) + cnt (A ∩ B) = cnt A + cnt B := by
  have hU : ∀ B, Fnt B → Fnt (A ∪ B) := fun B hB => fnt_of_mem_fins (X := A ∪ B)
    (union_mem_fins (fins_mono (fun _ h => mem_union.2 (.inl h)) _ (mem_fins_of_sizeLt hA))
      (fins_mono (fun _ h => mem_union.2 (.inr h)) _ (mem_fins_of_sizeLt hB)))
  have hI : ∀ B, Fnt (A ∩ B) := fun B => hA.subset fun x hx => (mem_inter.1 hx).1
  have h : ∀ B, Fnt B → (cnt (A ∪ B) + cnt (A ∩ B) = cnt A + cnt B ↔
      addN (crd (A ∪ B)) (crd (A ∩ B)) = addN (crd A) (crd B)) := fun B hB => by
    rw [← (hU B hB).cnt_val, ← (hI B).cnt_val, ← hA.cnt_val, ← hB.cnt_val, ← Nm.add_val, ← Nm.add_val]
    exact ⟨congrArg Subtype.val, Nm.ext⟩
  refine (h B hB).2 (hB.induction (P := fun B => addN (crd (A ∪ B)) (crd (A ∩ B)) =
    addN (crd A) (crd B)) (by prove_def) ((h ∅ fnt_empty).1 ?_) fun Y x hY _ hxY ih =>
      (h _ (hY.insert x)).1 ?_)
  · have h1 : A ∪ ∅ = A := ext fun x => by
      rw [mem_union]; exact ⟨fun h => h.elim id fun h => absurd h (notMem_empty x), .inl⟩
    have h2 : A ∩ ∅ = ∅ := ext fun x => by
      rw [mem_inter]; exact ⟨fun h => h.2, fun h => absurd h (notMem_empty x)⟩
    rw [h1, h2]
  · have ih := (h Y hY).2 ih
    rw [cnt_insert hY hxY]
    by_cases hxA : x ∈ A
    · have h1 : A ∪ (Y ∪ upair x x) = A ∪ Y := ext fun z => by
        rw [mem_union, mem_insert', mem_union]
        exact ⟨fun h => h.elim .inl fun h => h.elim .inr fun h => .inl (h ▸ hxA),
          fun h => h.imp id .inl⟩
      have h2 : A ∩ (Y ∪ upair x x) = (A ∩ Y) ∪ upair x x := ext fun z => by
        rw [mem_inter, mem_insert', mem_insert', mem_inter]
        exact ⟨fun h => h.2.imp (fun h' => ⟨h.1, h'⟩) id,
          fun h => h.elim (fun h => ⟨h.1, .inl h.2⟩) fun h => ⟨h ▸ hxA, .inr h⟩⟩
      rw [h1, h2, cnt_insert (hI Y) fun h => hxY (mem_inter.1 h).2, ← add_assoc, ih, add_assoc]
    · have h1 : A ∪ (Y ∪ upair x x) = (A ∪ Y) ∪ upair x x := ext fun z => by
        rw [mem_union, mem_insert', mem_insert', mem_union, or_assoc]
      have h2 : A ∩ (Y ∪ upair x x) = A ∩ Y := ext fun z => by
        rw [mem_inter, mem_insert', mem_inter]
        exact ⟨fun h => ⟨h.1, h.2.resolve_right fun h' => hxA (h' ▸ h.1)⟩, fun h => ⟨h.1, .inl h.2⟩⟩
      rw [h1, h2, cnt_insert (hU Y hY) fun h => (mem_union.1 h).elim hxA hxY, add_right_comm, ih,
        add_assoc]

theorem cnt_repl {A : V} {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) (hA : Fnt A)
    (hinj : ∀ a b, a ∈ A → b ∈ A → F a = F b → a = b) : cnt (repl A F) = cnt A := by
  have h1 : repl A F ≼ᶜ A := repl_leC A hF
  exact le_antisymm (cnt_le hA h1) (cnt_le (.mono h1 hA) (leC_of (F := F)
    (fun a ha => mem_repl_of_mem ha hF) hinj hF))

theorem eq_of_cnt_le {A B : V} (hB : Fnt B) (h : A ⊆ B) (hc : cnt B ≤ cnt A) : A = B := by
  refine ext fun x => ⟨h x, fun hx => by_contra fun hxA => ?_⟩
  have h1 := cnt_insert (hB.subset h) hxA
  have h2 : cnt (A ∪ upair x x) ≤ cnt B := cnt_le_cnt hB fun z hz => by
    rcases mem_union.1 hz with h3 | h3
    · exact h z h3
    · rw [mem_upair, or_self] at h3; exact h3 ▸ hx
  rw [h1] at h2
  exact not_le.2 (Nm.lt_add_one_iff.2 le_rfl) (h2.trans hc)

end Count

end Woodin2019
