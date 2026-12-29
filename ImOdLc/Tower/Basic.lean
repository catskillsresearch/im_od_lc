module

public import ImOdLc.Tower.Stationary

/-!
# The stationary towers `P_<δ` and `Q_<δ`

Larson (2012), Definitions 1.5, 1.6 and Lemmas 1.3, 1.8; used throughout Poveda (2026).
-/

@[expose] public section

universe u v

open Order Cardinal

namespace ImOdLc.Tower

noncomputable section

open Forcing

/-- The two towers of Poveda, Section 2: the full tower and the countable tower. -/
inductive Kind | full | countable

/-- Admissible members of conditions. For the countable tower we use `[X]^{≤ω}` (the
`P_{ω₁}(X)` convention of the Berkeley paper); for the full tower there is no restriction. -/
def Kind.ok : Kind → ZFSet.{u} → Prop
  | .full => fun _ => True
  | .countable => fun z => z.card < ℵ₁

/-- The support `⋃ a`. -/
abbrev supp (a : ZFSet.{u}) : ZFSet.{u} := ZFSet.sUnion a

/-- The tower order (Larson 1.5). -/
def Le (a b : ZFSet.{u}) : Prop := supp b ⊆ supp a ∧ ∀ z ∈ a, z ∩ supp b ∈ b

theorem Le.refl (a : ZFSet.{u}) : Le a a :=
  ⟨fun _ h => h, fun z h => by
    rwa [show z ∩ supp a = z from ZFSet.ext fun _ =>
      ⟨fun m => (ZFSet.mem_inter.1 m).1, fun m => ZFSet.mem_inter.2 ⟨m, subset_supp h m⟩⟩]⟩

theorem inter_inter_of_sub {z X Y : ZFSet.{u}} (h : X ⊆ Y) : z ∩ Y ∩ X = z ∩ X :=
  ZFSet.ext fun _ => by simp only [ZFSet.mem_inter]; exact ⟨fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩,
    fun ⟨a, b⟩ => ⟨⟨a, h b⟩, b⟩⟩

theorem Le.trans {a b c : ZFSet.{u}} (h : Le a b) (k : Le b c) : Le a c :=
  ⟨fun _ x => h.1 (k.1 x), fun z hz => inter_inter_of_sub k.1 ▸ k.2 _ (h.2 z hz)⟩

/-- Conditions of the tower of kind `k` below `δ` (Larson 1.6). -/
def Cond (k : Kind) (δ : Ordinal.{u}) (a : ZFSet.{u}) : Prop :=
  a ∈ V δ ∧ Stationary a ∧ ∀ z ∈ a, k.ok z

/-- The tower poset. -/
def tower (k : Kind) (δ : Ordinal.{u}) : Poset.{u} where
  C := {a : Shrink.{u} ↥(V δ : ZFSet.{u}) // Cond k δ ((equivShrink _).symm a).1}
  le a b := Le ((equivShrink _).symm a.1).1 ((equivShrink _).symm b.1).1
  refl _ := Le.refl _
  trans := Le.trans

/-- The set underlying a tower condition. -/
def Cond.get {k : Kind} {δ : Ordinal.{u}} (a : (tower k δ).C) : ZFSet.{u} :=
  ((equivShrink _).symm a.1).1

/-- Package a condition. -/
def Cond.mk' {k : Kind} {δ : Ordinal.{u}} {a : ZFSet.{u}} (h : Cond k δ a) : (tower k δ).C :=
  ⟨equivShrink _ ⟨a, h.1⟩, by simpa using h⟩

@[simp] theorem Cond.get_mk' {k : Kind} {δ : Ordinal.{u}} {a : ZFSet.{u}} (h : Cond k δ a) :
    Cond.get (Cond.mk' h) = a := by simp [Cond.get, Cond.mk']

/-- Compatibility, on underlying sets. -/
def Compat (k : Kind) (δ : Ordinal.{u}) (a b : ZFSet.{u}) : Prop := ∃ c, Cond k δ c ∧ Le c a ∧ Le c b

/-- `A` is predense in the tower. -/
def Predense (k : Kind) (δ : Ordinal.{u}) (A : ZFSet.{u}) : Prop :=
  (∀ a ∈ A, Cond k δ a) ∧ ∀ c, Cond k δ c → ∃ a ∈ A, Compat k δ c a

/-- The greatest lower bound candidate (Larson 1.5; Poveda Claim 2.15.2). -/
def meet (k : Kind) (a b : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => k.ok z ∧ z ∩ supp a ∈ a ∧ z ∩ supp b ∈ b) (ZFSet.powerset (supp a ∪ supp b))

theorem mem_meet {k : Kind} {a b z : ZFSet.{u}} :
    z ∈ meet k a b ↔ z ⊆ supp a ∪ supp b ∧ k.ok z ∧ z ∩ supp a ∈ a ∧ z ∩ supp b ∈ b := by
  rw [meet, ZFSet.mem_sep, ZFSet.mem_powerset]








/-! ## Skolem terms

Every element of the hull of `A ∪ B` is the value of one of countably many terms applied to
finitely many elements of `A` and of `B`. -/

/-- Binary-branching syntax for terms over two lists of generators. Arguments are chained. -/
inductive Tm
  | L (i : ℕ) | R (i : ℕ) | nil | cons (t ts : Tm) | app (n : ℕ) (ts : Tm)

mutual
/-- Evaluate a term. -/
def Tm.ev (F : Ops.{u}) (l r : List ZFSet.{u}) : Tm → ZFSet.{u}
  | .L i => l.getD i ∅
  | .R i => r.getD i ∅
  | .app n ts => F n (ts.evs F l r)
  | _ => ∅
/-- Evaluate an argument chain. -/
def Tm.evs (F : Ops.{u}) (l r : List ZFSet.{u}) : Tm → List ZFSet.{u}
  | .cons t ts => t.ev F l r :: ts.evs F l r
  | _ => []
end

mutual
/-- The term is well formed for `a` left and `b` right generators. -/
def Tm.ok (a b : ℕ) : Tm → Prop
  | .L i => i < a
  | .R i => i < b
  | .app _ ts => ts.oks a b
  | _ => False
/-- The argument chain is well formed. -/
def Tm.oks (a b : ℕ) : Tm → Prop
  | .nil => True
  | .cons t ts => t.ok a b ∧ ts.oks a b
  | _ => False
end

/-- Shift generator indices. -/
def Tm.sh (a b : ℕ) : Tm → Tm
  | .L i => .L (a + i)
  | .R i => .R (b + i)
  | .nil => .nil
  | .cons t ts => .cons (t.sh a b) (ts.sh a b)
  | .app n ts => .app n (ts.sh a b)

/-- Code of a term. -/
def Tm.code : Tm → ℕ
  | .L i => Nat.pair 0 i
  | .R i => Nat.pair 1 i
  | .nil => Nat.pair 2 0
  | .cons t ts => Nat.pair 3 (Nat.pair t.code ts.code)
  | .app n ts => Nat.pair 4 (Nat.pair n ts.code)

theorem Tm.code_inj : Function.Injective Tm.code := by
  intro s
  induction s with
  | L => rintro (_|_|_|_|_) <;> simp [Tm.code]
  | R => rintro (_|_|_|_|_) <;> simp [Tm.code]
  | nil => rintro (_|_|_|_|_) <;> simp [Tm.code]
  | cons s ss i j => rintro (_|_|_|_|_) <;> simp [Tm.code]; exact fun a b => ⟨i a, j b⟩
  | app n ss j => rintro (_|_|_|_|_) <;> simp [Tm.code]; exact fun a b => ⟨a, j b⟩

instance : Nonempty Tm := ⟨.nil⟩

/-- Decode a term. -/
def Tm.dec (c : ℕ) : Tm := Function.invFun Tm.code c

@[simp] theorem Tm.dec_code (t : Tm) : Tm.dec t.code = t := Function.leftInverse_invFun Tm.code_inj t

namespace Tm
variable {F : Ops.{u}}

theorem spec (t : Tm) (l r : List ZFSet.{u}) :
    (t.ok l.length r.length → (∀ {T}, Cl F T → (∀ x ∈ l, x ∈ T) → (∀ x ∈ r, x ∈ T) →
        t.ev F l r ∈ T) ∧ ∀ l0 r0 l2 r2, (t.sh l0.length r0.length).ok (l0 ++ l ++ l2).length
          (r0 ++ r ++ r2).length ∧ (t.sh l0.length r0.length).ev F (l0 ++ l ++ l2) (r0 ++ r ++ r2)
            = t.ev F l r) ∧
    (t.oks l.length r.length → (∀ {T}, Cl F T → (∀ x ∈ l, x ∈ T) → (∀ x ∈ r, x ∈ T) →
        ∀ x ∈ t.evs F l r, x ∈ T) ∧ ∀ l0 r0 l2 r2, (t.sh l0.length r0.length).oks
          (l0 ++ l ++ l2).length (r0 ++ r ++ r2).length ∧
          (t.sh l0.length r0.length).evs F (l0 ++ l ++ l2) (r0 ++ r ++ r2) = t.evs F l r) := by
  have g : ∀ (l0 l l2 : List ZFSet.{u}) i, i < l.length →
      (l0 ++ l ++ l2).getD (l0.length + i) ∅ = l.getD i ∅ := fun l0 l l2 i h => by
    simp [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right,
      List.getElem?_append_left h]
  have gm : ∀ (l : List ZFSet.{u}) i, i < l.length → l.getD i ∅ ∈ l := fun l i h => by
    simp [List.getD_eq_getElem?_getD, h]
  induction t with
  | L i =>
    simp only [ok, oks, ev, sh]
    exact ⟨fun h => ⟨fun _ hl _ => hl _ (gm l i h), fun l0 r0 l2 r2 => ⟨by simp; omega,
      g l0 l l2 i h⟩⟩, False.elim⟩
  | R i =>
    simp only [ok, oks, ev, sh]
    exact ⟨fun h => ⟨fun _ _ hr => hr _ (gm r i h), fun l0 r0 l2 r2 => ⟨by simp; omega,
      g r0 r r2 i h⟩⟩, False.elim⟩
  | nil => simp [ok, oks, evs, sh]
  | cons t ts i j =>
    simp only [ok, oks, evs, sh]
    exact ⟨False.elim, fun ⟨a, b⟩ => ⟨fun hc hl hr => List.forall_mem_cons.2
      ⟨(i.1 a).1 hc hl hr, (j.2 b).1 hc hl hr⟩, fun l0 r0 l2 r2 =>
      ⟨⟨((i.1 a).2 l0 r0 l2 r2).1, ((j.2 b).2 l0 r0 l2 r2).1⟩,
        by rw [((i.1 a).2 l0 r0 l2 r2).2, ((j.2 b).2 l0 r0 l2 r2).2]⟩⟩⟩
  | app n ts j =>
    simp only [ok, oks, ev, sh]
    exact ⟨fun a => ⟨fun hc hl hr => hc n _ ((j.2 a).1 hc hl hr), fun l0 r0 l2 r2 =>
      ⟨((j.2 a).2 l0 r0 l2 r2).1, by rw [((j.2 a).2 l0 r0 l2 r2).2]⟩⟩, False.elim⟩

theorem ext {t : Tm} {l r : List ZFSet.{u}} (h : t.ok l.length r.length) (l2 r2) :
    t.ok (l ++ l2).length (r ++ r2).length ∧ t.ev F (l ++ l2) (r ++ r2) = t.ev F l r := by
  have id0 : ∀ t : Tm, t.sh 0 0 = t := by intro t; induction t <;> simp_all [sh]
  simpa [id0] using ((spec (F := F) t l r).1 h).2 [] [] l2 r2

theorem ext2 {t : Tm} {l r : List ZFSet.{u}} (h : t.oks l.length r.length) (l2 r2) :
    t.oks (l ++ l2).length (r ++ r2).length ∧ t.evs F (l ++ l2) (r ++ r2) = t.evs F l r := by
  have id0 : ∀ t : Tm, t.sh 0 0 = t := by intro t; induction t <;> simp_all [sh]
  simpa [id0] using ((spec (F := F) t l r).2 h).2 [] [] l2 r2

end Tm

/-- `x` is the value of a term on generators from `A` and `B`. -/
def Derived (F : Ops.{u}) (A B : Set ZFSet.{u}) (x : ZFSet.{u}) : Prop :=
  ∃ (t : Tm) (l r : List ZFSet.{u}), (∀ y ∈ l, y ∈ A) ∧ (∀ y ∈ r, y ∈ B) ∧
    t.ok l.length r.length ∧ t.ev F l r = x

theorem derived_of_mem_hull {F : Ops.{u}} {A B : Set ZFSet.{u}} {x : ZFSet.{u}}
    (h : x ∈ hull F (A ∪ B)) : Derived F A B x := by
  refine h {x | Derived F A B x} (fun y hy => ?_) (fun n xs hxs => ?_)
  · rcases hy with hy | hy
    · exact ⟨.L 0, [y], [], by simpa, by simp, by simp [Tm.ok], by simp [Tm.ev]⟩
    · exact ⟨.R 0, [], [y], by simp, by simpa, by simp [Tm.ok], by simp [Tm.ev]⟩
  · have key : ∃ (t : Tm) (l r : List ZFSet.{u}), (∀ y ∈ l, y ∈ A) ∧ (∀ y ∈ r, y ∈ B) ∧
        t.oks l.length r.length ∧ t.evs F l r = xs := by
      induction xs with
      | nil => exact ⟨.nil, [], [], by simp, by simp, by simp [Tm.oks], by simp [Tm.evs]⟩
      | cons y xs ih =>
        obtain ⟨t0, l0, r0, a0, b0, o0, e0⟩ := hxs y (by simp)
        obtain ⟨t, l, r, a, b, o, e⟩ := ih fun z hz => hxs z (by simp [hz])
        obtain ⟨o1, e1⟩ := Tm.ext (F := F) o0 l r
        obtain ⟨o2, e2⟩ := ((Tm.spec (F := F) t l r).2 o).2 l0 r0 [] []
        simp only [List.append_nil] at o2 e2
        refine ⟨.cons t0 (t.sh l0.length r0.length), l0 ++ l, r0 ++ r, ?_, ?_, ?_, ?_⟩
        · exact List.forall_mem_append.2 ⟨a0, a⟩
        · exact List.forall_mem_append.2 ⟨b0, b⟩
        · rw [Tm.oks]; exact ⟨o1, o2⟩
        · rw [Tm.evs, e1, e2, e0, e]
    obtain ⟨t, l, r, a, b, o, e⟩ := key
    exact ⟨.app n t, l, r, a, b, by rwa [Tm.ok], by rw [Tm.ev, e]⟩

theorem Derived.mem_hull {F : Ops.{u}} {A B : Set ZFSet.{u}} {x : ZFSet.{u}}
    (h : Derived F A B x) : x ∈ hull F (A ∪ B) := by
  obtain ⟨t, l, r, a, b, o, rfl⟩ := h
  exact ((Tm.spec (F := F) t l r).1 o).1 (cl_hull F _) (fun y hy => sub_hull _ _ (Or.inl (a y hy)))
    (fun y hy => sub_hull _ _ (Or.inr (b y hy)))

open Classical in
/-- Enforce that an operation lands in `X`. -/
def clamp (X d : ZFSet.{u}) (f : List ZFSet.{u} → ZFSet.{u}) (l : List ZFSet.{u}) : ZFSet.{u} :=
  if f l ∈ X then f l else d

theorem clamp_mem {X d : ZFSet.{u}} (hd : d ∈ X) (f : List ZFSet.{u} → ZFSet.{u}) (l) :
    clamp X d f l ∈ X := by unfold clamp; split_ifs <;> assumption

theorem clamp_eq {X d : ZFSet.{u}} {f : List ZFSet.{u} → ZFSet.{u}} {l} (h : f l ∈ X) :
    clamp X d f l = f l := ite_eq_left h

/-- Downward projection (Larson 1.3(1)). -/
theorem Stationary.proj {a X : ZFSet.{u}} (h : Stationary a) (hX : X ⊆ supp a) :
    StationaryIn X (ZFSet.range fun z : a => z.1 ∩ X) := by
  refine ⟨fun w hw => ?_, fun f hf => ?_⟩
  · obtain ⟨z, rfl⟩ := ZFSet.mem_range.1 hw
    exact ZFSet.mem_powerset.2 fun _ m => (ZFSet.mem_inter.1 m).2
  · obtain ⟨d, hd⟩ := nonempty_of_supp h.1
    obtain ⟨z, hz, hc⟩ := h.2.2 (clamp (supp a) d f) fun l _ => clamp_mem hd f l
    refine ⟨_, ZFSet.mem_range_self (f := fun z : a => z.1 ∩ X) ⟨z, hz⟩, fun l hl => ?_⟩
    have h1 := hf l fun x hx => (ZFSet.mem_inter.1 (hl x hx)).2
    have := hc l fun x hx => (ZFSet.mem_inter.1 (hl x hx)).1
    rw [clamp_eq (hX h1)] at this
    exact ZFSet.mem_inter.2 ⟨this, h1⟩

open Classical in
/-- The `n`-th term, with constants already in `F`, read on `X`. -/
def termsOn (F : Ops.{u}) (X d : ZFSet.{u}) : Ops.{u} := fun n l =>
  if (Tm.dec n).ok l.length 0 then clamp X d (fun l => (Tm.dec n).ev F l []) l else d

theorem opOn_termsOn (F : Ops.{u}) {X d : ZFSet.{u}} (hd : d ∈ X) (n) :
    OpOn X (termsOn F X d n) := fun l _ => by
  unfold termsOn; split_ifs; exacts [clamp_mem hd _ _, hd]

/-- If `z` is closed under all terms then the hull of `z` adds nothing new inside `X`. -/
theorem trace_le {F : Ops.{u}} {X d z : ZFSet.{u}}
    (h : ∀ n, Closed (termsOn F X d n) z) :
    ∀ x ∈ hull F (z : Set ZFSet.{u}), x ∈ X → x ∈ z := by
  intro x hx hX
  rw [← Set.union_empty (z : Set ZFSet.{u})] at hx
  obtain ⟨t, l, r', a, b, o, rfl⟩ := derived_of_mem_hull hx
  obtain rfl : r' = [] := List.eq_nil_iff_forall_not_mem.2 b
  have := h t.code l a
  unfold termsOn at this
  rwa [Tm.dec_code, ite_eq_left (show t.ok l.length 0 from o),
    clamp_eq (f := fun l => t.ev F l []) hX] at this

/-- Upward projection (Larson 1.3(2,4)): for any countable family of operations and any
stationary `a`, some point of `a` is exactly the trace of its hull on `⋃ a`. -/
theorem Stationary.lift {a : ZFSet.{u}} (h : Stationary a) (F : Ops.{u}) :
    ∃ z ∈ a, ∀ x ∈ hull F (z : Set ZFSet.{u}), x ∈ supp a → x ∈ z := by
  obtain ⟨d, hd⟩ := nonempty_of_supp h.1
  obtain ⟨z, hz, _, hc⟩ := h.2.exists_closed hd _ (opOn_termsOn F hd)
  exact ⟨z, hz, trace_le hc⟩

theorem Kind.ok_sub {k : Kind} {z w : ZFSet.{u}} (h : k.ok w) (hs : z ⊆ w) : k.ok z := by
  cases k
  · trivial
  · exact (ZFSet.card_mono hs).trans_lt h

theorem Kind.ok_hull {k : Kind} {z Y : ZFSet.{u}} (h : k.ok z) (F : Ops.{u}) :
    k.ok (reify Y (hull F z)) := by
  cases k
  · trivial
  · exact sizeLt_coe.1 ((sizeLt_hull isReg_aleph_one F (sizeLt_coe.2 h)).mono
      fun _ m => (mem_reify.1 m).2)

/-- If two conditions are compatible then their meet is stationary (Larson 1.5). -/
theorem Compat.meet_stat {k : Kind} {δ : Ordinal.{u}} {a b : ZFSet.{u}} (ha : Cond k δ a)
    (h : Compat k δ a b) : Stationary (meet k a b) ∧ supp (meet k a b) = supp a ∪ supp b := by
  obtain ⟨c, hc, ca, cb⟩ := h
  have hs : supp a ∪ supp b ⊆ supp c := fun x hx =>
    (ZFSet.mem_union.1 hx).elim (fun m => ca.1 m) (fun m => cb.1 m)
  refine StationaryIn.stat ((hc.2.1.proj hs).mono (fun w hw => ?_) fun w hw => ZFSet.sep_subset hw)
    (let ⟨x, hx⟩ := nonempty_of_supp ha.2.1.1; ⟨x, ZFSet.mem_union.2 (Or.inl hx)⟩)
  obtain ⟨z, rfl⟩ := ZFSet.mem_range.1 hw
  refine mem_meet.2 ⟨fun _ m => (ZFSet.mem_inter.1 m).2, Kind.ok_sub (hc.2.2 _ z.2)
    fun _ m => (ZFSet.mem_inter.1 m).1, ?_, ?_⟩
  · rw [inter_inter_of_sub fun _ m => ZFSet.mem_union.2 (Or.inl m)]; exact ca.2 _ z.2
  · rw [inter_inter_of_sub fun _ m => ZFSet.mem_union.2 (Or.inr m)]; exact cb.2 _ z.2


end

end ImOdLc.Tower
