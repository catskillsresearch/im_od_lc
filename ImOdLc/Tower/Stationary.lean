module

public import ImOdLc.Forcing.Basic

/-!
# Generalized stationarity and the stationary towers

Following Larson, *Six lectures on the stationary tower* (2012), §1, the notion of club used
in the proof of Lemma 2.8 and Claim 2.15.2 of Poveda: closures under a finitary function.
-/

@[expose] public section

universe u v

open Order Cardinal

namespace ImOdLc.Tower

noncomputable section


open Forcing

/-- `X` is closed under the finitary function `f`. -/
def Closed (f : List ZFSet.{u} → ZFSet.{u}) (X : ZFSet.{u}) : Prop :=
  ∀ l : List ZFSet.{u}, (∀ x ∈ l, x ∈ X) → f l ∈ X

/-- `a` is stationary in `P(X)` (Larson 2012, Definition 1.1). -/
def StationaryIn (X a : ZFSet.{u}) : Prop :=
  a ⊆ ZFSet.powerset X ∧ ∀ f : List ZFSet.{u} → ZFSet.{u},
    (∀ l : List ZFSet.{u}, (∀ x ∈ l, x ∈ X) → f l ∈ X) → ∃ z ∈ a, Closed f z

/-- `a` is stationary (in `P(⋃ a)`). -/
def Stationary (a : ZFSet.{u}) : Prop :=
  (ZFSet.sUnion a) ≠ ∅ ∧ StationaryIn (ZFSet.sUnion a) a

theorem subset_supp {a z : ZFSet.{u}} (h : z ∈ a) : z ⊆ ZFSet.sUnion a :=
  fun _ hx => ZFSet.mem_sUnion.2 ⟨z, h, hx⟩

theorem nonempty_of_supp {a : ZFSet.{u}} (h : ZFSet.sUnion a ≠ ∅) : ∃ x, x ∈ ZFSet.sUnion a :=
  (ZFSet.eq_empty_or_nonempty _).resolve_left h

theorem Stationary.nonempty {a : ZFSet.{u}} (h : Stationary a) : ∃ z, z ∈ a :=
  let ⟨x, hx⟩ := nonempty_of_supp h.1; let ⟨z, hz, _⟩ := h.2.2 (fun _ => x) fun _ _ => hx; ⟨z, hz⟩

open Classical in
/-- Stationarity in `P(X)` implies stationarity. -/
theorem StationaryIn.stat {X a : ZFSet.{u}} (h : StationaryIn X a) (hX : ∃ x, x ∈ X) :
    Stationary a ∧ ZFSet.sUnion a = X := by
  have e : ZFSet.sUnion a = X := by
    apply ZFSet.ext; intro x; constructor
    · intro hx; obtain ⟨z, hz, hx⟩ := ZFSet.mem_sUnion.1 hx
      exact ZFSet.mem_powerset.1 (h.1 hz) hx
    · intro hx; obtain ⟨z, hz, hc⟩ := h.2 (fun _ => x) fun _ _ => hx
      exact ZFSet.mem_sUnion.2 ⟨z, hz, hc [] (by simp)⟩
  refine ⟨⟨fun h0 => ?_, e ▸ h⟩, e⟩
  obtain ⟨x, hx⟩ := hX; rw [← e, h0] at hx; exact ZFSet.notMem_empty x hx

/-- A finitary operation on `X`. -/
def OpOn (X : ZFSet.{u}) (f : List ZFSet.{u} → ZFSet.{u}) : Prop :=
  ∀ l : List ZFSet.{u}, (∀ x ∈ l, x ∈ X) → f l ∈ X

/-- Combine countably many operations into a single one, by length coding. -/
def combine (F : ℕ → List ZFSet.{u} → ZFSet.{u}) (d : ZFSet.{u}) : List ZFSet.{u} → ZFSet.{u}
  | [] => d
  | _ :: l => F (Nat.unpair l.length).1 (l.drop (l.length - (Nat.unpair l.length).2))

theorem opOn_combine {X d : ZFSet.{u}} (hd : d ∈ X) {F : ℕ → List ZFSet.{u} → ZFSet.{u}}
    (hF : ∀ n, OpOn X (F n)) : OpOn X (combine F d) := by
  intro l hl
  cases l with
  | nil => exact hd
  | cons _ l => exact hF _ _ fun x hx => hl x (List.mem_cons_of_mem _ (List.mem_of_mem_drop hx))

theorem closed_of_combine {F : ℕ → List ZFSet.{u} → ZFSet.{u}} {d z : ZFSet.{u}}
    (h : Closed (combine F d) z) (n : ℕ) : Closed (F n) z := by
  intro l hl
  have hd : d ∈ z := h [] (by simp)
  let k := Nat.pair n l.length
  have hk : l.length ≤ k := Nat.right_le_pair n l.length
  have := h (d :: (List.replicate (k - l.length) d ++ l)) (by
    intro x hx
    simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩ | hx
    · exact hd
    · exact hd
    · exact hl x hx)
  have e : (List.replicate (k - l.length) d ++ l).length = k := by simp; omega
  simp only [combine, e] at this
  simpa [k] using this

theorem StationaryIn.exists_closed {X a : ZFSet.{u}} (h : StationaryIn X a) {d : ZFSet.{u}}
    (hd : d ∈ X) (F : ℕ → List ZFSet.{u} → ZFSet.{u}) (hF : ∀ n, OpOn X (F n)) :
    ∃ z ∈ a, d ∈ z ∧ ∀ n, Closed (F n) z := by
  obtain ⟨z, hz, hc⟩ := h.2 _ (opOn_combine hd hF)
  exact ⟨z, hz, hc [] (by simp), closed_of_combine hc⟩

/-- Intersection of a stationary set with a club is stationary on the same support. -/
theorem StationaryIn.inter_club {X a : ZFSet.{u}} (h : StationaryIn X a) (hX : ∃ x, x ∈ X)
    {g : List ZFSet.{u} → ZFSet.{u}} (hg : OpOn X g) :
    StationaryIn X (ZFSet.sep (Closed g) a) := by
  refine ⟨fun z hz => h.1 (ZFSet.sep_subset hz), fun f hf => ?_⟩
  obtain ⟨z, hz, _, hc⟩ := h.exists_closed hX.choose_spec (fun n => if n = 0 then f else g)
    (fun n => by split_ifs <;> assumption)
  exact ⟨z, ZFSet.mem_sep.2 ⟨hz, by simpa using hc 1⟩, by simpa using hc 0⟩

theorem StationaryIn.mono {X a b : ZFSet.{u}} (h : StationaryIn X a) (hab : a ⊆ b)
    (hb : b ⊆ ZFSet.powerset X) : StationaryIn X b :=
  ⟨hb, fun f hf => let ⟨z, hz, hc⟩ := h.2 f hf; ⟨z, hab hz, hc⟩⟩

open Classical in
/-- Pressing down / normality (Larson 2012, Lemma 1.4). -/
theorem Stationary.press {a : ZFSet.{u}} (h : Stationary a) (r : ZFSet.{u} → ZFSet.{u})
    (hr : ∀ z ∈ a, r z ∈ z) : ∃ x ∈ ZFSet.sUnion a, Stationary (ZFSet.sep (fun z => r z = x) a) := by
  by_contra hno
  have bad : ∀ x ∈ ZFSet.sUnion a, ∃ g, OpOn (ZFSet.sUnion a) g ∧
      ∀ z ∈ a, r z = x → ¬ Closed g z := fun x hx => by
    by_contra hn
    refine hno ⟨x, hx, (StationaryIn.stat ⟨fun z hz => h.2.1 (ZFSet.sep_subset hz), fun g hg => ?_⟩
      ⟨x, hx⟩).1⟩
    by_contra hn2
    exact hn ⟨g, hg, fun z hz e hc => hn2 ⟨z, ZFSet.mem_sep.2 ⟨hz, e⟩, hc⟩⟩
  obtain ⟨d, hd⟩ := nonempty_of_supp h.1
  let G : ZFSet.{u} → List ZFSet.{u} → ZFSet.{u} := fun x =>
    Classical.epsilon fun g => OpOn (ZFSet.sUnion a) g ∧ ∀ z ∈ a, r z = x → ¬ Closed g z
  have hG : OpOn (ZFSet.sUnion a) fun l => match l with | [] => d | x :: l => G x l := by
    intro l hl
    cases l with
    | nil => exact hd
    | cons x l =>
      have hx := hl x (by simp)
      exact (Classical.epsilon_spec (bad x hx)).1 l fun y hy => hl y (by simp [hy])
  obtain ⟨z, hz, hc⟩ := h.2.2 _ hG
  have hx := subset_supp hz (hr z hz)
  apply (Classical.epsilon_spec (bad _ hx)).2 z hz rfl
  intro l hl
  have := hc (r z :: l) (by intro y hy; rcases List.mem_cons.1 hy with rfl | hy; exacts [hr z hz, hl y hy])
  exact this


/-! ## Size and hulls -/

/-- The class `S` of sets has fewer than `κ` elements. -/
def SizeLt (κ : Cardinal.{u}) (S : Set ZFSet.{u}) : Prop := #S < Cardinal.lift.{u + 1} κ

/-- Turn a class contained in `M` into a set. -/
def reify (M : ZFSet.{u}) (S : Set ZFSet.{u}) : ZFSet.{u} := ZFSet.sep (· ∈ S) M

theorem mem_reify {M : ZFSet.{u}} {S : Set ZFSet.{u}} {x : ZFSet.{u}} :
    x ∈ reify M S ↔ x ∈ M ∧ x ∈ S := ZFSet.mem_sep

theorem coe_reify {M : ZFSet.{u}} {S : Set ZFSet.{u}} (h : S ⊆ M) : (reify M S : Set ZFSet.{u}) = S :=
  Set.ext fun _ => ⟨fun h => (mem_reify.1 h).2, fun hx => mem_reify.2 ⟨h hx, hx⟩⟩

theorem sizeLt_coe {κ : Cardinal.{u}} {x : ZFSet.{u}} : SizeLt κ (x : Set ZFSet.{u}) ↔ x.card < κ := by
  rw [SizeLt, ← Cardinal.lift_lt.{u, u + 1} (a := x.card)]
  exact iff_of_eq (congrArg (· < _) ZFSet.cardinalMk_coe_sort)

theorem SizeLt.mono {κ : Cardinal.{u}} {S T : Set ZFSet.{u}} (h : SizeLt κ T) (hst : S ⊆ T) :
    SizeLt κ S := (Cardinal.mk_le_mk_of_subset hst).trans_lt h

/-- Uncountable regular cardinals, the admissible size bounds for hulls. -/
structure UncReg (κ : Cardinal.{u}) : Prop where
  gt : ℵ₀ < κ
  reg : κ.ord.cof = κ

theorem isReg_aleph_one : UncReg (ℵ₁ : Cardinal.{u}) :=
  ⟨Cardinal.aleph0_lt_aleph_one, (Cardinal.isRegular_aleph_one).cof_ord⟩

theorem UncReg.isRegular {κ : Cardinal.{u}} (h : UncReg κ) : κ.IsRegular := ⟨h.gt.le, h.reg.ge⟩

theorem UncReg.lift {κ : Cardinal.{u}} (h : UncReg κ) : (Cardinal.lift.{u + 1} κ : Cardinal.{u + 1}).IsRegular :=
  Cardinal.isRegular_lift_iff.2 h.isRegular

/-- Small types in the universe of classes of sets. -/
abbrev Lt' (κ : Cardinal.{u}) (α : Type (u + 1)) : Prop := #α < Cardinal.lift.{u + 1} κ

theorem lt'_image {κ : Cardinal.{u}} {α : Type (u + 1)} (h : Lt' κ α) (f : α → ZFSet.{u}) :
    SizeLt κ (Set.range f) := Cardinal.mk_range_le.trans_lt h

theorem sizeLt_iUnion {κ : Cardinal.{u}} (hk : UncReg κ) {ι : Type (u + 1)} (hι : Lt' κ ι)
    (f : ι → Set ZFSet.{u}) (hf : ∀ i, SizeLt κ (f i)) : SizeLt κ (⋃ i, f i) :=
  Cardinal.mk_iUnion_le_sum_mk.trans_lt (Cardinal.sum_lt_of_isRegular hk.lift hι hf)

theorem lt'_nat (κ : Cardinal.{u}) (hk : UncReg κ) : Lt' κ (ULift.{u + 1} ℕ) := by
  simpa using hk.gt

theorem SizeLt.union {κ : Cardinal.{u}} (hk : UncReg κ) {S T : Set ZFSet.{u}} (h : SizeLt κ S)
    (h' : SizeLt κ T) : SizeLt κ (S ∪ T) :=
  (Cardinal.mk_union_le S T).trans_lt (Cardinal.add_lt_of_lt hk.lift.aleph0_le h h')

theorem SizeLt.image {κ : Cardinal.{u}} {S : Set ZFSet.{u}} (h : SizeLt κ S)
    (f : ZFSet.{u} → ZFSet.{u}) : SizeLt κ (f '' S) := Cardinal.mk_image_le.trans_lt h

theorem lt'_prod {κ : Cardinal.{u}} (hk : UncReg κ) {α β : Type (u + 1)} (h : Lt' κ α)
    (h' : Lt' κ β) : Lt' κ (α × β) := by
  unfold Lt'; rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  exact Cardinal.mul_lt_of_lt hk.lift.aleph0_le h h'

/-- A countable family of operations. -/
abbrev Ops := ℕ → List ZFSet.{u} → ZFSet.{u}

/-- Classes closed under all operations of `F`. -/
def Cl (F : Ops.{u}) (S : Set ZFSet.{u}) : Prop := ∀ n l, (∀ x ∈ l, x ∈ S) → F n l ∈ S

/-- The hull of `S` under `F`. -/
def hull (F : Ops.{u}) (S : Set ZFSet.{u}) : Set ZFSet.{u} := {x | ∀ T, S ⊆ T → Cl F T → x ∈ T}

theorem sub_hull (F : Ops.{u}) (S : Set ZFSet.{u}) : S ⊆ hull F S := fun _ hx _ h _ => h hx

theorem cl_hull (F : Ops.{u}) (S : Set ZFSet.{u}) : Cl F (hull F S) :=
  fun n l hl T hs hc => hc n l fun x hx => hl x hx T hs hc

theorem hull_le {F : Ops.{u}} {S T : Set ZFSet.{u}} (hs : S ⊆ T) (hc : Cl F T) : hull F S ⊆ T :=
  fun _ hx => hx T hs hc

/-- One round of closing. -/
def rnd (F : Ops.{u}) (S : Set ZFSet.{u}) : Set ZFSet.{u} :=
  S ∪ Set.range fun q : ULift.{u + 1} ℕ × List S => F q.1.down (q.2.map Subtype.val)

theorem SizeLt.rnd {κ : Cardinal.{u}} (hk : UncReg κ) (F : Ops.{u}) {S : Set ZFSet.{u}}
    (h : SizeLt κ S) : SizeLt κ (rnd F S) := by
  have hl : Lt' κ (List S) := by
    by_cases hinf : ℵ₀ ≤ #S
    · have := Cardinal.infinite_iff.2 hinf
      rwa [Lt', Cardinal.mk_list_eq_mk]
    · have : Countable S := Cardinal.mk_le_aleph0_iff.1 (le_of_not_ge hinf)
      exact Cardinal.mk_le_aleph0.trans_lt (by simpa using hk.gt)
  exact h.union hk (lt'_image (lt'_prod hk (lt'_nat κ hk) hl) _)

theorem sizeLt_hull {κ : Cardinal.{u}} (hk : UncReg κ) (F : Ops.{u}) {S : Set ZFSet.{u}}
    (h : SizeLt κ S) : SizeLt κ (hull F S) := by
  let A : ℕ → Set ZFSet.{u} := fun n => (rnd F)^[n] S
  have A1 : ∀ n, A (n + 1) = rnd F (A n) := fun n => Function.iterate_succ_apply' _ _ _
  have mono : Monotone A := monotone_nat_of_le_succ fun n => by rw [A1]; exact Set.subset_union_left
  have hs : ∀ n, SizeLt κ (A n) := fun n => by
    induction n with | zero => exact h | succ n ih => rw [A1]; exact ih.rnd hk F
  refine (sizeLt_iUnion hk (lt'_nat κ hk) (fun n => A n.down) fun n => hs _).mono
    (hull_le (fun x hx => Set.mem_iUnion.2 ⟨⟨0⟩, hx⟩) fun n l hl => ?_)
  have : ∃ m, ∀ x ∈ l, x ∈ A m := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons x l ih =>
      obtain ⟨m, hm⟩ := ih fun y hy => hl y (by simp [hy])
      obtain ⟨k, hk'⟩ := Set.mem_iUnion.1 (hl x (by simp))
      exact ⟨max m k.down, List.forall_mem_cons.2 ⟨mono (le_max_right _ _) hk',
        fun y hy => mono (le_max_left _ _) (hm y hy)⟩⟩
  obtain ⟨m, hm⟩ := this
  refine Set.mem_iUnion.2 ⟨⟨m + 1⟩, ?_⟩
  show _ ∈ A (m + 1); rw [A1]
  exact Or.inr ⟨(⟨n⟩, l.attach.map fun x => ⟨x.1, hm _ x.2⟩), by simp⟩

theorem sizeLt_empty {κ : Cardinal.{u}} (hk : UncReg κ) : SizeLt κ (∅ : Set ZFSet.{u}) := by
  simp [SizeLt, (Cardinal.aleph0_pos.trans hk.gt)]

theorem sizeLt_single {κ : Cardinal.{u}} (hk : UncReg κ) (x : ZFSet.{u}) : SizeLt κ {x} := by
  simp only [SizeLt, Cardinal.mk_singleton]
  exact Cardinal.one_lt_aleph0.trans (by simpa using hk.gt)


end

end ImOdLc.Tower
