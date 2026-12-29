module

public import ImOdLc.MeasurableDefinability

/-!
# Internal definability of the definable power set

The definable subsets of a set are characterized by closing a collection of sets of assignments
under Boolean operations and existential quantification.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc

/-- A natural number as a von Neumann set. -/
noncomputable def natSet (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet

@[simp] theorem natSet_zero : (natSet 0 : ZFSet.{u}) = ∅ := by
  simp [natSet]

theorem natSet_succ (n : ℕ) : (natSet (n + 1) : ZFSet.{u}) = insert (natSet n) (natSet n) := by
  simp [natSet]

theorem natSet_injective : Function.Injective (natSet : ℕ → ZFSet.{u}) := by
  intro n m h
  exact Nat.cast_injective (R := Ordinal.{u}) (Ordinal.toZFSet_injective h)

@[simp] theorem natSet_inj {n m : ℕ} : (natSet n : ZFSet.{u}) = natSet m ↔ n = m :=
  natSet_injective.eq_iff

@[simp] theorem natSet_mem_omega (n : ℕ) : (natSet n : ZFSet.{u}) ∈ ZFSet.omega := by
  rw [← toZFSet_omega0, natSet, toZFSet_mem_iff]
  exact Ordinal.natCast_lt_omega0 n

theorem mem_omega_iff {x : ZFSet.{u}} : x ∈ ZFSet.omega ↔ ∃ n : ℕ, x = natSet n := by
  constructor
  · intro hx
    rw [← toZFSet_omega0] at hx
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hα
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact natSet_mem_omega n

/-- All assignments of elements of M to natural-number variables. -/
noncomputable def assignments (M : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.funs ZFSet.omega M

/-- Encode a sequence as an assignment. -/
noncomputable def encodeSeq (f : ℕ → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (fun n : ULift.{u} ℕ => ZFSet.pair (natSet n.down) (f n.down))

@[simp] theorem graphMem_encodeSeq {f : ℕ → ZFSet.{u}} {i : ℕ} {x : ZFSet.{u}} :
    GraphMem (encodeSeq f) (natSet i) x ↔ f i = x := by
  rw [GraphMem, encodeSeq, ZFSet.mem_range]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 hn
    rw [← natSet_inj.1 h1]
    exact h2
  · rintro rfl
    exact ⟨⟨i⟩, rfl⟩

theorem encodeSeq_mem {M : ZFSet.{u}} {f : ℕ → ZFSet.{u}} (hf : ∀ n, f n ∈ M) :
    encodeSeq f ∈ assignments M := by
  rw [assignments, ZFSet.mem_funs]
  constructor
  · intro p hp
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.1 hp
    exact ZFSet.pair_mem_prod.2 ⟨natSet_mem_omega _, hf _⟩
  · intro z hz
    obtain ⟨n, rfl⟩ := mem_omega_iff.1 hz
    exact ⟨f n, graphMem_encodeSeq.2 rfl, fun y hy => (graphMem_encodeSeq.1 hy).symm⟩

/-- Decode an assignment at a natural number. -/
noncomputable def seqValue (s : ZFSet.{u}) (n : ℕ) : ZFSet.{u} :=
  funcValue s (natSet n)

@[simp] theorem seqValue_encodeSeq (f : ℕ → ZFSet.{u}) {M : ZFSet.{u}}
    (hf : ∀ n, f n ∈ M) (n : ℕ) : seqValue (encodeSeq f) n = f n :=
  funcValue_eq (ZFSet.mem_funs.1 (encodeSeq_mem hf)) (graphMem_encodeSeq.2 rfl)

theorem seqValue_mem {M s : ZFSet.{u}} (hs : s ∈ assignments M) (n : ℕ) :
    seqValue s n ∈ M :=
  funcValue_mem (ZFSet.mem_funs.1 hs) (natSet_mem_omega n)

theorem graphMem_seqValue {M s : ZFSet.{u}} (hs : s ∈ assignments M) (n : ℕ) :
    GraphMem s (natSet n) (seqValue s n) :=
  funcValue_graph (ZFSet.mem_funs.1 hs) (natSet_mem_omega n)

theorem graphMem_iff_seqValue {M s x : ZFSet.{u}} (hs : s ∈ assignments M) (n : ℕ) :
    GraphMem s (natSet n) x ↔ seqValue s n = x := by
  constructor
  · exact funcValue_eq (ZFSet.mem_funs.1 hs)
  · rintro rfl
    exact graphMem_seqValue hs n

theorem encodeSeq_seqValue {M s : ZFSet.{u}} (hs : s ∈ assignments M) :
    encodeSeq (seqValue s) = s := by
  have hf := ZFSet.mem_funs.1 hs
  ext p
  constructor
  · intro hp
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.1 hp
    exact graphMem_seqValue hs n.down
  · intro hp
    obtain ⟨i, hi, x, _, rfl⟩ := ZFSet.mem_prod.1 (hf.1 hp)
    obtain ⟨n, rfl⟩ := mem_omega_iff.1 hi
    exact graphMem_encodeSeq.2 ((graphMem_iff_seqValue hs n).1 hp)

theorem assignments_ext {M s t : ZFSet.{u}} (hs : s ∈ assignments M)
    (ht : t ∈ assignments M) (h : ∀ n, seqValue s n = seqValue t n) : s = t := by
  rw [← encodeSeq_seqValue hs, ← encodeSeq_seqValue ht]
  congr 1
  funext n
  exact h n

/-- Two assignments agree at every variable other than i. -/
def AgreeExcept (s t i : ZFSet.{u}) : Prop :=
  ∀ j ∈ ZFSet.omega, j ≠ i → ∀ x, (GraphMem s j x ↔ GraphMem t j x)

/-- Existential quantification of a set of assignments over the variable i. -/
noncomputable def quantifyAssignments (M S i : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun s => ∃ t ∈ S, AgreeExcept s t i) (assignments M)

/-- A collection of sets of assignments containing the atomic sets and closed under
complement, union, and existential quantification. -/
structure IsSatisfactionClosed (M C : ZFSet.{u}) : Prop where
  memAtom : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega,
    ZFSet.sep (fun s => ∃ x ∈ M, ∃ y ∈ M,
      GraphMem s i x ∧ GraphMem s j y ∧ x ∈ y) (assignments M) ∈ C
  eqAtom : ∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega,
    ZFSet.sep (fun s => ∃ x ∈ M, ∃ y ∈ M,
      GraphMem s i x ∧ GraphMem s j y ∧ x = y) (assignments M) ∈ C
  paramAtom : ∀ i ∈ ZFSet.omega, ∀ p ∈ M,
    ZFSet.sep (fun s => GraphMem s i p) (assignments M) ∈ C
  compl : ∀ S ∈ C, assignments M \ S ∈ C
  union : ∀ S ∈ C, ∀ T ∈ C, S ∪ T ∈ C
  existsVar : ∀ S ∈ C, ∀ i ∈ ZFSet.omega, quantifyAssignments M S i ∈ C

/-- The smallest collection containing the atomic sets of assignments and closed under
the logical operations. -/
noncomputable def satisfactionSets (M : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun S => ∀ C, IsSatisfactionClosed M C → S ∈ C)
    (ZFSet.powerset (assignments M))

theorem satisfactionSets_closed (M : ZFSet.{u}) :
    IsSatisfactionClosed M (satisfactionSets M) := by
  have hp : ∀ S, S ⊆ assignments M → (∀ C, IsSatisfactionClosed M C → S ∈ C) →
      S ∈ satisfactionSets M := by
    intro S h1 h2
    exact ZFSet.mem_sep.2 ⟨ZFSet.mem_powerset.2 h1, h2⟩
  constructor
  · intro i hi j hj
    exact hp _ ZFSet.sep_subset (fun C hC => hC.memAtom i hi j hj)
  · intro i hi j hj
    exact hp _ ZFSet.sep_subset (fun C hC => hC.eqAtom i hi j hj)
  · intro i hi p hp'
    exact hp _ ZFSet.sep_subset (fun C hC => hC.paramAtom i hi p hp')
  · intro S hS
    apply hp
    · intro x hx
      exact (ZFSet.mem_sdiff.1 hx).1
    · intro C hC
      exact hC.compl S ((ZFSet.mem_sep.1 hS).2 C hC)
  · intro S hS T hT
    apply hp
    · intro x hx
      rcases ZFSet.mem_union.1 hx with h | h
      · exact ZFSet.mem_powerset.1 (ZFSet.mem_sep.1 hS).1 h
      · exact ZFSet.mem_powerset.1 (ZFSet.mem_sep.1 hT).1 h
    · intro C hC
      exact hC.union _ ((ZFSet.mem_sep.1 hS).2 C hC) _ ((ZFSet.mem_sep.1 hT).2 C hC)
  · intro S hS i hi
    exact hp _ ZFSet.sep_subset
      (fun C hC => hC.existsVar _ ((ZFSet.mem_sep.1 hS).2 C hC) i hi)

theorem subset_of_mem_satisfactionSets {M S : ZFSet.{u}} (h : S ∈ satisfactionSets M) :
    S ⊆ assignments M :=
  ZFSet.mem_powerset.1 (ZFSet.mem_sep.1 h).1

theorem satisfactionSets_minimal {M C S : ZFSet.{u}} (hC : IsSatisfactionClosed M C)
    (hS : S ∈ satisfactionSets M) : S ∈ C :=
  (ZFSet.mem_sep.1 hS).2 C hC

theorem agreeExcept_iff {M s t : ZFSet.{u}} (hs : s ∈ assignments M)
    (ht : t ∈ assignments M) (i : ℕ) :
    AgreeExcept s t (natSet i) ↔ ∀ n, n ≠ i → seqValue s n = seqValue t n := by
  constructor
  · intro h n hn
    have hne : (natSet n : ZFSet.{u}) ≠ natSet i := fun e => hn (natSet_inj.1 e)
    exact ((graphMem_iff_seqValue ht n).1
      ((h _ (natSet_mem_omega n) hne _).1 (graphMem_seqValue hs n))).symm
  · intro h j hj hji x
    obtain ⟨n, rfl⟩ := mem_omega_iff.1 hj
    have hn : n ≠ i := fun e => hji (by rw [e])
    rw [graphMem_iff_seqValue hs, graphMem_iff_seqValue ht, h n hn]

/-- Update one position of a sequence. -/
def updateSeq {A : Type*} (f : ℕ → A) (i : ℕ) (x : A) : ℕ → A :=
  fun n => if n = i then x else f n

theorem term_eq_var {α : Type v} (t : setLanguage.Term α) : ∃ a, t = Term.var a := by
  cases t with
  | var a => exact ⟨a, rfl⟩
  | func f ts => exact Empty.elim f

/-- Every first-order formula determines a member of the generated collection of
sets of assignments. -/
theorem formula_mem_satisfactionSets (M : ZFSet.{u}) {α : Type v}
    (ρ : α → ℕ) (b : ℕ) (hρ : ∀ a, ρ a < b) :
    ∀ {l : ℕ} (φ : setLanguage.BoundedFormula α l),
      ∃ S ∈ satisfactionSets M, ∀ (s : ZFSet.{u}) (hs : s ∈ assignments M),
        (s ∈ S ↔ φ.Realize
          (fun a => (⟨seqValue s (ρ a), seqValue_mem hs _⟩ : ↥M))
          (fun j : Fin l => (⟨seqValue s (b + j.val), seqValue_mem hs _⟩ : ↥M))) := by
  have hC := satisfactionSets_closed M
  intro l φ
  induction φ with
  | @falsum l =>
    let A := ZFSet.sep (fun s => ∃ x ∈ M, ∃ y ∈ M,
      GraphMem s (natSet 0) x ∧ GraphMem s (natSet 0) y ∧ x = y) (assignments M)
    have hA : A ∈ satisfactionSets M :=
      hC.eqAtom _ (natSet_mem_omega 0) _ (natSet_mem_omega 0)
    have hB := hC.compl _ (hC.union _ hA _ (hC.compl _ hA))
    refine ⟨_, hB, ?_⟩
    intro s hs
    simp only [BoundedFormula.Realize, iff_false]
    intro h
    have h1 := (ZFSet.mem_sdiff.1 h).2
    apply h1
    by_cases hsa : s ∈ A
    · exact ZFSet.mem_union.2 (Or.inl hsa)
    · exact ZFSet.mem_union.2 (Or.inr (ZFSet.mem_sdiff.2 ⟨hs, hsa⟩))
  | @equal l t₁ t₂ =>
    obtain ⟨a₁, rfl⟩ := term_eq_var t₁
    obtain ⟨a₂, rfl⟩ := term_eq_var t₂
    let idx : α ⊕ Fin l → ℕ := Sum.elim ρ (fun j => b + j.val)
    refine ⟨_, hC.eqAtom _ (natSet_mem_omega (idx a₁)) _ (natSet_mem_omega (idx a₂)), ?_⟩
    intro s hs
    simp only [ZFSet.mem_sep, hs, true_and, BoundedFormula.Realize, Term.realize_var]
    have hv : ∀ a : α ⊕ Fin l,
        (Sum.elim (fun a => (⟨seqValue s (ρ a), seqValue_mem hs _⟩ : ↥M))
          (fun j : Fin l => (⟨seqValue s (b + j.val), seqValue_mem hs _⟩ : ↥M)) a).1 =
          seqValue s (idx a) := by
      intro a
      cases a <;> rfl
    constructor
    · rintro ⟨x, _, y, _, hx, hy, rfl⟩
      apply Subtype.ext
      rw [hv, hv]
      exact ((graphMem_iff_seqValue hs _).1 hx).trans
        ((graphMem_iff_seqValue hs _).1 hy).symm
    · intro h
      refine ⟨_, seqValue_mem hs (idx a₁), _, seqValue_mem hs (idx a₂),
        graphMem_seqValue hs _, graphMem_seqValue hs _, ?_⟩
      rw [← hv, ← hv, h]
  | @rel l n R ts =>
    cases R with
    | mem =>
      obtain ⟨a₁, h₁⟩ := term_eq_var (ts 0)
      obtain ⟨a₂, h₂⟩ := term_eq_var (ts 1)
      let idx : α ⊕ Fin l → ℕ := Sum.elim ρ (fun j => b + j.val)
      refine ⟨_, hC.memAtom _ (natSet_mem_omega (idx a₁)) _ (natSet_mem_omega (idx a₂)), ?_⟩
      intro s hs
      simp only [ZFSet.mem_sep, hs, true_and, BoundedFormula.Realize]
      have hv : ∀ a : α ⊕ Fin l,
          (Sum.elim (fun a => (⟨seqValue s (ρ a), seqValue_mem hs _⟩ : ↥M))
            (fun j : Fin l => (⟨seqValue s (b + j.val), seqValue_mem hs _⟩ : ↥M)) a).1 =
            seqValue s (idx a) := by
        intro a
        cases a <;> rfl
      change _ ↔ ((ts 0).realize
        (Sum.elim (fun a => (⟨seqValue s (ρ a), seqValue_mem hs _⟩ : ↥M))
          (fun j : Fin l => (⟨seqValue s (b + j.val), seqValue_mem hs _⟩ : ↥M)))).1 ∈
      ((ts 1).realize
        (Sum.elim (fun a => (⟨seqValue s (ρ a), seqValue_mem hs _⟩ : ↥M))
          (fun j : Fin l => (⟨seqValue s (b + j.val), seqValue_mem hs _⟩ : ↥M)))).1
      rw [h₁, h₂]
      simp only [Term.realize_var, hv]
      constructor
      · rintro ⟨x, _, y, _, hx, hy, hxy⟩
        rwa [(graphMem_iff_seqValue hs _).1 hx, (graphMem_iff_seqValue hs _).1 hy]
      · intro h
        exact ⟨_, seqValue_mem hs _, _, seqValue_mem hs _,
          graphMem_seqValue hs _, graphMem_seqValue hs _, h⟩
  | @imp l φ ψ ihφ ihψ =>
    obtain ⟨S, hS, hsS⟩ := ihφ
    obtain ⟨T, hT, hsT⟩ := ihψ
    refine ⟨_, hC.union _ (hC.compl _ hS) _ hT, ?_⟩
    intro s hs
    simp only [ZFSet.mem_union, ZFSet.mem_sdiff, hs, true_and, BoundedFormula.Realize,
      hsS s hs, hsT s hs]
    tauto
  | @all l φ ih =>
    obtain ⟨S, hS, hsS⟩ := ih
    refine ⟨_, hC.compl _ (hC.existsVar _ (hC.compl _ hS) _ (natSet_mem_omega (b + l))), ?_⟩
    intro s hs
    simp only [ZFSet.mem_sdiff, hs, true_and, BoundedFormula.Realize,
      quantifyAssignments, ZFSet.mem_sep]
    constructor
    · intro h x
      let t := encodeSeq (updateSeq (seqValue s) (b + l) x.1)
      have htval : ∀ n, updateSeq (seqValue s) (b + l) x.1 n ∈ M := by
        intro n
        unfold updateSeq
        split_ifs
        · exact x.2
        · exact seqValue_mem hs n
      have ht : t ∈ assignments M := encodeSeq_mem htval
      have htv : ∀ n, seqValue t n = updateSeq (seqValue s) (b + l) x.1 n :=
        seqValue_encodeSeq (f := updateSeq (seqValue s) (b + l) x.1) htval
      have htS : t ∈ S := by
        by_contra hn
        apply h
        refine ⟨t, ⟨ht, hn⟩, (agreeExcept_iff hs ht _).2 ?_⟩
        intro n hn'
        rw [htv]
        simp [updateSeq, hn']
      have hr := (hsS t ht).1 htS
      have e1 :
          (fun a => (⟨seqValue t (ρ a), seqValue_mem ht _⟩ : ↥M)) =
          (fun a => (⟨seqValue s (ρ a), seqValue_mem hs _⟩ : ↥M)) := by
        funext a
        apply Subtype.ext
        change seqValue t (ρ a) = seqValue s (ρ a)
        rw [htv]
        have : ρ a ≠ b + l := by have := hρ a; omega
        simp [updateSeq, this]
      have e2 :
          (fun j : Fin (l + 1) => (⟨seqValue t (b + j.val), seqValue_mem ht _⟩ : ↥M)) =
          Fin.snoc (fun j : Fin l => (⟨seqValue s (b + j.val), seqValue_mem hs _⟩ : ↥M)) x := by
        funext j
        apply Subtype.ext
        change seqValue t (b + j.val) = _
        rw [htv]
        refine Fin.lastCases ?_ (fun k => ?_) j
        · simp [updateSeq]
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc, updateSeq]
          have : b + k.val ≠ b + l := by have := k.isLt; omega
          exact ite_eq_right this
      rwa [e1, e2] at hr
    · intro h
      rintro ⟨t, ⟨ht, htS⟩, hag⟩
      apply htS
      apply (hsS t ht).2
      have hagree := (agreeExcept_iff hs ht _).1 hag
      have hx := h ⟨seqValue t (b + l), seqValue_mem ht _⟩
      have e1 :
          (fun a => (⟨seqValue t (ρ a), seqValue_mem ht _⟩ : ↥M)) =
          (fun a => (⟨seqValue s (ρ a), seqValue_mem hs _⟩ : ↥M)) := by
        funext a
        apply Subtype.ext
        exact (hagree _ (by have := hρ a; omega)).symm
      have e2 :
          (fun j : Fin (l + 1) => (⟨seqValue t (b + j.val), seqValue_mem ht _⟩ : ↥M)) =
          Fin.snoc (fun j : Fin l => (⟨seqValue s (b + j.val), seqValue_mem hs _⟩ : ↥M))
            ⟨seqValue t (b + l), seqValue_mem ht _⟩ := by
        funext j
        apply Subtype.ext
        refine Fin.lastCases ?_ (fun k => ?_) j
        · simp
        · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
          exact (hagree _ (by have := k.isLt; omega)).symm
      rwa [e1, e2]

/-- A set of assignments represented by a formula with parameters from M. -/
def Represented (M S : ZFSet.{u}) : Prop :=
  S ⊆ assignments M ∧
    ∃ φ : SetFormula (ℕ ⊕ ↥M), ∀ (s : ZFSet.{u}) (hs : s ∈ assignments M),
      s ∈ S ↔ φ.Realize
        (Sum.elim (fun n => (⟨seqValue s n, seqValue_mem hs n⟩ : ↥M)) id)

/-- The collection of all represented sets of assignments. -/
noncomputable def representedSets (M : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (Represented M) (ZFSet.powerset (assignments M))

theorem mem_representedSets {M S : ZFSet.{u}} :
    S ∈ representedSets M ↔ Represented M S := by
  rw [representedSets, ZFSet.mem_sep, ZFSet.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem representedSets_closed (M : ZFSet.{u}) :
    IsSatisfactionClosed M (representedSets M) := by
  constructor
  · intro i hi j hj
    obtain ⟨i, rfl⟩ := mem_omega_iff.1 hi
    obtain ⟨j, rfl⟩ := mem_omega_iff.1 hj
    rw [mem_representedSets]
    refine ⟨ZFSet.sep_subset, memFormula (Sum.inl i) (Sum.inl j), ?_⟩
    intro s hs
    rw [ZFSet.mem_sep, realize_memFormula]
    change _ ↔ seqValue s i ∈ seqValue s j
    constructor
    · rintro ⟨_, x, _, y, _, hx, hy, hxy⟩
      rwa [(graphMem_iff_seqValue hs i).1 hx, (graphMem_iff_seqValue hs j).1 hy]
    · intro h
      exact ⟨hs, _, seqValue_mem hs i, _, seqValue_mem hs j,
        graphMem_seqValue hs i, graphMem_seqValue hs j, h⟩
  · intro i hi j hj
    obtain ⟨i, rfl⟩ := mem_omega_iff.1 hi
    obtain ⟨j, rfl⟩ := mem_omega_iff.1 hj
    rw [mem_representedSets]
    refine ⟨ZFSet.sep_subset, eqFormula (Sum.inl i) (Sum.inl j), ?_⟩
    intro s hs
    rw [ZFSet.mem_sep, realize_eqFormula]
    change _ ↔ (⟨seqValue s i, seqValue_mem hs i⟩ : ↥M) =
      ⟨seqValue s j, seqValue_mem hs j⟩
    constructor
    · rintro ⟨_, x, _, y, _, hx, hy, hxy⟩
      apply Subtype.ext
      exact ((graphMem_iff_seqValue hs i).1 hx).trans
        (hxy.trans ((graphMem_iff_seqValue hs j).1 hy).symm)
    · intro h
      exact ⟨hs, _, seqValue_mem hs i, _, seqValue_mem hs j,
        graphMem_seqValue hs i, graphMem_seqValue hs j, congrArg Subtype.val h⟩
  · intro i hi p hp
    obtain ⟨i, rfl⟩ := mem_omega_iff.1 hi
    rw [mem_representedSets]
    refine ⟨ZFSet.sep_subset, eqFormula (Sum.inl i) (Sum.inr ⟨p, hp⟩), ?_⟩
    intro s hs
    rw [ZFSet.mem_sep, realize_eqFormula, graphMem_iff_seqValue hs]
    exact ⟨fun h => Subtype.ext h.2, fun h => ⟨hs, congrArg Subtype.val h⟩⟩
  · intro S hS
    rw [mem_representedSets] at hS ⊢
    obtain ⟨_, φ, hφ⟩ := hS
    refine ⟨fun x hx => (ZFSet.mem_sdiff.1 hx).1, φ.not, ?_⟩
    intro s hs
    rw [ZFSet.mem_sdiff, Formula.realize_not]
    exact ⟨fun h => (hφ s hs).not.1 h.2, fun h => ⟨hs, (hφ s hs).not.2 h⟩⟩
  · intro S hS T hT
    rw [mem_representedSets] at hS hT ⊢
    obtain ⟨hS1, φ, hφ⟩ := hS
    obtain ⟨hT1, ψ, hψ⟩ := hT
    refine ⟨?_, φ ⊔ ψ, ?_⟩
    · intro x hx
      rcases ZFSet.mem_union.1 hx with h | h
      · exact hS1 h
      · exact hT1 h
    · intro s hs
      rw [ZFSet.mem_union, Formula.realize_sup, hφ s hs, hψ s hs]
  · intro S hS i hi
    obtain ⟨i, rfl⟩ := mem_omega_iff.1 hi
    rw [mem_representedSets] at hS ⊢
    obtain ⟨hS1, φ, hφ⟩ := hS
    let r : ℕ ⊕ ↥M → (ℕ ⊕ ↥M) ⊕ Unit :=
      Sum.elim (fun n => if n = i then Sum.inr () else Sum.inl (Sum.inl n))
        (fun p => Sum.inl (Sum.inr p))
    refine ⟨ZFSet.sep_subset, exFormula (φ.relabel r), ?_⟩
    intro s hs
    rw [quantifyAssignments, ZFSet.mem_sep, realize_exFormula]
    simp only [hs, true_and, Formula.realize_relabel]
    constructor
    · rintro ⟨t, htS, hag⟩
      have ht := hS1 htS
      refine ⟨⟨seqValue t i, seqValue_mem ht i⟩, ?_⟩
      have he :
          (Sum.elim
            (Sum.elim (fun n => (⟨seqValue s n, seqValue_mem hs n⟩ : ↥M)) id)
            (fun _ : Unit => (⟨seqValue t i, seqValue_mem ht i⟩ : ↥M))) ∘ r =
          Sum.elim (fun n => (⟨seqValue t n, seqValue_mem ht n⟩ : ↥M)) id := by
        funext a
        cases a with
        | inl n =>
          by_cases hn : n = i
          · subst hn
            simp [r]
          · simp only [r, Function.comp_apply, Sum.elim_inl, ite_eq_right hn]
            apply Subtype.ext
            exact (agreeExcept_iff hs ht i).1 hag n hn
        | inr p => rfl
      rw [he]
      exact (hφ t ht).1 htS
    · rintro ⟨x, hx⟩
      let f := updateSeq (seqValue s) i x.1
      have hf : ∀ n, f n ∈ M := by
        intro n
        dsimp [f, updateSeq]
        split_ifs
        · exact x.2
        · exact seqValue_mem hs n
      let t := encodeSeq f
      have ht : t ∈ assignments M := encodeSeq_mem hf
      have htv : ∀ n, seqValue t n = f n := seqValue_encodeSeq (f := f) hf
      refine ⟨t, (hφ t ht).2 ?_, (agreeExcept_iff hs ht i).2 ?_⟩
      · have he :
            (Sum.elim
              (Sum.elim (fun n => (⟨seqValue s n, seqValue_mem hs n⟩ : ↥M)) id)
              (fun _ : Unit => x)) ∘ r =
            Sum.elim (fun n => (⟨seqValue t n, seqValue_mem ht n⟩ : ↥M)) id := by
          funext a
          cases a with
          | inl n =>
            apply Subtype.ext
            change _ = seqValue t n
            rw [htv]
            by_cases hn : n = i
            · subst hn
              simp [r, f, updateSeq]
            · simp [r, f, updateSeq, hn]
          | inr p => rfl
        rwa [← he]
      · intro n hn
        rw [htv]
        simp [f, updateSeq, hn]

theorem satisfactionSets_represented {M S : ZFSet.{u}} (h : S ∈ satisfactionSets M) :
    Represented M S :=
  mem_representedSets.1 (satisfactionSets_minimal (representedSets_closed M) h)

theorem satisfactionSets_inter {M S T : ZFSet.{u}}
    (hS : S ∈ satisfactionSets M) (hT : T ∈ satisfactionSets M) :
    S ∩ T ∈ satisfactionSets M := by
  have hC := satisfactionSets_closed M
  have h := hC.compl _ (hC.union _ (hC.compl _ hS) _ (hC.compl _ hT))
  convert h using 1
  ext s
  simp only [ZFSet.mem_inter, ZFSet.mem_sdiff, ZFSet.mem_union]
  have h1 := @subset_of_mem_satisfactionSets M S hS s
  have h2 := @subset_of_mem_satisfactionSets M T hT s
  tauto

/-- Index the distinguished variable and the parameters of a defining formula. -/
def definitionIndex {m : ℕ} : Option (Fin m) → ℕ
  | none => 0
  | some k => k.val + 1

theorem definitionIndex_lt {m : ℕ} (a : Option (Fin m)) : definitionIndex a < m + 1 := by
  cases a with
  | none => simp [definitionIndex]
  | some k => simp [definitionIndex, k.isLt]

/-- Bind the parameters of a formula to fixed elements of M. -/
theorem exists_parameter_binding (M : ZFSet.{u}) {m : ℕ}
    (φ : SetFormula (Option (Fin m))) (a : Fin m → ↥M) :
    ∃ T ∈ satisfactionSets M, ∀ (s : ZFSet.{u}) (hs : s ∈ assignments M),
      s ∈ T ↔ Satisfies M φ (assign ⟨seqValue s 0, seqValue_mem hs 0⟩ a) := by
  classical
  have hC := satisfactionSets_closed M
  obtain ⟨S, hS, hSs⟩ := formula_mem_satisfactionSets M definitionIndex (m + 1)
    definitionIndex_lt φ
  -- Add the constraints fixing every parameter.
  have hcon : ∀ k ≤ m, ∃ S' ∈ satisfactionSets M, ∀ s,
      s ∈ S' ↔ s ∈ S ∧ ∀ j : Fin m, j.val < k → seqValue s (j.val + 1) = (a j).1 := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨S, hS, fun s => by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨S', hS', hs'⟩ := ih (by omega)
      let j : Fin m := ⟨k, by omega⟩
      let P := ZFSet.sep (fun s => GraphMem s (natSet (k + 1)) (a j).1) (assignments M)
      have hP : P ∈ satisfactionSets M :=
        hC.paramAtom _ (natSet_mem_omega _) _ (a j).2
      refine ⟨S' ∩ P, satisfactionSets_inter hS' hP, ?_⟩
      intro s
      rw [ZFSet.mem_inter, hs', ZFSet.mem_sep]
      constructor
      · rintro ⟨⟨hsS, hall⟩, hsA, hp⟩
        refine ⟨hsS, ?_⟩
        intro l hl
        by_cases he : l.val = k
        · have : l = j := Fin.ext he
          subst this
          exact (graphMem_iff_seqValue hsA _).1 hp
        · exact hall l (by omega)
      · rintro ⟨hsS, hall⟩
        have hsA := subset_of_mem_satisfactionSets hS hsS
        refine ⟨⟨hsS, fun l hl => hall l (by omega)⟩, hsA, ?_⟩
        exact (graphMem_iff_seqValue hsA _).2 (hall j (by simp [j]))
  obtain ⟨S0, hS0, hS0s⟩ := hcon m le_rfl

  -- Eliminate the parameter variables by existential quantification.
  have hquant : ∀ k ≤ m, ∃ T ∈ satisfactionSets M,
      ∀ (s : ZFSet.{u}) (hs : s ∈ assignments M),
        (s ∈ T ↔
          (∀ j : Fin m, k ≤ j.val → seqValue s (j.val + 1) = (a j).1) ∧
          Satisfies M φ (assign ⟨seqValue s 0, seqValue_mem hs 0⟩ a)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨S0, hS0, ?_⟩
      intro s hs
      rw [hS0s, hSs s hs]
      have build :
          (∀ j : Fin m, seqValue s (j.val + 1) = (a j).1) →
          (fun q => (⟨seqValue s (definitionIndex q), seqValue_mem hs _⟩ : ↥M)) =
            assign ⟨seqValue s 0, seqValue_mem hs 0⟩ a := by
        intro h
        funext q
        cases q with
        | none => rfl
        | some j => exact Subtype.ext (h j)
      constructor
      · rintro ⟨hφ, hall⟩
        have hall' : ∀ j : Fin m, seqValue s (j.val + 1) = (a j).1 :=
          fun j => hall j j.isLt
        refine ⟨fun j _ => hall' j, ?_⟩
        have hd : (fun j : Fin 0 => (⟨seqValue s (m + 1 + j.val), seqValue_mem hs _⟩ : ↥M)) =
            default := Subsingleton.elim _ _
        rw [build hall', hd] at hφ
        exact hφ
      · rintro ⟨hall, hφ⟩
        have hall' : ∀ j : Fin m, seqValue s (j.val + 1) = (a j).1 :=
          fun j => hall j (Nat.zero_le _)
        refine ⟨?_, fun j _ => hall' j⟩
        have hd : (fun j : Fin 0 => (⟨seqValue s (m + 1 + j.val), seqValue_mem hs _⟩ : ↥M)) =
            default := Subsingleton.elim _ _
        rw [build hall', hd]
        exact hφ
    | succ k ih =>
      intro hk
      obtain ⟨T, hT, hTs⟩ := ih (by omega)
      refine ⟨_, hC.existsVar _ hT _ (natSet_mem_omega (k + 1)), ?_⟩
      intro s hs
      rw [quantifyAssignments, ZFSet.mem_sep]
      simp only [hs, true_and]
      constructor
      · rintro ⟨t, htT, hag⟩
        have ht := subset_of_mem_satisfactionSets hT htT
        have ha := (agreeExcept_iff hs ht _).1 hag
        obtain ⟨hpar, hφ⟩ := (hTs t ht).1 htT
        have h0 : seqValue s 0 = seqValue t 0 := ha 0 (by omega)
        constructor
        · intro j hj
          rw [ha _ (by omega)]
          exact hpar j (by omega)
        · have he : (⟨seqValue s 0, seqValue_mem hs 0⟩ : ↥M) =
              ⟨seqValue t 0, seqValue_mem ht 0⟩ := Subtype.ext h0
          rwa [he]
      · rintro ⟨hpar, hφ⟩
        let j : Fin m := ⟨k, by omega⟩
        let f := updateSeq (seqValue s) (k + 1) (a j).1
        have hf : ∀ n, f n ∈ M := by
          intro n
          dsimp [f, updateSeq]
          split_ifs
          · exact (a j).2
          · exact seqValue_mem hs n
        let t := encodeSeq f
        have ht : t ∈ assignments M := encodeSeq_mem hf
        have htv : ∀ n, seqValue t n = f n := seqValue_encodeSeq (f := f) hf
        refine ⟨t, (hTs t ht).2 ⟨?_, ?_⟩, (agreeExcept_iff hs ht _).2 ?_⟩
        · intro l hl
          rw [htv]
          by_cases he : l.val = k
          · have : l = j := Fin.ext he
            subst this
            simp [f, updateSeq, j]
          · have : l.val + 1 ≠ k + 1 := by omega
            simp only [f, updateSeq, ite_eq_right this]
            exact hpar l (by omega)
        · have he : (⟨seqValue t 0, seqValue_mem ht 0⟩ : ↥M) =
              ⟨seqValue s 0, seqValue_mem hs 0⟩ := by
            apply Subtype.ext
            change seqValue t 0 = _
            rw [htv]
            simp [f, updateSeq]
          rwa [he]
        · intro n hn
          rw [htv]
          simp [f, updateSeq, hn]
  obtain ⟨T, hT, hTs⟩ := hquant m le_rfl
  refine ⟨T, hT, ?_⟩
  intro s hs
  rw [hTs s hs]
  exact ⟨fun h => h.2, fun h => ⟨fun j hj => (not_le_of_gt j.isLt hj).elim, h⟩⟩

/-- A subset of M is definable precisely when it is obtained from a generated set of
assignments by evaluating constant assignments. -/
theorem mem_Def_iff_satisfactionSets {M y : ZFSet.{u}} :
    y ∈ Def M ↔ y ⊆ M ∧ ∃ S ∈ satisfactionSets M,
      ∀ x ∈ M, (x ∈ y ↔ encodeSeq (fun _ => x) ∈ S) := by
  classical
  constructor
  · intro hy
    obtain ⟨m, φ, a, rfl⟩ := mem_Def.1 hy
    obtain ⟨T, hT, hTs⟩ := exists_parameter_binding M φ a
    refine ⟨subset_of_mem_Def (mem_Def.2 ⟨m, φ, a, rfl⟩), T, hT, ?_⟩
    intro x hx
    have hs : encodeSeq (fun _ : ℕ => x) ∈ assignments M := encodeSeq_mem (fun _ => hx)
    rw [hTs _ hs, definableSubset_eq, ZFSet.mem_sep]
    have he : (⟨seqValue (encodeSeq (fun _ : ℕ => x)) 0, seqValue_mem hs 0⟩ : ↥M) =
        ⟨x, hx⟩ := Subtype.ext (seqValue_encodeSeq (f := fun _ : ℕ => x) (fun _ => hx) 0)
    rw [he]
    exact ⟨fun h => h.2.2, fun h => ⟨hx, hx, h⟩⟩
  · rintro ⟨hyM, S, hS, hSy⟩
    obtain ⟨_, φ, hφ⟩ := satisfactionSets_represented hS
    let F := φ.freeVarFinset
    let P : Finset ↥M := F.biUnion (fun a =>
      match a with
      | Sum.inl _ => ∅
      | Sum.inr p => {p})
    let e : ↥P ≃ Fin P.card := P.equivFin
    let r : ↥F → Option (Fin P.card) := fun a =>
      match a with
      | ⟨Sum.inl _, _⟩ => none
      | ⟨Sum.inr p, hp⟩ => some (e ⟨p, Finset.mem_biUnion.2 ⟨_, hp, by simp⟩⟩)
    -- Every parameter index refers to a parameter occurring in the formula.
    have hparam : ∀ k : Fin P.card, ∃ p : ↥M, p = (e.symm k).1 := fun k => ⟨_, rfl⟩
    let params : Fin P.card → ↥M := fun k => (e.symm k).1
    let ψ : SetFormula (Option (Fin P.card)) := φ.restrictFreeVar r
    apply mem_Def_of_formula ψ params
    intro x
    constructor
    · intro hx
      have hxM := hyM hx
      refine ⟨hxM, ?_⟩
      have hs : encodeSeq (fun _ : ℕ => x) ∈ assignments M := encodeSeq_mem (fun _ => hxM)
      have hmem := (hSy x hxM).1 hx
      have hr := (hφ _ hs).1 hmem
      change BoundedFormula.Realize ψ (assign ⟨x, hxM⟩ params) default
      rw [BoundedFormula.realize_restrictFreeVar
        (v' := Sum.elim (fun n => (⟨seqValue (encodeSeq (fun _ : ℕ => x)) n,
          seqValue_mem hs n⟩ : ↥M)) id)]
      · exact hr
      · rintro ⟨a, ha⟩
        cases a with
        | inl n =>
          apply Subtype.ext
          exact (seqValue_encodeSeq (f := fun _ : ℕ => x) (fun _ => hxM) n).symm
        | inr p =>
          simp [r, params]
    · rintro ⟨hxM, hr⟩
      have hs : encodeSeq (fun _ : ℕ => x) ∈ assignments M := encodeSeq_mem (fun _ => hxM)
      apply (hSy x hxM).2
      apply (hφ _ hs).2
      change BoundedFormula.Realize ψ (assign ⟨x, hxM⟩ params) default at hr
      rw [BoundedFormula.realize_restrictFreeVar
        (v' := Sum.elim (fun n => (⟨seqValue (encodeSeq (fun _ : ℕ => x)) n,
          seqValue_mem hs n⟩ : ↥M)) id)] at hr
      · exact hr
      · rintro ⟨a, ha⟩
        cases a with
        | inl n =>
          apply Subtype.ext
          exact (seqValue_encodeSeq (f := fun _ : ℕ => x) (fun _ => hxM) n).symm
        | inr p =>
          simp [r, params]

end ImOdLc
