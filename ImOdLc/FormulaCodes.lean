module

public import ImOdLc.AbsoluteConstructibility

/-!
# Coded formulas and their evaluation

Formulas are coded as finite straight-line programs whose instructions build sets of
assignments. Programs are themselves sets, are well-ordered lexicographically, and their
evaluation can be certified inside a transitive class.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc


/-! ## Programs as external objects -/

/-- An instruction with an opcode and two natural-number operands. -/
structure Instr where
  op : ℕ
  a : ℕ
  b : ℕ
deriving DecidableEq

/-- Encode an instruction as a set. -/
noncomputable def Instr.enc (t : Instr) : ZFSet.{u} :=
  ZFSet.pair (natSet t.op) (ZFSet.pair (natSet t.a) (natSet t.b))

theorem Instr.enc_injective : Function.Injective (Instr.enc : Instr → ZFSet.{u}) := by
  rintro ⟨o, a, b⟩ ⟨o', a', b'⟩ h
  simp only [Instr.enc, ZFSet.pair_inj, natSet_inj] at h
  obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- c is the code of some instruction. -/
def IsInstrCode (w c : ZFSet.{u}) : Prop :=
  ∃ o ∈ w, ∃ a ∈ w, ∃ b ∈ w, ∃ r, r = ZFSet.pair a b ∧ c = ZFSet.pair o r

theorem isInstrCode_iff {c : ZFSet.{u}} : IsInstrCode ZFSet.omega c ↔ ∃ t : Instr, c = t.enc := by
  constructor
  · rintro ⟨o, ho, a, ha, b, hb, r, rfl, rfl⟩
    obtain ⟨o, rfl⟩ := mem_omega_iff.1 ho
    obtain ⟨a, rfl⟩ := mem_omega_iff.1 ha
    obtain ⟨b, rfl⟩ := mem_omega_iff.1 hb
    exact ⟨⟨o, a, b⟩, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, natSet_mem_omega _, _, natSet_mem_omega _, _, natSet_mem_omega _, _, rfl, rfl⟩

noncomputable def Instr.dec (c : ZFSet.{u}) : Instr :=
  open Classical in if h : ∃ t : Instr, c = t.enc then h.choose else ⟨4, 0, 0⟩

@[simp] theorem Instr.dec_enc (t : Instr) : Instr.dec (t.enc : ZFSet.{u}) = t := by
  have h : ∃ t' : Instr, (t.enc : ZFSet.{u}) = t'.enc := ⟨t, rfl⟩
  rw [Instr.dec, dite_eq_left h]; exact (Instr.enc_injective h.choose_spec).symm

/-- Encode a finite sequence as a set. -/
noncomputable def listEnc {X : Type*} (e : X → ZFSet.{u}) (l : List X) : ZFSet.{u} :=
  ordGraph (fun α => (l[α.card.toNat]?).elim ∅ e) l.length

theorem toNat_natCast (n : ℕ) : ((n : Ordinal.{u}).card).toNat = n := by simp

theorem graphMem_listEnc {X : Type*} {e : X → ZFSet.{u}} {l : List X} {i y : ZFSet.{u}} :
    GraphMem (listEnc e l) i y ↔ ∃ (k : ℕ) (h : k < l.length), i = natSet k ∧ y = e l[k] := by
  rw [listEnc, graphMem_ordGraph]
  constructor
  · rintro ⟨β, hβ, rfl, rfl⟩
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 (hβ.trans (Ordinal.natCast_lt_omega0 _))
    have hk : k < l.length := Nat.cast_lt.1 hβ
    exact ⟨k, hk, rfl, by simp [hk]⟩
  · rintro ⟨k, hk, rfl, rfl⟩
    exact ⟨k, Nat.cast_lt.2 hk, rfl, by simp [hk]⟩

/-! ## Evaluation -/

/-- The extension computed by one instruction, given earlier extensions. -/
noncomputable def Instr.sem (A M : ZFSet.{u}) (arg : ℕ → ZFSet.{u}) : Instr → ZFSet.{u}
  | ⟨0, a, b⟩ => ZFSet.sep (fun s => ∃ x ∈ M, ∃ y ∈ M,
      GraphMem s (natSet a) x ∧ GraphMem s (natSet b) y ∧ x ∈ y) A
  | ⟨1, a, b⟩ => ZFSet.sep (fun s => ∃ x ∈ M, ∃ y ∈ M,
      GraphMem s (natSet a) x ∧ GraphMem s (natSet b) y ∧ x = y) A
  | ⟨2, a, b⟩ => ZFSet.sep (fun s => ¬ (s ∈ arg a ∧ s ∈ arg b)) A
  | ⟨3, a, b⟩ => quantOn A (arg b) (natSet a)
  | ⟨_ + 4, _, _⟩ => ∅

theorem Instr.sem_subset {A M : ZFSet.{u}} {arg : ℕ → ZFSet.{u}} (t : Instr) :
    t.sem A M arg ⊆ A := by
  unfold Instr.sem; split
  all_goals first | exact ZFSet.sep_subset | exact ZFSet.empty_subset _

/-- The extension at position k of the evaluation of program P. -/
noncomputable def evalFn (A M P : ZFSet.{u}) (k : ℕ) (prev : ℕ → ZFSet.{u}) : ZFSet.{u} :=
  open Classical in
  if ∃ t : Instr, funcValue P (natSet k) = t.enc ∧ GraphMem P (natSet k) t.enc then
    (Instr.dec (funcValue P (natSet k))).sem A M (fun n => if n < k then prev n else ∅) else ∅

theorem evalFn_congr (A M P : ZFSet.{u}) (k : ℕ) (f g : ℕ → ZFSet.{u})
    (h : ∀ n < k, f n = g n) : evalFn A M P k f = evalFn A M P k g := by
  have : (fun n => if n < k then f n else ∅) = fun n => if n < k then g n else ∅ := by
    funext n; split_ifs with hn
    exacts [h n hn, rfl]
  unfold evalFn; rw [this]

/-- Evaluation of a program at each position. -/
noncomputable def evalAt (A M P : ZFSet.{u}) (k : ℕ) : ZFSet.{u} :=
  (Nat.lt_wfRel.wf).fix (fun k ih => evalFn A M P k (fun n => if h : n < k then ih n h else ∅)) k

theorem evalAt_eq (A M P : ZFSet.{u}) (k : ℕ) :
    evalAt A M P k = evalFn A M P k (evalAt A M P) := by
  conv_lhs => unfold evalAt; rw [WellFounded.fix_eq]
  exact evalFn_congr _ _ _ _ _ _ (fun n hn => by simp [hn]; rfl)

/-! ## Assembling programs -/

abbrev Prog := List Instr

noncomputable abbrev Prog.enc (l : Prog) : ZFSet.{u} := listEnc Instr.enc l

theorem evalAt_prog {A M : ZFSet.{u}} (r tl : Prog) (t : Instr) :
    evalAt A M (Prog.enc (r ++ t :: tl)) r.length =
      t.sem A M (fun n => if n < r.length then evalAt A M (Prog.enc (r ++ t :: tl)) n else ∅) := by
  have h : (r.length : Ordinal.{u}) < ((r ++ t :: tl).length : ℕ) := by simp
  have : funcValue (Prog.enc (r ++ t :: tl) : ZFSet.{u}) (natSet r.length) = t.enc := by
    show funcValue (funcGraph _ _) _ = _
    unfold natSet; rw [funcValue_funcGraph _ ((toZFSet_mem_iff _ _).2 h)]; simp
  rw [evalAt_eq, evalFn, this, Instr.dec_enc, ite_eq_left ⟨t, rfl, by
    rw [← this]; exact graphMem_value ((graphMem_ordGraph_at h _).2 rfl)⟩]

theorem evalFn_ind {A M P : ZFSet.{u}} {k : ℕ} {g : ℕ → ZFSet.{u}} (Q : ZFSet.{u} → Prop)
    (h0 : Q ∅) (h1 : ∀ t : Instr, Q (t.sem A M (fun n => if n < k then g n else ∅))) :
    Q (evalFn A M P k g) := by
  unfold evalFn; split_ifs
  exacts [h1 _, h0]

theorem evalAt_sub {A M P : ZFSet.{u}} {k : ℕ} : evalAt A M P k ⊆ A := by
  rw [evalAt_eq]; exact evalFn_ind (· ⊆ A) (ZFSet.empty_subset _) Instr.sem_subset

/-- Some nonempty program, appended at any position, has S as the value of its last entry. -/
def Compilable (A M S : ZFSet.{u}) : Prop :=
  ∀ r : Prog, ∃ (p : Prog) (t : Instr), ∀ tl : Prog,
    evalAt A M (Prog.enc (r ++ p ++ t :: tl)) (r ++ p).length = S

namespace Compilable
variable {A M S T : ZFSet.{u}}

theorem prim (t : Instr) (h : ∀ g, t.sem A M g = S) : Compilable A M S := fun r =>
  ⟨[], t, fun tl => by rw [evalAt_prog, h]⟩

theorem mem (a b : ℕ) : Compilable A M ((⟨0, a, b⟩ : Instr).sem A M (fun _ => ∅)) := prim ⟨0, a, b⟩ (fun _ => rfl)
theorem eq (a b : ℕ) : Compilable A M ((⟨1, a, b⟩ : Instr).sem A M (fun _ => ∅)) := prim ⟨1, a, b⟩ (fun _ => rfl)
theorem empty : Compilable A M ∅ := prim ⟨4, 0, 0⟩ (fun _ => rfl)

theorem nand (hS : Compilable A M S) (hT : Compilable A M T) :
    Compilable A M (ZFSet.sep (fun s => ¬ (s ∈ S ∧ s ∈ T)) A) := fun r => by
  obtain ⟨p, t, hp⟩ := hS r
  obtain ⟨q, u, hq⟩ := hT (r ++ p ++ [t])
  refine ⟨p ++ t :: (q ++ [u]), ⟨2, (r ++ p).length, (r ++ p ++ [t] ++ q).length⟩, fun tl => ?_⟩
  rw [evalAt_prog]
  have e1 := hp (q ++ u :: ⟨2, (r ++ p).length, (r ++ p ++ [t] ++ q).length⟩ :: tl)
  have e2 := hq (⟨2, (r ++ p).length, (r ++ p ++ [t] ++ q).length⟩ :: tl)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e1 e2 ⊢
  simp only [Instr.sem]
  rw [ite_eq_left (by simp), ite_eq_left (by simp), e1, e2]

theorem ex (i : ℕ) (hS : Compilable A M S) : Compilable A M (quantOn A S (natSet i)) := fun r => by
  obtain ⟨p, t, hp⟩ := hS r
  refine ⟨p ++ [t], ⟨3, i, (r ++ p).length⟩, fun tl => ?_⟩
  rw [evalAt_prog]
  have e1 := hp (⟨3, i, (r ++ p).length⟩ :: tl)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e1 ⊢
  simp only [Instr.sem]
  rw [ite_eq_left (by simp), e1]

theorem congr (h : Compilable A M S) (hsub : T ⊆ A) (hs : S ⊆ A)
    (e : ∀ s ∈ A, s ∈ S ↔ s ∈ T) : Compilable A M T := by
  convert h; ext s
  exact ⟨fun g => (e s (hsub g)).2 g, fun g => (e s (hs g)).1 g⟩

theorem not (h : Compilable A M S) : Compilable A M (ZFSet.sep (· ∉ S) A) :=
  (h.nand h).congr ZFSet.sep_subset ZFSet.sep_subset (by simp_all)

theorem sub (h : Compilable A M S) : S ⊆ A := by
  obtain ⟨p, t, e⟩ := h []; rw [← e List.nil]; exact evalAt_sub

end Compilable

namespace Compilable
variable {M S T : ZFSet.{u}}

/-- S represents the predicate Φ on eventually constant assignments. -/
def Rep (M : ZFSet.{u}) (Φ : (ℕ → ZFSet.{u}) → Prop) : Prop :=
  ∃ S, Compilable (finSeqs M) M S ∧ ∀ s ∈ finSeqs M, s ∈ S ↔ Φ (seqValue s)

theorem Rep.congr {Φ Ψ : (ℕ → ZFSet.{u}) → Prop} (h : Rep M Φ)
    (e : ∀ f, (∀ n, f n ∈ M) → (Φ f ↔ Ψ f)) : Rep M Ψ := by
  obtain ⟨S, c, hs⟩ := h
  exact ⟨S, c, fun s m => (hs s m).trans (e _ (seqValue_mem (finSeqs_subset M m)))⟩

theorem mem_atom {s : ZFSet.{u}} (hs : s ∈ finSeqs M) (a b : ℕ) (R : ZFSet.{u} → ZFSet.{u} → Prop) :
    (∃ x ∈ M, ∃ y ∈ M, GraphMem s (natSet a) x ∧ GraphMem s (natSet b) y ∧ R x y) ↔
      R (seqValue s a) (seqValue s b) := by
  have m := finSeqs_subset M hs
  simp only [graphMem_iff_seqValue m]
  exact ⟨fun ⟨_, _, _, _, e1, e2, r⟩ => e1 ▸ e2 ▸ r,
    fun r => ⟨_, seqValue_mem m a, _, seqValue_mem m b, rfl, rfl, r⟩⟩

theorem Rep.mem (a b : ℕ) : Rep M (fun f => f a ∈ f b) :=
  ⟨_, Compilable.mem a b, fun s hs => by
    simp only [Instr.sem, ZFSet.mem_sep, hs, true_and]; exact mem_atom hs a b (· ∈ ·)⟩

theorem Rep.eq (a b : ℕ) : Rep M (fun f => f a = f b) :=
  ⟨_, Compilable.eq a b, fun s hs => by
    simp only [Instr.sem, ZFSet.mem_sep, hs, true_and]; exact mem_atom hs a b (· = ·)⟩

theorem Rep.fals : Rep M (fun _ => False) := ⟨_, Compilable.empty, by simp⟩

theorem Rep.nand {Φ Ψ : (ℕ → ZFSet.{u}) → Prop} (h : Rep M Φ) (k : Rep M Ψ) :
    Rep M (fun f => ¬ (Φ f ∧ Ψ f)) := by
  obtain ⟨S, c, hs⟩ := h; obtain ⟨T, d, ht⟩ := k
  exact ⟨_, c.nand d, fun s m => by simp [m, hs s m, ht s m]⟩

theorem Rep.not {Φ : (ℕ → ZFSet.{u}) → Prop} (h : Rep M Φ) : Rep M (fun f => ¬ Φ f) :=
  (h.nand h).congr fun _ _ => by simp

theorem Rep.ex {Φ : (ℕ → ZFSet.{u}) → Prop} (i : ℕ) (h : Rep M Φ) :
    Rep M (fun f => ∃ x ∈ M, Φ (updateSeq f i x)) := by
  obtain ⟨S, c, hs⟩ := h
  refine ⟨_, c.ex i, fun s m => ?_⟩
  have ma := finSeqs_subset M m
  simp only [quantOn, ZFSet.mem_sep, m, true_and]
  constructor
  · rintro ⟨t, htS, hag⟩
    by_cases ht : t ∈ finSeqs M
    · refine ⟨seqValue t i, seqValue_mem (finSeqs_subset M ht) i, ?_⟩
      have e : updateSeq (seqValue s) i (seqValue t i) = seqValue t := by
        funext n; unfold updateSeq; split_ifs with hn
        · rw [hn]
        · exact (agreeExcept_iff ma (finSeqs_subset M ht) i).1 hag n hn
      rw [e]; exact (hs t ht).1 htS
    · exact absurd (c.sub htS) ht
  · rintro ⟨x, hx, hf⟩
    obtain ⟨t, ht, hv, hag⟩ := exists_update m hx i
    refine ⟨t, (hs t ht).2 ?_, hag⟩
    have e : updateSeq (seqValue s) i x = seqValue t := by
      funext n; unfold updateSeq; split_ifs with hn
      · rw [hn, hv]
      · exact (agreeExcept_iff ma (finSeqs_subset M ht) i).1 hag n hn
    rwa [← e]

end Compilable

/-- Index of a free or bound variable. -/
def varIdx {m l : ℕ} : Option (Fin m) ⊕ Fin l → ℕ :=
  Sum.elim definitionIndex (fun j => m + 1 + j.val)

/-- Satisfaction of a formula on a sequence of values. -/
def SeqSat (M : ZFSet.{u}) {m l : ℕ} (φ : setLanguage.BoundedFormula (Option (Fin m)) l)
    (f : ℕ → ZFSet.{u}) : Prop :=
  ∃ hf : ∀ n, f n ∈ M, φ.Realize
    (fun a => (⟨f (definitionIndex a), hf _⟩ : ↥M))
    (fun j : Fin l => (⟨f (m + 1 + j.val), hf _⟩ : ↥M))

theorem varIdx_val {M : ZFSet.{u}} {m l : ℕ} {f : ℕ → ZFSet.{u}} (hf : ∀ n, f n ∈ M)
    (a : Option (Fin m) ⊕ Fin l) :
    (Sum.elim (fun a => (⟨f (definitionIndex a), hf _⟩ : ↥M))
      (fun j : Fin l => (⟨f (m + 1 + j.val), hf _⟩ : ↥M)) a).1 = f (varIdx a) := by
  rcases a with _ | _ <;> rfl

open Compilable in
/-- Every formula is compiled to a program. -/
theorem rep_of_formula (M : ZFSet.{u}) {m : ℕ} : ∀ {l : ℕ}
    (φ : setLanguage.BoundedFormula (Option (Fin m)) l), Rep M (SeqSat M φ)
  | _, .falsum => Rep.fals.congr fun _ _ => ⟨False.elim, fun ⟨_, h⟩ => h⟩
  | _, .equal t₁ t₂ => by
    obtain ⟨a₁, rfl⟩ := term_eq_var t₁
    obtain ⟨a₂, rfl⟩ := term_eq_var t₂
    refine (Rep.eq (varIdx a₁) (varIdx a₂)).congr fun f hf => ?_
    rw [← varIdx_val hf, ← varIdx_val hf]
    exact ⟨fun h => ⟨hf, Subtype.ext h⟩, fun ⟨_, h⟩ => congrArg Subtype.val h⟩
  | l, .rel .mem ts => by
    obtain ⟨a₁, h₁⟩ := term_eq_var (ts 0)
    obtain ⟨a₂, h₂⟩ := term_eq_var (ts 1)
    refine (Rep.mem (varIdx a₁) (varIdx a₂)).congr fun f hf => ?_
    let env := Sum.elim (fun (a : Option (Fin m)) => (⟨f (definitionIndex a), hf _⟩ : ↥M))
        (fun j : Fin l => (⟨f (m + 1 + j.val), hf _⟩ : ↥M))
    have key : ((ts 0).realize env).1 ∈ ((ts 1).realize env).1 ↔
        f (varIdx a₁) ∈ f (varIdx a₂) := by
      rw [h₁, h₂, ← varIdx_val hf, ← varIdx_val hf]; rfl
    exact ⟨fun h => ⟨hf, key.2 h⟩, fun ⟨_, h⟩ => key.1 h⟩
  | _, .imp φ ψ => ((rep_of_formula M ψ).not.nand (rep_of_formula M φ)).congr fun f hf => by
    unfold SeqSat
    exact ⟨fun h => ⟨hf, fun g => Classical.byContradiction fun n =>
        h ⟨fun ⟨_, k⟩ => n k, hf, g⟩⟩,
      fun ⟨_, h⟩ ⟨n, _, g⟩ => n ⟨hf, h g⟩⟩
  | _, .all (n := l) φ => ((rep_of_formula M φ).not.ex (m + 1 + l)).not.congr fun f hf => by
    have hu : ∀ x ∈ M, ∀ n, updateSeq f (m + 1 + l) x n ∈ M := fun x hx n => by
      unfold updateSeq; split_ifs
      exacts [hx, hf n]
    have key : ∀ x (hx : x ∈ M), SeqSat M φ (updateSeq f (m + 1 + l) x) ↔
        φ.Realize (fun a => (⟨f (definitionIndex a), hf _⟩ : ↥M))
          (Fin.snoc (fun j : Fin l => (⟨f (m + 1 + j.val), hf _⟩ : ↥M)) ⟨x, hx⟩) := by
      intro x hx
      have e1 : (fun (a : Option (Fin m)) => (⟨updateSeq f (m + 1 + l) x (definitionIndex a), hu x hx _⟩ : ↥M)) =
          fun a => ⟨f (definitionIndex a), hf _⟩ := by
        funext a; apply Subtype.ext
        exact ite_eq_right (by have := definitionIndex_lt (m := m) a; omega)
      have e2 : (fun j : Fin (l + 1) => (⟨updateSeq f (m + 1 + l) x (m + 1 + j.val),
          hu x hx _⟩ : ↥M)) =
          Fin.snoc (fun j : Fin l => (⟨f (m + 1 + j.val), hf _⟩ : ↥M)) ⟨x, hx⟩ := by
        funext j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · apply Subtype.ext; simp [updateSeq]
        · apply Subtype.ext; rw [Fin.snoc_castSucc]
          exact ite_eq_right (by simp; omega)
      unfold SeqSat
      exact ⟨fun ⟨_, h⟩ => by rwa [e1, e2] at h, fun h => ⟨hu x hx, by rwa [e1, e2]⟩⟩
    constructor
    · intro h; refine ⟨hf, fun x => (key x.1 x.2).1 ?_⟩
      exact Classical.byContradiction fun n => h ⟨x.1, x.2, n⟩
    · rintro ⟨_, h⟩ ⟨x, hx, n⟩
      exact n ((key x hx).2 (h ⟨x, hx⟩))

/-! ## Binding parameters -/

/-- The assignment s puts x at position z, agrees with q at the other positions of d, and
puts x everywhere else. -/
def Fits (w z d q x s : ZFSet.{u}) : Prop :=
  ∀ i ∈ w, (i ∈ d ∧ ¬ i = z ∧ ∀ y, GraphMem q i y → GraphMem s i y) ∨
    (¬ (i ∈ d ∧ ¬ i = z) ∧ GraphMem s i x)

/-- The subset of M defined by the extension S with parameters q on domain d. -/
noncomputable def project (M d q S : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun x => ∃ s ∈ S, Fits ZFSet.omega ∅ d q x s) M

/-- Parameter sequence filling positions 1, …, m. -/
noncomputable def paramSeq {m : ℕ} {M : ZFSet.{u}} (a : Fin m → ↥M) (x0 : ZFSet.{u}) : ZFSet.{u} :=
  funcGraph (natSet (m + 1)) (fun i =>
    if h : 1 ≤ i.rank.card.toNat ∧ i.rank.card.toNat ≤ m then
      (a ⟨i.rank.card.toNat - 1, by omega⟩).1 else x0)

@[simp] theorem natSet_toNat (n : ℕ) : (natSet n : ZFSet.{u}).rank.card.toNat = n := by
  simp [natSet]

theorem natSet_mem {m n : ℕ} : (natSet m : ZFSet.{u}) ∈ natSet n ↔ m < n := by
  rw [natSet, natSet, toZFSet_mem_iff, Nat.cast_lt]

theorem mem_natSet {n : ℕ} {i : ZFSet.{u}} (h : i ∈ natSet n) : ∃ k < n, i = natSet k := by
  obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 h
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 (hβ.trans (Ordinal.natCast_lt_omega0 _))
  exact ⟨k, Nat.cast_lt.1 hβ, rfl⟩

theorem graphMem_paramSeq {m : ℕ} {M x0 : ZFSet.{u}} {a : Fin m → ↥M} (k : Fin m)
    (y : ZFSet.{u}) : GraphMem (paramSeq a x0) (natSet (k.val + 1)) y ↔ (a k).1 = y := by
  rw [paramSeq, graphMem_funcGraph, natSet_mem]
  simp [k.isLt]

/-- A compilable extension is computed by a nonempty program. -/
theorem Compilable.realize {A M S : ZFSet.{u}} (h : Compilable A M S) :
    ∃ (P : Prog) (k : ℕ), P.length = k + 1 ∧ evalAt A M P.enc k = S := by
  obtain ⟨p, t, e⟩ := h []
  refine ⟨[] ++ p ++ [t], ([] ++ p : Prog).length, by simp, e []⟩



/-- q assigns an element of M to each position of its domain. -/
def IsParams (M d q : ZFSet.{u}) : Prop := d ∈ ZFSet.omega ∧ ZFSet.IsFunc d M q

noncomputable def fitSeq (d q x : ZFSet.{u}) (i : ℕ) : ZFSet.{u} :=
  open Classical in if (natSet i : ZFSet.{u}) ∈ d ∧ i ≠ 0 then funcValue q (natSet i) else x

theorem fitSeq_mem {M d q x : ZFSet.{u}} (hq : IsParams M d q) (hx : x ∈ M) (i : ℕ) :
    fitSeq d q x i ∈ M := by
  unfold fitSeq; split_ifs with h
  exacts [funcValue_mem hq.2 h.1, hx]

theorem natSet_ne_zero {i : ℕ} : ¬ (natSet i : ZFSet.{u}) = ∅ ↔ i ≠ 0 := by
  rw [← natSet_zero, ne_eq, natSet_inj]

theorem fits_iff {M d q x s : ZFSet.{u}} (hq : IsParams M d q) (hs : s ∈ assignments M) :
    Fits ZFSet.omega ∅ d q x s ↔ seqValue s = fitSeq d q x := by
  have nz : ∀ i : ℕ, ((natSet i : ZFSet.{u}) ∈ d ∧ ¬ (natSet i : ZFSet.{u}) = ∅) ↔
      ((natSet i : ZFSet.{u}) ∈ d ∧ i ≠ 0) := fun i => and_congr_right fun _ => natSet_ne_zero
  have one : ∀ i : ℕ, (((natSet i : ZFSet.{u}) ∈ d ∧ ¬ (natSet i : ZFSet.{u}) = ∅ ∧
      ∀ y, GraphMem q (natSet i) y → GraphMem s (natSet i) y) ∨
      (¬ ((natSet i : ZFSet.{u}) ∈ d ∧ ¬ (natSet i : ZFSet.{u}) = ∅) ∧ GraphMem s (natSet i) x)) ↔
      seqValue s i = fitSeq d q x i := by
    intro i
    simp only [nz, graphMem_iff_seqValue hs]
    unfold fitSeq; split_ifs with h
    · exact ⟨fun g => g.elim (fun g => g.2.2 _ (funcValue_graph hq.2 h.1)) (fun g => (g.1 h).elim),
        fun g => Or.inl ⟨h.1, natSet_ne_zero.2 h.2, fun y hy => g.trans (funcValue_eq hq.2 hy)⟩⟩
    · exact ⟨fun g => g.elim (fun g => (h ⟨g.1, natSet_ne_zero.1 g.2.1⟩).elim) And.right, fun g => Or.inr ⟨h, g⟩⟩
  rw [funext_iff]
  refine ⟨fun H i => (one i).1 (H _ (natSet_mem_omega i)), fun H i hi => ?_⟩
  obtain ⟨i, rfl⟩ := mem_omega_iff.1 hi
  exact (one i).2 (H i)

theorem fitSeq_fin {M d q x : ZFSet.{u}} (hq : IsParams M d q) (hx : x ∈ M) :
    encodeSeq (fitSeq d q x) ∈ finSeqs M := by
  obtain ⟨n, rfl⟩ := mem_omega_iff.1 hq.1
  have gen : ∀ k, encodeSeq (fun i => if i < k then fitSeq (natSet n) q x i else x) ∈ finSeqs M := by
    intro k
    induction k with
    | zero => simpa using constSeq_mem hx
    | succ k ih =>
      apply finSeqs_update (i := k) ih
      · exact encodeSeq_mem fun i => by split_ifs; exacts [fitSeq_mem hq hx i, hx]
      · refine (agreeExcept_iff (finSeqs_subset M ih) (encodeSeq_mem (M := M)
          fun i => by split_ifs; exacts [fitSeq_mem hq hx i, hx]) k).2 fun j hj => ?_
        rw [seqValue_encodeSeq (M := M) _ (fun i => by split_ifs; exacts [fitSeq_mem hq hx i, hx]),
          seqValue_encodeSeq (M := M) _ (fun i => by split_ifs; exacts [fitSeq_mem hq hx i, hx])]
        have : (j < k) ↔ j < k + 1 := by omega
        simp [this]
  convert gen n using 2
  funext i; split_ifs with h
  · rfl
  · simp [fitSeq, natSet_mem, h]

theorem mem_project {M d q S x : ZFSet.{u}} (hq : IsParams M d q) (hS : S ⊆ finSeqs M) :
    x ∈ project M d q S ↔ x ∈ M ∧ encodeSeq (fitSeq d q x) ∈ S := by
  rw [project, ZFSet.mem_sep]
  refine and_congr_right fun hx => ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨s, hs, f⟩
    have ha := finSeqs_subset M (hS hs)
    rwa [← (fits_iff hq ha).1 f, encodeSeq_seqValue ha]
  · exact (fits_iff hq (encodeSeq_mem (fitSeq_mem hq hx))).2
      (funext (seqValue_encodeSeq _ (fitSeq_mem hq hx)))

theorem paramSeq_fit {m : ℕ} {M x0 x : ZFSet.{u}} {a : Fin m → ↥M} (k : Fin m) :
    fitSeq (natSet (m + 1)) (paramSeq a x0) x (k.val + 1) = (a k).1 := by
  have g := (graphMem_paramSeq (x0 := x0) (a := a) k _).2 rfl
  rw [fitSeq, ite_eq_left ⟨natSet_mem.2 (by omega), by omega⟩]
  exact ((graphMem_paramSeq k _).1 (graphMem_value g)).symm

theorem paramSeq_isParams {m : ℕ} {M x0 : ZFSet.{u}} (a : Fin m → ↥M) (h0 : x0 ∈ M) :
    IsParams M (natSet (m + 1)) (paramSeq a x0) :=
  ⟨natSet_mem_omega _, funcGraph_isFunc fun _ _ => by split_ifs; exacts [(a _).2, h0]⟩

/-- Every defined subset arises from a program and a parameter sequence. -/
theorem exists_code {M : ZFSet.{u}} {m : ℕ} (φ : SetFormula (Option (Fin m)))
    (a : Fin m → ↥M) {x0 : ZFSet.{u}} (h0 : x0 ∈ M) :
    ∃ (P : Prog) (k : ℕ), P.length = k + 1 ∧
      project M (natSet (m + 1)) (paramSeq a x0) (evalAt (finSeqs M) M P.enc k) =
        definableSubset M φ a := by
  obtain ⟨S, c, hS⟩ := rep_of_formula M φ
  obtain ⟨P, k, hP, e⟩ := c.realize
  refine ⟨P, k, hP, ZFSet.ext fun x => ?_⟩
  have hq := paramSeq_isParams a h0
  rw [e, mem_project hq c.sub, definableSubset_eq, ZFSet.mem_sep]
  refine and_congr_right fun hx => ?_
  set f := fitSeq (natSet (m + 1)) (paramSeq a x0) x with hfe
  have hf : ∀ n, f n ∈ M := fitSeq_mem hq hx
  have e0 : seqValue (encodeSeq f) = f := funext (seqValue_encodeSeq f hf)
  have e1 : (fun b => (⟨f (definitionIndex b), hf _⟩ : ↥M)) = assign ⟨x, hx⟩ a := by
    funext b; apply Subtype.ext
    rcases b with _ | j
    · simp [f, fitSeq, definitionIndex]
    · exact paramSeq_fit j
  have e2 : (fun j : Fin 0 => (⟨f (m + 1 + j.val), hf _⟩ : ↥M)) = default :=
    Subsingleton.elim _ _
  rw [hS _ (fitSeq_fin hq hx), e0]
  exact ⟨fun ⟨_, h⟩ => ⟨hx, by rw [e1, e2] at h; exact h⟩, fun ⟨_, h⟩ => ⟨hf, by rw [e1, e2]; exact h⟩⟩

/-! ## Outputs of programs lie in Def -/

/-- S is the restriction of some satisfaction set. -/
def Lifted (M S : ZFSet.{u}) : Prop := ∃ S' ∈ satisfactionSets M, S' ∩ finSeqs M = S

theorem lifted_empty (M : ZFSet.{u}) : Lifted M ∅ := by
  have c := satisfactionSets_closed M
  have h := c.eqAtom _ (natSet_mem_omega 0) _ (natSet_mem_omega 0)
  refine ⟨_, satisfactionSets_inter h (c.compl _ h), ZFSet.ext fun s => ?_⟩
  simp only [ZFSet.mem_inter, ZFSet.mem_sdiff, ZFSet.notMem_empty, iff_false]; tauto

theorem lifted_nand {M S T : ZFSet.{u}} (h1 : Lifted M S) (h2 : Lifted M T) :
    Lifted M (ZFSet.sep (fun s => ¬ (s ∈ S ∧ s ∈ T)) (finSeqs M)) := by
  obtain ⟨S, hS, rfl⟩ := h1; obtain ⟨T, hT, rfl⟩ := h2
  refine ⟨_, (satisfactionSets_closed M).compl _ (satisfactionSets_inter hS hT),
    ZFSet.ext fun s => ?_⟩
  simp only [ZFSet.mem_inter, ZFSet.mem_sdiff, ZFSet.mem_sep]
  have := fun h => @finSeqs_subset M s h; tauto

theorem lifted_ex {M S : ZFSet.{u}} (h : Lifted M S) (i : ℕ) :
    Lifted M (quantOn (finSeqs M) S (natSet i)) := by
  obtain ⟨S, hS, rfl⟩ := h
  exact ⟨_, (satisfactionSets_closed M).existsVar _ hS _ (natSet_mem_omega _),
    quant_restrict hS (natSet_mem_omega _)⟩

theorem lifted_sem {M : ZFSet.{u}} {g : ℕ → ZFSet.{u}} (hg : ∀ n, Lifted M (g n)) (t : Instr) :
    Lifted M (t.sem (finSeqs M) M g) := by
  have c := satisfactionSets_closed M
  obtain ⟨op, a, b⟩ := t
  rcases op with _ | _ | _ | _ | op
  · exact ⟨_, c.memAtom _ (natSet_mem_omega a) _ (natSet_mem_omega b), sep_restrict M _⟩
  · exact ⟨_, c.eqAtom _ (natSet_mem_omega a) _ (natSet_mem_omega b), sep_restrict M _⟩
  · exact lifted_nand (hg a) (hg b)
  · exact lifted_ex (hg b) a
  · exact lifted_empty M

theorem lifted_eval (M P : ZFSet.{u}) (k : ℕ) : Lifted M (evalAt (finSeqs M) M P k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [evalAt_eq]
    refine evalFn_ind (Lifted M) (lifted_empty M) (lifted_sem (fun n => ?_))
    split_ifs with h
    exacts [ih n h, lifted_empty M]

/-- Fix position i of the assignments in T to the value p. -/
theorem fix_position {M T p : ZFSet.{u}} (hT : T ∈ satisfactionSets M) (hp : p ∈ M) (i : ℕ) :
    ∃ U ∈ satisfactionSets M, ∀ s ∈ assignments M,
      s ∈ U ↔ encodeSeq (updateSeq (seqValue s) i p) ∈ T := by
  have c := satisfactionSets_closed M
  refine ⟨_, c.existsVar _ (satisfactionSets_inter hT (c.paramAtom _ (natSet_mem_omega i) p hp)) _
    (natSet_mem_omega i), fun s hs => ?_⟩
  have hu := updateSeq_mem hs hp i
  have hv : ∀ n, seqValue (encodeSeq (updateSeq (seqValue s) i p)) n =
      updateSeq (seqValue s) i p n := seqValue_encodeSeq _ hu
  have ht := encodeSeq_mem hu
  rw [quantifyAssignments, ZFSet.mem_sep, and_iff_right hs]
  constructor
  · rintro ⟨t, htm, hag⟩
    obtain ⟨h1, h2⟩ := ZFSet.mem_inter.1 htm
    obtain ⟨hta, h2⟩ := ZFSet.mem_sep.1 h2
    convert h1
    refine assignments_ext ht hta fun n => ?_
    rw [hv]; unfold updateSeq; split_ifs with hn
    · subst hn; exact ((graphMem_iff_seqValue hta _).1 h2).symm
    · exact (agreeExcept_iff hs hta i).1 hag n hn
  · intro h
    exact ⟨_, ZFSet.mem_inter.2 ⟨h, ZFSet.mem_sep.2 ⟨ht, (graphMem_iff_seqValue ht i).2
      (by rw [hv]; simp [updateSeq])⟩⟩, (agreeExcept_iff hs ht i).2 fun n hn => by
        rw [hv]; simp [updateSeq, hn]⟩

theorem project_mem_Def {M d q S : ZFSet.{u}} (hq : IsParams M d q) (hS : Lifted M S) :
    project M d q S ∈ Def M := by
  obtain ⟨n, rfl⟩ := mem_omega_iff.1 hq.1
  obtain ⟨T, hT, rfl⟩ := hS
  let g : ℕ → (ℕ → ZFSet.{u}) → ℕ → ZFSet.{u} := fun k f i =>
    if i < k ∧ i ≠ 0 then funcValue q (natSet i) else f i
  have main : ∀ k ≤ n, ∃ U ∈ satisfactionSets M, ∀ s ∈ assignments M,
      s ∈ U ↔ encodeSeq (g k (seqValue s)) ∈ T := by
    intro k
    induction k with
    | zero => intro _; exact ⟨T, hT, fun s hs => by simp [g, encodeSeq_seqValue hs]⟩
    | succ k ih =>
      intro hk
      obtain ⟨U, hU, e⟩ := ih (by omega)
      by_cases k0 : k = 0
      · subst k0
        refine ⟨U, hU, fun s hs => ?_⟩
        have : g (0 + 1) (seqValue s) = g 0 (seqValue s) := by
          funext i; simp only [g]; split_ifs <;> first | rfl | omega
        rw [this]; exact e s hs
      · have hp := funcValue_mem hq.2 (natSet_mem.2 hk)
        obtain ⟨V', hV, e'⟩ := fix_position hU hp k
        refine ⟨V', hV, fun s hs => ?_⟩
        have hu := updateSeq_mem hs hp k
        rw [e' s hs, e _ (encodeSeq_mem hu)]
        have : seqValue (encodeSeq (updateSeq (seqValue s) k (funcValue q (natSet k)))) =
            updateSeq (seqValue s) k (funcValue q (natSet k)) :=
          funext (seqValue_encodeSeq _ hu)
        rw [this]
        have : g k (updateSeq (seqValue s) k (funcValue q (natSet k))) =
            g (k + 1) (seqValue s) := by
          funext i; simp only [g, updateSeq]
          by_cases h1 : i = k
          · subst h1; simp [k0]
          · have : (i < k + 1) ↔ i < k := by omega
            simp [h1, this]
        rw [this]
  obtain ⟨U, hU, e⟩ := main n le_rfl
  refine mem_Def_iff_satisfactionSets.2 ⟨ZFSet.sep_subset, U, hU, fun x hx => ?_⟩
  rw [mem_project hq (fun _ h => (ZFSet.mem_inter.1 h).2), and_iff_right hx, ZFSet.mem_inter,
    and_iff_left (fitSeq_fin hq hx), e _ (encodeSeq_mem (M := M) fun _ => hx)]
  have : g n (seqValue (encodeSeq fun _ => x)) = fitSeq (natSet n) q x := by
    rw [show seqValue (encodeSeq fun _ => x) = fun _ => x from
      funext (seqValue_encodeSeq _ (M := M) fun _ => hx)]
    funext i; simp [g, fitSeq, natSet_mem]
  rw [this]

/-! ## Internal evaluation -/

/-- c encodes the instruction (o, a, b). -/
def CodeIs (c o a b : ZFSet.{u}) : Prop := ∃ r, r = ZFSet.pair a b ∧ c = ZFSet.pair o r

theorem codeIs_iff {c o a b : ZFSet.{u}} :
    CodeIs c o a b ↔ c = ZFSet.pair o (ZFSet.pair a b) :=
  ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨_, rfl, h⟩⟩

/-- s lies in the earlier value of f at a. -/
def InArg (f k a s : ZFSet.{u}) : Prop := a ∈ k ∧ ∃ v, GraphMem f a v ∧ s ∈ v

def NandDef (A f k a b U : ZFSet.{u}) : Prop :=
  HasMem U fun s => s ∈ A ∧ ¬ (InArg f k a s ∧ InArg f k b s)

def ExDef (w A f k a b U : ZFSet.{u}) : Prop :=
  HasMem U fun s => s ∈ A ∧ b ∈ k ∧ ∃ v, GraphMem f b v ∧ ∃ t ∈ v, AgreeOn w s t a

/-- c is the numeral n. -/
def Num (n : ℕ) (c : ZFSet.{u}) : Prop := c = natSet n

theorem num_succ {n : ℕ} {c : ZFSet.{u}} : Num (n + 1) c ↔ ∃ d ∈ c, Num n d ∧ c = insert d d := by
  unfold Num; rw [natSet_succ]
  constructor
  · rintro rfl; exact ⟨_, ZFSet.mem_insert _ _, rfl, rfl⟩
  · rintro ⟨_, _, rfl, rfl⟩; rfl

@[simp] theorem num_nat (m n : ℕ) : Num m (natSet n : ZFSet.{u}) ↔ n = m := natSet_inj

def SemDef (w A M f k o a b U : ZFSet.{u}) : Prop :=
  (o = ∅ ∧ AtomMem A M a b U) ∨ (Num 1 o ∧ AtomEq A M a b U) ∨
  (Num 2 o ∧ NandDef A f k a b U) ∨ (Num 3 o ∧ ExDef w A f k a b U) ∨
  (¬ o = ∅ ∧ ¬ Num 1 o ∧ ¬ Num 2 o ∧ ¬ Num 3 o ∧ U = ∅)

def InstrAt (w P k o a b : ZFSet.{u}) : Prop :=
  o ∈ w ∧ a ∈ w ∧ b ∈ w ∧ ∃ c, GraphMem P k c ∧ CodeIs c o a b

def EvalStep (w A M P f k U : ZFSet.{u}) : Prop :=
  ∀ o ∈ w, ∀ a ∈ w, ∀ b ∈ w, InstrAt w P k o a b → SemDef w A M f k o a b U

/-- P is a nonempty program with domain insert k k. Every position carries an instruction. -/
def IsProg (w P k l : ZFSet.{u}) : Prop :=
  k ∈ l ∧ l = insert k k ∧ l ∈ w ∧ IsFunctionOn P l ∧
    ∀ i ∈ l, ∃ o ∈ w, ∃ a ∈ w, ∃ b ∈ w, InstrAt w P i o a b

end ImOdLc
