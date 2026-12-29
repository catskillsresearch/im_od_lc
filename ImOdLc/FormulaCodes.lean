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
  ∃ o ∈ w, ∃ a ∈ w, ∃ b ∈ w, c = ZFSet.pair o (ZFSet.pair a b)

theorem isInstrCode_iff {c : ZFSet.{u}} : IsInstrCode ZFSet.omega c ↔ ∃ t : Instr, c = t.enc := by
  constructor
  · rintro ⟨o, ho, a, ha, b, hb, rfl⟩
    obtain ⟨o, rfl⟩ := mem_omega_iff.1 ho
    obtain ⟨a, rfl⟩ := mem_omega_iff.1 ha
    obtain ⟨b, rfl⟩ := mem_omega_iff.1 hb
    exact ⟨⟨o, a, b⟩, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, natSet_mem_omega _, _, natSet_mem_omega _, _, natSet_mem_omega _, rfl⟩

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
  if (∀ c c', GraphMem P (natSet k) c → GraphMem P (natSet k) c' → c = c') ∧
      ∃ t : Instr, funcValue P (natSet k) = t.enc ∧ GraphMem P (natSet k) t.enc then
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
  rw [evalAt_eq, evalFn, this, Instr.dec_enc, ite_eq_left ⟨(funcGraph_isFunctionOn _ _).2.2.2 _, t, rfl, by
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
variable {M : ZFSet.{u}}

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
def CodeIs (c o a b : ZFSet.{u}) : Prop :=
  ∃ r ∈ c, ∃ s ∈ r, s = ZFSet.pair a b ∧ c = ZFSet.pair o s

theorem snd_in_pair (x y : ZFSet.{u}) : ∃ r ∈ ZFSet.pair x y, y ∈ r :=
  ⟨{x, y}, by simp [ZFSet.pair], by simp⟩

theorem fst_in_pair (x y : ZFSet.{u}) : ∃ r ∈ ZFSet.pair x y, x ∈ r :=
  ⟨{x, y}, by simp [ZFSet.pair], by simp⟩

theorem codeIs_iff {c o a b : ZFSet.{u}} :
    CodeIs c o a b ↔ c = ZFSet.pair o (ZFSet.pair a b) := by
  refine ⟨fun ⟨_, _, _, _, e, h⟩ => e ▸ h, ?_⟩
  rintro rfl
  obtain ⟨r, hr, hs⟩ := snd_in_pair o (ZFSet.pair a b)
  exact ⟨r, hr, _, hs, rfl, rfl⟩

/-- The instruction at position k of P is (o, a, b), and P is functional there. -/
def InstrAt (D : ZFClass.{u}) (w P k o a b : ZFSet.{u}) : Prop :=
  o ∈ w ∧ a ∈ w ∧ b ∈ w ∧ (∃ c ∈ D, GraphMem P k c ∧ CodeIs c o a b) ∧
    ∀ c ∈ D, ∀ c' ∈ D, GraphMem P k c → GraphMem P k c' → c = c'

def HasInstr (D : ZFClass.{u}) (w P k : ZFSet.{u}) : Prop :=
  ∃ o ∈ w, ∃ a ∈ w, ∃ b ∈ w, InstrAt D w P k o a b

/-- s lies in the earlier value of f at a. -/
def InArg (D : ZFClass.{u}) (f k a s : ZFSet.{u}) : Prop :=
  a ∈ k ∧ ∃ v ∈ D, GraphMem f a v ∧ s ∈ v

def GenArg (D : ZFClass.{u}) (w f k a b s : ZFSet.{u}) : Prop :=
  b ∈ k ∧ ∃ v ∈ D, GraphMem f b v ∧ ∃ t ∈ v, AgreeOn w s t a

/-- c is the numeral n. -/
def Num (n : ℕ) (c : ZFSet.{u}) : Prop := c = natSet n

theorem num_succ {n : ℕ} {c : ZFSet.{u}} : Num (n + 1) c ↔ ∃ d ∈ c, Num n d ∧ c = insert d d := by
  unfold Num; rw [natSet_succ]
  constructor
  · rintro rfl; exact ⟨_, ZFSet.mem_insert _ _, rfl, rfl⟩
  · rintro ⟨_, _, rfl, rfl⟩; rfl

@[simp] theorem num_nat (m n : ℕ) : Num m (natSet n : ZFSet.{u}) ↔ n = m := natSet_inj

def SemDef (D : ZFClass.{u}) (w A M f k o a b U : ZFSet.{u}) : Prop :=
  (Num 0 o ∧ AtomMem A M a b U) ∨ (Num 1 o ∧ AtomEq A M a b U) ∨
  (Num 2 o ∧ HasMem U fun s => s ∈ A ∧ ¬ (InArg D f k a s ∧ InArg D f k b s)) ∨
  (Num 3 o ∧ HasMem U fun s => s ∈ A ∧ GenArg D w f k a b s) ∨
  (¬ Num 0 o ∧ ¬ Num 1 o ∧ ¬ Num 2 o ∧ ¬ Num 3 o ∧ U = ∅)

def EvalStep (D : ZFClass.{u}) (w A M P f k U : ZFSet.{u}) : Prop :=
  (∃ o ∈ w, ∃ a ∈ w, ∃ b ∈ w, InstrAt D w P k o a b ∧ SemDef D w A M f k o a b U) ∨
    (¬ HasInstr D w P k ∧ U = ∅)

def EvalCert (D : ZFClass.{u}) (w A M P k U : ZFSet.{u}) : Prop :=
  Certified D (EvalStep D w A M P) k U


/-- The evaluation of P as a function on ordinals. -/
noncomputable def evalOrd (A M P : ZFSet.{u}) (β : Ordinal.{u}) : ZFSet.{u} :=
  open Classical in if β < Ordinal.omega0 then evalAt A M P β.card.toNat else ∅

theorem evalOrd_nat (A M P : ZFSet.{u}) (n : ℕ) : evalOrd A M P n = evalAt A M P n := by
  rw [evalOrd, ite_eq_left (Ordinal.natCast_lt_omega0 n), toNat_natCast]

/-- The unique instruction at a position. -/
def ValidAt (P k : ZFSet.{u}) (t : Instr) : Prop :=
  GraphMem P k t.enc ∧ ∀ c c', GraphMem P k c → GraphMem P k c' → c = c'

theorem evalFn_valid {A M P : ZFSet.{u}} {k : ℕ} {g : ℕ → ZFSet.{u}} {t : Instr}
    (h : ValidAt P (natSet k) t) :
    evalFn A M P k g = t.sem A M (fun n => if n < k then g n else ∅) := by
  have e : funcValue P (natSet k) = t.enc := h.2 _ _ (graphMem_value h.1) h.1
  rw [evalFn, e, Instr.dec_enc, ite_eq_left ⟨h.2, t, rfl, h.1⟩]

theorem evalFn_invalid {A M P : ZFSet.{u}} {k : ℕ} {g : ℕ → ZFSet.{u}}
    (h : ¬ ∃ t, ValidAt P (natSet k) t) : evalFn A M P k g = ∅ := by
  rw [evalFn, ite_eq_right]
  rintro ⟨hu, t, _, ht⟩; exact h ⟨t, ht, hu⟩

theorem instrAt_iff {D : ZFClass.{u}} (hD : ClassTransitive D) {P k o a b : ZFSet.{u}}
    (hP : P ∈ D) : InstrAt D ZFSet.omega P k o a b ↔
      ∃ t : Instr, ValidAt P k t ∧ o = natSet t.op ∧ a = natSet t.a ∧ b = natSet t.b := by
  constructor
  · rintro ⟨ho, ha, hb, ⟨c, _, g, e⟩, hu⟩
    obtain ⟨o, rfl⟩ := mem_omega_iff.1 ho
    obtain ⟨a, rfl⟩ := mem_omega_iff.1 ha
    obtain ⟨b, rfl⟩ := mem_omega_iff.1 hb
    rw [codeIs_iff.1 e] at g
    exact ⟨⟨o, a, b⟩, ⟨g, fun c c' g1 g2 => hu c (pair_components_mem hD hP g1).2 c'
      (pair_components_mem hD hP g2).2 g1 g2⟩, rfl, rfl, rfl⟩
  · rintro ⟨t, ⟨g, hu⟩, rfl, rfl, rfl⟩
    exact ⟨natSet_mem_omega _, natSet_mem_omega _, natSet_mem_omega _,
      ⟨_, (pair_components_mem hD hP g).2, g, codeIs_iff.2 rfl⟩, fun c _ c' _ => hu c c'⟩

/-- Matches earlier entries of a computation graph with earlier evaluation values. -/
def Agrees (A M P f : ZFSet.{u}) (k : ℕ) : Prop :=
  ∀ n < k, ∀ v, GraphMem f (natSet n) v ↔ v = evalAt A M P n

theorem mem_arg (A M P : ZFSet.{u}) (k n : ℕ) (s : ZFSet.{u}) :
    s ∈ (if n < k then evalAt A M P n else ∅) ↔ n < k ∧ s ∈ evalAt A M P n := by
  split_ifs <;> simp [*]

theorem inArg_iff {D : ZFClass.{u}} (hD : ClassTransitive D) {A M P f : ZFSet.{u}} {k : ℕ}
    (hf : f ∈ D) (ag : Agrees A M P f k) (n : ℕ) (s : ZFSet.{u}) :
    InArg D f (natSet k) (natSet n) s ↔ s ∈ (if n < k then evalAt A M P n else ∅) := by
  rw [mem_arg, InArg, natSet_mem]
  refine and_congr_right fun hn => ⟨?_, fun h => ?_⟩
  · rintro ⟨v, _, g, h⟩; rwa [(ag n hn v).1 g] at h
  · have g := (ag n hn _).2 rfl
    exact ⟨_, (pair_components_mem hD hf g).2, g, h⟩

theorem genArg_iff {D : ZFClass.{u}} (hD : ClassTransitive D) {A M P f : ZFSet.{u}} {k : ℕ}
    (hf : f ∈ D) (ag : Agrees A M P f k) (a b : ℕ) (s : ZFSet.{u}) :
    GenArg D ZFSet.omega f (natSet k) (natSet a) (natSet b) s ↔
      ∃ t ∈ (if b < k then evalAt A M P b else ∅), AgreeExcept s t (natSet a) := by
  simp only [GenArg, natSet_mem, mem_arg]
  constructor
  · rintro ⟨hn, v, _, g, t, ht, h⟩; exact ⟨t, ⟨hn, by rwa [(ag b hn v).1 g] at ht⟩, h⟩
  · rintro ⟨t, ⟨hn, ht⟩, h⟩
    have g := (ag b hn _).2 rfl
    exact ⟨hn, _, (pair_components_mem hD hf g).2, g, t, ht, h⟩

theorem semDef_iff {D : ZFClass.{u}} (hD : ClassTransitive D) {A M P f : ZFSet.{u}} {k : ℕ}
    (hf : f ∈ D) (ag : Agrees A M P f k) (t : Instr) (U : ZFSet.{u}) :
    SemDef D ZFSet.omega A M f (natSet k) (natSet t.op) (natSet t.a) (natSet t.b) U ↔
      U = t.sem A M (fun n => if n < k then evalAt A M P n else ∅) := by
  obtain ⟨o, a, b⟩ := t
  simp only [SemDef, num_nat, inArg_iff hD hf ag, genArg_iff hD hf ag, AtomMem, AtomEq, HasMem,
    ext_iff (g := ZFSet.sep _ A) (fun _ => ZFSet.mem_sep)]
  match o with
  | 0 => simp [Instr.sem]
  | 1 => simp [Instr.sem]
  | 2 => simp [Instr.sem]
  | 3 => simp [Instr.sem, quantOn]
  | _ + 4 => simp [Instr.sem]

theorem agrees_of {A M P f : ZFSet.{u}} {k : ℕ}
    (ih : ∀ γ < (k : Ordinal.{u}), ∀ v, GraphMem f γ.toZFSet v ↔ v = evalOrd A M P γ) :
    Agrees A M P f k := fun n hn v => by
  rw [← evalOrd_nat]; exact ih n (Nat.cast_lt.2 hn) v

theorem evalStep_iff {D : ZFClass.{u}} (hD : ClassTransitive D) {A M P f : ZFSet.{u}} {k : ℕ}
    (hP : P ∈ D) (hf : f ∈ D) (ag : Agrees A M P f k) (U : ZFSet.{u}) :
    EvalStep D ZFSet.omega A M P f (natSet k) U ↔ U = evalAt A M P k := by
  rw [evalAt_eq]
  simp only [EvalStep, HasInstr, instrAt_iff hD hP]
  by_cases hv : ∃ t, ValidAt P (natSet k) t
  · obtain ⟨t, ht⟩ := hv
    rw [evalFn_valid ht, ← semDef_iff hD hf ag]
    constructor
    · rintro (⟨_, _, _, _, _, _, ⟨t', ht', rfl, rfl, rfl⟩, hs⟩ | ⟨hn, _⟩)
      · obtain rfl : t' = t := Instr.enc_injective (ht.2 _ _ ht'.1 ht.1)
        exact hs
      · exact (hn ⟨_, natSet_mem_omega _, _, natSet_mem_omega _, _, natSet_mem_omega _,
          t, ht, rfl, rfl, rfl⟩).elim
    · exact fun hs => Or.inl ⟨_, natSet_mem_omega _, _, natSet_mem_omega _, _,
        natSet_mem_omega _, ⟨t, ht, rfl, rfl, rfl⟩, hs⟩
  · rw [evalFn_invalid hv]
    constructor
    · rintro (⟨_, _, _, _, _, _, ⟨t, ht, _⟩, _⟩ | ⟨_, h⟩)
      · exact (hv ⟨t, ht⟩).elim
      · exact h
    · refine fun h => Or.inr ⟨?_, h⟩
      rintro ⟨_, _, _, _, _, _, t, ht, _⟩; exact hv ⟨t, ht⟩

/-- Soundness of certified evaluations. -/
theorem EvalCert.sound {D : ZFClass.{u}} (hD : ClassTransitive D) {A M P U : ZFSet.{u}}
    {k : ℕ} (hP : P ∈ D) (h : EvalCert D ZFSet.omega A M P (natSet k) U) :
    U = evalAt A M P k := by
  obtain ⟨f, hf, ⟨_, _, hdom, huniq, hstep⟩, h⟩ := h
  have below : ∀ j : ℕ, InSucc (natSet k) (natSet j) → j ≤ k := fun j hj =>
    hj.elim (fun h => (natSet_mem.1 h).le) (fun e => (natSet_inj.1 e).le)
  have key : ∀ j : ℕ, ∀ v, GraphMem f (natSet j) v → v = evalAt A M P j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro v hv
      obtain ⟨v', hv', hr⟩ := hstep _ (hdom _ _ hv)
      rw [huniq _ _ _ hv hv']
      refine (evalStep_iff hD hP hf (fun n hn u => ⟨ih n hn u, ?_⟩) v').1 hr
      rintro rfl
      obtain ⟨u, hu, _⟩ := hstep (natSet n) (Or.inl (natSet_mem.2 (hn.trans_le (below j (hdom _ _ hv)))))
      rwa [← ih n hn u hu]
  exact key k U h

theorem EvalCert.mk' {D : ZFClass.{u}} (hD : ClassTransitive D) {A M P : ZFSet.{u}}
    {k : ℕ} (hP : P ∈ D) (h : ordGraph (evalOrd A M P) (k + 1) ∈ D) :
    EvalCert D ZFSet.omega A M P (natSet k) (evalAt A M P k) := by
  obtain ⟨h1, _, h3, h4⟩ := funcGraph_isFunctionOn ((k : Ordinal.{u}) + 1).toZFSet
    (ordFun (evalOrd A M P))
  refine ⟨_, h, ⟨ZFSet.isOrdinal_toZFSet _, h1, fun c w g => inSucc_iff.2 (h3 c w g), h4,
    fun c hc => ?_⟩, ?_⟩
  · obtain ⟨j, hj, rfl⟩ : ∃ j ≤ k, c = natSet j := by
      rcases hc with hc | rfl
      · obtain ⟨j, hj, e⟩ := mem_natSet hc; exact ⟨j, hj.le, e⟩
      · exact ⟨k, le_rfl, rfl⟩
    have lt : (j : Ordinal.{u}) < k + 1 := Order.lt_add_one_iff.2 (Nat.cast_le.2 hj)
    have g := (graphMem_ordGraph_at (F := evalOrd A M P) lt _).2 rfl
    rw [evalOrd_nat] at g
    exact ⟨_, g, (evalStep_iff hD hP h (agrees_of fun γ hγ => graphMem_ordGraph_at
      (hγ.trans lt)) _).2 rfl⟩
  · rw [← evalOrd_nat]; exact (graphMem_ordGraph_at (lt_add_one _) _).2 rfl

/-- Fitting assignments, with an explicit range M for parameter values. -/
def FitsIn (w M d q x s : ZFSet.{u}) : Prop :=
  ∀ i ∈ w, (i ∈ d ∧ ¬ i = ∅ ∧ ∃ y ∈ M, GraphMem q i y ∧ GraphMem s i y) ∨
    (¬ (i ∈ d ∧ ¬ i = ∅) ∧ GraphMem s i x)

/-- y is cut out from M by S using the parameters q. -/
def ProjWith (w M d q S y : ZFSet.{u}) : Prop :=
  HasMem y fun x => x ∈ M ∧ ∃ s ∈ S, FitsIn w M d q x s

theorem projWith_iff {M d q S y : ZFSet.{u}} (hq : IsParams M d q) :
    ProjWith ZFSet.omega M d q S y ↔ y = project M d q S := by
  have k : ∀ x s, FitsIn ZFSet.omega M d q x s ↔ Fits ZFSet.omega ∅ d q x s := by
    intro x s
    refine forall₂_congr fun i _ => or_congr_left (and_congr_right fun hi =>
      and_congr_right fun _ => ⟨?_, fun h => ⟨_, funcValue_mem hq.2 hi, funcValue_graph hq.2 hi,
        h _ (funcValue_graph hq.2 hi)⟩⟩)
    rintro ⟨y, _, g, g'⟩ y' g2
    rwa [(funcValue_eq hq.2 g2).symm.trans (funcValue_eq hq.2 g)]
  simp only [ProjWith, HasMem, k, project]
  exact ext_iff fun _ => ZFSet.mem_sep

/-- A class-dependent version of separation descriptions. -/
theorem UniformDef.sepIsD {𝒞 : ZFClass.{u} → Prop} [TransitiveCollection 𝒞] {α : Type}
    (w A : α) (P : ZFClass.{u} → (α → ZFSet.{u}) → ZFSet.{u} → Prop)
    (h : UniformDef 𝒞 (fun D (v : α ⊕ Unit → ZFSet.{u}) =>
      P D (fun i => v (Sum.inl i)) (v (Sum.inr ())))) :
    UniformDef 𝒞 (fun D a => HasMem (a w) fun s => s ∈ a A ∧ P D a s) := by
  apply UniformDef.congr (P := fun D a => (∀ s ∈ a w, s ∈ a A ∧ P D a s) ∧
    ∀ s ∈ a A, P D a s → s ∈ a w)
  · definabilityWith h
  · intro D _ a _
    exact ⟨fun ⟨h1, h2⟩ s => ⟨h1 s, fun g => h2 s g.1 g.2⟩,
      fun h => ⟨fun s => (h s).1, fun s h1 h2 => (h s).2 ⟨h1, h2⟩⟩⟩

namespace UniformDef
variable {𝒞 : ZFClass.{u} → Prop} [TransitiveCollection 𝒞] {α : Type}

theorem num (n : ℕ) (c : α) : UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => Num n (a c)) := by
  induction n generalizing α with
  | zero => exact (empty c).congr fun _ _ _ _ => by rw [Num, natSet_zero]
  | succ n ih =>
    refine congr (P := fun _ a => ∃ d ∈ a c, Num n d ∧ a c = insert d d) ?_
      fun _ _ _ _ => num_succ.symm
    definabilityWith (ih _)

theorem codeIs (c o a b : α) : UniformDef 𝒞 (fun _ (a' : α → ZFSet.{u}) =>
    CodeIs (a' c) (a' o) (a' a) (a' b)) := by
  unfold CodeIs; definability

theorem instrAt (w P k o a b : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    InstrAt D (a' w) (a' P) (a' k) (a' o) (a' a) (a' b)) := by
  unfold InstrAt; definability

theorem hasInstr (w P k : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    HasInstr D (a' w) (a' P) (a' k)) := by
  unfold HasInstr; definability

theorem inArg (f k a s : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    InArg D (a' f) (a' k) (a' a) (a' s)) := by
  unfold InArg; definability

theorem genArg (w f k a b s : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    GenArg D (a' w) (a' f) (a' k) (a' a) (a' b) (a' s)) := by
  unfold GenArg; definability

theorem fitsIn (w M d q x s : α) : UniformDef 𝒞 (fun _ (a' : α → ZFSet.{u}) =>
    FitsIn (a' w) (a' M) (a' d) (a' q) (a' x) (a' s)) := by
  unfold FitsIn; definability


theorem projWith (w M d q S y : α) : UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) =>
    ProjWith (a w) (a M) (a d) (a q) (a S) (a y)) :=
  sepIs y M (fun a x => ∃ s ∈ a S, FitsIn (a w) (a M) (a d) (a q) x s) (by definability)

theorem semDef (w A M f k o a b U : α) : UniformDef 𝒞 (fun D (e : α → ZFSet.{u}) =>
    SemDef D (e w) (e A) (e M) (e f) (e k) (e o) (e a) (e b) (e U)) := by
  unfold SemDef
  refine or (by definability) (or (by definability) (or (and (by definability) ?_)
    (or (and (by definability) ?_) (by definability))))
  · exact sepIsD U A (fun D e s => ¬ (InArg D (e f) (e k) (e a) s ∧ InArg D (e f) (e k) (e b) s))
      (by definability)
  · exact sepIsD U A (fun D e s => GenArg D (e w) (e f) (e k) (e a) (e b) s) (by definability)

theorem evalStep (w A M P f k U : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    EvalStep D (a' w) (a' A) (a' M) (a' P) (a' f) (a' k) (a' U)) := by
  unfold EvalStep; definability


theorem evalCert (w A M P k U : α) : UniformDef 𝒞 (fun D (e : α → ZFSet.{u}) =>
    EvalCert D (e w) (e A) (e M) (e P) (e k) (e U)) :=
  certified (R := fun D e => EvalStep D (e w) (e A) (e M) (e P)) k U
    (evalStep (Sum.inl (Sum.inl (Sum.inl w))) (Sum.inl (Sum.inl (Sum.inl A)))
      (Sum.inl (Sum.inl (Sum.inl M))) (Sum.inl (Sum.inl (Sum.inl P))) _ _ _)

end UniformDef


/-- Natural numbers below a given one. -/
theorem nat_of_le {β : Ordinal.{u}} {k : ℕ} (h : β ≤ k) : ∃ j : ℕ, β = j :=
  Ordinal.lt_omega0.1 (h.trans_lt (Ordinal.natCast_lt_omega0 k))

theorem Instr.sem_mem {C : ZFClass.{u}} (hC : ModelsZFClass C) (ho : (ZFSet.omega : ZFSet.{u}) ∈ C)
    {A M : ZFSet.{u}} (hA : A ∈ C) (hM : M ∈ C) {g : ℕ → ZFSet.{u}} (hg : ∀ n, g n ∈ C)
    (t : Instr) : t.sem A M g ∈ C := by
  have o := fun n => hC.transitive _ ho _ (natSet_mem_omega n)
  obtain ⟨m, a, b⟩ := t
  match m with
  | 0 => exact hC.satElem ho hA hM hC.empty (Or.inr (Or.inl ⟨_, natSet_mem_omega a, _,
          natSet_mem_omega b, rfl⟩))
  | 1 => exact hC.satElem ho hA hM hC.empty (Or.inr (Or.inr (Or.inl ⟨_, natSet_mem_omega a, _,
          natSet_mem_omega b, rfl⟩)))
  | 2 =>
    have := hC.transitiveCollection
    exact hC.classSep _ (par2 (hg a) (hg b)) hA
      (fun v => ¬ (v none ∈ v (some 0) ∧ v none ∈ v (some 1))) (by definability)
  | 3 => exact hC.satElem (U := quantOn A (g b) (natSet a)) ho hA hM
          (hC.pairing _ (hg b) _ (hg b)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, ZFSet.mem_pair.2 (Or.inl rfl), _, natSet_mem_omega a, rfl⟩))))))
  | _ + 4 => exact hC.empty

/-- Programs are evaluated inside every class model of ZF. -/
theorem ModelsZFClass.evalComputed {C : ZFClass.{u}} (hC : ModelsZFClass C)
    (ho : (ZFSet.omega : ZFSet.{u}) ∈ C) {A M P : ZFSet.{u}} (hA : A ∈ C) (hM : M ∈ C)
    (hP : P ∈ C) (k : ℕ) :
    EvalCert C ZFSet.omega A M P (natSet k) (evalAt A M P k) ∧ evalAt A M P k ∈ C := by
  have := hC.transitiveCollection
  obtain ⟨g, v⟩ := hC.recursionTo (F := evalOrd A M P) k
    (fun α hα => omega_ord_mem hC ho α (hα.trans (Ordinal.natCast_lt_omega0 k).le))
    _ (par4 ho hA hM hP)
    (fun D v => EvalCert D (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4)) (v none) (v (some 0)))
    (UniformDef.evalCert _ _ _ _ _ _)
    (fun γ hγ w h => by
      obtain ⟨j, rfl⟩ := nat_of_le hγ.le
      rw [evalOrd_nat]; exact EvalCert.sound hC.transitive hP h)
    (fun γ hγ g _ => by
      obtain ⟨j, rfl⟩ := nat_of_le hγ.le
      rw [evalOrd_nat]; exact EvalCert.mk' hC.transitive hP g)
    (fun γ hγ _ ih => by
      obtain ⟨j, rfl⟩ := nat_of_le hγ
      rw [evalOrd_nat, evalAt_eq]
      refine evalFn_ind (· ∈ C) hC.empty fun t => t.sem_mem hC ho hA hM (fun n => ?_)
      split_ifs with hn
      · rw [← evalOrd_nat]; exact ih n (Nat.cast_lt.2 hn)
      · exact hC.empty)
  rw [evalOrd_nat] at v
  exact ⟨EvalCert.mk' hC.transitive hP g, v⟩

end ImOdLc
