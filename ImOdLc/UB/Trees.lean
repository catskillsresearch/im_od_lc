module
public import ImOdLc.Forcing.Extensions
public import ImOdLc.ModernRefutations

/-!
# Trees and universally Baire sets in forcing extensions

The tree characterization of universal Baireness (Poveda 2026, Theorem 3.2; Woodin 2019,
Lemma 2.3), both in `V` and inside a forcing extension `V[P]`, and Lemma 3.3 of Poveda:
a forcing that adds no reals preserves universal Baireness.

Trees are indexed by an arbitrary small type `I` in place of an ordinal `α`; only the
cardinality matters. Closure under initial segments is not imposed, since membership in the
projection inspects every initial segment.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.UB

noncomputable section

open Forcing Forcing.Poset
open Classical

/-! ## Ground trees -/

/-- A tree on `ω × I`. -/
structure Tree where
  I : Type u
  mem : List ℕ → List I → Prop

/-- `(x, g)` is a branch through `T`. -/
def Tree.Branch (T : Tree.{u}) (x : BaireReal) (g : ℕ → T.I) : Prop :=
  ∀ n, T.mem (Seq.seg x n) (Seq.seg g n)

/-- The projection `p[T]`. -/
def Tree.proj (T : Tree.{u}) : Set BaireReal := {x | ∃ g, T.Branch x g}

/-- A name for a tree in `V[P]`. -/
structure NTree (P : Poset.{u}) where
  I : Type u
  mem : List ℕ → List I → P.Val

namespace NTree
variable {P R : Poset.{u}}

/-- A ground tree inside `V[P]`. -/
abbrev ofTree (T : Tree.{u}) : NTree P := ⟨T.I, fun a b => ofProp (T.mem a b)⟩

def up (π : Proj R P) (T : NTree P) : NTree R := ⟨T.I, fun a b => π.up (T.mem a b)⟩

/-- The node of length `n` along `(x, g)`, witnessed by `a` and `b`. -/
def node (T : NTree P) (x : RName P) (g : Seq P T.I) (n : ℕ) (ab : (ℕ → ℕ) × (ℕ → T.I)) : P.Val :=
  conj (x.pre ab.1 n) (conj (g.pre ab.2 n) (reg (T.mem (Seq.seg ab.1 n) (Seq.seg ab.2 n))))

theorem reg_node (T : NTree P) (x : RName P) (g : Seq P T.I) (n ab) : Reg (T.node x g n ab) :=
  Reg.conj' (x.reg_pre _ _) (Reg.conj' (g.reg_pre _ _) (reg_reg _))

/-- `(x, g)` is a branch. -/
def branch (T : NTree P) (x : RName P) (g : Seq P T.I) : P.Val := all fun n => ex (T.node x g n)

/-- `x ∈ p[T]` in `V[P]`. -/
def proj (T : NTree P) (x : RName P) : P.Val := ex fun g => T.branch x g

theorem reg_proj (T : NTree P) (x : RName P) : Reg (T.proj x) := reg_reg _

theorem proj_congr (T : NTree P) {x y : RName P} {p : P.C} (e : x.eq y p) (h : T.proj x p) :
    T.proj y p := by
  intro q m
  obtain ⟨r, o, g, hg⟩ := h q m
  refine ⟨r, o, g, fun n s l => ?_⟩
  obtain ⟨t, k, ab, a1, a2⟩ := hg n s l
  have et := (Seq.reg_eq _ _).mono e (P.trans k (P.trans l (P.trans o m)))
  exact ⟨t, k, ab, fun i hi => Seq.eq_val et (a1 i hi), a2⟩

end NTree

/-- `p[T₀] = ℝ ∖ p[T₁]` in `V[P]`. -/
def Compl {P : Poset.{u}} (T₀ T₁ : NTree P) : P.Val :=
  all fun x => conj (disj (T₀.proj x) (T₁.proj x)) (neg (conj (T₀.proj x) (T₁.proj x)))

theorem reg_compl {P : Poset.{u}} (T₀ T₁ : NTree P) : Reg (Compl T₀ T₁) :=
  Reg.all' fun _ => Reg.conj' (reg_reg _) (Reg.neg' (Reg.conj' (reg_reg _) (reg_reg _)))

/-- `T₀, T₁` `S`-complement `A` (Poveda, Theorem 3.2(2)). -/
def Complements (S : Poset.{u}) (A : Set BaireReal) (T₀ T₁ : Tree.{u}) : Prop :=
  T₀.proj = A ∧ T₁.proj = Aᶜ ∧ Valid (Compl (NTree.ofTree (P := S) T₀) (NTree.ofTree T₁))

/-- The tree form of universal Baireness in `V`. -/
def TreeUB (A : Set BaireReal) : Prop :=
  ∀ S : Poset.{u}, ∃ T₀ T₁ : Tree.{u}, Complements S A T₀ T₁

/-! ## Sets of reals in an extension -/

/-- A name for a set of reals in `V[P]`. -/
structure SName (P : Poset.{u}) where
  mem : RName P → P.Val
  reg : ∀ x, Reg (mem x)
  congr : ∀ x y p, x.eq y p → mem x p → mem y p

namespace SName
variable {P R : Poset.{u}}

/-- Saturate an arbitrary assignment under forced equality. -/
def sat (f : RName P → P.Val) : SName P where
  mem x := ex fun y => conj (x.eq y) (Poset.reg (f y))
  reg _ := reg_reg _
  congr _ _ _ e h q m := let ⟨r, o, z, a, b⟩ := h q m
    ⟨r, o, z, Seq.eq_trans (Seq.eq_symm ((Seq.reg_eq _ _).mono e (P.trans o m))) a, b⟩

theorem sat_iff {f : RName P → P.Val} (hf : ∀ x, Reg (f x))
    (hc : ∀ x y p, x.eq y p → f x p → f y p) (x : RName P) (p : P.C) : (sat f).mem x p ↔ f x p :=
  ⟨fun h => ex_elim (hf x) h fun _ _ z a => hc z x _ (Seq.eq_symm a.1) ((hf z).dense a.2),
    fun h => ex_intro (c := fun z => conj (x.eq z) (Poset.reg (f z))) (fun _ => Reg.conj' (Seq.reg_eq _ _) (reg_reg _)) x
      ⟨Seq.eq_refl x p, fun q m => ⟨q, P.refl q, (hf x).mono h m⟩⟩⟩

/-- A ground set of reals inside `V[P]`. -/
def ofSet (A : Set BaireReal) : SName P :=
  sat fun y => ex fun a : A => y.eq (Seq.const a.1)

theorem ofSet_iff (A : Set BaireReal) (x : RName P) (p : P.C) :
    (ofSet A).mem x p ↔ ex (fun a : A => x.eq (Seq.const a.1)) p :=
  sat_iff (f := fun y => ex fun a : A => y.eq (Seq.const a.1)) (fun _ => reg_reg _)
    (fun _ _ _ e h q m => by
      obtain ⟨r, o, a, b⟩ := h q m
      exact ⟨r, o, a, Seq.eq_trans (Seq.eq_symm ((Seq.reg_eq _ _).mono e (P.trans o m))) b⟩) x p

def ofProj (T : NTree P) : SName P := ⟨T.proj, T.reg_proj, fun _ _ _ => T.proj_congr⟩

/-- The same set of reals inside a further extension. -/
def up (π : Proj R P) (A : SName P) : SName R :=
  sat fun y => ex fun x : RName P => conj (y.eq (x.up π)) (π.up (A.mem x))

def eq (A B : SName P) : P.Val := all fun x => iffV (A.mem x) (B.mem x)

theorem reg_eq (A B : SName P) : Reg (A.eq B) := Reg.all' fun x => reg_iffV (A.reg x) (B.reg x)

theorem eq_refl (A : SName P) (p : P.C) : A.eq A p := fun _ => iffV_of fun _ _ => Iff.rfl

theorem eq_symm {A B : SName P} {p} (h : A.eq B p) : B.eq A p := fun x => ⟨(h x).2, (h x).1⟩

theorem eq_trans {A B C : SName P} {p} (h : A.eq B p) (k : B.eq C p) : A.eq C p := fun x =>
  iffV_of fun q m => ⟨fun a => (k x).1 q m ((h x).1 q m a), fun a => (h x).2 q m ((k x).2 q m a)⟩

end SName

/-- A name for a family of sets of reals in `V[P]`. -/
structure FName (P : Poset.{u}) where
  mem : SName P → P.Val
  reg : ∀ x, Reg (mem x)
  congr : ∀ x y p, x.eq y p → mem x p → mem y p

namespace FName
variable {P R : Poset.{u}}

def sat (f : SName P → P.Val) : FName P where
  mem x := ex fun y => conj (x.eq y) (Poset.reg (f y))
  reg _ := reg_reg _
  congr _ _ _ e h q m := let ⟨r, o, z, a, b⟩ := h q m
    ⟨r, o, z, SName.eq_trans (SName.eq_symm ((SName.reg_eq _ _).mono e (P.trans o m))) a, b⟩

theorem sat_intro {f : SName P → P.Val} {x : SName P} {p : P.C} (hf : Reg (f x)) (h : f x p) :
    (sat f).mem x p :=
  ex_intro (c := fun z => conj (x.eq z) (Poset.reg (f z))) (fun _ => Reg.conj' (SName.reg_eq _ _) (reg_reg _)) x
    ⟨SName.eq_refl x p, fun q m => ⟨q, P.refl q, hf.mono h m⟩⟩

theorem sat_elim {f : SName P → P.Val} {x : SName P} {p : P.C} {b : P.Val} (hb : Reg b)
    (h : (sat f).mem x p) (k : ∀ q, P.le q p → ∀ y, x.eq y q → f y q → b q) : b p :=
  ex_elim hb h fun _ m y a => hb.dense fun r o => by
    obtain ⟨s, l, c⟩ := a.2 r o
    exact ⟨s, l, k s (P.trans l (P.trans o m)) y ((SName.reg_eq _ _).mono a.1 (P.trans l o)) c⟩

/-- The same family inside a further extension. -/
def up (π : Proj R P) (F : FName P) : FName R :=
  sat fun y => ex fun x : SName P => conj (y.eq (x.up π)) (π.up (F.mem x))

end FName

/-! ## Universal Baireness inside an extension -/

/-- `T₀, T₁` complement `A` with respect to the further extension `E`. -/
def NCompl {P : Poset.{u}} (E : Further P) (A : SName P) (T : NTree P × NTree P) : P.Val :=
  conj ((SName.ofProj T.1).eq A) (conj (Compl T.1 T.2) (E.π.all' (Compl (T.1.up E.π) (T.2.up E.π))))

theorem reg_ncompl {P : Poset.{u}} (E : Further P) (A : SName P) (T) : Reg (NCompl E A T) :=
  Reg.conj' (SName.reg_eq _ _) (Reg.conj' (reg_compl _ _) (E.π.reg_all' (reg_compl _ _)))

/-- `A` is universally Baire in `V[P]`. -/
def NUB {P : Poset.{u}} (A : SName P) : P.Val := all fun E : Further P => ex (NCompl E A)

theorem reg_nub {P : Poset.{u}} (A : SName P) : Reg (NUB A) := Reg.all' fun _ => reg_reg _

theorem nub_congr {P : Poset.{u}} {A B : SName P} {p : P.C} (e : A.eq B p) (h : NUB A p) :
    NUB B p := fun E q m => let ⟨r, o, T, a⟩ := h E q m
  ⟨r, o, T, SName.eq_trans a.1 ((SName.reg_eq _ _).mono e (P.trans o m)), a.2⟩

/-- `Γ∞` of `V[P]`. -/
def gamma (P : Poset.{u}) : FName P := ⟨NUB, reg_nub, fun _ _ _ => nub_congr⟩

/-! ## Absoluteness -/

section
variable {P : Poset.{u}}

theorem seg_congr {I : Type v} {f g : ℕ → I} {n : ℕ} (h : ∀ k < n, f k = g k) :
    Seq.seg f n = Seq.seg g n := by
  unfold Seq.seg; congr 1; funext k; exact h k k.2

/-- Reading off a decided node of a ground tree. -/
theorem node_of {T : Tree.{u}} {x : RName P} {g : Seq P T.I} {n : ℕ} {ab : (ℕ → ℕ) × (ℕ → T.I)}
    {p : P.C} (h : (NTree.ofTree T).node x g n ab p) : T.mem (Seq.seg ab.1 n) (Seq.seg ab.2 n) :=
  (h.2.2 p (P.refl p)).choose_spec.2

/-- If a branch through a ground tree is forced, a descending chain decides an actual branch
whose initial segments are forced along the chain. -/
theorem realize {T : Tree.{u}} {x : RName P} {g : Seq P T.I} {p : P.C}
    (h : (NTree.ofTree T).branch x g p) :
    ∃ (a : BaireReal) (b : ℕ → T.I) (c : ℕ → P.C), T.Branch a b ∧
      ∀ n, P.le (c n) p ∧ x.pre a n (c n) ∧ g.pre b n (c n) := by
  obtain ⟨c, ab, hc, hm⟩ := chain (p := p) (fun n q ab => (NTree.ofTree T).node x g n ab q)
    fun n q m => Reg.exists_of_ex (h n |> fun hn => (reg_reg _).mono hn m)
  let a : BaireReal := fun k => (ab (k + 1)).1 k
  let b : ℕ → T.I := fun k => (ab (k + 1)).2 k
  have ha : ∀ n k, k < n → (ab n).1 k = a k := fun n k hk =>
    x.disj k _ _ _ ((hc n).2.1 k hk) ((x.reg _ _).mono ((hc (k + 1)).2.1 k (Nat.lt_succ_self k)) (hm _ _ hk))
  have hb : ∀ n k, k < n → (ab n).2 k = b k := fun n k hk =>
    g.disj k _ _ _ ((hc n).2.2.1 k hk) ((g.reg _ _).mono ((hc (k + 1)).2.2.1 k (Nat.lt_succ_self k)) (hm _ _ hk))
  refine ⟨a, b, c, fun n => ?_, fun n => ⟨(hc n).1, fun k hk => ha n k hk ▸ (hc n).2.1 k hk,
    fun k hk => hb n k hk ▸ (hc n).2.2.1 k hk⟩⟩
  have h0 : T.mem (Seq.seg (ab n).1 n) (Seq.seg (ab n).2 n) := node_of (hc n).2
  have e2 : Seq.seg (ab n).2 n = Seq.seg b n := seg_congr (hb n)
  rwa [seg_congr (ha n), e2] at h0

theorem proj_of_mem {T : Tree.{u}} {a : BaireReal} (h : a ∈ T.proj) (p : P.C) :
    (NTree.ofTree T).proj (Seq.const a) p := by
  obtain ⟨g, hg⟩ := h
  exact ex_intro (fun _ => Reg.all' fun _ => reg_reg _) (Seq.const g) fun n =>
    ex_intro ((NTree.ofTree T).reg_node _ _ n) (a, g)
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun q _ => ⟨q, P.refl q, hg n⟩⟩

/-- Absoluteness of well-foundedness (Poveda, Claim 3.3.1): for a ground real, membership in
the projection of a ground tree is the same in `V` and in `V[P]`. -/
theorem proj_const_iff (T : Tree.{u}) (a : BaireReal) (p : P.C) :
    (NTree.ofTree T).proj (Seq.const a) p ↔ a ∈ T.proj := by
  refine ⟨fun h => ?_, fun h => proj_of_mem h p⟩
  obtain ⟨q, _, g, hg⟩ := Reg.exists_of_ex h
  obtain ⟨a', b, c, hb, hc⟩ := realize hg
  have : a' = a := funext fun k => ((hc (k + 1)).2.1 k (Nat.lt_succ_self k)).symm
  exact ⟨b, this ▸ hb⟩

/-- `P` adds no reals. -/
def NoNewReals (P : Poset.{u}) : Prop := ∀ x : RName P, P.Dense fun q => ∃ a, x.eq (Seq.const a) q

theorem noNewReals_of_closed (h : P.DirectedClosed ℵ₁) : NoNewReals P := fun x => x.no_new h

/-- Claim 3.3.1. -/
theorem claim_3_3_1 (hP : NoNewReals P) (T : Tree.{u}) (p : P.C) :
    (SName.ofProj (NTree.ofTree T)).eq (SName.ofSet T.proj) p := by
  intro x
  have key : ∀ q, (NTree.ofTree T).proj x q ↔ (SName.ofSet T.proj).mem x q := fun q => by
    rw [SName.ofSet_iff]
    constructor
    · intro h r o
      obtain ⟨s, l, a, e⟩ := hP x r
      have := (proj_const_iff T a s).1 ((NTree.ofTree T).proj_congr e ((reg_reg _).mono h (P.trans l o)))
      exact ⟨s, l, ⟨a, this⟩, e⟩
    · exact fun h => ex_elim (reg_reg _) h fun s _ a e =>
        (NTree.ofTree T).proj_congr (Seq.eq_symm e) (proj_of_mem a.2 s)
  exact iffV_of fun q _ => key q

/-- The second half of Claim 3.3.2: disjointness of projections of ground trees persists in
every forcing extension, by well-foundedness of `T₀ ⊗ T₁`. -/
theorem disjoint_abs {T₀ T₁ : Tree.{u}} (hd : ∀ a, a ∈ T₀.proj → a ∉ T₁.proj) (x : RName P)
    (p : P.C) : neg (conj ((NTree.ofTree T₀).proj x) ((NTree.ofTree T₁).proj x)) p := by
  intro q _ ⟨h0, h1⟩
  obtain ⟨r, _, g0, b0⟩ := Reg.exists_of_ex h0
  obtain ⟨s, l, g1, b1⟩ := Reg.exists_of_ex ((reg_reg _).mono h1 ‹_›)
  have b0' : (NTree.ofTree T₀).branch x g0 s := fun n => (reg_reg _).mono (b0 n) l
  obtain ⟨c, w, hc, hm⟩ := chain (p := s) (β := ((ℕ → ℕ) × (ℕ → T₀.I)) × ((ℕ → ℕ) × (ℕ → T₁.I)))
    (fun n t w => (NTree.ofTree T₀).node x g0 n w.1 t ∧ (NTree.ofTree T₁).node x g1 n w.2 t)
    fun n t m => by
      obtain ⟨t1, m1, w0, y0⟩ := Reg.exists_of_ex ((reg_reg _).mono (b0' n) m)
      obtain ⟨t2, m2, w1, y1⟩ := Reg.exists_of_ex ((reg_reg _).mono (b1 n) (P.trans m1 m))
      exact ⟨t2, P.trans m2 m1, (w0, w1), ((NTree.ofTree T₀).reg_node _ _ _ _).mono y0 m2, y1⟩
  let a : BaireReal := fun k => (w (k + 1)).1.1 k
  let u0 : ℕ → T₀.I := fun k => (w (k + 1)).1.2 k
  let u1 : ℕ → T₁.I := fun k => (w (k + 1)).2.2 k
  have lt := fun k : ℕ => Nat.lt_succ_self k
  refine hd a ⟨u0, fun n => ?_⟩ ⟨u1, fun n => ?_⟩
  · have e1 : Seq.seg (w n).1.1 n = Seq.seg a n := seg_congr fun k hk =>
      x.disj k _ _ _ ((hc n).2.1.1 k hk) ((x.reg _ _).mono ((hc (k+1)).2.1.1 k (lt k)) (hm _ _ hk))
    have e2 : Seq.seg (w n).1.2 n = Seq.seg u0 n := seg_congr fun k hk =>
      g0.disj k _ _ _ ((hc n).2.1.2.1 k hk) ((g0.reg _ _).mono ((hc (k+1)).2.1.2.1 k (lt k)) (hm _ _ hk))
    rw [← e1, ← e2]; exact node_of (hc n).2.1
  · have e1 : Seq.seg (w n).2.1 n = Seq.seg a n := seg_congr fun k hk =>
      x.disj k _ _ _ ((hc n).2.2.1 k hk) ((x.reg _ _).mono ((hc (k+1)).2.1.1 k (lt k)) (hm _ _ hk))
    have e2 : Seq.seg (w n).2.2 n = Seq.seg u1 n := seg_congr fun k hk =>
      g1.disj k _ _ _ ((hc n).2.2.2.1 k hk) ((g1.reg _ _).mono ((hc (k+1)).2.2.2.1 k (lt k)) (hm _ _ hk))
    rw [← e1, ← e2]; exact node_of (hc n).2.2

/-- Trees complementing `A` for the composite forcing `E.R` complement `A` inside `V[P]`
with respect to `E` (Claims 3.3.1 and 3.3.2). -/
theorem ncompl_of_complements (hP : NoNewReals P) {E : Further P} {A : Set BaireReal}
    {T₀ T₁ : Tree.{u}} (h : Complements E.R A T₀ T₁) (p : P.C) :
    NCompl E (SName.ofSet A) (NTree.ofTree T₀, NTree.ofTree T₁) p := by
  obtain ⟨rfl, h1, h2⟩ := h
  have hd : ∀ a, a ∈ T₀.proj → a ∉ T₁.proj := fun a ha hb => (h1 ▸ hb : a ∈ T₀.projᶜ) ha
  refine ⟨claim_3_3_1 hP T₀ p, fun x => ⟨fun q _ => ?_, disjoint_abs hd x p⟩, fun r _ x =>
    ⟨(h2 r x).1, disjoint_abs hd x r⟩⟩
  obtain ⟨s, l, a, e⟩ := hP x q
  refine ⟨s, l, ?_⟩
  by_cases ha : a ∈ T₀.proj
  · exact Or.inl ((NTree.ofTree T₀).proj_congr (Seq.eq_symm e) (proj_of_mem ha s))
  · exact Or.inr ((NTree.ofTree T₁).proj_congr (Seq.eq_symm e) (proj_of_mem (h1 ▸ ha) s))

/-- Lemma 3.3 of Poveda, in tree form: if `P` adds no reals then `1 ⊩_P Γ∞ ⊆ Γ∞^G`. -/
theorem lemma_3_3_tree (hP : NoNewReals P) {A : Set BaireReal} (hA : TreeUB.{u} A) :
    Valid (NUB (SName.ofSet (P := P) A)) := fun p E => by
  obtain ⟨T₀, T₁, h⟩ := hA E.R
  exact ex_intro (reg_ncompl E _) _ (ncompl_of_complements hP h p)

end

end

end ImOdLc.UB
