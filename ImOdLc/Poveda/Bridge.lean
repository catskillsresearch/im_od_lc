module
public import ImOdLc.Poveda.Mixed

/-!
# Transferring forcing values along an induced filter

The forcing theorem in the form needed in Section 2 of Poveda (2026). A filter `G` on a poset
`T` is given by Boolean values of another poset `K`. The transferred value of `v` says that
some condition of `G` forces `v`. We show that transfer commutes with the Boolean operations
and with quantifiers, which on the side of `K` range only over the indices present in the
substructure, provided `G` meets the corresponding dense sets.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Poveda

noncomputable section

open Tower Forcing Forcing.Poset
open Classical


/-- A `T`-filter described by values of `K`. -/
structure Bridge (T K : Poset.{u}) where
  G : T.C → K.Val
  rG : ∀ b, Reg (G b)
  dir : ∀ {b c p}, G b p → G c p → K.DenseBelow p fun q => ∃ d, G d q ∧ T.le d b ∧ T.le d c

namespace Bridge
variable {T K : Poset.{u}} (B : Bridge T K) {I : Type v}

abbrev hit (v : T.Val) (b : T.C) : K.Val := conj (B.G b) (ofProp (v b))

theorem rhit (v : T.Val) (b : T.C) : Reg (B.hit v b) := Reg.conj' (B.rG b) (Reg.ofProp' _)

/-- The transferred value. -/
abbrev L (v : T.Val) : K.Val := ex (B.hit v)

variable {B}

theorem L_mk {v : T.Val} {b : T.C} {p : K.C} (g : B.G b p) (h : v b) : B.L v p :=
  ex_intro (B.rhit v) b ⟨g, h⟩

theorem L_elim {v : T.Val} {p : K.C} {w : K.Val} (hw : Reg w) (h : B.L v p)
    (k : ∀ q, K.le q p → ∀ b, B.G b q → v b → w q) : w p :=
  ex_elim hw h fun q m b x => k q m b x.1 x.2

theorem L_mono {v w : T.Val} (hvw : ∀ b, v b → w b) {p : K.C} (h : B.L v p) : B.L w p :=
  L_elim (reg_reg _) h fun _ _ _ g x => L_mk g (hvw _ x)

theorem op {v : T.Val} (r : Reg v) : T.IsOpen v := fun _ _ x l => r.mono x l
theorem opImp (v w : T.Val) : T.IsOpen (imp v w) := fun _ _ x l r n => x r (T.trans n l)
theorem opNeg (v : T.Val) : T.IsOpen (neg v) := fun _ _ x l r n => x r (T.trans n l)

theorem L_and {v w u : T.Val} (rv : T.IsOpen v) (rw' : T.IsOpen w) (hvu : ∀ b, v b → w b → u b)
    {p : K.C} (h : B.L v p) (k : B.L w p) : B.L u p :=
  L_elim (reg_reg _) h fun _ m b g x => L_elim (reg_reg _) ((reg_reg _).mono k m) fun _ n _ g' y =>
    (reg_reg _).dense fun q o =>
      let ⟨r, o', d, z, z1, z2⟩ := B.dir ((B.rG b).mono g n) g' q o
      ⟨r, o', L_mk z (hvu d (rv _ _ x z1) (rw' _ _ y z2))⟩

theorem L_absurd {v : T.Val} (rv : Reg v) {p : K.C} (h : B.L v p) (k : B.L (neg v) p) : False := by
  obtain ⟨_, _, _, _, x⟩ := Reg.exists_of_ex (L_and (u := ofProp False) (op rv) (opNeg v)
    (fun b x y => y b (T.refl b) x) h k); exact x

/-- The value `v` is decided by `G` below `p`. -/
abbrev Dec (B : Bridge T K) (p : K.C) (v : T.Val) : Prop := disj (B.L v) (B.L (neg v)) p

theorem dec_mono {p q : K.C} {v : T.Val} (h : B.Dec p v) (m : K.le q p) : B.Dec q v :=
  (reg_reg _).mono h m

theorem dec_cases {p : K.C} {v : T.Val} (h : B.Dec p v) {w : K.Val} (hw : Reg w)
    (a : ∀ q, K.le q p → B.L v q → w q) (b : ∀ q, K.le q p → B.L (neg v) q → w q) : w p :=
  hw.dense fun q m => let ⟨r, n, x⟩ := h q m
    ⟨r, n, x.elim (a r (K.trans n m)) (b r (K.trans n m))⟩

theorem L_conj {v w : T.Val} (rv : Reg v) (rw' : Reg w) {p : K.C} {a b : K.Val}
    (ia : IffB p (B.L v) a) (ib : IffB p (B.L w) b) : IffB p (B.L (conj v w)) (conj a b) :=
  IffB.mk' (fun q m h => ⟨(ia q m).1 (L_mono (fun _ x => x.1) h), (ib q m).1 (L_mono (fun _ x => x.2) h)⟩)
    fun q m h => L_and (op rv) (op rw') (fun _ x y => ⟨x, y⟩) ((ia q m).2 h.1) ((ib q m).2 h.2)

theorem L_imp {v w : T.Val} (rv : Reg v) (rw' : Reg w) {p : K.C} (d : B.Dec p v) {a b : K.Val}
    (ia : IffB p (B.L v) a) (ib : IffB p (B.L w) b) : IffB p (B.L (imp v w)) (imp a b) := by
  refine IffB.mk' (fun _ m h r n x => ?_) (fun q m h => ?_)
  · have mn := K.trans n m
    exact (ib r mn).1 (L_and (opImp v w) (op rv) (fun c x y => x c (T.refl c) y)
      ((reg_reg _).mono h n) ((ia r mn).2 x))
  · refine dec_cases (dec_mono d m) (reg_reg _) (fun r n x => ?_) fun _ _ x =>
      L_mono (fun _ y c l z => (y c l z).elim) x
    exact L_mono (fun _ y _ l _ => rw'.mono y l) ((ib r (K.trans n m)).2 (h r n ((ia r (K.trans n m)).1 x)))

theorem iffB_congr {v w : T.Val} (e : ∀ b, v b ↔ w b) (p : K.C) : IffB p (B.L v) (B.L w) :=
  IffB.mk' (fun _ _ => L_mono fun b => (e b).1) fun _ _ => L_mono fun b => (e b).2

theorem dec_congr {v w : T.Val} (e : ∀ b, v b ↔ w b) {p : K.C} (h : B.Dec p v) : B.Dec p w :=
  dec_cases h (reg_reg _) (fun _ _ x => disj_left (reg_reg _) (L_mono (fun b => (e b).1) x))
    fun _ _ x => disj_right (reg_reg _) (L_mono (fun _ y c l z => y c l ((e c).2 z)) x)

theorem L_neg {v : T.Val} (rv : Reg v) {p : K.C} (d : B.Dec p v) {a : K.Val}
    (ia : IffB p (B.L v) a) : IffB p (B.L (neg v)) (neg a) := by
  refine IffB.mk' (fun _ m h r n x => L_absurd rv ((ia r (K.trans n m)).2 x) ((reg_reg _).mono h n))
    fun _ m h => dec_cases (dec_mono d m) (reg_reg _)
      (fun r n x => (h r n ((ia r (K.trans n m)).1 x)).elim) fun _ _ x => x

/-- Existential quantification over available indices. -/
abbrev exP {K : Poset.{u}} (pres : I → K.C → Prop) (c : I → K.Val) : K.Val :=
  ex fun i => conj (pres i) (c i)

/-- Whenever `G` forces `∃ i, c i`, it forces `c i` for some available index. -/
abbrev Wit (B : Bridge T K) (pres : I → K.C → Prop) (p : K.C) (c : I → T.Val) : Prop :=
  imp (B.L (ex c)) (exP pres fun i => B.L (c i)) p

theorem exP_congr {pres : I → K.C → Prop} {c d : I → K.Val} {p : K.C}
    (h : ∀ q, K.le q p → ∀ i, pres i q → (c i q ↔ d i q)) :
    IffB p (exP pres c) (exP pres d) :=
  IffB.mk' (fun _ m e r n => let ⟨s, o, i, x, y⟩ := e r n
      ⟨s, o, i, x, (h s (K.trans o (K.trans n m)) i x).1 y⟩)
    fun _ m e r n => let ⟨s, o, i, x, y⟩ := e r n
      ⟨s, o, i, x, (h s (K.trans o (K.trans n m)) i x).2 y⟩

theorem L_ex {pres : I → K.C → Prop} {c : I → T.Val} (rc : ∀ i, Reg (c i)) {p : K.C}
    (w : B.Wit pres p c) {d : I → K.Val} (h : ∀ q, K.le q p → ∀ i, pres i q → (B.L (c i) q ↔ d i q)) :
    IffB p (B.L (ex c)) (exP pres d) :=
  IffB.trans (IffB.mk' (fun q m h => w q m h) fun _ _ h =>
    exMono h fun _ _ i x => L_mono (fun _ => ex_intro rc i) x.2) (exP_congr h)

end Bridge

end

end ImOdLc.Poveda
