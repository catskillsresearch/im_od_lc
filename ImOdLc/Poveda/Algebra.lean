module

public import ImOdLc.Poveda.Representation

/-!
# A concrete algebra

An instance of the structure `A*` of Notation 2.3 in which the closure properties used in
Lemmas 2.8–2.17 are realized by explicit operations.
-/

@[expose] public section

universe u v

open Order Cardinal

namespace ImOdLc.Poveda

noncomputable section

open Tower Forcing Forcing.Poset
open Classical
/-- Height of the algebra. -/
abbrev top (Θ : Ordinal.{u}) : Ordinal.{u} := Θ + Ordinal.omega0

theorem lt_top (Θ : Ordinal.{u}) : Θ < top Θ := lt_add_of_pos_right _ Ordinal.omega0_pos

/-- A default element of `M`. -/
def dflt (M : ZFSet.{u}) : ZFSet.{u} := witness M ∅ fun _ => True

/-- Auxiliary operations. -/
def auxOps (k : Kind) (δ : Cardinal.{u}) : Ops.{u}
  | 0 => fun l => rk (l.getD 0 ∅)
  | 1 => fun l => obound δ.ord (l.getD 0 ∅)
  | 2 => fun l => meet k (l.getD 0 ∅) (l.getD 1 ∅)
  | 3 => avoidOp k 0
  | 4 => clubOp k δ 0
  | 5 => inner δ 0
  | 6 => inner δ 1
  | 7 => fun l => pdom (l.getD 0 ∅).rank
  | _ => fun l => orep δ.ord (l.getD 0 ∅) (l.getD 1 ∅) (l.getD 2 ∅) (dflt (l.getD 2 ∅))

section
variable {δ : Cardinal.{u}}

/-- The expansion, with further constants or operations `c` carrying the parameters of
Notation 2.3. -/
def alg {Θ : Ordinal.{u}} (U : Measure δ (V Θ)) (k : Kind) (c : Ops.{u}) : Exp.{u} :=
  Exp.std (top Θ) (both (auxOps k δ) c) (fun _ => δ.ord) fun _ => umean U

def algStr (hδ : IsStronglyInaccessible δ) {Θ : Ordinal.{u}} (U : Measure δ (V Θ)) (k : Kind)
    (c : Ops.{u}) : Str.{u} :=
  (alg U k c).str δ.ord (Kind.bound k δ) (bound_reg hδ k) (Exp.std_mem (isLimit_add_omega Θ) _ _ _)

variable {hδ : IsStronglyInaccessible δ} {Θ : Ordinal.{u}} {U : Measure δ (V Θ)} {k : Kind}
  {c : Ops.{u}}

theorem aux_eq {X : ZFSet.{u}} (hX : (algStr hδ U k c).IsMod X) (n : ℕ)
    (l : List ZFSet.{u}) (hl : ∀ y ∈ l, y ∈ X) {v : ZFSet.{u}} (e : auxOps k δ n l = v)
    (hm : v ∈ (V (top Θ) : ZFSet.{u})) : v ∈ X := by
  subst e
  have := cl_right (cl_right (Exp.cl_base (E := alg U k c) hX.2.2)) (2 * n) l hl
  change into (V (top Θ)) (both (auxOps k δ) c (2 * n) l) ∈ _ at this
  rwa [both_l, into_eq hm] at this

theorem low_top (hΘ : δ.ord < Θ) {x : ZFSet.{u}} (h : x ∈ V δ.ord) : x ∈ (V (top Θ) : ZFSet.{u}) :=
  V_mono (hΘ.trans (lt_top Θ)).le h

theorem W_top (hΘ : δ.ord < Θ) {x : ZFSet.{u}} (h : x ∈ W δ) : x ∈ (V (top Θ) : ZFSet.{u}) :=
  V_mono ((Order.add_one_le_of_lt hΘ).trans (lt_top Θ).le) h

variable (hδ U k c) in
/-- The concrete setup. -/
def concrete (W' : Measure δ (W δ)) (hΘ : δ.ord < Θ) : Cov k δ where
  inacc := hδ
  U := W'
  E := alg U k c
  S := algStr hδ U k c
  hF := rfl
  hSθ := rfl
  hSδ := rfl
  hSμ := rfl
  j := 0
  stage := rfl
  tall := hΘ.trans (lt_top Θ)
  clubs X hX _ l hl := by
    refine aux_eq (v := clubOp k δ 0 l) (hδ := hδ) hX 4 l hl rfl ?_
    cases l with
    | nil => exact limit_empty_mem (isLimit_add_omega Θ)
    | cons A l => exact W_top hΘ (into_mem (zero_W δ))
  inner_cl X hX n l hl := by
    by_cases hn : n = 0
    · subst hn; exact aux_eq (hδ := hδ) hX 5 l hl rfl (W_top hΘ (inner_mem δ 0 l))
    · exact aux_eq (hδ := hδ) hX 6 l hl (by simp [auxOps, inner, hn]) (W_top hΘ (inner_mem δ n l))
  ranks X hX x hx hd := below_of_rk hd (aux_eq (hδ := hδ) hX 0 [x] (by simpa using hx) rfl
    (low_top hΘ (toZFSet_mem_V_iff.2 (hδ.isLimitOrd.2 _ (mem_V_iff.1 hd))))) hδ.isLimitOrd
  Θ := Θ
  VΘ := U
  quote := rfl
  above := hΘ
  below := lt_top Θ
  bounds X hX y hy hs := aux_eq (hδ := hδ) hX 1 [y] (by simpa using hy) rfl
    (low_top hΘ (toZFSet_mem_V_iff.2 (dlt_lt hδ (ZFSet.mem_sep.1 hs).2)))


/-- Claim 2.15.2 in the concrete algebra. -/
theorem concrete_directed (W' : Measure δ (W δ)) (hΘ : δ.ord < Θ) {a : (algStr hδ U k c).poset.C} {p q : ZFSet.{u}}
    (hp : InG k (algStr hδ U k c) p a) (hq : InG k (algStr hδ U k c) q a) :
    InG k (algStr hδ U k c) (meet k p q) a ∧ Le (meet k p q) p ∧ Le (meet k p q) q := by
  refine (concrete hδ U k c W' hΘ).claim_2_15_2_dir (fun X hX b bX d dX cb cd l hl hg => ?_)
    (fun X hX b bX d dX cm => aux_eq (hδ := hδ) hX 2 [b, d] (by simp [bX, dX]) rfl (low_top hΘ cm.1)) hp hq
  have m := hg l fun y h => (hl y h).2
  exact aux_eq (hδ := hδ) hX 3 (b :: d :: l) (by simp [bX, dX]; exact fun y h => (hl y h).1) (into_eq m)
    (low_top hΘ (V_transitive (union_V (union_mem_V cb.1) (union_mem_V cd.1)) m))

/-- Claim 2.17.2 (surjectivity, full tower) in the concrete algebra. -/
theorem concrete_surj (W' : Measure δ (W δ)) (hΘ : δ.ord < Θ) {M x : ZFSet.{u}} (hM : M ∈ V Θ)
    (hx : x ∈ M) {a} (ha : M ∈ Str.val (A := algStr hδ U .full c) a) :
    ∃ d, (algStr hδ U .full c).poset.le d a ∧
      ∃ r, IsRep .full δ.ord M (Str.val d) r ∧ kG (Str.val d) r = x := by
  have hx0 : dflt M ∈ M := (witness_spec (M := M) (P := fun _ => True) ∅ ⟨x, hx, trivial⟩).1
  refine (concrete hδ U .full c W' hΘ).kG_surj_full (V_transitive hM) hx
    (fun X hX mX y yX _ o oX ho => ⟨?_, ?_⟩) hx0 ha
  · refine aux_eq (hδ := hδ) hX 8 [y, o.toZFSet, M] (by simp [yX, oX, mX]) rfl ?_
    have hb := (pdom_cond hδ.isLimitOrd ho).1
    have hT := isLimit_add_omega Θ
    unfold orep mkRep
    rw [Ordinal.rank_toZFSet]
    refine limit_orderedPair_mem hT (low_top hΘ hb) (graph_mem hT (low_top hΘ hb)
      (V_mono (lt_top Θ).le hM) fun z _ => ?_)
    unfold decode; split_ifs with h; exacts [h.2, hx0]
  · exact aux_eq (hδ := hδ) hX 7 [o.toZFSet] (by simpa using oX)
      (by simp [auxOps]) (low_top hΘ (pdom_cond hδ.isLimitOrd ho).1)

/-- From supercompactness alone the concrete setup exists and its poset is nonempty. -/
theorem exists_concrete {δ : Cardinal.{u}} (hs : IsSupercompact δ) (k : Kind) {Θ : Ordinal.{u}}
    (hΘ : δ.ord < Θ) (c : Ops.{u}) : ∃ P : Cov k δ, P.Θ = Θ ∧ Nonempty P.S.poset.C := by
  have hδ := hs.isMeasurable.isStronglyInaccessible
  obtain ⟨W'⟩ := exists_measure hs ⟨∅, zero_W δ⟩
  obtain ⟨U⟩ := exists_measure hs ⟨∅, V_mono hΘ.le (limit_empty_mem hδ.isLimitOrd)⟩
  let P := concrete hδ U k c W' hΘ
  exact ⟨P, rfl, ⟨Str.mk' (P.S.isMod_H (Set.empty_subset _) (sizeLt_empty P.S.reg))⟩⟩

end

end

end ImOdLc.Poveda
