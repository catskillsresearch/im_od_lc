module
public import ImOdLc.Poveda.Reps

/-!
# The two posets of models

The algebras `A*` and `A_*` of Notation 2.3 and the projection of Lemma 2.6 of Poveda
(2026), for either tower. The lower algebra lives on `V_{δ+ω}` and carries no parameters:
its induced substructure `𝒳_*` determines the filter `G`, which only involves sets in
`V_δ`.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Poveda

noncomputable section

open Tower Forcing Forcing.Poset
open Classical


section
variable {δ : Cardinal.{u}} (hδ : IsStronglyInaccessible δ) (k : Kind)

/-- Operations of the lower algebra. -/
def lowOps (δ : Cardinal.{u}) : Ops.{u} := baseOps (top δ.ord) fun _ l => rk (l.getD 0 ∅)

/-- The lower algebra `A_*`. -/
abbrev lowStr : Str.{u} :=
  ⟨δ.ord, top δ.ord, Kind.bound k δ, bound_reg hδ k, lowOps δ, base_mem (isLimit_add_omega _) _⟩

/-- Membership of `b` in `G`, as seen in the lower poset. -/
def lowG (b : ZFSet.{u}) : (lowStr hδ k).poset.Val := fun c => InG k (lowStr hδ k) b c

theorem lowG_open (b : ZFSet.{u}) : (lowStr hδ k).poset.IsOpen (lowG hδ k b) := by
  rintro c d ⟨m, cd, cp⟩ l
  rw [Str.le_iff] at l
  refine ⟨l.1 m, cd, ?_⟩
  have hd : b ∈ V δ.ord := cd.1
  have r1 := cl_right (cl_right (Str.isMod c).2.2) 0 [b] (by simpa using m)
  have hr : rk b ∈ V δ.ord := toZFSet_mem_V_iff.2 (hδ.isLimitOrd.2 _ (mem_V_iff.1 hd))
  have e : into (V (top δ.ord)) (rk b) ∈ Str.val c := r1
  rw [into_eq (V_mono (lt_top _).le hr)] at e
  unfold Cap; rwa [cap_stays (supp_V (below_of_rk hd e hδ.isLimitOrd)) l]

/-- Upper stage function: stage 0 is `δ`, later stages form the ladder over `δ`. -/
def upStage (δ : Ordinal.{u}) : ℕ → Ordinal.{u}
  | 0 => δ
  | n + 1 => δ + n

theorem ladder_up (δ : Ordinal.{u}) : Ladder (top δ) (upStage δ) := fun r x hr hx =>
  let ⟨j, h⟩ := ladder_omega δ r x hr hx; ⟨j + 1, h⟩



theorem le_add_omega {a b : Ordinal.{u}} (h : a < b) : top a ≤ top b := by unfold top; gcongr

/-- Data of an environment for the proof of Theorem 2.1. -/
structure Env (k : Kind) (δ : Cardinal.{u}) where
  hδ : IsStronglyInaccessible δ
  W' : Measure δ (W δ)
  Θ : Ordinal.{u}
  hΘ : δ.ord < Θ
  U : Measure δ (V Θ)
  c : Ops.{u}

end

namespace Env
variable {k : Kind} {δ : Cardinal.{u}} (N : Env k δ)

def upC : Ops.{u} := both (guard (top δ.ord) (lowOps δ)) (both (auxOps k δ) N.c)
abbrev upAlg : Exp.{u} := Exp.std (top N.Θ) N.upC (upStage δ.ord) fun _ => umean N.U
abbrev K0 : Str.{u} :=
  N.upAlg.str δ.ord (Kind.bound k δ) (bound_reg N.hδ k) (Exp.std_mem (isLimit_add_omega N.Θ) _ _ _)
abbrev Kp : Poset.{u} := N.K0.poset

variable {N} in
theorem upC_eq {X : ZFSet.{u}} (hX : N.K0.IsMod X) (n : ℕ)
    (l : List ZFSet.{u}) (hl : ∀ y ∈ l, y ∈ X) {v : ZFSet.{u}} (e : both (auxOps k δ) N.c n l = v)
    (hm : v ∈ (V (top N.Θ) : ZFSet.{u})) : v ∈ X := by
  subst e
  have := cl_right (cl_right (Exp.cl_base (E := N.upAlg) hX.2.2)) (2 * n + 1) l hl
  change into (V (top N.Θ)) (N.upC (2 * n + 1) l) ∈ _ at this
  rwa [upC, both_r, into_eq hm] at this

variable {N} in
theorem up_aux {X : ZFSet.{u}} (hX : N.K0.IsMod X) (n : ℕ)
    (l : List ZFSet.{u}) (hl : ∀ y ∈ l, y ∈ X) {v : ZFSet.{u}} (e : auxOps k δ n l = v)
    (hm : v ∈ (V (top N.Θ) : ZFSet.{u})) : v ∈ X := upC_eq hX (2 * n) l hl (by rw [both_l, e]) hm

variable {N} in
theorem up_c {X : ZFSet.{u}} (hX : N.K0.IsMod X) (n : ℕ)
    (l : List ZFSet.{u}) (hl : ∀ y ∈ l, y ∈ X) {v : ZFSet.{u}} (e : N.c n l = v)
    (hm : v ∈ (V (top N.Θ) : ZFSet.{u})) : v ∈ X := upC_eq hX (2 * n + 1) l hl (by rw [both_r, e]) hm


/-- The pair of algebras (Notation 2.3, Lemma 2.6). -/
abbrev upPair : Pair.{u} where
  E := N.upAlg
  A := N.K0
  B := lowStr N.hδ k
  hA := rfl
  hθA := rfl
  hδ := rfl
  hμ := rfl
  le := le_add_omega N.hΘ
  low := (lt_top _).le
  lad := ladder_up _
  read := fun _ h => reads_base le_rfl _ h
  down := fun _ hX => down_aux (F := lowOps δ) (G := both (auxOps k δ) N.c) (le_add_omega N.hΘ) (base_mem (isLimit_add_omega _) _) (Exp.cl_base (E := N.upAlg) hX.2.2)

/-- The setup on the upper algebra. -/
abbrev upCov : Cov k δ where
  inacc := N.hδ
  U := N.W'
  E := N.upAlg
  S := N.K0
  hF := rfl
  hSθ := rfl
  hSδ := rfl
  hSμ := rfl
  j := 0
  stage := rfl
  tall := N.hΘ.trans (lt_top N.Θ)
  clubs X hX _ l hl := by
    refine up_aux (v := clubOp k δ 0 l) hX 4 l hl rfl ?_
    cases l with
    | nil => exact limit_empty_mem (isLimit_add_omega N.Θ)
    | cons A l => exact W_top N.hΘ (into_mem (zero_W δ))
  inner_cl X hX n l hl := by
    by_cases hn : n = 0
    · subst hn; exact up_aux hX 5 l hl rfl (W_top N.hΘ (inner_mem δ 0 l))
    · exact up_aux hX 6 l hl (by simp [auxOps, inner, hn]) (W_top N.hΘ (inner_mem δ n l))
  ranks X hX x hx hd := below_of_rk hd (up_aux hX 0 [x] (by simpa using hx) rfl
    (low_top N.hΘ (toZFSet_mem_V_iff.2 (N.hδ.isLimitOrd.2 _ (mem_V_iff.1 hd))))) N.hδ.isLimitOrd
  Θ := N.Θ
  VΘ := N.U
  quote := rfl
  above := N.hΘ
  below := lt_top N.Θ
  bounds X hX y hy hs := up_aux hX 1 [y] (by simpa using hy) rfl
    (low_top N.hΘ (toZFSet_mem_V_iff.2 (dlt_lt N.hδ (ZFSet.mem_sep.1 hs).2)))


end Env

end

end ImOdLc.Poveda
