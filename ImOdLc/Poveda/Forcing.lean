module

public import ImOdLc.Tower.Structures
public import ImOdLc.Tower.Measure

/-!
# Poveda's forcing with end-extending models

Notation 2.3, Definition 2.4 and Lemmas 2.6, 2.7 and 2.12 of Poveda (2026). The structures of
Notation 2.3 are presented through Skolem functions (`Str`); every argument of the paper
that a certain function "is definable in `A*` from `x⃗`" is realized by an explicit
operation of the expanded structure. Conditions may also be reused for the Berkeley
paper (§2.4), which takes countable models of such a structure.
-/

@[expose] public section

universe u v

open Order Cardinal

namespace ImOdLc.Poveda

noncomputable section

open Tower Forcing

open Classical

/-- Graph of `g` on `D`. -/
def graph (D : ZFSet.{u}) (g : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun y : D => ZFSet.pair y.1 (g y.1)

/-- Application of a graph. -/
def app (G y : ZFSet.{u}) : ZFSet.{u} :=
  Classical.epsilon fun z => ZFSet.pair y z ∈ G

instance : Nonempty ZFSet.{u} := ⟨∅⟩

theorem app_graph {D y : ZFSet.{u}} (g : ZFSet.{u} → ZFSet.{u}) (h : y ∈ D) :
    app (graph D g) y = g y := by
  have := @Classical.epsilon_spec _ (fun z => ZFSet.pair y z ∈ graph D g)
    ⟨g y, ZFSet.mem_range_self (f := fun y : D => ZFSet.pair y.1 (g y.1)) ⟨y, h⟩⟩
  obtain ⟨y', e⟩ := ZFSet.mem_range.1 this
  obtain ⟨e1, e2⟩ := ZFSet.pair_inj.1 e
  exact e1 ▸ e2.symm

/-- Code a list as nested pairs. -/
def enc : List ZFSet.{u} → ZFSet.{u}
  | [] => ∅
  | x :: l => ZFSet.pair x (enc l)

/-- First component. -/
def fst' (c : ZFSet.{u}) : ZFSet.{u} := Classical.epsilon fun x => ∃ y, c = ZFSet.pair x y
/-- Second component. -/
def snd' (c : ZFSet.{u}) : ZFSet.{u} := Classical.epsilon fun y => ∃ x, c = ZFSet.pair x y

theorem fst'_pair (x y : ZFSet.{u}) : fst' (ZFSet.pair x y) = x := by
  obtain ⟨_, e⟩ := @Classical.epsilon_spec _ (fun x' => ∃ y', ZFSet.pair x y = ZFSet.pair x' y')
    ⟨x, y, rfl⟩
  exact (ZFSet.pair_inj.1 e).1.symm
theorem snd'_pair (x y : ZFSet.{u}) : snd' (ZFSet.pair x y) = y := by
  obtain ⟨_, e⟩ := @Classical.epsilon_spec _ (fun y' => ∃ x', ZFSet.pair x y = ZFSet.pair x' y')
    ⟨y, x, rfl⟩
  exact (ZFSet.pair_inj.1 e).2.symm

/-- Decode a coded list of a given length. -/
def dec : ℕ → ZFSet.{u} → List ZFSet.{u}
  | 0, _ => []
  | n + 1, c => fst' c :: dec n (snd' c)

@[simp] theorem dec_enc (l : List ZFSet.{u}) : dec l.length (enc l) = l := by
  induction l <;> simp_all [dec, enc, fst'_pair, snd'_pair]

theorem enc_mem {θ : Ordinal.{u}} (hθ : IsLimitOrd θ) :
    ∀ l : List ZFSet.{u}, (∀ x ∈ l, x ∈ V θ) → enc l ∈ V θ
  | [], _ => limit_empty_mem hθ
  | _ :: l, h => limit_orderedPair_mem hθ (h _ (by simp))
      (enc_mem hθ l fun x hx => h x (by simp [hx]))

theorem graph_mem {θ : Ordinal.{u}} (hθ : IsLimitOrd θ) {D E : ZFSet.{u}} (hD : D ∈ V θ)
    (hE : E ∈ V θ) {g : ZFSet.{u} → ZFSet.{u}} (hg : ∀ y ∈ D, g y ∈ E) : graph D g ∈ V θ := by
  have hu : D ∪ E ∈ (V θ : ZFSet.{u}) := by
    rw [mem_V_iff, ZFSet.rank_union]; exact max_lt (mem_V_iff.1 hD) (mem_V_iff.1 hE)
  refine V_subset_of_mem (y := ZFSet.pairSep (fun _ _ => True) D E) (fun p hp => ?_)
    (V_subset_of_mem ZFSet.sep_subset (limit_powerset_mem hθ (limit_powerset_mem hθ hu)))
  obtain ⟨y, rfl⟩ := ZFSet.mem_range.1 hp
  exact ZFSet.pair_mem_prod.2 ⟨y.2, hg _ y.2⟩

/-- The value if in `E`, otherwise `∅`. -/
def into (E x : ZFSet.{u}) : ZFSet.{u} := if x ∈ E then x else ∅

theorem into_mem {E x : ZFSet.{u}} (h : ∅ ∈ E) : into E x ∈ E := by
  unfold into; split_ifs <;> assumption
theorem into_eq {E x : ZFSet.{u}} (h : x ∈ E) : into E x = x := ite_eq_left h

/-- Keep values inside `V_θ`. -/
def guard (θ : Ordinal.{u}) (F : Ops.{u}) : Ops.{u} := fun n l => into (V θ) (F n l)

theorem guard_eq {θ} {F : Ops.{u}} {n l} (h : F n l ∈ (V θ : ZFSet.{u})) : guard θ F n l = F n l :=
  into_eq h

/-- Interleave two families of operations. -/
def both (F G : Ops.{u}) : Ops.{u} := fun n => if n % 2 = 0 then F (n / 2) else G (n / 2)

theorem both_l (F G : Ops.{u}) (n) : both F G (2 * n) = F n := by simp [both]
theorem both_r (F G : Ops.{u}) (n) : both F G (2 * n + 1) = G n := by
  have : (2 * n + 1) / 2 = n := by omega
  simp [both, this]

theorem cl_left {F G : Ops.{u}} {S} (h : Cl (both F G) S) : Cl F S := fun n l hl => by
  simpa [both_l] using h (2 * n) l hl
theorem cl_right {F G : Ops.{u}} {S} (h : Cl (both F G) S) : Cl G S := fun n l hl => by
  simpa [both_r] using h (2 * n + 1) l hl
theorem both_mem {Z : ZFSet.{u}} {F G : Ops.{u}} (hF : ∀ n l, F n l ∈ Z)
    (hG : ∀ n l, G n l ∈ Z) (n l) : both F G n l ∈ Z := by
  unfold both; split_ifs; exacts [hF _ _, hG _ _]

def nat (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet
def unnat (c : ZFSet.{u}) : ℕ := Classical.epsilon fun n : ℕ => c = nat n
@[simp] theorem unnat_nat (n : ℕ) : unnat (nat n : ZFSet.{u}) = n :=
  (Nat.cast_injective (R := Ordinal.{u}) (Ordinal.toZFSet_injective
    (@Classical.epsilon_spec ℕ (fun m => (nat n : ZFSet.{u}) = nat m) ⟨n, rfl⟩))).symm

theorem rank_pair_left_lt (x y : ZFSet.{u}) : x.rank < (ZFSet.pair x y).rank :=
  (ZFSet.rank_lt_of_mem (show x ∈ ({x} : ZFSet.{u}) from ZFSet.mem_singleton.2 rfl)).trans
    (ZFSet.rank_lt_of_mem (ZFSet.mem_pair.2 (Or.inl rfl)))
theorem rank_pair_right_lt (x y : ZFSet.{u}) : y.rank < (ZFSet.pair x y).rank :=
  (ZFSet.rank_lt_of_mem (show y ∈ ({x, y} : ZFSet.{u}) from ZFSet.mem_pair.2 (Or.inr rfl))).trans
    (ZFSet.rank_lt_of_mem (ZFSet.mem_pair.2 (Or.inr rfl)))


/-! ## Quoting terms inside the structure

Poveda's arguments use that the function `u ↦ t(x⃗, u)` attached to a Skolem term `t` is
definable from `x⃗`, hence lies in every submodel containing `x⃗`. To obtain the same for
all terms of `A*`, including terms that mention quoting itself, the quoting operations are
stratified by levels: an operation of level `n + 1` quotes terms whose operations have
level at most `n`. This mirrors the fact that in `A*` the function `g` is defined by a
formula one step more complex than `t`. -/

/-- A table for `f`: the graph of `f` restricted to the pairs that fit in `V_ρ`. -/
def tab (ρ : Ordinal.{u}) (f : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  graph (ZFSet.sep (fun u => ZFSet.pair u (f u) ∈ (V ρ : ZFSet.{u})) (V ρ)) f

theorem app_tab {ρ : Ordinal.{u}} {f : ZFSet.{u} → ZFSet.{u}} {u} (hu : u ∈ (V ρ : ZFSet.{u}))
    (h : ZFSet.pair u (f u) ∈ (V ρ : ZFSet.{u})) : app (tab ρ f) u = f u :=
  app_graph f (ZFSet.mem_sep.2 ⟨hu, h⟩)

theorem tab_sub (ρ : Ordinal.{u}) (f : ZFSet.{u} → ZFSet.{u}) : tab ρ f ⊆ V ρ := by
  intro p hp
  obtain ⟨u, rfl⟩ := ZFSet.mem_range.1 hp
  exact (ZFSet.mem_sep.1 u.2).2

theorem rank_le_of_sub {ρ : Ordinal.{u}} {g : ZFSet.{u}} (h : g ⊆ V ρ) : g.rank ≤ ρ :=
  (ZFSet.rank_mono h).trans_eq (ZFSet.rank_vonNeumann ρ)

/-- Operation mix combining application, tupling, constants and first-order Skolem
functions of `(M, ∈)`. `c i` lists further base operations and parameters (Notation 2.3). -/
def baseOps (θ : Ordinal.{u}) (c : Ops.{u}) : Ops.{u} :=
  both (skolem (V θ) ∅) (both (fun n l => into (V θ) (if n = 0 then app (l.getD 0 ∅) (l.getD 1 ∅) else enc l)) (guard θ c))

/-- Decode an input: even kinds read a coded list, odd kinds repeat one point. -/
def rdIn (k m : ℕ) (s : ZFSet.{u}) : List ZFSet.{u} := if k % 2 = 0 then dec m s else List.replicate m s

/-- Data for the expansion of `(V_θ, ∈)`. -/
structure Exp where
  θ : Ordinal.{u}
  base : Ops.{u}
  /-- Countably many stages at which terms may be tabulated. -/
  stage : ℕ → Ordinal.{u}
  /-- Further quoters of kind `k`, e.g. the `U`-value of a term (Lemma 2.12). -/
  quote : ℕ → ((ZFSet.{u} → ZFSet.{u}) → ZFSet.{u})

/-- Kind, term code and arity of a quoting operation. -/
def qcode (k c m : ℕ) : ℕ := Nat.pair k (Nat.pair c m)

namespace Exp
variable (E : Exp.{u})

/-- One quoting operation of code `q`, evaluating terms in the algebra `F`. Even kinds
`2j` tabulate at stage `j`; odd kinds `2k+1` use `E.quote k`. -/
def qop (F : Ops.{u}) (q : ℕ) (l : List ZFSet.{u}) : ZFSet.{u} :=
  let k := q.unpair.1
  let t := Tm.dec q.unpair.2.unpair.1
  let m := q.unpair.2.unpair.2
  let f := fun s => t.ev F l (rdIn k m s)
  into (V E.θ) (if k % 2 = 0 then tab (E.stage (k / 2)) f else E.quote (k / 2) f)

/-- The algebra of level `n`. -/
def lev : ℕ → Ops.{u}
  | 0 => fun _ _ => ∅
  | n + 1 => both E.base fun q l =>
      if q.unpair.1 ≤ n then E.qop (lev q.unpair.1) q.unpair.2 l else ∅
termination_by n => n
decreasing_by omega

/-- The full algebra of the structure. -/
def ops : Ops.{u} := both E.base fun q l => E.qop (E.lev q.unpair.1) q.unpair.2 l

/-- Level bound needed for operation `i`. -/
def need (i : ℕ) : ℕ := if i % 2 = 0 then 1 else (i / 2).unpair.1 + 1

theorem lev_eq {i n : ℕ} (h : need i ≤ n) : E.lev n i = E.ops i := by
  cases n with
  | zero => unfold need at h; split_ifs at h <;> omega
  | succ n =>
    rw [lev, ops, both, both]
    split_ifs with h2
    · rfl
    · rfl
    · unfold need at h
      rw [ite_eq_right h2] at h
      omega

end Exp

/-- Level bound of a term. -/
def needT : Tm → ℕ
  | .cons t s => max (needT t) (needT s)
  | .app i s => max (Exp.need i) (needT s)
  | _ => 0

theorem ev_congr (E : Exp.{u}) {n} (l r : List ZFSet.{u}) (t : Tm) (h : needT t ≤ n) :
    t.ev (E.lev n) l r = t.ev E.ops l r ∧ t.evs (E.lev n) l r = t.evs E.ops l r := by
  match t with
  | .L _ => exact ⟨by simp [Tm.ev], by simp [Tm.evs]⟩
  | .R _ => exact ⟨by simp [Tm.ev], by simp [Tm.evs]⟩
  | .nil => exact ⟨by simp [Tm.ev], by simp [Tm.evs]⟩
  | .cons t s =>
    simp only [needT, max_le_iff] at h
    rw [Tm.evs, Tm.evs, (ev_congr E l r t h.1).1, (ev_congr E l r s h.2).2]
    exact ⟨by simp [Tm.ev], rfl⟩
  | .app i s =>
    simp only [needT, max_le_iff] at h
    rw [Tm.ev, Tm.ev, E.lev_eq h.1, (ev_congr E l r s h.2).2]
    exact ⟨rfl, by simp [Tm.evs]⟩


/-- Stages `α`, `α + 1`, ... cover `V_{α+ω}`. -/
def Ladder (σ : Ordinal.{u}) (st : ℕ → Ordinal.{u}) : Prop :=
  ∀ r : List ZFSet.{u}, ∀ x, (∀ y ∈ r, y ∈ V σ) → x ∈ V σ →
    ∃ j, st j < σ ∧ enc r ∈ V (st j) ∧ ZFSet.pair (enc r) x ∈ V (st j)

theorem pr_mem {σ : Ordinal.{u}} (hσ : IsLimitOrd σ) (r : List ZFSet.{u}) {x}
    (hr : ∀ y ∈ r, y ∈ V σ) (hx : x ∈ V σ) : enc r ∈ V σ ∧ ZFSet.pair (enc r) x ∈ V σ :=
  ⟨enc_mem hσ r hr, limit_orderedPair_mem hσ (enc_mem hσ r hr) hx⟩

theorem succ_lt_limit {σ : Ordinal.{u}} (hσ : IsLimitOrd σ) {x : ZFSet.{u}} (hx : x ∈ V σ) :
    x.rank + 1 < σ := hσ.2 _ (mem_V_iff.1 hx)

/-- The ladder `α + n` below `α + ω`. -/
theorem ladder_omega (α : Ordinal.{u}) : Ladder (α + Ordinal.omega0) fun n => α + n := by
  intro r x hr hx
  have hσ : IsLimitOrd (α + Ordinal.omega0) := (isLimitOrd_iff_isSuccLimit _).2
    (Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0)
  obtain ⟨a, b⟩ := pr_mem hσ r hr hx
  have hlt := succ_lt_limit hσ b
  obtain ⟨β, hβ, hle⟩ : ∃ β < Ordinal.omega0, (ZFSet.pair (enc r) x).rank + 1 ≤ α + β := by
    generalize (ZFSet.pair (enc r) x).rank + 1 = γ at hlt
    by_cases h : γ < α
    · exact ⟨0, Ordinal.omega0_pos, by simpa using h.le⟩
    · have e := Ordinal.add_sub_cancel_of_le (not_lt.1 h)
      exact ⟨γ - α, (add_lt_add_iff_left α).1 (lt_of_eq_of_lt e hlt), e.ge⟩
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hβ
  have hb : ZFSet.pair (enc r) x ∈ (V (α + n) : ZFSet.{u}) :=
    mem_V_iff.2 (lt_of_lt_of_le (lt_add_one _) hle)
  exact ⟨n, (add_lt_add_iff_left α).2 hβ, mem_V_iff.2 ((rank_pair_left_lt _ _).trans (mem_V_iff.1 hb)), hb⟩

/-- `N` can apply tables and form tuples inside `V_σ`. -/
structure Reads (σ : Ordinal.{u}) (N : Set ZFSet.{u}) : Prop where
  app : ∀ g ∈ N, ∀ u ∈ N, _root_.ImOdLc.Poveda.app g u ∈ V σ → _root_.ImOdLc.Poveda.app g u ∈ N
  enc : ∀ r : List ZFSet.{u}, (∀ y ∈ r, y ∈ N) → _root_.ImOdLc.Poveda.enc r ∈ V σ →
    _root_.ImOdLc.Poveda.enc r ∈ N

theorem reads_base {θ σ : Ordinal.{u}} (h : σ ≤ θ) (c : Ops.{u}) {N : Set ZFSet.{u}}
    (hN : Cl (baseOps θ c) N) : Reads σ N := by
  constructor
  · intro g hg u hu hm
    have := cl_left (cl_right hN) 0 [g, u] (by simp [hg, hu])
    change into (V θ) (app g u) ∈ N at this
    rwa [into_eq (V_mono h hm)] at this
  · intro r hr hm
    have := cl_left (cl_right hN) 1 r hr
    change into (V θ) (enc r) ∈ N at this
    rwa [into_eq (V_mono h hm)] at this

namespace Exp
variable (E : Exp.{u}) {X : Set ZFSet.{u}}

/-- The function %%s ↦ t(l, s)%% coded by a quoting operation. -/
def fn (t : Tm) (m : ℕ) (l : List ZFSet.{u}) (s : ZFSet.{u}) : ZFSet.{u} := t.ev E.ops l (dec m s)

/-- The function `s ↦ t(l, s, …, s)`. -/
def fn1 (t : Tm) (m : ℕ) (l : List ZFSet.{u}) (s : ZFSet.{u}) : ZFSet.{u} :=
  t.ev E.ops l (List.replicate m s)

theorem fn_enc (t : Tm) (l r : List ZFSet.{u}) : E.fn t r.length l (enc r) = t.ev E.ops l r := by
  simp [fn]

theorem q_mem (hX : Cl E.ops X) (k : ℕ) (t : Tm) (m : ℕ) {l : List ZFSet.{u}}
    (hl : ∀ y ∈ l, y ∈ X) {v : ZFSet.{u}} (hv : v ∈ (V E.θ : ZFSet.{u}))
    (e : v = if k % 2 = 0 then tab (E.stage (k / 2)) (E.fn t m l)
      else E.quote (k / 2) (E.fn1 t m l)) : v ∈ X := by
  have := cl_right hX (Nat.pair (needT t) (qcode k t.code m)) l hl
  have ef : (fun s => t.ev (E.lev (needT t)) l (rdIn k m s)) =
      if k % 2 = 0 then E.fn t m l else E.fn1 t m l :=
    by
    unfold rdIn; split_ifs <;> exact funext fun s => (ev_congr E l _ t le_rfl).1
  simp only [Nat.unpair_pair, Exp.qop, qcode, Tm.dec_code] at this
  rw [ef] at this
  split_ifs at this e <;> rwa [← e, into_eq hv] at this

/-- The function %%g(u) = t(x⃗, u)%% of Claims 2.6.1 and 2.8.2 lies in %%X%%. -/
theorem tab_mem (hX : Cl E.ops X) (j : ℕ) (hj : E.stage j < E.θ) (t : Tm) (m : ℕ)
    {l : List ZFSet.{u}} (hl : ∀ y ∈ l, y ∈ X) : tab (E.stage j) (E.fn t m l) ∈ X :=
  E.q_mem hX (2 * j) t m hl (mem_V_iff.2 ((rank_le_of_sub (tab_sub _ _)).trans_lt hj))
    (by simp)

theorem quote_mem (hX : Cl E.ops X) (k : ℕ) (t : Tm) (m : ℕ)
    {l : List ZFSet.{u}} (hl : ∀ y ∈ l, y ∈ X) (hv : E.quote k (E.fn1 t m l) ∈ (V E.θ : ZFSet.{u})) :
    E.quote k (E.fn1 t m l) ∈ X :=
  E.q_mem hX (2 * k + 1) t m hl hv (by
    have : (2 * k + 1) / 2 = k := by omega
    simp [this])

/-- The trace argument of Claims 2.6.1 and 2.8.2: if %%N%% contains the tables of %%X%% that
fit below %%W%%, then adjoining generators from %%N%% to %%X%% adds nothing below %%W%% outside
%%N%%. Each list of generators needs some stage %%j%% in which it can be tabulated. -/
theorem trace (hX : Cl E.ops X) {B N : Set ZFSet.{u}} {W : ZFSet.{u}}
    (hst : ∀ r : List ZFSet.{u}, ∀ x, (∀ y ∈ r, y ∈ B) → x ∈ W → ∃ j, E.stage j < E.θ ∧
      enc r ∈ V (E.stage j) ∧ ZFSet.pair (enc r) x ∈ V (E.stage j) ∧
      ∀ g ⊆ (V (E.stage j) : ZFSet.{u}), g ∈ X → app g (enc r) = x → x ∈ N)
    {x} (hx : x ∈ hull E.ops (X ∪ B)) (hW : x ∈ W) : x ∈ N := by
  obtain ⟨t, l, r, hl, hr, _, rfl⟩ := derived_of_mem_hull hx
  obtain ⟨j, hj, a, b, d⟩ := hst r _ hr hW
  have g := E.tab_mem hX j hj t r.length hl
  refine d _ (tab_sub _ _) g ?_
  rw [app_tab a (f := E.fn t r.length l) (by rwa [fn_enc]), fn_enc]

end Exp


theorem sub_mem_V {ρ σ : Ordinal.{u}} (h : ρ < σ) {g : ZFSet.{u}} (hg : g ⊆ V ρ) :
    g ∈ (V σ : ZFSet.{u}) := mem_V_iff.2 ((rank_le_of_sub hg).trans_lt h)

/-- `δ_X = sup(X ∩ δ)` (Definition 2.4). -/
def dlt (δ : Ordinal.{u}) (X : ZFSet.{u}) : Ordinal.{u} := (ZFSet.sUnion (X ∩ δ.toZFSet)).rank

/-- `x ∈ V_{δ_X}` exactly when `x` has rank below some ordinal in `X ∩ δ`. -/
theorem mem_dlt {δ : Ordinal.{u}} {X x : ZFSet.{u}} :
    x ∈ V (dlt δ X) ↔ ∃ o ∈ X, o ∈ δ.toZFSet ∧ x.rank < o.rank := by
  rw [mem_V_iff, dlt, ← not_le, ZFSet.rank_le_iff]
  push Not
  constructor
  · rintro ⟨y, hy, hle⟩
    obtain ⟨o, ho, hyo⟩ := ZFSet.mem_sUnion.1 hy
    exact ⟨o, (ZFSet.mem_inter.1 ho).1, (ZFSet.mem_inter.1 ho).2,
      hle.trans_lt (ZFSet.rank_lt_of_mem hyo)⟩
  · rintro ⟨o, h1, h2, h3⟩
    have := Ordinal.mem_toZFSet_iff.1 h2
    obtain ⟨o', _, rfl⟩ := this
    rw [Ordinal.rank_toZFSet] at h3
    exact ⟨x.rank.toZFSet, ZFSet.mem_sUnion.2 ⟨o'.toZFSet, ZFSet.mem_inter.2 ⟨h1, h2⟩,
      Ordinal.toZFSet_mem_toZFSet_iff.2 h3⟩, by simp⟩

theorem dlt_le (δ : Ordinal.{u}) (X : ZFSet.{u}) : dlt δ X ≤ δ :=
  rank_le_of_sub fun _ hy => by
    obtain ⟨o, ho, hyo⟩ := ZFSet.mem_sUnion.1 hy
    have : o ∈ (V δ : ZFSet.{u}) := by
      rw [mem_V_iff]
      exact (ZFSet.rank_lt_of_mem (ZFSet.mem_inter.1 ho).2).trans_eq (Ordinal.rank_toZFSet δ)
    exact V_transitive this hyo

/-- `Y` end-extends `X` (Definition 2.4). -/
def EndExt (δ : Ordinal.{u}) (Y X : ZFSet.{u}) : Prop :=
  X ⊆ Y ∧ X ∩ V (dlt δ X) = Y ∩ V (dlt δ X)

theorem EndExt.refl (δ : Ordinal.{u}) (X : ZFSet.{u}) : EndExt δ X X := ⟨fun _ h => h, rfl⟩

theorem EndExt.mk' {δ : Ordinal.{u}} {Y X : ZFSet.{u}} (h : X ⊆ Y)
    (k : ∀ x ∈ Y, x ∈ V (dlt δ X) → x ∈ X) : EndExt δ Y X :=
  ⟨h, ZFSet.ext fun x => by
    simp only [ZFSet.mem_inter]; exact ⟨fun ⟨a, b⟩ => ⟨h a, b⟩, fun ⟨a, b⟩ => ⟨k x a b, b⟩⟩⟩

theorem EndExt.back {δ : Ordinal.{u}} {Y X x : ZFSet.{u}} (h : EndExt δ Y X) (hx : x ∈ Y)
    (hv : x ∈ V (dlt δ X)) : x ∈ X := by
  have : x ∈ Y ∩ V (dlt δ X) := ZFSet.mem_inter.2 ⟨hx, hv⟩
  rw [← h.2] at this
  exact (ZFSet.mem_inter.1 this).1

theorem dlt_mono {δ : Ordinal.{u}} {X Y : ZFSet.{u}} (h : X ⊆ Y) : dlt δ X ≤ dlt δ Y :=
  ZFSet.rank_mono fun _ hy => by
    obtain ⟨o, ho, hyo⟩ := ZFSet.mem_sUnion.1 hy
    exact ZFSet.mem_sUnion.2 ⟨o, ZFSet.mem_inter.2 ⟨h (ZFSet.mem_inter.1 ho).1,
      (ZFSet.mem_inter.1 ho).2⟩, hyo⟩

theorem EndExt.trans {δ : Ordinal.{u}} {Z Y X : ZFSet.{u}} (h : EndExt δ Z Y)
    (k : EndExt δ Y X) : EndExt δ Z X :=
  EndExt.mk' (fun _ a => h.1 (k.1 a)) fun _ hz hv => k.back (h.back hz (V_mono (dlt_mono k.1) hv)) hv

/-- An algebra of Notation 2.3: models are subsets of `V_θ` of size `< μ` closed under `F`,
where `μ = δ` for the full tower and `μ = ω₁` for the countable tower. -/
structure Str where
  δ : Ordinal.{u}
  θ : Ordinal.{u}
  μ : Cardinal.{u}
  reg : UncReg μ
  F : Ops.{u}
  mem : ∀ n l, F n l ∈ (V θ : ZFSet.{u})

/-- The size bound for models attached to a tower (Definition 2.4). -/
def Kind.bound : Kind → Cardinal.{u} → Cardinal.{u}
  | .full, δ => δ
  | .countable, _ => ℵ₁

namespace Str
variable (A : Str.{u})

/-- Conditions of `X(A)` (Definition 2.4). -/
def IsMod (X : ZFSet.{u}) : Prop := X ⊆ V A.θ ∧ X.card < A.μ ∧ Cl A.F X

/-- The poset `X(A)` of Definition 2.4. -/
def poset : Poset.{u} where
  C := {a : Shrink.{u} ↥(ZFSet.powerset (V A.θ : ZFSet.{u})) // A.IsMod ((equivShrink _).symm a).1}
  le a b := EndExt A.δ ((equivShrink _).symm a.1).1 ((equivShrink _).symm b.1).1
  refl _ := EndExt.refl _ _
  trans := EndExt.trans

variable {A}
/-- Underlying set of a condition. -/
def val (a : A.poset.C) : ZFSet.{u} := ((equivShrink _).symm a.1).1
/-- Package a condition. -/
def mk' {X : ZFSet.{u}} (h : A.IsMod X) : A.poset.C :=
  ⟨equivShrink _ ⟨X, ZFSet.mem_powerset.2 h.1⟩, by simpa using h⟩
@[simp] theorem val_mk' {X : ZFSet.{u}} (h : A.IsMod X) : val (mk' h) = X := by simp [val, mk']
theorem isMod (a : A.poset.C) : A.IsMod (val a) := a.2
theorem le_iff {a b : A.poset.C} : A.poset.le a b ↔ EndExt A.δ (val a) (val b) := Iff.rfl

variable (A)
/-- The hull of `S` in `A`, as a set. -/
def H (S : Set ZFSet.{u}) : ZFSet.{u} := reify (V A.θ) (hull A.F S)

theorem hull_sub {S : Set ZFSet.{u}} (hS : S ⊆ (V A.θ : ZFSet.{u})) :
    hull A.F S ⊆ (V A.θ : ZFSet.{u}) := hull_le hS fun n l _ => A.mem n l

theorem coe_H {S : Set ZFSet.{u}} (hS : S ⊆ (V A.θ : ZFSet.{u})) :
    (A.H S : Set ZFSet.{u}) = hull A.F S := coe_reify (A.hull_sub hS)

theorem mem_H {S : Set ZFSet.{u}} (hS : S ⊆ (V A.θ : ZFSet.{u})) {x} :
    x ∈ A.H S ↔ x ∈ hull A.F S := by
  rw [← coe_H A hS]; rfl

theorem isMod_H {S : Set ZFSet.{u}} (hS : S ⊆ (V A.θ : ZFSet.{u})) (hs : SizeLt A.μ S) :
    A.IsMod (A.H S) := by
  refine ⟨ZFSet.sep_subset, ?_, ?_⟩
  · rw [← sizeLt_coe, A.coe_H hS]; exact sizeLt_hull A.reg _ hs
  · rw [A.coe_H hS]; exact cl_hull _ _



/-- Lemma 2.7: `X*` is `δ`-directed closed (resp. `ω₁`-directed closed). -/
theorem directedClosed : A.poset.DirectedClosed A.μ := by
  intro D hne hD hd
  let U : ZFSet.{u} := reify (V A.θ) (⋃ d : D, (val d.1 : Set ZFSet.{u}))
  have mU : ∀ x, x ∈ U ↔ ∃ d ∈ D, x ∈ val d := fun x => by
    rw [mem_reify, Set.mem_iUnion]
    exact ⟨fun ⟨_, d, h⟩ => ⟨d.1, d.2, h⟩, fun ⟨d, hd, h⟩ => ⟨(isMod d).1 h, ⟨d, hd⟩, h⟩⟩
  have fin : ∀ l : List ZFSet.{u}, (∀ x ∈ l, x ∈ U) → ∃ d ∈ D, ∀ x ∈ l, x ∈ val d := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨_, hne.some_mem, by simp⟩
    | cons x l ih =>
      intro hl
      obtain ⟨d, hd1, hx⟩ := (mU x).1 (hl x (by simp))
      obtain ⟨e, he, hle⟩ := ih fun y hy => hl y (by simp [hy])
      obtain ⟨r, hr, h1, h2⟩ := hd d hd1 e he
      exact ⟨r, hr, List.forall_mem_cons.2 ⟨h1.1 hx, fun y hy => h2.1 (hle y hy)⟩⟩
  have mod : A.IsMod U := by
    refine ⟨ZFSet.sep_subset, sizeLt_coe.1 ?_, fun n l hl => ?_⟩
    · have hc : (U : Set ZFSet.{u}) = ⋃ d : ULift.{u + 1} D, (val d.down.1 : Set ZFSet.{u}) :=
        Set.ext fun x => by
          rw [Set.mem_iUnion]
          exact (mU x).trans ⟨fun ⟨d, a, b⟩ => ⟨⟨⟨d, a⟩⟩, b⟩, fun ⟨d, b⟩ => ⟨_, d.down.2, b⟩⟩
      rw [hc]
      exact sizeLt_iUnion A.reg (by simpa [Lt'] using hD) _ fun d => sizeLt_coe.2 (isMod d.down.1).2.1
    · obtain ⟨d, hd1, h⟩ := fin l hl
      exact (mU _).2 ⟨d, hd1, (isMod d).2.2 n l h⟩
  refine ⟨mk' mod, fun d hd1 => ?_⟩
  rw [le_iff, val_mk']
  refine EndExt.mk' (fun x hx => (mU x).2 ⟨d, hd1, hx⟩) fun x hx hv => ?_
  obtain ⟨e, he, hxe⟩ := (mU x).1 hx
  obtain ⟨r, _, h1, h2⟩ := hd d hd1 e he
  exact EndExt.back h1 (h2.1 hxe) hv

end Str

theorem guard_mem {θ : Ordinal.{u}} (hθ : IsLimitOrd θ) (F : Ops.{u}) (n l) :
    guard θ F n l ∈ (V θ : ZFSet.{u}) := into_mem (limit_empty_mem hθ)

theorem base_mem {θ : Ordinal.{u}} (hθ : IsLimitOrd θ) (c : Ops.{u}) (n l) :
    baseOps θ c n l ∈ (V θ : ZFSet.{u}) := by
  have h0 := limit_empty_mem hθ
  refine both_mem (fun _ _ => witness_mem h0 _) (both_mem (fun _ _ => into_mem h0) (guard_mem hθ c)) n l

theorem exp_mem (E : Exp.{u}) (hB : ∀ n l, E.base n l ∈ (V E.θ : ZFSet.{u}))
    (hθ : IsLimitOrd E.θ) (n l) : E.ops n l ∈ (V E.θ : ZFSet.{u}) :=
  both_mem hB (fun _ _ => into_mem (limit_empty_mem hθ)) n l

/-- The structure determined by an expansion. -/
def Exp.str (E : Exp.{u}) (δ : Ordinal.{u}) (μ : Cardinal.{u}) (reg : UncReg μ)
    (mem : ∀ n l, E.ops n l ∈ (V E.θ : ZFSet.{u})) : Str.{u} := ⟨δ, E.θ, μ, reg, E.ops, mem⟩


/-- The data relating the large algebra `A*` and its truncation `A_*` (Notation 2.3). -/
structure Pair where
  E : Exp.{u}
  A : Str.{u}
  B : Str.{u}
  hA : A.F = E.ops
  hθA : A.θ = E.θ
  hδ : B.δ = A.δ
  hμ : B.μ = A.μ
  le : B.θ ≤ E.θ
  low : A.δ ≤ B.θ
  lad : Ladder B.θ E.stage
  read : ∀ S, Cl B.F S → Reads B.θ S
  /-- The trace on `V_σ` of a submodel of the large algebra is a submodel of the small one. -/
  down : ∀ X, A.IsMod X → Cl B.F (X ∩ V B.θ : ZFSet.{u})

namespace Pair
variable (P : Pair.{u})

theorem isMod_Pi (a : P.A.poset.C) : P.B.IsMod (Str.val a ∩ V P.B.θ) :=
  ⟨fun _ h => (ZFSet.mem_inter.1 h).2,
    (ZFSet.card_mono (y := Str.val a) fun _ h => (ZFSet.mem_inter.1 h).1).trans_lt
      (P.hμ ▸ (Str.isMod a).2.1), P.down _ (Str.isMod a)⟩

/-- The map `Π(X) = X ∩ V_{λ^{++}+ω}` of Lemma 2.6. -/
def Pi (a : P.A.poset.C) : P.B.poset.C := Str.mk' (P.isMod_Pi a)

@[simp] theorem val_Pi (a : P.A.poset.C) : Str.val (P.Pi a) = Str.val a ∩ V P.B.θ :=
  Str.val_mk' _

theorem dlt_inter {δ σ : Ordinal.{u}} (h : δ ≤ σ) (X : ZFSet.{u}) :
    dlt δ (X ∩ V σ) = dlt δ X := by
  unfold dlt
  rw [ZFSet.ext (x := X ∩ V σ ∩ δ.toZFSet) (y := X ∩ δ.toZFSet) fun o => ?_]
  simp only [ZFSet.mem_inter]
  exact ⟨fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨⟨a, V_mono h (mem_V_iff.2
    ((ZFSet.rank_lt_of_mem b).trans_eq (Ordinal.rank_toZFSet δ)))⟩, b⟩⟩

theorem Pi_mono {a b : P.A.poset.C} (h : P.A.poset.le a b) : P.B.poset.le (P.Pi a) (P.Pi b) := by
  rw [Str.le_iff] at h ⊢
  rw [val_Pi, val_Pi]
  refine EndExt.mk' (fun _ m => ZFSet.mem_inter.2 ⟨h.1 (ZFSet.mem_inter.1 m).1,
    (ZFSet.mem_inter.1 m).2⟩) fun x hx hv => ?_
  rw [P.hδ, dlt_inter P.low] at hv
  exact ZFSet.mem_inter.2 ⟨h.back (ZFSet.mem_inter.1 hx).1 hv, (ZFSet.mem_inter.1 hx).2⟩

/-- Claim 2.6.1. -/
theorem claim_2_6_1 {X Y : ZFSet.{u}} (hX : P.A.IsMod X) (hY : P.B.IsMod Y)
    (hsub : X ∩ V P.B.θ ⊆ Y) :
    P.A.H ((X : Set ZFSet.{u}) ∪ Y) ∩ V P.B.θ = Y := by
  have hS : (X : Set ZFSet.{u}) ∪ Y ⊆ (V P.A.θ : ZFSet.{u}) :=
    Set.union_subset hX.1 fun _ m => V_mono (P.hθA ▸ P.le) (hY.1 m)
  ext x
  rw [ZFSet.mem_inter, P.A.mem_H hS]
  refine ⟨fun ⟨hx, hv⟩ => ?_, fun hy => ⟨sub_hull _ _ (Or.inr hy), hY.1 hy⟩⟩
  rw [P.hA] at hx
  have hXc : Cl P.E.ops X := P.hA ▸ hX.2.2
  refine P.E.trace hXc (N := Y) (fun r z hr hz => ?_) hx hv
  obtain ⟨j, hj, a, b⟩ := P.lad r z (fun y hy => hY.1 (hr y hy)) hz
  have R := P.read _ hY.2.2
  exact ⟨j, hj.trans_le P.le, a, b, fun g hg hgX e => e ▸ R.app g
    (hsub (ZFSet.mem_inter.2 ⟨hgX, sub_mem_V hj hg⟩)) _ (R.enc r hr (sub_mem_V hj
      (g := enc r) (fun _ m => V_transitive a m))) (e ▸ hz)⟩

/-- Lemma 2.6: `Π` is a projection. Besides being order preserving, every extension `b` of
`Π(a)` is the projection of an extension of `a`. -/
theorem projection {a : P.A.poset.C} {b : P.B.poset.C} (h : P.B.poset.le b (P.Pi a)) :
    ∃ c, P.A.poset.le c a ∧ Str.val (P.Pi c) = Str.val b := by
  rw [Str.le_iff, val_Pi] at h
  have hX := Str.isMod a
  have hY := Str.isMod b
  have hS : (Str.val a : Set ZFSet.{u}) ∪ Str.val b ⊆ (V P.A.θ : ZFSet.{u}) :=
    Set.union_subset hX.1 fun _ m => V_mono (P.hθA ▸ P.le) (hY.1 m)
  have key := P.claim_2_6_1 hX hY h.1
  refine ⟨Str.mk' (P.A.isMod_H hS (SizeLt.union P.A.reg (sizeLt_coe.2 hX.2.1)
    (sizeLt_coe.2 (P.hμ ▸ hY.2.1)))), ?_, by rwa [val_Pi, Str.val_mk']⟩
  rw [Str.le_iff, Str.val_mk']
  refine EndExt.mk' (fun _ m => (P.A.mem_H hS).2 (sub_hull _ _ (Or.inl m))) fun x hx hv => ?_
  have hvσ : x ∈ (V P.B.θ : ZFSet.{u}) := V_mono ((dlt_le _ _).trans P.low) hv
  have hy : x ∈ Str.val b := key ▸ ZFSet.mem_inter.2 ⟨hx, hvσ⟩
  rw [P.hδ] at h
  exact (ZFSet.mem_inter.1 (h.back hy (by rwa [dlt_inter P.low]))).1

end Pair


/-! ## The covering lemma -/

/-- The member of `V_δ` that `f` takes on `U`-almost all points (proof of Lemma 2.12). -/
def umean {δ : Cardinal.{u}} {Z : ZFSet.{u}} (U : Measure δ Z) (f : ZFSet.{u} → ZFSet.{u}) :
    ZFSet.{u} := witness (V δ.ord) ∅ fun y => ∀ᶠ i in U.U, f (U.pt i) = y

theorem umean_eq {δ : Cardinal.{u}} {Z : ZFSet.{u}} (U : Measure δ Z) {f : ZFSet.{u} → ZFSet.{u}}
    {y} (hy : y ∈ (V δ.ord : ZFSet.{u})) (h : ∀ᶠ i in U.U, f (U.pt i) = y) : umean U f = y := by
  obtain ⟨_, h2⟩ := witness_spec (M := V δ.ord) (P := fun y => ∀ᶠ i in U.U, f (U.pt i) = y) ∅ ⟨y, hy, h⟩
  obtain ⟨i, a, b⟩ := (h2.and h).exists
  exact a.symm.trans b

instance : Countable Tm := Tm.code_inj.countable

/-- `P_δ(Z)`. -/
def small (δ : Cardinal.{u}) (Z : ZFSet.{u}) : ZFSet.{u} := ZFSet.sep (·.card < δ) (ZFSet.powerset Z)

/-- The set `D_x` of Lemma 2.12. -/
def Covers {A : Str.{u}} (δ : Cardinal.{u}) (Z x : ZFSet.{u}) (a : A.poset.C) : Prop :=
  ∃ y ∈ Str.val a, y ∈ small δ Z ∧ x ∈ y

/-- Intersecting over all terms with parameters from a small set %%X%%. -/
theorem ae_terms {δ : Cardinal.{u}} {Z : ZFSet.{u}} (U : Measure δ Z) (hδ : UncReg δ)
    {X : ZFSet.{u}} (hs : X.card < δ) (P : Tm → List ZFSet.{u} → U.I → Prop)
    (h : ∀ t l, (∀ y ∈ l, y ∈ X) → ∀ᶠ i in U.U, P t l i) :
    ∀ᶠ i in U.U, ∀ t l, (∀ y ∈ l, y ∈ X) → P t l i := by
  let Ix := Shrink.{u} ↥X
  let get : List Ix → List ZFSet.{u} := List.map fun a => ((equivShrink _).symm a).1
  have hg : ∀ l, ∀ y ∈ get l, y ∈ X := fun l y hy => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hy; exact ((equivShrink _).symm a).2
  have hIx : #(ULift.{u} Tm × List Ix) < δ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    refine Cardinal.mul_lt_of_lt hδ.gt.le ?_ ((Cardinal.mk_list_le_max _).trans_lt (max_lt hδ.gt hs))
    exact (Cardinal.mk_le_aleph0).trans_lt hδ.gt
  have := U.inter hIx (P := fun q i => P q.1.down (get q.2) i) fun q => h _ _ (hg _)
  have back : ∀ l : List ZFSet.{u}, (∀ y ∈ l, y ∈ X) → ∃ l', get l' = l := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons y l ih =>
      intro hl
      obtain ⟨l', e⟩ := ih fun z hz => hl z (by simp [hz])
      exact ⟨equivShrink _ ⟨y, hl y (by simp)⟩ :: l', by simp [get] at e ⊢; exact e⟩
  filter_upwards [this] with i hi t l hl
  obtain ⟨l', rfl⟩ := back l hl
  exact hi (⟨t⟩, l')


/-- The heart of Lemma 2.12: for a stage `β < δ` and `U`-almost every point, adjoining that
point to `X` adds nothing in `V_β`. -/
theorem ae_trace {δ : Cardinal.{u}} {Z : ZFSet.{u}} (U : Measure δ Z)
    (hδ : IsStronglyInaccessible δ) (E : Exp.{u}) (hq : E.quote 0 = umean U)
    (hθ : δ.ord ≤ E.θ) {X : ZFSet.{u}} (hX : Cl E.ops X) (hs : X.card < δ)
    {β : Ordinal.{u}} (hβ : β < δ.ord) :
    ∀ᶠ i in U.U, ∀ x ∈ hull E.ops ((X : Set ZFSet.{u}) ∪ {U.pt i}), x ∈ V β → x ∈ X := by
  have hW : (V β : ZFSet.{u}).card < δ := hδ.card_lt (V_mem_V_iff.2 hβ)
  have G : ∀ t m l, (∀ y ∈ l, y ∈ X) → ∀ᶠ i in U.U,
      E.fn1 t m l (U.pt i) ∈ V β → E.fn1 t m l (U.pt i) ∈ X := by
    intro t m l hl
    by_cases h : ∀ᶠ i in U.U, E.fn1 t m l (U.pt i) ∈ V β
    · obtain ⟨y, ⟨j, rfl⟩, hy⟩ := U.const hW (fun j : Shrink.{u} ↥(V β : ZFSet.{u}) =>
        ((equivShrink _).symm j).1) (fun i => E.fn1 t m l (U.pt i)) (h.mono fun i hi =>
          ⟨equivShrink _ ⟨_, hi⟩, by simp⟩)
      have hyd := V_mono hβ.le ((equivShrink _).symm j).2
      have hyX := E.quote_mem hX 0 t m hl (by rw [hq, umean_eq U hyd hy]; exact V_mono hθ hyd)
      rw [hq, umean_eq U hyd hy] at hyX
      exact hy.mono fun i hi _ => hi ▸ hyX
    · exact (Ultrafilter.eventually_not.2 h).mono fun i hi h' => (hi h').elim
  let P : Tm → List ZFSet.{u} → U.I → Prop := fun c l i => match c with
    | .app m t => E.fn1 t m l (U.pt i) ∈ V β → E.fn1 t m l (U.pt i) ∈ X
    | _ => True
  have hall := ae_terms U ⟨hδ.aleph0_lt, hδ.regular⟩ hs P fun c l hl => by
    cases c
    case app m t => exact G t m l hl
    all_goals exact Filter.Eventually.of_forall fun _ => trivial
  filter_upwards [hall] with i hi x hx hxβ
  obtain ⟨t, l, r, hl, hr, _, rfl⟩ := derived_of_mem_hull hx
  have e : E.fn1 t r.length l (U.pt i) = t.ev E.ops l r := by
    rw [Exp.fn1, ← List.eq_replicate_iff.2 ⟨rfl, hr⟩]
  have : E.fn1 t r.length l (U.pt i) ∈ V β → E.fn1 t r.length l (U.pt i) ∈ X := hi (.app r.length t) l hl
  rw [e] at this
  exact this hxβ

theorem dlt_lt {δ : Cardinal.{u}} (hδ : IsStronglyInaccessible δ) {X : ZFSet.{u}}
    (hs : X.card < δ) : dlt δ.ord X < δ.ord := by
  let Y := X ∩ δ.ord.toZFSet
  have hY : Y.card < δ := (ZFSet.card_mono (y := X) fun _ h => (ZFSet.mem_inter.1 h).1).trans_lt hs
  have := hδ.range_mem (ι := Shrink.{u} ↥Y) hY (fun j => ((equivShrink _).symm j).1) fun j =>
    mem_V_iff.2 ((ZFSet.rank_lt_of_mem (ZFSet.mem_inter.1 ((equivShrink _).symm j).2).2).trans_eq
      (Ordinal.rank_toZFSet _))
  refine ((ZFSet.rank_sUnion_le Y).trans (ZFSet.rank_mono fun y hy => ?_)).trans_lt (mem_V_iff.1 this)
  have := ZFSet.mem_range_self (f := fun j : Shrink.{u} ↥Y => ((equivShrink _).symm j).1)
    (equivShrink _ ⟨y, hy⟩)
  simpa using this

section
variable {δ : Cardinal.{u}} {Z : ZFSet.{u}}

theorem covering_open (A : Str.{u}) (x : ZFSet.{u}) : A.poset.IsOpen (Covers δ Z x) :=
  fun _ _ ⟨y, hy, h⟩ hle => ⟨y, (Str.le_iff.1 hle).1 hy, h⟩

/-- Lemma 2.12 (Covering), density: for each `x ∈ V_Θ` the set `D_x` is dense. The
proof, as written by Poveda, concerns models of size `< δ`, i.e. the full tower. -/
theorem covering_dense (U : Measure δ Z) (hδ : IsStronglyInaccessible δ) (E : Exp.{u})
    (mem : ∀ n l, E.ops n l ∈ (V E.θ : ZFSet.{u})) (hq : E.quote 0 = umean U)
    (hθ : δ.ord ≤ E.θ) (hZ : Z ∈ (V E.θ : ZFSet.{u})) {x : ZFSet.{u}} (hx : x ∈ Z) :
    (E.str δ.ord δ ⟨hδ.aleph0_lt, hδ.regular⟩ mem).poset.Dense (Covers δ Z x) := by
  intro a
  obtain ⟨hc, hs, hX⟩ := Str.isMod a
  obtain ⟨i, h1, h2⟩ := ((U.fine x hx).and (ae_trace U hδ E hq hθ hX hs (dlt_lt hδ hs))).exists
  let A := E.str δ.ord δ ⟨hδ.aleph0_lt, hδ.regular⟩ mem
  have hS : (Str.val a : Set ZFSet.{u}) ∪ {U.pt i} ⊆ (V A.θ : ZFSet.{u}) :=
    Set.union_subset hc (Set.singleton_subset_iff.2 (V_subset_of_mem (U.sub i) hZ))
  have hm := A.isMod_H hS (SizeLt.union A.reg (sizeLt_coe.2 hs) (sizeLt_single A.reg _))
  refine ⟨Str.mk' hm, ?_, U.pt i, ?_, ZFSet.mem_sep.2 ⟨ZFSet.mem_powerset.2 (U.sub i), U.small i⟩, h1⟩
  · rw [Str.le_iff, Str.val_mk']
    exact EndExt.mk' (fun _ m => (A.mem_H hS).2 (sub_hull _ _ (Or.inl m)))
      fun y hy => h2 y ((A.mem_H hS).1 hy)
  · rw [Str.val_mk']
    exact (A.mem_H hS).2 (sub_hull _ _ (Or.inr rfl))

end

/-! ## Concrete algebras -/

theorem isLimit_add_omega (α : Ordinal.{u}) : IsLimitOrd (α + Ordinal.omega0) :=
  (isLimitOrd_iff_isSuccLimit _).2 (Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0)

/-- The standard expansion over `V_θ`. -/
def Exp.std (θ : Ordinal.{u}) (c : Ops.{u}) (st : ℕ → Ordinal.{u})
    (q : ℕ → (ZFSet.{u} → ZFSet.{u}) → ZFSet.{u}) : Exp.{u} := ⟨θ, baseOps θ c, st, q⟩

theorem Exp.std_mem {θ : Ordinal.{u}} (hθ : IsLimitOrd θ) (c st q) (n l) :
    (Exp.std θ c st q).ops n l ∈ (V θ : ZFSet.{u}) := exp_mem (Exp.std θ c st q) (base_mem hθ c) hθ n l

theorem Exp.cl_base {E : Exp.{u}} {S} (h : Cl E.ops S) : Cl E.base S :=
  fun n l hl => by simpa [Exp.ops, both_l] using h (2 * n) l hl

theorem Exp.reads {θ σ : Ordinal.{u}} (h : σ ≤ θ) {c st q} {S : Set ZFSet.{u}}
    (hS : Cl (Exp.std θ c st q).ops S) : Reads σ S := reads_base h c (cl_left hS)

/-- Submodels of a standard expansion are elementary in `(V_θ, ∈)`. -/
theorem Exp.elem {θ : Ordinal.{u}} {c st q} {X : ZFSet.{u}} (hX : X ⊆ V θ)
    (hS : Cl (Exp.std θ c st q).ops X) : IsElementarySubstructure X (V θ) :=
  elem_of_skolem hX (cl_left (cl_left hS))

theorem down_aux {θ σ : Ordinal.{u}} (hle : σ ≤ θ) {F G : Ops.{u}}
    (hF : ∀ n l, F n l ∈ (V σ : ZFSet.{u})) {X : ZFSet.{u}}
    (hX : Cl (baseOps θ (both (guard σ F) G)) X) : Cl F (X ∩ V σ : ZFSet.{u}) := by
  intro n l hl
  have := hX (2 * (2 * (2 * n) + 1) + 1) l fun y hy => (ZFSet.mem_inter.1 (hl y hy)).1
  simp only [baseOps, both_r] at this
  simp only [guard, both_l] at this
  rw [into_eq (hF n l), into_eq (V_mono hle (hF n l))] at this
  exact ZFSet.mem_inter.2 ⟨this, hF n l⟩

/-- The pair of algebras of Notation 2.3 with lower height `α + ω`, where `α` plays the role
of `λ^{++}`. The upper algebra contains the operations of the lower one. -/
def Pair.std {δ : Cardinal.{u}} (hδ : IsStronglyInaccessible δ) {α θ : Ordinal.{u}}
    (hα : δ.ord ≤ α) (hθ : IsLimitOrd θ) (hle : α + Ordinal.omega0 ≤ θ) (c d : Ops.{u})
    (q : ℕ → (ZFSet.{u} → ZFSet.{u}) → ZFSet.{u}) : Pair.{u} :=
  let σ := α + Ordinal.omega0
  let E0 := Exp.std σ c (fun _ => δ.ord) fun _ _ => ∅
  let E := Exp.std θ (both (guard σ E0.ops) d) (fun n => α + n) q
  { E := E
    A := E.str δ.ord δ ⟨hδ.aleph0_lt, hδ.regular⟩ (Exp.std_mem hθ _ _ _)
    B := E0.str δ.ord δ ⟨hδ.aleph0_lt, hδ.regular⟩ (Exp.std_mem (isLimit_add_omega α) _ _ _)
    hA := rfl, hθA := rfl, hδ := rfl, hμ := rfl, le := hle
    low := le_self_add.trans' hα
    lad := ladder_omega α
    read := fun _ h => Exp.reads le_rfl h
    down := fun _ hX => down_aux hle (Exp.std_mem (isLimit_add_omega α) c _ _) (G := d)
      (Exp.cl_base (E := E) hX.2.2) }

end

end ImOdLc.Poveda
