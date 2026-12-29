module

public import ImOdLc.InternalEmbeddings

/-!
# Critical sequences of exact embeddings

Embeddings of the form appearing in Definition 2.1 and Definition 2.4 of
Aguilera–Bagaria–Lücke, their critical sequences, and the consequences of Kunen's
inconsistency used in Section 2: `λ` is the supremum of the critical sequence, and
 the remark after Definition 2.4 on countable cofinality.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc

/-- `J` is an *exact embedding at `λ`*: `V_λ ∪ {λ} ⊆ X`, `j(λ) = λ` and `j ↾ λ ≠ id`.
This is the shape required in Definition 2.1(i) and Definition 2.4. -/
structure ExactEmb {X M : ZFSet.{u}} (J : SubEmb X M) (lam : Ordinal.{u}) : Prop where
  sub : (V lam : ZFSet.{u}) ⊆ X
  mem : lam.toZFSet ∈ X
  fix : J.ap lam.toZFSet = lam.toZFSet
  moved : ∃ α < lam, J.ap α.toZFSet ≠ α.toZFSet

/-- The embedding fixes every ordinal below `β`. -/
def SubEmb.FixesBelow {X M : ZFSet.{u}} (J : SubEmb X M) (β : Ordinal.{u}) : Prop :=
  ∀ γ < β, J.ap γ.toZFSet = γ.toZFSet

/-- A limit stage above `ω` reflecting the relations used around Kunen's theorem. -/
structure ReadyStage (ζ : Ordinal.{u}) : Prop where
  lim : IsLimitOrd ζ
  omega : Ordinal.omega0 < ζ
  kunen : KunenReady (V ζ)

/-- Relation: the distinguished set bounds from above all values in `a 2` of the graph `a 1`
on `a 0`, and is the least such ordinal. -/
def SeqBound (o s lam b : ZFSet.{u}) : Prop := ∀ i ∈ o, ∀ y ∈ lam, GraphMem s i y → y ∈ b

def SupRel (b o s lam : ZFSet.{u}) : Prop :=
  b ∈ lam ∧ SeqBound o s lam b ∧ ∀ c ∈ b, ¬ SeqBound o s lam c

/-- Relation: `b` is the least member of `lam` strictly above the range of `s`. -/
def supRel : VRel.{u} 3 := fun b a => SupRel b (a 0) (a 1) (a 2)

theorem UniformDef.seqBound {α : Type} (o s l b : α) : UniformDef (InV.{u})
    (fun _ (a : α → ZFSet.{u}) => SeqBound (a o) (a s) (a l) (a b)) := by
  unfold SeqBound; definability

theorem supRel_def : VRel.Definable.{u} supRel := by
  change UniformDef InV fun _ (v : Option (Fin 3) → ZFSet.{u}) =>
    SupRel (v none) (v (some 0)) (v (some 1)) (v (some 2))
  unfold SupRel; definability

/-- Relation: the distinguished set is a subset of `a 0`. -/
def subsetRel : VRel.{u} 1 := fun x a => x ⊆ a 0

/-- Relation: the distinguished set is the stage `V_{a 0}`. -/
def stageRel : VRel.{u} 1 := fun w a => VCert (Univ : ZFClass.{u}) (a 0) w

theorem stageRel_def : VRel.Definable.{u} stageRel :=
  VDef.of (UniformDef.vCertD (some 0) none)

/-- Relations used to analyze critical sequences. -/
def exactRels : List AnyVRel.{u} := [⟨3, supRel⟩, ⟨1, stageRel⟩, ⟨1, subsetRel⟩]

theorem exactRels_def : ∀ R ∈ exactRels.{u}, R.2.Definable := by
  simp only [exactRels, List.forall_mem_cons]
  refine ⟨supRel_def, stageRel_def, UniformDef.subset none (some 0), ?_⟩
  simp

/-- A ready stage also reflecting `exactRels`. -/
structure ExactStage (ζ : Ordinal.{u}) : Prop extends ReadyStage ζ where
  sup : ExpressedIn (V ζ) supRel
  stage : ExpressedIn (V ζ) stageRel
  subset : ExpressedIn (V ζ) subsetRel

/-- Choose a stage above `α` and `ω` ready for Kunen's argument and reflecting `Rs`. -/
theorem exists_readyStage (Rs : List AnyVRel.{u}) (hRs : ∀ R ∈ Rs, R.2.Definable)
    (α : Ordinal.{u}) : ∃ ζ, α < ζ ∧ ReadyStage ζ ∧ ∀ R ∈ Rs, ExpressedIn (V ζ) R.2 := by
  obtain ⟨ζ, h, hl, hr⟩ := exists_reflecting_stage (kunenRels ++ Rs)
    (fun R m => (List.mem_append.1 m).elim (kunenRels_def R) (hRs R)) (max α Ordinal.omega0)
  exact ⟨ζ, (le_max_left _ _).trans_lt h, ⟨hl, (le_max_right _ _).trans_lt h,
    fun R m => hr R (List.mem_append_left _ m)⟩, fun R m => hr R (List.mem_append_right _ m)⟩

theorem exists_exactStage (Rs : List AnyVRel.{u}) (hRs : ∀ R ∈ Rs, R.2.Definable)
    (α : Ordinal.{u}) : ∃ ζ, α < ζ ∧ ExactStage ζ ∧ ∀ R ∈ Rs, ExpressedIn (V ζ) R.2 := by
  obtain ⟨ζ, h, R, r⟩ := exists_readyStage (exactRels ++ Rs)
    (fun R m => (List.mem_append.1 m).elim (exactRels_def R) (hRs R)) α
  exact ⟨ζ, h, ⟨R, r ⟨3, supRel⟩ (by simp [exactRels]), r ⟨1, stageRel⟩ (by simp [exactRels]),
    r ⟨1, subsetRel⟩ (by simp [exactRels])⟩, fun R m => r R (List.mem_append_right _ m)⟩

theorem one_param {P : ZFSet.{u} → Prop} {x : ZFSet.{u}} (h : P x) :
    ∀ i, P ((![x] : Fin 1 → ZFSet.{u}) i) := fun i => match i with | 0 => h

theorem three_params {P : ZFSet.{u} → Prop} {x y z : ZFSet.{u}} (h : P x) (k : P y) (l : P z) :
    ∀ i, P ((![x, y, z] : Fin 3 → ZFSet.{u}) i) := fun i => match i with
  | 0 => h | 1 => k | 2 => l

theorem comp_three (f : ZFSet.{u} → ZFSet.{u}) (x y z : ZFSet.{u}) :
    (fun i => f (![x, y, z] i)) = ![f x, f y, f z] := by
  funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl

section
variable {X M : ZFSet.{u}} {J : SubEmb X M} {lam : Ordinal.{u}}

theorem omega_mem_V_of {ζ : Ordinal.{u}} (h : Ordinal.omega0 < ζ) :
    (ZFSet.omega : ZFSet.{u}) ∈ V ζ := by
  rw [← toZFSet_omega0]; exact toZFSet_mem_V_iff.2 h

namespace ExactEmb

theorem omem (h : ExactEmb J lam) {α : Ordinal.{u}} (hα : α < lam) : α.toZFSet ∈ X :=
  h.sub (toZFSet_mem_V_iff.2 hα)

theorem apO (h : ExactEmb J lam) {α : Ordinal.{u}} (hα : α < lam) :
    J.ap α.toZFSet = (J.ord α).toZFSet := (J.ap_below h.mem h.fix hα (h.omem hα)).1
theorem ordLt (h : ExactEmb J lam) {α : Ordinal.{u}} (hα : α < lam) : J.ord α < lam :=
  (J.ap_below h.mem h.fix hα (h.omem hα)).2
theorem leOrd (h : ExactEmb J lam) {α : Ordinal.{u}} (hα : α < lam) : α ≤ J.ord α :=
  J.le_ord h.mem h.fix (fun _ => h.omem) α hα
theorem ordMono (h : ExactEmb J lam) {α γ : Ordinal.{u}} (l : α < γ) (g : γ < lam) :
    J.ord α < J.ord γ := J.ord_lt_ord h.mem h.fix (fun _ => h.omem) l g
theorem ordMono' (h : ExactEmb J lam) {α γ : Ordinal.{u}} (l : α ≤ γ) (g : γ < lam) :
    J.ord α ≤ J.ord γ := l.eq_or_lt.elim (fun e => e ▸ le_rfl) fun l => (h.ordMono l g).le
theorem fixed_iff (h : ExactEmb J lam) {α : Ordinal.{u}} (hα : α < lam) :
    J.ap α.toZFSet = α.toZFSet ↔ J.ord α = α := J.ord_eq_iff h.mem h.fix hα (h.omem hα)
theorem lam_lt {ζ : Ordinal.{u}} {J : SubEmb X (V ζ)} (h : ExactEmb J lam) : lam < ζ :=
  toZFSet_mem_V_iff.1 (J.subset h.mem)

end ExactEmb

/-- The critical point of `J` below `λ`. -/
noncomputable def SubEmb.crit (J : SubEmb X M) (lam : Ordinal.{u}) : Ordinal.{u} :=
  sInf {α | α < lam ∧ J.ap α.toZFSet ≠ α.toZFSet}

/-- The critical sequence crit(j), j(crit(j)), j(j(crit(j))), ... -/
noncomputable def SubEmb.critSeq (J : SubEmb X M) (lam : Ordinal.{u}) (n : ℕ) : Ordinal.{u} :=
  J.ord^[n] (J.crit lam)

/-- The supremum of the critical sequence. -/
noncomputable def SubEmb.critSup (J : SubEmb X M) (lam : Ordinal.{u}) : Ordinal.{u} :=
  ⨆ n, J.critSeq lam n

/-- For an increasing sequence, `SupRel` picks out its supremum. -/
theorem supRel_iff {lam μ : Ordinal.{u}} (f : ℕ → Ordinal.{u}) (hf : ∀ n, f n < lam)
    (hn : ∀ n, ∃ m, f n < f m) {s b : ZFSet.{u}}
    (hs : ∀ (n : ℕ) y, GraphMem s (natSet n) y → y = (f n).toZFSet)
    (hs' : ∀ n : ℕ, GraphMem s (natSet n) (f n).toZFSet)
    (hμ : ⨆ n, f n = μ) (hb : b ∈ lam.toZFSet) :
    SupRel b ZFSet.omega s lam.toZFSet ↔ b = μ.toZFSet := by
  have bnd : ∀ c : Ordinal.{u}, SeqBound ZFSet.omega s lam.toZFSet c.toZFSet ↔ μ ≤ c := by
    intro c
    rw [← hμ, Ordinal.iSup_le_iff]
    constructor
    · intro k n
      obtain ⟨m, hm⟩ := hn n
      exact (hm.trans ((toZFSet_mem_iff _ _).1 (k _ (natSet_mem_omega m) _
        ((toZFSet_mem_iff _ _).2 (hf m)) (hs' m)))).le
    · intro k i hi y _ g
      obtain ⟨n, rfl⟩ := mem_omega_iff.1 hi
      obtain ⟨m, hm⟩ := hn n
      exact hs n y g ▸ (toZFSet_mem_iff _ _).2 (hm.trans_le (k m))
  have least : ∀ c : Ordinal.{u}, (∀ d ∈ c.toZFSet, ¬ SeqBound ZFSet.omega s lam.toZFSet d) ↔
      ¬ μ < c := fun c =>
    ⟨fun k l => k _ ((toZFSet_mem_iff _ _).2 l) ((bnd μ).2 le_rfl), fun k d hd q => by
      obtain ⟨e, he, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hd
      exact k (((bnd e).1 q).trans_lt he)⟩
  obtain ⟨c, hc, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hb
  rw [SupRel, bnd, least, Ordinal.toZFSet_injective.eq_iff]
  exact ⟨fun ⟨_, l1, l2⟩ => le_antisymm (not_lt.1 l2) l1,
    fun e => ⟨hb, e ▸ le_rfl, e ▸ lt_irrefl μ⟩⟩

namespace ExactEmb

theorem crit_spec (h : ExactEmb J lam) :
    J.crit lam < lam ∧ J.ap (J.crit lam).toZFSet ≠ (J.crit lam).toZFSet :=
  csInf_mem (s := {α | α < lam ∧ J.ap α.toZFSet ≠ α.toZFSet}) h.moved

theorem fixesBelow_crit (h : ExactEmb J lam) : J.FixesBelow (J.crit lam) := fun γ l => by
  by_contra ne
  exact not_le.2 l (csInf_le' (s := {α | α < lam ∧ J.ap α.toZFSet ≠ α.toZFSet})
    ⟨l.trans h.crit_spec.1, ne⟩)

theorem critSeq_succ (n : ℕ) : J.critSeq lam (n + 1) = J.ord (J.critSeq lam n) :=
  Function.iterate_succ_apply' _ _ _

theorem critSeq_spec (h : ExactEmb J lam) (n : ℕ) :
    J.critSeq lam n < lam ∧ J.critSeq lam n < J.ord (J.critSeq lam n) := by
  induction n with
  | zero =>
    obtain ⟨l, ne⟩ := h.crit_spec
    exact ⟨l, (h.leOrd l).lt_of_ne fun e => ne ((h.fixed_iff l).2 e.symm)⟩
  | succ n ih => rw [critSeq_succ]; exact ⟨h.ordLt ih.1, h.ordMono ih.2 (h.ordLt ih.1)⟩

theorem critSeq_strictMono (h : ExactEmb J lam) : StrictMono (J.critSeq lam) :=
  strictMono_nat_of_lt_succ fun n => by rw [critSeq_succ]; exact (h.critSeq_spec n).2

end ExactEmb
end

section
variable {X : ZFSet.{u}} {ζ lam : Ordinal.{u}} {J : SubEmb X (V ζ)}
namespace ExactEmb

/-- A fixed ordinal `crit < μ` with `ω^μ ⊆ X` is impossible. -/
theorem moves_of_kunen (h : ExactEmb J lam) (R : ReadyStage ζ) {μ : Ordinal.{u}}
    (hc : J.crit lam < μ) (hμζ : μ < ζ) (hw : ZFSet.omega ⊆ X) (hsub : μ.toZFSet ⊆ X)
    (hseq : assignments μ.toZFSet ⊆ X) (hm : μ.toZFSet ∈ X) : J.ap μ.toZFSet ≠ μ.toZFSet :=
  fun f => h.crit_spec.2 (kunen_inconsistency J R.lim R.kunen R.omega hμζ hw hsub hseq hm f _
    ((toZFSet_mem_iff _ _).2 hc))

/-- If all predecessors of `α < λ` are fixed and `α` is zero or a successor, `α` is fixed. -/
theorem fixed_of_not_limit (h : ExactEmb J lam) (R : ReadyStage ζ) {α : Ordinal.{u}}
    (hα : α < lam) (hf : J.FixesBelow α) (hn : ¬ IsLimitOrd α) : J.ap α.toZFSet = α.toZFSet := by
  have h1 : ExpressedIn (V ζ) memRel' := R.kunen ⟨1, memRel'⟩ (by simp [kunenRels])
  have h2 : ExpressedIn (V ζ) betweenRel := R.kunen ⟨2, betweenRel⟩ (by simp [kunenRels])
  by_contra ne
  have lt := (h.leOrd hα).lt_of_ne fun e => ne ((h.fixed_iff hα).2 e.symm)
  have m2 : α.toZFSet ∈ J.ap α.toZFSet := by rw [h.apO hα]; exact (toZFSet_mem_iff _ _).2 lt
  have mV := J.subset (h.omem hα)
  rcases ordinal_zero_or_succ_or_limit α with rfl | ⟨β, rfl⟩ | l
  · obtain ⟨x, _, hx⟩ := J.witness_map h1 (a := fun _ => (0 : Ordinal.{u}).toZFSet)
      (fun _ => h.omem hα) ⟨_, mV, m2⟩
    obtain ⟨_, l', _⟩ := Ordinal.mem_toZFSet_iff.1 hx
    exact not_lt_zero l'
  · have hb := lt_add_one β
    obtain ⟨x, _, x1, x2⟩ := J.witness_map h2 (a := ![β.toZFSet, (β + 1).toZFSet])
      (two_params (P := (· ∈ X)) (h.omem (hb.trans hα)) (h.omem hα))
      ⟨_, mV, by rw [SubEmb.comp_two, hf β hb]; exact ⟨(toZFSet_mem_iff _ _).2 hb, m2⟩⟩
    obtain ⟨γ, g2, rfl⟩ := Ordinal.mem_toZFSet_iff.1 x2
    exact not_le.2 ((toZFSet_mem_iff _ _).1 x1) (Order.lt_add_one_iff.1 g2)
  · exact hn l

theorem crit_limit (h : ExactEmb J lam) (R : ReadyStage ζ) : IsLimitOrd (J.crit lam) := by
  by_contra n
  exact h.crit_spec.2 (h.fixed_of_not_limit R h.crit_spec.1 h.fixesBelow_crit n)

theorem omega_facts (_ : ExactEmb J lam) (R : ReadyStage ζ) :
    (ZFSet.omega : ZFSet.{u}) ∈ X ∧ J.ap ZFSet.omega = ZFSet.omega :=
  J.fix_omega (R.kunen ⟨0, omegaRel⟩ (by simp [kunenRels])) (omega_mem_V_of R.omega)

theorem omega_lt_crit (h : ExactEmb J lam) (R : ReadyStage ζ) : Ordinal.omega0 < J.crit lam := by
  refine (Ordinal.omega0_le_of_isSuccLimit
    ((isLimitOrd_iff_isSuccLimit _).1 (h.crit_limit R))).lt_of_ne fun e => h.crit_spec.2 ?_
  rw [← e, toZFSet_omega0]; exact (h.omega_facts R).2

theorem omega_lt (h : ExactEmb J lam) (R : ReadyStage ζ) : Ordinal.omega0 < lam :=
  (h.omega_lt_crit R).trans h.crit_spec.1


theorem critSeq_lt_sup (h : ExactEmb J lam) (n : ℕ) : J.critSeq lam n < J.critSup lam :=
  (h.critSeq_strictMono n.lt_succ_self).trans_le (Ordinal.le_iSup (J.critSeq lam) (n + 1))

theorem critSup_limit (h : ExactEmb J lam) : IsLimitOrd (J.critSup lam) := by
  refine ⟨(lt_of_le_of_lt zero_le (h.critSeq_lt_sup 0)).ne', fun β hβ => ?_⟩
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hβ
  exact (Order.add_one_le_of_lt hn).trans_lt (h.critSeq_lt_sup n)

/-- Kunen's inconsistency below λ, inside the stage V_μ for a limit μ above crit(j). -/
theorem moved_limit (h : ExactEmb J lam) (R : ReadyStage ζ) {μ : Ordinal.{u}}
    (hl : IsLimitOrd μ) (hc : J.crit lam < μ) (hμ : μ < lam) :
    J.ap μ.toZFSet ≠ μ.toZFSet := by
  have hw : (ZFSet.omega : ZFSet.{u}) ∈ V μ := omega_mem_V_of ((h.omega_lt_crit R).trans hc)
  have up : (V μ : ZFSet.{u}) ⊆ V lam := V_mono hμ.le
  refine h.moves_of_kunen R hc (hμ.trans h.lam_lt) (fun _ m => h.sub (up (V_transitive hw m)))
    (fun _ m => h.sub (up (ord_sub_V μ m))) (fun t ht => ?_) (h.omem hμ)
  have sub : t ⊆ (V μ : ZFSet.{u}) := by
    intro p hp
    obtain ⟨i, hi, y, hy, rfl⟩ := ZFSet.mem_prod.1 (func_subset_prod (ZFSet.mem_funs.1 ht) hp)
    exact limit_orderedPair_mem hl (V_transitive hw hi) (ord_sub_V μ hy)
  refine h.sub (V_mono (Order.add_one_le_of_lt hμ) ?_)
  rw [V_add_one]
  exact ZFSet.mem_powerset.2 sub

/-- The supremum of the critical sequence is λ, by Kunen's inconsistency. -/
theorem critSup_eq (h : ExactEmb J lam) (R : ReadyStage ζ) (hS : ExpressedIn (V ζ) supRel) :
    J.critSup lam = lam := by
  refine (Ordinal.iSup_le fun n => (h.critSeq_spec n).1.le).eq_or_lt.resolve_right fun hμ => ?_
  refine h.moved_limit R h.critSup_limit (h.critSeq_lt_sup 0) hμ ?_
  obtain ⟨hw, hwf⟩ := h.omega_facts R
  have natX : ∀ k : ℕ, (natSet k : ZFSet.{u}) ∈ X := fun k => h.omem
    ((Ordinal.natCast_lt_omega0 k).trans (h.omega_lt R))
  let c := J.critSeq lam
  let s := encodeSeq fun n => (c n).toZFSet
  have smem : s ∈ (V lam : ZFSet.{u}) := by
    refine V_mono (Order.add_one_le_of_lt hμ) ?_
    rw [V_add_one, ZFSet.mem_powerset]
    intro p hp
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.1 hp
    have hl := h.critSup_limit
    have w : Ordinal.omega0 < J.critSup lam := (h.omega_lt_crit R).trans (h.critSeq_lt_sup 0)
    exact limit_orderedPair_mem hl
      (toZFSet_mem_V_iff.2 ((Ordinal.natCast_lt_omega0 n.down).trans w))
      (toZFSet_mem_V_iff.2 (h.critSeq_lt_sup n.down))
  have hsX := h.sub smem
  have hF : ExpressedIn (V ζ) funRel := R.kunen ⟨2, funRel⟩ (by simp [kunenRels])
  have hG : ExpressedIn (V ζ) graphRel := R.kunen ⟨2, graphRel⟩ (by simp [kunenRels])
  have img : J.ap s ∈ assignments lam.toZFSet := by
    have := (J.map_rel2 hF hsX hw h.mem).2 (ZFSet.mem_funs.1 (encodeSeq_mem
      (M := lam.toZFSet) fun n => (toZFSet_mem_iff _ _).2 (h.critSeq_spec n).1))
    rw [hwf, h.fix] at this
    exact ZFSet.mem_funs.2 this
  have gimg : ∀ n, GraphMem (J.ap s) (natSet n) (c (n + 1)).toZFSet := fun n => by
    have := (J.map_graph hG hsX (natX n) (h.omem (h.critSeq_spec n).1)).2
      (graphMem_encodeSeq.2 rfl)
    rwa [J.ap_nat R.kunen hw hwf natX n, h.apO (h.critSeq_spec n).1, ← critSeq_succ] at this
  have sup2 : ⨆ n, c (n + 1) = J.critSup lam := le_antisymm
    (Ordinal.iSup_le fun n => (h.critSeq_lt_sup _).le)
    (Ordinal.iSup_le fun n =>
      (h.critSeq_strictMono n.lt_succ_self).le.trans (Ordinal.le_iSup (fun n => c (n + 1)) n))
  have r1 : SupRel (J.critSup lam).toZFSet ZFSet.omega s lam.toZFSet :=
    (supRel_iff c (fun n => (h.critSeq_spec n).1) (fun n => ⟨_, h.critSeq_strictMono n.lt_succ_self⟩)
      (fun _ _ g => (graphMem_encodeSeq.1 g).symm) (fun _ => graphMem_encodeSeq.2 rfl) rfl
      ((toZFSet_mem_iff _ _).2 hμ)).2 rfl
  have r2 := (J.map_rel hS (h.omem hμ) (a := ![ZFSet.omega, s, lam.toZFSet])
    (three_params (P := (· ∈ X)) hw hsX h.mem)).2 r1
  rw [comp_three, hwf, h.fix] at r2
  exact (supRel_iff (fun n => c (n + 1)) (fun n => (h.critSeq_spec _).1)
    (fun n => ⟨n + 1, h.critSeq_strictMono (n + 1).lt_succ_self⟩)
    (fun n _ g => ((graphMem_iff_seqValue img n).1 g).symm.trans
      ((graphMem_iff_seqValue img n).1 (gimg n))) gimg sup2 r2.1).1 r2

/-- All ordinals from the critical point up to λ are moved upward (proof of Theorem 2.10). -/
theorem lt_ord (h : ExactEmb J lam) (R : ExactStage ζ) {γ : Ordinal.{u}}
    (hc : J.crit lam ≤ γ) (hγ : γ < lam) : γ < J.ord γ := by
  have hl : IsLimitOrd lam := h.critSup_eq R.toReadyStage R.sup ▸ h.critSup_limit
  refine (h.leOrd hγ).lt_of_ne fun e => ?_
  have fx := (h.fixed_iff hγ).2 e.symm
  rcases hc.eq_or_lt with rfl | hc
  · exact h.crit_spec.2 fx
  have hw := omega_mem_V_of (h.omega_lt R.toReadyStage)
  have hA : assignments γ.toZFSet ∈ (V lam : ZFSet.{u}) :=
    (closedClass_V hl).funs hw (toZFSet_mem_V_iff.2 hγ)
  exact h.moves_of_kunen R.toReadyStage hc (hγ.trans h.lam_lt)
    (fun _ m => h.sub (V_transitive hw m)) (fun _ m => h.sub (V_mono hγ.le (ord_sub_V γ m)))
    (fun _ m => h.sub (V_transitive hA m)) (h.omem hγ) fx

theorem isLimit (h : ExactEmb J lam) (R : ExactStage ζ) : IsLimitOrd lam :=
  h.critSup_eq R.toReadyStage R.sup ▸ h.critSup_limit

/-- λ has countable cofinality (remark after Definition 2.4). -/
theorem cof_eq (h : ExactEmb J lam) (R : ExactStage ζ) : lam.cof = ℵ₀ := by
  have le : lam.cof ≤ ℵ₀ := by
    let f : ULift.{u} ℕ → Ordinal.{u} := fun n => J.critSeq lam n.down
    have := Ordinal.cof_iSup_add_one_le f
    have e : ⨆ n, f n + 1 = lam := le_antisymm (Ordinal.iSup_add_one_le fun n => (h.critSeq_spec _).1)
      ((h.critSup_eq R.toReadyStage R.sup).ge.trans
        (Ordinal.iSup_le fun n => (Ordinal.lt_iSup_add_one f ⟨n⟩).le))
    rw [e] at this
    simpa using this
  exact le.antisymm (Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2
    ((isLimitOrd_iff_isSuccLimit _).1 (h.isLimit R))))

/-- A stage V_α lies in X and is fixed whenever α is. -/
theorem fix_stage (J : SubEmb X (V ζ)) (R : ExactStage ζ)
    {α : Ordinal.{u}} (hα : α < ζ) (hm : α.toZFSet ∈ X) (fx : J.ap α.toZFSet = α.toZFSet) :
    (V α : ZFSet.{u}) ∈ X ∧ J.ap (V α) = V α :=
  J.fix_unique R.stage (a := ![α.toZFSet]) (one_param (P := (· ∈ X)) hm)
    (one_param (P := fun y => J.ap y = y) fx)
    (V_mem_V_iff.2 hα) fun _ _ => ⟨vSpec.certified_at, fun e => e ▸ vCert α⟩

/-- If j is the identity below β ≤ λ, then j is the identity on V_β. This is implicit in
the proof of Theorem 2.10. -/
theorem fix_rank (h : ExactEmb J lam) (R : ExactStage ζ) {β : Ordinal.{u}}
    (hβ : β ≤ lam) (hf : J.FixesBelow β) : ∀ z ∈ (V β : ZFSet.{u}), J.ap z = z := by
  have aux : ∀ r : Ordinal.{u}, r < β → ∀ z : ZFSet.{u}, z.rank = r → J.ap z = z := by
    intro r
    induction r using Ordinal.lt_wf.induction with
    | ind r ih =>
    intro hr z hzr
    subst hzr
    have hl := hr.trans_le hβ
    have zX := h.sub (mem_V_iff.2 hl)
    obtain ⟨wX, wf⟩ := fix_stage J R (hl.trans h.lam_lt) (h.omem hl) (hf _ hr)
    have sub : z ⊆ (V z.rank : ZFSet.{u}) := ZFSet.subset_vonNeumann_self z
    have tr : J.ap z ⊆ J.ap (V z.rank) :=
      (J.map_rel R.subset zX (one_param (P := (· ∈ X)) wX)).2 sub
    rw [wf] at tr
    have low : ∀ w ∈ (V z.rank : ZFSet.{u}), J.ap w ∈ J.ap z ↔ w ∈ z := fun w hw =>
      J.mem_iff (h.sub (V_mono hl.le hw)) zX
    have lowf : ∀ w ∈ (V z.rank : ZFSet.{u}), J.ap w = w := fun w hw =>
      ih _ (mem_V_iff.1 hw) ((mem_V_iff.1 hw).trans hr) w rfl
    ext w
    constructor
    · intro hw; have := low w (tr hw); rw [lowf w (tr hw)] at this; exact this.1 hw
    · intro hw; have := low w (sub hw); rw [lowf w (sub hw)] at this; exact this.2 hw
  exact fun z hz => aux z.rank (mem_V_iff.1 hz) z rfl
/-- The restriction of an exact embedding at λ is a nontrivial elementary embedding
V_λ → V_λ (remarks before Section 2.1 and after Definition 2.4). -/
theorem exists_rankEmb (h : ExactEmb J lam) (R : ExactStage ζ) :
    ∃ I : SubEmb (X ∩ V lam) (V lam), (V lam : ZFSet.{u}) ⊆ X ∩ V lam ∧
      J.crit lam < lam ∧ I.ap (J.crit lam).toZFSet = J.ap (J.crit lam).toZFSet ∧
      I.ap (J.crit lam).toZFSet ≠ (J.crit lam).toZFSet := by
  obtain ⟨w, wf⟩ := fix_stage J R h.lam_lt h.mem h.fix
  obtain ⟨I, e⟩ := J.exists_restrict (ZFSet.isTransitive_vonNeumann ζ) w wf
  have sub : (V lam : ZFSet.{u}) ⊆ X ∩ V lam := fun _ m => ZFSet.mem_inter.2 ⟨h.sub m, m⟩
  have eq := e _ (sub (toZFSet_mem_V_iff.2 h.crit_spec.1))
  exact ⟨I, sub, h.crit_spec.1, eq, eq ▸ h.crit_spec.2⟩

/-- The second assertion of Proposition 2.2: X does not contain all ω-sequences in λ. -/
theorem not_seqs_subset (h : ExactEmb J lam) (R : ReadyStage ζ) :
    ¬ assignments lam.toZFSet ⊆ X := fun q =>
  let ⟨_, l, ne⟩ := h.moved
  ne (kunen_inconsistency J R.lim R.kunen R.omega h.lam_lt
    (fun _ m => h.sub (V_transitive (omega_mem_V_of (h.omega_lt R)) m))
    (fun _ m => h.sub (ord_sub_V lam m)) q h.mem h.fix _ ((toZFSet_mem_iff _ _).2 l))

end ExactEmb
end

/-- Exacting cardinals have exact embeddings at every stage above them. -/
theorem IsExacting.exactEmb {lam : Cardinal.{u}} (h : IsExacting lam) {ζ : Ordinal.{u}}
    (hζ : lam.ord < ζ) : ∃ (X : ZFSet.{u}) (J : SubEmb X (V ζ)), ExactEmb J lam.ord := by
  obtain ⟨X, j, sub, hs, hl, fx, α, hα, m, ne⟩ := h ζ hζ
  exact ⟨X, ⟨sub, j⟩, hs, hl, (embApp_of_mem j hl).trans fx, α, hα,
    fun e => ne ((embApp_of_mem j m).symm.trans e)⟩

/-- An exacting cardinal is a limit ordinal above ω with countable cofinality (remark
after Definition 2.4). -/
theorem IsExacting.cofinality {lam : Cardinal.{u}} (h : IsExacting lam) :
    IsLimitOrd lam.ord ∧ Ordinal.omega0 < lam.ord ∧ lam.ord.cof = ℵ₀ := by
  obtain ⟨ζ, hζ, R, -⟩ := exists_exactStage [] (by simp) lam.ord
  obtain ⟨_, _, e⟩ := h.exactEmb hζ
  exact ⟨e.isLimit R, e.omega_lt R.toReadyStage, e.cof_eq R⟩

end ImOdLc
