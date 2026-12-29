module

public import ImOdLc.CriticalSequence

/-!
# Lifting the critical point of exact embeddings

Lemma 2.3 and Corollary 2.5 of Aguilera–Bagaria–Lücke. One exact embedding at `λ` fixing
`x`, into a suitably reflecting stage, yields for every `ζ > λ` with `x ∈ V_ζ` and every
`α < λ` an exact embedding into `V_ζ` fixing `x` and every ordinal below `α`.

A `ReadyStage` reflecting the relevant formulas takes the place of the stages with
`η ∈ C^(n)` and `ζ ∈ C^(n+1)` in (i), and the domain and codomain of the given embedding
come from the same stage. The final application of Kunen's inconsistency acts on the
fixed ordinal `β` itself, using that `X` contains `ω^β`, rather than through a
nontrivial embedding of `V_{β+2}`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc

/-- Existence of an exact embedding at `λ` into `V_ζ` that fixes `x` and every ordinal
below `α` (Lemma 2.3(iii)). -/
def HasExactEmb (lam : Ordinal.{u}) (x : ZFSet.{u}) (ζ α : Ordinal.{u}) : Prop :=
  ∃ (X : ZFSet.{u}) (J : SubEmb X (V ζ)), ExactEmb J lam ∧ x ∈ X ∧ J.ap x = x ∧ J.FixesBelow α

/-- `f : X → M` fixes `l` and `x`, moves something in `l`, and fixes everything in `a`. -/
def ExactGraph (L l x a X f : ZFSet.{u}) : Prop :=
  L ⊆ X ∧ l ∈ X ∧ x ∈ X ∧ GraphMem f l l ∧ GraphMem f x x ∧
  (∃ γ ∈ l, ¬ GraphMem f γ γ) ∧ ∀ γ ∈ a, GraphMem f γ γ

/-- Internal form of `HasExactEmb`, with `L = V_λ` and `M = V_ζ`. -/
def HasExactIn (D : ZFClass.{u}) (L l x M a : ZFSet.{u}) : Prop :=
  ∃ X ∈ D, ∃ f ∈ D, ExactGraph L l x a X f ∧ SubEmbIn D X M f

/-- `(ξ, a)` is a counterexample: `λ < ξ`, `x ∈ V_ξ`, `a < λ` and no suitable embedding
exists. -/
def NoExact (D : ZFClass.{u}) (l x ξ a : ZFSet.{u}) : Prop :=
  l ∈ ξ ∧ a ∈ l ∧ ∃ M ∈ D, VCert D ξ M ∧ x ∈ M ∧ ∃ L ∈ D, VCert D l L ∧ ¬ HasExactIn D L l x M a

def NoExactAt (D : ZFClass.{u}) (l x ξ : ZFSet.{u}) : Prop := ∃ a ∈ l, NoExact D l x ξ a

/-- The least stage `ξ` admitting a counterexample. -/
def LeastNoExact (D : ZFClass.{u}) (l x ξ : ZFSet.{u}) : Prop :=
  NoExactAt D l x ξ ∧ ∀ η ∈ ξ, ¬ NoExactAt D l x η

/-- The least bound `a` witnessing failure at `ξ`. -/
def LeastNoBound (D : ZFClass.{u}) (l x ξ a : ZFSet.{u}) : Prop :=
  NoExact D l x ξ a ∧ ∀ b ∈ a, ¬ NoExact D l x ξ b

namespace UniformDef
variable {α : Type}

theorem exactGraph (L l x a X f : α) : UniformDef (InV.{u})
    (fun _ (v : α → ZFSet.{u}) => ExactGraph (v L) (v l) (v x) (v a) (v X) (v f)) := by
  unfold ExactGraph; definability

set_option maxHeartbeats 4000000 in
theorem hasExactIn (L l x M a : α) : UniformDef (InV.{u})
    (fun D (v : α → ZFSet.{u}) => HasExactIn D (v L) (v l) (v x) (v M) (v a)) := by
  unfold HasExactIn; definability

set_option maxHeartbeats 4000000 in
theorem noExact (l x ξ a : α) : UniformDef (InV.{u})
    (fun D (v : α → ZFSet.{u}) => NoExact D (v l) (v x) (v ξ) (v a)) := by
  unfold NoExact; definability

set_option maxHeartbeats 4000000 in
theorem noExactAt (l x ξ : α) : UniformDef (InV.{u})
    (fun D (v : α → ZFSet.{u}) => NoExactAt D (v l) (v x) (v ξ)) := by
  unfold NoExactAt; definability

set_option maxHeartbeats 4000000 in
theorem leastNoExact (l x ξ : α) : UniformDef (InV.{u})
    (fun D (v : α → ZFSet.{u}) => LeastNoExact D (v l) (v x) (v ξ)) := by
  unfold LeastNoExact; definability

set_option maxHeartbeats 4000000 in
theorem leastNoBound (l x ξ a : α) : UniformDef (InV.{u})
    (fun D (v : α → ZFSet.{u}) => LeastNoBound D (v l) (v x) (v ξ) (v a)) := by
  unfold LeastNoBound; definability

end UniformDef

theorem hasExactIn_iff {lam ζ α : Ordinal.{u}} {x : ZFSet.{u}} (hζ : lam < ζ) (hα : α < lam)
    (hx : x ∈ (V ζ : ZFSet.{u})) :
    HasExactIn (Univ : ZFClass.{u}) (V lam) lam.toZFSet x (V ζ) α.toZFSet ↔
      HasExactEmb lam x ζ α := by
  have hlM := toZFSet_mem_V_iff.2 hζ
  have gM : ∀ γ < lam, γ.toZFSet ∈ (V ζ : ZFSet.{u}) := fun γ l => toZFSet_mem_V_iff.2 (l.trans hζ)
  constructor
  · rintro ⟨X, -, f, -, ⟨sub, m, mx, fl, fx, ⟨_, hγ0, ne⟩, fa⟩, se⟩
    obtain ⟨J, e⟩ := se.exists ⟨_, m⟩
    obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hγ0
    exact ⟨X, J, ⟨sub, m, (e _ m _ hlM).1 fl, γ, hγ,
      fun q => ne ((e _ (sub (toZFSet_mem_V_iff.2 hγ)) _ (gM γ hγ)).2 q)⟩, mx,
      (e _ mx _ hx).1 fx, fun δ d => (e _ (sub (toZFSet_mem_V_iff.2 (d.trans hα))) _
        (gM δ (d.trans hα))).1 (fa _ ((toZFSet_mem_iff _ _).2 d))⟩
  · rintro ⟨X, J, h, mx, fx, fa⟩
    obtain ⟨γ, hγ, ne⟩ := h.moved
    exact ⟨X, trivial, _, trivial, ⟨h.sub, h.mem, mx, graphMem_funcGraph.2 ⟨h.mem, h.fix⟩,
      graphMem_funcGraph.2 ⟨mx, fx⟩, ⟨_, (toZFSet_mem_iff _ _).2 hγ,
        fun g => ne (graphMem_funcGraph.1 g).2⟩, fun _ hd0 => by
          obtain ⟨d, hd, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hd0
          exact graphMem_funcGraph.2 ⟨h.omem (hd.trans hα), fa d hd⟩⟩, J.subEmbIn⟩

/-- The counterexamples considered in the proof of Lemma 2.3. -/
def ExactFails (lam : Ordinal.{u}) (x : ZFSet.{u}) (ξ α : Ordinal.{u}) : Prop :=
  lam < ξ ∧ α < lam ∧ x ∈ (V ξ : ZFSet.{u}) ∧ ¬ HasExactEmb lam x ξ α

theorem noExact_iff {lam ξ α : Ordinal.{u}} {x : ZFSet.{u}} :
    NoExact (Univ : ZFClass.{u}) lam.toZFSet x ξ.toZFSet α.toZFSet ↔ ExactFails lam x ξ α := by
  constructor
  · rintro ⟨l1, l2, _, -, v1, hx, _, -, v2, n⟩
    obtain rfl : _ = (V ξ : ZFSet.{u}) := vSpec.certified_at v1
    obtain rfl : _ = (V lam : ZFSet.{u}) := vSpec.certified_at v2
    have l1 := (toZFSet_mem_iff _ _).1 l1
    have l2 := (toZFSet_mem_iff _ _).1 l2
    exact ⟨l1, l2, hx, mt (hasExactIn_iff l1 l2 hx).2 n⟩
  · rintro ⟨l1, l2, hx, n⟩
    exact ⟨(toZFSet_mem_iff _ _).2 l1, (toZFSet_mem_iff _ _).2 l2, _, trivial, vCert ξ, hx, _,
      trivial, vCert lam, mt (hasExactIn_iff l1 l2 hx).1 n⟩

theorem noExactAt_iff {lam ξ : Ordinal.{u}} {x : ZFSet.{u}} :
    NoExactAt (Univ : ZFClass.{u}) lam.toZFSet x ξ.toZFSet ↔ ∃ α, ExactFails lam x ξ α :=
  ⟨fun ⟨_, ha, n⟩ => let ⟨α, _, e⟩ := Ordinal.mem_toZFSet_iff.1 ha; ⟨α, noExact_iff.1 (e ▸ n)⟩,
    fun ⟨α, n⟩ => ⟨α.toZFSet, (toZFSet_mem_iff _ _).2 n.2.1, noExact_iff.2 n⟩⟩

theorem least_pred {P : Ordinal.{u} → Prop} {Q : ZFSet.{u} → Prop} (e : ∀ η, Q η.toZFSet ↔ P η)
    {ξ : Ordinal.{u}} (hP : P ξ) (hm : ∀ η, P η → ξ ≤ η) :
    Q ξ.toZFSet ∧ ∀ η ∈ ξ.toZFSet, ¬ Q η :=
  ⟨(e ξ).2 hP, fun _ hn q => let ⟨η, l, eq⟩ := Ordinal.mem_toZFSet_iff.1 hn
    not_le.2 l (hm η ((e η).1 (eq ▸ q)))⟩

theorem least_pred_unique {y z : ZFSet.{u}} {Q : ZFSet.{u} → Prop} (hy : y.IsOrdinal)
    (hz : z.IsOrdinal) (a : Q y ∧ ∀ η ∈ y, ¬ Q η) (b : Q z ∧ ∀ η ∈ z, ¬ Q η) :
    y = z := by
  obtain ⟨y, rfl⟩ := exists_ord hy
  obtain ⟨z, rfl⟩ := exists_ord hz
  rcases lt_trichotomy y z with l | rfl | l
  · exact (b.2 _ ((toZFSet_mem_iff _ _).2 l) a.1).elim
  · rfl
  · exact (a.2 _ ((toZFSet_mem_iff _ _).2 l) b.1).elim

/-- Relation: `ξ` is the least stage admitting a counterexample for `(λ, x)`. -/
def leastStageRel : VRel.{u} 2 := fun ξ a => LeastNoExact (Univ : ZFClass.{u}) (a 0) (a 1) ξ

/-- Relation: `β` is the least failing bound at the stage `ξ`. -/
def leastBoundRel : VRel.{u} 3 := fun β a =>
  LeastNoBound (Univ : ZFClass.{u}) (a 0) (a 1) (a 2) β

def liftRels : List AnyVRel.{u} := [⟨2, leastStageRel⟩, ⟨3, leastBoundRel⟩]

theorem liftRels_def : ∀ R ∈ liftRels.{u}, R.2.Definable := by
  simp only [liftRels, List.forall_mem_cons]
  refine ⟨VDef.of (UniformDef.leastNoExact (some 0) (some 1) none),
    VDef.of (UniformDef.leastNoBound (some 0) (some 1) (some 2) none), ?_⟩
  simp
theorem leastNoExact_ord {l x y : ZFSet.{u}} (h : LeastNoExact (Univ : ZFClass.{u}) l x y) :
    y.IsOrdinal := by
  obtain ⟨_, _, _, _, _, _, v, _⟩ := h.1
  obtain ⟨_, rfl, _⟩ := vCert_iff.1 v
  exact ZFSet.isOrdinal_toZFSet _

/-- For fixed `λ` and `x` there is a cutoff `θ`: an exact embedding into any stage `V_ζ`
with `ζ > θ` that reflects the formulas of the lifting argument yields the conclusion of
Lemma 2.3(iii). This is the substance of Lemma 2.3 (i)⇒(iii) of Aguilera–Bagaria–Lücke. -/
theorem exists_lift_cutoff (lam : Ordinal.{u}) (x : ZFSet.{u}) :
    ∃ θ, lam ≤ θ ∧ ∀ {ζ : Ordinal.{u}} {X : ZFSet.{u}} {J : SubEmb X (V ζ)}, θ < ζ →
      ExactStage ζ → (∀ R ∈ liftRels.{u}, ExpressedIn (V ζ) R.2) →
      ExactEmb J lam → x ∈ X → J.ap x = x →
      ∀ ξ, lam < ξ → x ∈ (V ξ : ZFSet.{u}) → ∀ α < lam, HasExactEmb lam x ξ α := by
  by_cases bad : ∃ ξ α, ExactFails lam x ξ α
  swap
  · exact ⟨lam, le_rfl, fun _ _ _ _ _ _ ξ l1 hx α l2 =>
      not_not.1 fun n => bad ⟨ξ, α, l1, l2, hx, n⟩⟩
  obtain ⟨ξ, ⟨α0, f0⟩, mξ⟩ := ordinal_exists_least (S := {ξ | ∃ α, ExactFails lam x ξ α}) bad
  obtain ⟨β, fβ, mβ⟩ := ordinal_exists_least (S := {α | ExactFails lam x ξ α}) ⟨α0, f0⟩
  change ExactFails lam x ξ β at fβ
  refine ⟨ξ, fβ.1.le, fun {ζ X J} hζ R hr h mx fx => ?_⟩
  exfalso
  have r1 : ExpressedIn (V ζ) leastStageRel := hr ⟨2, leastStageRel⟩ (by simp [liftRels])
  have r2 : ExpressedIn (V ζ) leastBoundRel := hr ⟨3, leastBoundRel⟩ (by simp [liftRels])
  have k1 : LeastNoExact (Univ : ZFClass.{u}) lam.toZFSet x ξ.toZFSet :=
    least_pred (P := fun η => ∃ α, ExactFails lam x η α) (fun _ => noExactAt_iff) ⟨α0, f0⟩ mξ
  obtain ⟨sX, sf⟩ := J.fix_unique r1 (a := ![lam.toZFSet, x]) (c := ξ.toZFSet)
    (two_params (P := (· ∈ X)) h.mem mx) (map_two_params h.fix fx) (toZFSet_mem_V_iff.2 hζ)
    fun _ _ => ⟨fun k => least_pred_unique (leastNoExact_ord k) (leastNoExact_ord k1) k k1,
      fun e => e ▸ k1⟩
  have k2 : LeastNoBound (Univ : ZFClass.{u}) lam.toZFSet x ξ.toZFSet β.toZFSet :=
    least_pred (P := ExactFails lam x ξ) (fun _ => noExact_iff) fβ mβ
  have ordL : ∀ y, y ∈ lam.toZFSet → y.IsOrdinal := fun _ m =>
    (ZFSet.isOrdinal_toZFSet lam).mem m
  have bX := h.omem fβ.2.1
  have bf := (J.fix_unique r2 (a := ![lam.toZFSet, x, ξ.toZFSet]) (c := β.toZFSet)
    (three_params (P := (· ∈ X)) h.mem mx sX)
    (three_params (P := fun y => J.ap y = y) h.fix fx sf) (J.subset bX)
    fun _ _ => ⟨fun k => least_pred_unique (ordL _ k.1.2.1) (ordL _ k2.1.2.1) k k2,
      fun e => e ▸ k2⟩).2
  obtain ⟨wX, wf⟩ := ExactEmb.fix_stage J R hζ sX sf
  obtain ⟨I, e⟩ := J.exists_restrict (ZFSet.isTransitive_vonNeumann ζ) wX wf
  have inI : ∀ y ∈ X, y ∈ (V ξ : ZFSet.{u}) → y ∈ X ∩ (V ξ : ZFSet.{u}) := fun _ a b =>
    ZFSet.mem_inter.2 ⟨a, b⟩
  have belowI : ∀ γ < lam, γ.toZFSet ∈ X ∩ (V ξ : ZFSet.{u}) := fun _ g =>
    inI _ (h.omem g) (toZFSet_mem_V_iff.2 (g.trans fβ.1))
  have lI := inI _ h.mem (toZFSet_mem_V_iff.2 fβ.1)
  have xI := inI _ mx fβ.2.2.1
  have moved : ¬ I.FixesBelow β := fun fb => fβ.2.2.2 ⟨_, I,
    ⟨fun _ m => inI _ (h.sub m) (V_mono fβ.1.le m), lI, (e _ lI).trans h.fix,
      let ⟨γ, g, n⟩ := h.moved; ⟨γ, g, e _ (belowI γ g) ▸ n⟩⟩, xI, (e _ xI).trans fx, fb⟩
  unfold SubEmb.FixesBelow at moved
  push Not at moved
  obtain ⟨γ, g, n⟩ := moved
  have cβ : J.crit lam < β := lt_of_le_of_lt (not_lt.1 fun l => n
    ((e _ (belowI γ (g.trans fβ.2.1))).trans (h.fixesBelow_crit γ l))) g
  exact (h.lt_ord R cβ.le fβ.2.1).ne' ((h.fixed_iff fβ.2.1).1 bf)

/-- Lifting for exacting cardinals (Lemma 2.3 with the fixed parameter λ): the embedding
into V_ζ may be chosen to fix every ordinal below any given α < λ. -/
theorem IsExacting.lift {lam : Cardinal.{u}} (h : IsExacting lam) {ξ α : Ordinal.{u}}
    (hξ : lam.ord < ξ) (hα : α < lam.ord) :
    ∃ (X : ZFSet.{u}) (J : SubEmb X (V ξ)), ExactEmb J lam.ord ∧ J.FixesBelow α := by
  obtain ⟨θ, hθ, lift⟩ := exists_lift_cutoff lam.ord lam.ord.toZFSet
  obtain ⟨ζ, hζ, R, r⟩ := exists_exactStage liftRels liftRels_def θ
  obtain ⟨_, _, e⟩ := h.exactEmb (hθ.trans_lt hζ)
  obtain ⟨X, J, e', -, -, fa⟩ := lift hζ R r e e.mem e.fix ξ hξ (toZFSet_mem_V_iff.2 hξ) α hα
  exact ⟨X, J, e', fa⟩

/-- Lemma 2.3 of Aguilera–Bagaria–Lücke. Item (i), the existence of an n-exact embedding
fixing `x`, is represented by an exact embedding fixing `x` into a stage above a cutoff θ
that reflects the formulas of the proof. Items (ii) and (iii) are as published. -/
theorem lemma_two_three {lam : Ordinal.{u}} (hpos : 0 < lam) (x : ZFSet.{u})
    : ∃ θ, lam ≤ θ ∧
      List.TFAE [∃ ζ > θ, ExactStage ζ ∧ (∀ R ∈ liftRels.{u}, ExpressedIn (V ζ) R.2) ∧
          HasExactEmb lam x ζ 0,
        ∀ ξ, lam < ξ → x ∈ (V ξ : ZFSet.{u}) → HasExactEmb lam x ξ 0,
        ∀ ξ, lam < ξ → x ∈ (V ξ : ZFSet.{u}) → ∀ α < lam, HasExactEmb lam x ξ α] := by
  obtain ⟨θ, hθ, lift⟩ := exists_lift_cutoff lam x
  refine ⟨θ, hθ, ?_⟩
  tfae_have 1 → 3 := fun ⟨_, hζ, R, r, _, _, h, hx, fx, _⟩ => lift hζ R r h hx fx
  tfae_have 3 → 2 := fun H ξ a b => H ξ a b 0 hpos
  tfae_have 2 → 1 := fun H => by
    obtain ⟨ζ, hζ, R, r⟩ := exists_exactStage liftRels liftRels_def (max θ x.rank)
    have t := (le_max_left θ x.rank).trans_lt hζ
    exact ⟨ζ, t, R, r, H ζ (hθ.trans_lt t) (mem_V_iff.2 ((le_max_right θ x.rank).trans_lt hζ))⟩
  tfae_finish

/-- Corollary 2.5: λ is exacting iff one exact embedding at λ exists into a suitable
reflecting stage above a cutoff. -/
theorem corollary_two_five (lam : Cardinal.{u}) :
    ∃ θ, lam.ord ≤ θ ∧ (IsExacting lam ↔ ∃ ζ > θ, ExactStage ζ ∧
      (∀ R ∈ liftRels.{u}, ExpressedIn (V ζ) R.2) ∧
      ∃ (X : ZFSet.{u}) (J : SubEmb X (V ζ)), ExactEmb J lam.ord) := by
  obtain ⟨θ, hθ, lift⟩ := exists_lift_cutoff lam.ord lam.ord.toZFSet
  refine ⟨θ, hθ, fun h => ?_, fun ⟨_, hζ, R, r, _, _, e⟩ ξ hξ => ?_⟩
  · obtain ⟨ζ, hζ, R, r⟩ := exists_exactStage liftRels liftRels_def θ
    exact ⟨ζ, hζ, R, r, h.exactEmb (hθ.trans_lt hζ)⟩
  · obtain ⟨X, J, e', -⟩ := lift hζ R r e e.mem e.fix ξ hξ (toZFSet_mem_V_iff.2 hξ) 0
      (Ordinal.omega0_pos.trans (e.omega_lt R.toReadyStage))
    obtain ⟨α, hα, n⟩ := e'.moved
    exact ⟨X, J.emb, J.sub, e'.sub, e'.mem, (J.ap_eq e'.mem).symm.trans e'.fix, α, hα,
      e'.omem hα, fun q => n ((J.ap_eq (e'.omem hα)).trans q)⟩

end ImOdLc
