module

public import ImOdLc.PartialEmbeddings
public import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# Kunen's inconsistency

Kunen's inconsistency theorem in the form needed for embeddings of substructures: if an
elementary embedding `j : X → V_ζ` fixes an ordinal `μ`, and `X` contains `μ` and every
countable sequence from `μ`, then `j` moves no ordinal below `μ`.

The proof follows Kunen's original argument with an `ω`-Jónsson function, in the form due
to Galvin and Prikry: an `ω`-ary operation with no infinite descending chain of
subalgebras has a minimal subalgebra of full size, which is transported to the whole set.
The transported property is stated for subalgebras directly rather than for the range of
a single application of the operation. Zapletal's proof relies on a theorem of Shelah on
scales that is cited there without proof, so it is not used.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc


open Function

/-! ## Galvin's operation -/

section Galvin
variable {T : Type*}

/-- The subsequence of `s` starting at position `k`. -/
def seqShift (s : ℕ → T) (k : ℕ) : ℕ → T := fun i => s (k + i)

/-- Injective countable sequences. -/
abbrev InjSeq (T : Type*) := {s : ℕ → T // Injective s}

/-- Two sequences share a tail. -/
def SharedTail (s t : ℕ → T) : Prop := ∃ m n, seqShift s m = seqShift t n

theorem seqShift_shift (s : ℕ → T) (m k : ℕ) : seqShift (seqShift s m) k = seqShift s (m + k) := by
  funext i; simp [seqShift, Nat.add_assoc]

theorem shift_inj {s : ℕ → T} (hs : Injective s) {m n : ℕ} (h : seqShift s m = seqShift s n) :
    m = n := by
  simpa [seqShift] using hs (congrFun h 0)

def sharedTailSetoid (T : Type*) : Setoid (InjSeq T) where
  r s t := SharedTail s.1 t.1
  iseqv := ⟨fun _ => ⟨0, 0, rfl⟩, fun ⟨m, n, h⟩ => ⟨n, m, h.symm⟩, fun ⟨m, n, h⟩ ⟨p, q, k⟩ =>
    ⟨m + p, q + n, by
      rw [← seqShift_shift, h, seqShift_shift, Nat.add_comm, ← seqShift_shift, k,
        seqShift_shift]⟩⟩

/-- A chosen representative of the shared-tail class. -/
noncomputable def tailRep (s : InjSeq T) : ℕ → T := (Quotient.mk (sharedTailSetoid T) s).out.1

theorem tailRep_spec (s : InjSeq T) : SharedTail s.1 (tailRep s) :=
  (Quotient.mk_out (s := sharedTailSetoid T) s).elim fun m ⟨n, h⟩ => ⟨n, m, h.symm⟩

theorem tailRep_inj (s : InjSeq T) : Injective (tailRep s) :=
  (Quotient.mk (sharedTailSetoid T) s).out.2

/-- `x` immediately precedes `s` inside the representative of the class of `s`. -/
def Precedes (s : ℕ → T) (x : T) : Prop :=
  ∃ (h : Injective s) (n : ℕ), seqShift (tailRep ⟨s, h⟩) (n + 1) = s ∧ tailRep ⟨s, h⟩ n = x

theorem Precedes.unique {s : ℕ → T} {x y : T} (h : Precedes s x) (k : Precedes s y) : x = y := by
  obtain ⟨_, n, e, rfl⟩ := h
  obtain ⟨hi, m, e', rfl⟩ := k
  have := shift_inj (tailRep_inj ⟨s, hi⟩) (e.trans e'.symm)
  rw [Nat.succ_injective this]

/-- Galvin's `ω`-ary operation. -/
noncomputable def galvinOp (s : ℕ → T) : T :=
  open Classical in if h : ∃ x, Precedes s x then h.choose else s 0

theorem galvinOp_eq {s : ℕ → T} {x : T} (h : Precedes s x) : galvinOp s = x := by
  have e : ∃ x, Precedes s x := ⟨x, h⟩
  unfold galvinOp; rw [dite_eq_left e]; exact e.choose_spec.unique h

/-- A subalgebra for an `ω`-ary operation. -/
def OpClosed (g : (ℕ → T) → T) (A : Set T) : Prop := ∀ s : ℕ → T, (∀ i, s i ∈ A) → g s ∈ A

/-- There is no infinite strictly descending chain of subalgebras of Galvin's operation. -/
theorem galvin_no_chain (A : ℕ → Set T) (hc : ∀ n, OpClosed galvinOp (A n))
    (hd : ∀ n, A (n + 1) ⊂ A n) : False := by
  have hle : ∀ {m n}, m ≤ n → A n ⊆ A m := fun {m n} h =>
    by induction h with | refl => exact le_rfl | step _ ih => exact (hd _).le.trans ih
  choose s hs hn using fun n => Set.exists_of_ssubset (hd n)
  have inj : Injective s := by
    intro i k e
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with l | l
    · exact hn i (hle l (e ▸ hs k))
    · exact hn k (hle l (e ▸ hs i))
  obtain ⟨m, n, e⟩ := tailRep_spec ⟨s, inj⟩
  have it : Injective (seqShift s (m + 1)) := inj.comp (add_right_injective _)
  have rep : tailRep ⟨_, it⟩ = tailRep ⟨s, inj⟩ := by
    unfold tailRep
    rw [Quotient.sound (s := sharedTailSetoid T) (a := ⟨_, it⟩) (b := ⟨s, inj⟩) ⟨0, m + 1, by
      funext i; simp [seqShift]⟩]
  have sm : tailRep ⟨s, inj⟩ n = s m := by simpa [seqShift] using (congrFun e 0).symm
  have pre : Precedes (seqShift s (m + 1)) (s m) := by
    refine ⟨it, n, ?_, by rw [rep, sm]⟩
    rw [rep, ← seqShift_shift, ← e, seqShift_shift]
  exact hn m (galvinOp_eq pre ▸ hc (m + 1) _ fun i => hle (Nat.le_add_right _ i) (hs _))

/-- `A` receives an injection from the whole type. -/
def FullSize (A : Set T) : Prop := ∃ f : T → A, Injective f

/-- An `ω`-Jónsson algebra in the subalgebra form. -/
def IsJonssonOp (g : (ℕ → T) → T) : Prop :=
  ∀ A : Set T, FullSize A → OpClosed g A → ∀ x, x ∈ A

/-- **Erdős–Hajnal**, in the subalgebra form of Galvin–Prikry. -/
theorem exists_jonssonOp : ∃ g : (ℕ → T) → T, IsJonssonOp g := by
  classical
  let K := {A : Set T // FullSize A ∧ OpClosed galvinOp A}
  have wf : WellFounded fun A B : K => A.1 ⊂ B.1 :=
    wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨c, hc⟩ =>
      galvin_no_chain (fun n => (c n).1) (fun n => (c n).2.2) hc⟩
  obtain ⟨⟨B, ⟨f, hf⟩, hB⟩, -, hmin⟩ := wf.has_min Set.univ
    ⟨⟨Set.univ, ⟨fun x => ⟨x, trivial⟩, fun _ _ e => congrArg Subtype.val e⟩,
      fun _ _ => trivial⟩, trivial⟩
  obtain ⟨e⟩ := Function.Embedding.antisymm ⟨f, hf⟩ (Embedding.subtype _)
  let g : (ℕ → T) → T := fun s => e.symm ⟨galvinOp fun i => (e (s i)).1, hB _ fun i => (e (s i)).2⟩
  refine ⟨g, fun A ⟨f', hf'⟩ hA x => ?_⟩
  let img : T → T := fun a => (e a).1
  have imgInj : Injective img := Subtype.val_injective.comp e.injective
  let C : K := ⟨img '' A, ⟨fun t => ⟨img (f' t), _, (f' t).2, rfl⟩,
    fun _ _ h => hf' (Subtype.ext (imgInj (congrArg (fun z : ↥(img '' A) => z.1) h)))⟩, fun s hs => by
      choose t ht hts using hs
      refine ⟨g t, hA t ht, ?_⟩
      simp only [img, g, Equiv.apply_symm_apply]
      exact congrArg galvinOp (funext hts)⟩
  have hsub : C.1 ⊆ B := by rintro _ ⟨a, _, rfl⟩; exact (e a).2
  have heq : C.1 = B := by_contra fun ne => hmin C trivial ⟨hsub, fun h => ne (hsub.antisymm h)⟩
  obtain ⟨a, ha, hax⟩ : img x ∈ C.1 := heq ▸ (e x).2
  exact imgInj hax ▸ ha

end Galvin

/-! ## The operation as a set -/

/-- The universe, as the range of unbounded quantifiers in predicates defined over `V`. -/
def VDom : ZFClass.{u} := Set.univ

/-- Turn a predicate quantified over the class `D` into one defined over `V`. -/
theorem vdef_of {α : Type} {P : ZFClass.{u} → (α → ZFSet.{u}) → Prop}
    {Q : (α → ZFSet.{u}) → Prop} (e : P VDom = Q) (h : UniformDef InV P) : VDef Q :=
  e ▸ (h.toOnly rfl : VDef (P Set.univ))

/-- `Z` is closed under the operation coded by `F` on `w`-sequences into `μ`. -/
def ClosedIn (D : ZFClass.{u}) (w F μ Z : ZFSet.{u}) : Prop :=
  ∀ s ∈ D, ZFSet.IsFunc w Z s → ∀ y ∈ μ, GraphMem F s y → y ∈ Z

/-- `h` is an injection from `μ` into `Z`. -/
def InjectsTo (h μ Z : ZFSet.{u}) : Prop :=
  ZFSet.IsFunc μ Z h ∧ ∀ a ∈ μ, ∀ b ∈ μ, ∀ y ∈ Z, GraphMem h a y → GraphMem h b y → a = b

/-- `F` codes an `ω`-Jónsson algebra on `μ`: every subalgebra into which `μ` injects is
all of `μ`. -/
def JonssonIn (D : ZFClass.{u}) (w F μ : ZFSet.{u}) : Prop :=
  (∀ s ∈ D, ∀ y ∈ μ, ∀ z ∈ μ, GraphMem F s y → GraphMem F s z → y = z) ∧
  ∀ Z ∈ D, Z ⊆ μ → ∀ h ∈ D, InjectsTo h μ Z →
    ClosedIn D w F μ Z → μ ⊆ Z

theorem UniformDef.closedIn {α : Type} (w F μ Z : α) : UniformDef (InV.{u})
    (fun D (a : α → ZFSet.{u}) => ClosedIn D (a w) (a F) (a μ) (a Z)) := by
  unfold ClosedIn; definability

theorem UniformDef.injectsTo {α : Type} (h μ Z : α) : UniformDef (InV.{u})
    (fun _ (a : α → ZFSet.{u}) => InjectsTo (a h) (a μ) (a Z)) := by
  unfold InjectsTo; definability

theorem UniformDef.jonssonIn {α : Type} (w F μ : α) : UniformDef (InV.{u})
    (fun D (a : α → ZFSet.{u}) => JonssonIn D (a w) (a F) (a μ)) := by
  unfold JonssonIn; definability

theorem graphMem_pairSep' {r : ZFSet.{u} → ZFSet.{u} → Prop} {A B x y : ZFSet.{u}} :
    GraphMem (ZFSet.pairSep r A B) x y ↔ x ∈ A ∧ y ∈ B ∧ r x y := by
  rw [GraphMem, ZFSet.mem_pairSep]
  refine ⟨?_, fun h => ⟨x, h.1, y, h.2.1, rfl, h.2.2⟩⟩
  rintro ⟨_, a, _, b, e, c⟩
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e; exact ⟨a, b, c⟩

theorem pairSep_subset {r : ZFSet.{u} → ZFSet.{u} → Prop} {A B : ZFSet.{u}} :
    ZFSet.pairSep r A B ⊆ ZFSet.prod A B := by
  intro p hp
  obtain ⟨x, hx, y, hy, rfl, _⟩ := ZFSet.mem_pairSep.1 hp
  exact mem_prod_pair hx hy

theorem func_subset_prod {x y f : ZFSet.{u}} (h : ZFSet.IsFunc x y f) : f ⊆ ZFSet.prod x y := h.1

/-- Every nonempty set carries an `ω`-Jónsson algebra coded by a set. -/
theorem exists_jonssonIn {μ x0 : ZFSet.{u}} (h0 : x0 ∈ μ) :
    ∃ F ⊆ ZFSet.prod (assignments μ) μ, JonssonIn (Set.univ : ZFClass.{u}) ZFSet.omega F μ := by
  classical
  obtain ⟨g, hg⟩ := exists_jonssonOp (T := ↥μ)
  let lift : ZFSet.{u} → ↥μ := fun x => if h : x ∈ μ then ⟨x, h⟩ else ⟨x0, h0⟩
  have lift_eq : ∀ x (h : x ∈ μ), (lift x).1 = x := fun x h => by simp [lift, h]
  refine ⟨ZFSet.pairSep (fun s y => (g fun i => lift (seqValue s i)).1 = y) (assignments μ) μ,
    pairSep_subset, fun _ _ _ _ _ _ h1 h2 =>
      (graphMem_pairSep'.1 h1).2.2.symm.trans (graphMem_pairSep'.1 h2).2.2, ?_⟩
  intro Z _ hZ h _ hI hc y hy
  obtain ⟨hh, hinj⟩ := hI
  refine hg {x | x.1 ∈ Z} ⟨fun a => ⟨⟨funcValue h a.1, hZ (funcValue_mem hh a.2)⟩,
    funcValue_mem hh a.2⟩, fun a b e => Subtype.ext ?_⟩ (fun s hs => ?_) ⟨y, hy⟩
  · have e' : funcValue h a.1 = funcValue h b.1 := congrArg (fun z : {x : ↥μ | x.1 ∈ Z} => z.1.1) e
    exact hinj _ a.2 _ b.2 _ (funcValue_mem hh a.2) (funcValue_graph hh a.2)
      (e' ▸ funcValue_graph hh b.2)
  · have hμ : ∀ i, (s i).1 ∈ μ := fun i => (s i).2
    have hZ' : ZFSet.IsFunc ZFSet.omega Z (encodeSeq fun i => (s i).1) :=
      ZFSet.mem_funs.1 (encodeSeq_mem (M := Z) hs)
    have : (fun i => lift (seqValue (encodeSeq fun i => (s i).1) i)) = s := by
      funext i; apply Subtype.ext
      rw [seqValue_encodeSeq _ hμ, lift_eq _ (hμ i)]
    exact hc _ trivial hZ' _ (g s).2 (graphMem_pairSep'.2 ⟨encodeSeq_mem hμ, (g s).2, by rw [this]⟩)

/-! ## Relations preserved by embeddings -/

/-- Relation: the distinguished set is a graph sending `a 0` to `a 1`. -/
def graphRel : VRel.{u} 2 := fun f a => GraphMem f (a 0) (a 1)
/-- Relation: the distinguished set is `ω`. -/
def omegaRel : VRel.{u} 0 := fun w _ => w = ZFSet.omega
/-- Relation: the distinguished set codes an `ω`-Jónsson algebra on `a 1`, where `a 0` is `ω`. -/
def jonssonRel : VRel.{u} 2 := fun F a => JonssonIn (Set.univ : ZFClass.{u}) (a 0) F (a 1)

/-- Relation: the distinguished set belongs to `a 0`. -/
def memRel' : VRel.{u} 1 := fun x a => x ∈ a 0
/-- Relation: the distinguished set lies strictly between `a 0` and `a 1`. -/
def betweenRel : VRel.{u} 2 := fun x a => a 0 ∈ x ∧ x ∈ a 1

/-- Relation: the distinguished set is a function from `a 0` to `a 1`. -/
def funRel : VRel.{u} 2 := fun s a => ZFSet.IsFunc (a 0) (a 1) s
/-- Relation: the distinguished set lies in `a 2` and is a value of `a 0` at `a 1`. -/
def valueRel : VRel.{u} 3 := fun y a => y ∈ a 2 ∧ GraphMem (a 0) (a 1) y

/-- The relations used in the proof of Kunen's inconsistency. -/
def kunenRels : List AnyVRel.{u} :=
  [⟨2, graphRel⟩, ⟨0, omegaRel⟩, ⟨2, jonssonRel⟩, ⟨1, memRel'⟩, ⟨2, betweenRel⟩,
    ⟨2, funRel⟩, ⟨3, valueRel⟩]

theorem kunenRels_def : ∀ R ∈ kunenRels.{u}, R.2.Definable := by
  simp only [kunenRels, List.forall_mem_cons]
  refine ⟨UniformDef.graphMem none (some 0) (some 1), UniformDef.omega none,
    VDef.of (UniformDef.jonssonIn (some 0) none (some 1)), UniformDef.mem none (some 0),
    UniformDef.and (UniformDef.mem (some 0) none) (UniformDef.mem none (some 1)),
    UniformDef.isFunc (some 0) (some 1) none,
    UniformDef.and (UniformDef.mem none (some 2))
      (UniformDef.graphMem (some 0) (some 1) none), ?_⟩
  simp

/-- The relations for Kunen's argument are correctly expressed in `M`. -/
def KunenReady (M : ZFSet.{u}) : Prop := ∀ R ∈ kunenRels.{u}, ExpressedIn M R.2

theorem map_two_params {f : ZFSet.{u} → ZFSet.{u}} {x y : ZFSet.{u}} (hx : f x = x)
    (hy : f y = y) : ∀ i, f ((![x, y] : Fin 2 → ZFSet.{u}) i) = ![x, y] i :=
  fun i => match i with | 0 => hx | 1 => hy

theorem empty_params {P : ZFSet.{u} → Prop} : ∀ i, P ((Fin.elim0 : Fin 0 → ZFSet.{u}) i) :=
  fun i => i.elim0
theorem two_params {P : ZFSet.{u} → Prop} {x y : ZFSet.{u}} (hx : P x) (hy : P y) :
    ∀ i, P ((![x, y] : Fin 2 → ZFSet.{u}) i) := fun i => match i with | 0 => hx | 1 => hy

namespace SubEmb
variable {X M : ZFSet.{u}} (J : SubEmb X M)

theorem comp_two (f : ZFSet.{u} → ZFSet.{u}) (x y : ZFSet.{u}) :
    (fun i => f (![x, y] i)) = ![f x, f y] := by
  funext i; match i with | 0 => rfl | 1 => rfl

theorem map_rel2 {R : VRel.{u} 2} (hR : ExpressedIn M R) {f x y : ZFSet.{u}} (hf : f ∈ X)
    (hx : x ∈ X) (hy : y ∈ X) : R (J.ap f) ![J.ap x, J.ap y] ↔ R f ![x, y] := by
  have := J.map_rel hR hf (a := ![x, y]) (two_params (P := (· ∈ X)) hx hy)
  rwa [comp_two] at this

theorem map_graph (hR : ExpressedIn M graphRel) {f x y : ZFSet.{u}} (hf : f ∈ X) (hx : x ∈ X)
    (hy : y ∈ X) : GraphMem (J.ap f) (J.ap x) (J.ap y) ↔ GraphMem f x y :=
  J.map_rel2 hR hf hx hy

theorem fix_omega (hR : ExpressedIn M omegaRel) (hw : (ZFSet.omega : ZFSet.{u}) ∈ M) :
    (ZFSet.omega : ZFSet.{u}) ∈ X ∧ J.ap ZFSet.omega = ZFSet.omega :=
  J.fix_unique hR (a := Fin.elim0) empty_params (fun i => i.elim0) hw fun _ _ => Iff.rfl

/-- The action on ordinals. -/
noncomputable def ord (α : Ordinal.{u}) : Ordinal.{u} := (J.ap α.toZFSet).rank

/-- Ordinals below a fixed ordinal are sent to ordinals below it. -/
theorem ap_below {μ α : Ordinal.{u}} (hμ : μ.toZFSet ∈ X) (hfix : J.ap μ.toZFSet = μ.toZFSet)
    (hα : α < μ) (hαX : α.toZFSet ∈ X) : J.ap α.toZFSet = (J.ord α).toZFSet ∧ J.ord α < μ := by
  have := (J.mem_iff hαX hμ).2 ((toZFSet_mem_iff _ _).2 hα)
  rw [hfix] at this
  obtain ⟨β, hβ, e⟩ := Ordinal.mem_toZFSet_iff.1 this
  rw [ord, ← e, Ordinal.rank_toZFSet]; exact ⟨rfl, hβ⟩

/-- Below a fixed ordinal `b` all of whose predecessors lie in `X`, the embedding does not
move ordinals down. -/
theorem le_ord {b : Ordinal.{u}} (hb : b.toZFSet ∈ X) (hfix : J.ap b.toZFSet = b.toZFSet)
    (hsub : ∀ α < b, α.toZFSet ∈ X) : ∀ α < b, α ≤ J.ord α := by
  intro α
  induction α using Ordinal.lt_wf.induction with
  | ind α ih =>
    intro hα
    by_contra! lt
    have hγα := ih _ lt (lt.trans hα)
    have e1 := (J.ap_below hb hfix hα (hsub α hα)).1
    have e2 := (J.ap_below hb hfix (lt.trans hα) (hsub _ (lt.trans hα))).1
    have m := (J.mem_iff (hsub _ (lt.trans hα)) (hsub α hα)).2 ((toZFSet_mem_iff _ _).2 lt)
    rw [e1, e2, toZFSet_mem_iff] at m
    exact absurd hγα (not_le.2 m)

theorem ord_lt_ord {b : Ordinal.{u}} (hb : b.toZFSet ∈ X) (hfix : J.ap b.toZFSet = b.toZFSet)
    (hsub : ∀ α < b, α.toZFSet ∈ X) {α γ : Ordinal.{u}} (h : α < γ) (hγ : γ < b) :
    J.ord α < J.ord γ := by
  have m := (J.mem_iff (hsub α (h.trans hγ)) (hsub γ hγ)).2 ((toZFSet_mem_iff _ _).2 h)
  rwa [(J.ap_below hb hfix (h.trans hγ) (hsub α (h.trans hγ))).1,
    (J.ap_below hb hfix hγ (hsub γ hγ)).1, toZFSet_mem_iff] at m

theorem ord_eq_iff {b : Ordinal.{u}} (hb : b.toZFSet ∈ X) (hfix : J.ap b.toZFSet = b.toZFSet)
    {α : Ordinal.{u}} (hα : α < b) (hαX : α.toZFSet ∈ X) :
    J.ap α.toZFSet = α.toZFSet ↔ J.ord α = α := by
  rw [(J.ap_below hb hfix hα hαX).1]; exact Ordinal.toZFSet_injective.eq_iff

/-- Natural numbers are fixed. -/
theorem ap_nat (hK : KunenReady M) (hw : (ZFSet.omega : ZFSet.{u}) ∈ X)
    (hfix : J.ap ZFSet.omega = ZFSet.omega)
    (hsub : ∀ k : ℕ, (natSet k : ZFSet.{u}) ∈ X) (n : ℕ) : J.ap (natSet n) = natSet n := by
  have h1 : ExpressedIn M memRel' := hK ⟨1, memRel'⟩ (by simp [kunenRels])
  have h2 : ExpressedIn M betweenRel := hK ⟨2, betweenRel⟩ (by simp [kunenRels])
  have hM : ∀ k : ℕ, (natSet k : ZFSet.{u}) ∈ M := fun k => J.subset (hsub k)
  rw [← toZFSet_omega0] at hw hfix
  have val : ∀ n : ℕ, ∃ k : ℕ, J.ap (natSet n) = natSet k := fun n => by
    obtain ⟨e, lt⟩ := J.ap_below hw hfix (Ordinal.natCast_lt_omega0 n) (hsub n)
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 lt
    exact ⟨k, e.trans (congrArg _ hk)⟩
  induction n with
  | zero =>
    obtain ⟨k, e⟩ := val 0
    rcases k with _ | k
    · exact e
    · obtain ⟨x, _, hx⟩ := J.witness_map h1 (a := fun _ => natSet 0) (fun _ => hsub 0)
        ⟨_, hM 0, by change _ ∈ J.ap (natSet 0); rw [e]; exact natSet_mem.2 k.succ_pos⟩
      simp [memRel'] at hx
  | succ n ih =>
    obtain ⟨k, e⟩ := val (n + 1)
    have m := (J.mem_iff (hsub n) (hsub (n + 1))).2 (natSet_mem.2 n.lt_succ_self)
    rw [ih, e, natSet_mem] at m
    rcases (Nat.succ_le_of_lt m).eq_or_lt with rfl | lt
    · exact e
    obtain ⟨x, _, hx1, hx2⟩ := J.witness_map h2 (a := ![natSet n, natSet (n + 1)])
      (two_params (P := (· ∈ X)) (hsub n) (hsub (n + 1)))
      ⟨_, hM (n + 1), by
        rw [comp_two, ih, e]; exact ⟨natSet_mem.2 n.lt_succ_self, natSet_mem.2 lt⟩⟩
    obtain ⟨i, hi, rfl⟩ := mem_natSet (n := n + 1) hx2
    have : n < i := natSet_mem.1 hx1
    omega

end SubEmb

theorem prod_mem_V {ζ : Ordinal.{u}} (hζ : IsLimitOrd ζ) {x y : ZFSet.{u}} (hx : x ∈ V ζ)
    (hy : y ∈ V ζ) : ZFSet.prod x y ∈ (V ζ : ZFSet.{u}) := (closedClass_V hζ).prod hx hy

/-! ## Kunen's theorem -/

/-- **Kunen's inconsistency**, adapted to embeddings of substructures. Let `V_ζ` be a limit
stage correctly expressing the relations of `kunenRels`, and let `j : X → V_ζ` fix `μ`.
If `μ ⊆ X`, every countable sequence from `μ` lies in `X`, and `ω < ζ`, then `j` fixes
every ordinal below `μ`. This is the form invoked in the proof of Lemma 2.3 and of
Theorem 2.10 of Aguilera–Bagaria–Lücke. -/
theorem kunen_inconsistency {X : ZFSet.{u}} {ζ μ : Ordinal.{u}} (J : SubEmb X (V ζ))
    (hlim : IsLimitOrd ζ) (hK : KunenReady (V ζ)) (hωζ : Ordinal.omega0 < ζ) (hμζ : μ < ζ)
    (hωX : ZFSet.omega ⊆ X) (hsub : μ.toZFSet ⊆ X) (hseq : assignments μ.toZFSet ⊆ X)
    (hμX : μ.toZFSet ∈ X) (hfix : J.ap μ.toZFSet = μ.toZFSet) :
    ∀ α ∈ μ.toZFSet, J.ap α = α := by
  intro a0 ha0
  by_contra hne
  have ord_sub : ∀ α < μ, α.toZFSet ∈ X := fun α h => hsub ((toZFSet_mem_iff _ _).2 h)
  obtain ⟨β0, hβ0, rfl⟩ := Ordinal.mem_toZFSet_iff.1 ha0
  have move : ∀ α < μ, J.ap α.toZFSet ≠ α.toZFSet → α < J.ord α := fun α h ne =>
    (J.le_ord hμX hfix ord_sub α h).lt_of_ne
      fun e => ne ((J.ord_eq_iff hμX hfix h (ord_sub α h)).2 e.symm)
  obtain ⟨κ, ⟨hκμ, hκ⟩, hmin⟩ := ordinal_exists_least (S := {α | α < μ ∧ α < J.ord α})
    ⟨β0, hβ0, move β0 hβ0 hne⟩
  have hG : ExpressedIn (V ζ) graphRel := hK ⟨2, graphRel⟩ (by simp [kunenRels])
  have hO : ExpressedIn (V ζ) omegaRel := hK ⟨0, omegaRel⟩ (by simp [kunenRels])
  have hJ : ExpressedIn (V ζ) jonssonRel := hK ⟨2, jonssonRel⟩ (by simp [kunenRels])
  have hωV : (ZFSet.omega : ZFSet.{u}) ∈ V ζ := by
    rw [← toZFSet_omega0]; exact toZFSet_mem_V_iff.2 hωζ
  have hμV : μ.toZFSet ∈ (V ζ : ZFSet.{u}) := toZFSet_mem_V_iff.2 hμζ
  obtain ⟨hw, hwf⟩ := J.fix_omega hO hωV
  have hnat : ∀ k : ℕ, (natSet k : ZFSet.{u}) ∈ X := fun k => hωX (natSet_mem_omega k)
  obtain ⟨F0, hF0, hJ0⟩ := exists_jonssonIn ha0
  have hA : assignments μ.toZFSet ∈ (V ζ : ZFSet.{u}) := (closedClass_V hlim).funs hωV hμV
  obtain ⟨F, hFX, _, hJF⟩ := J.witness_fixed hJ (a := ![ZFSet.omega, μ.toZFSet])
    (two_params (P := (· ∈ X)) hw hμX) (map_two_params hwf hfix)
    ⟨F0, V_subset_of_mem hF0 (prod_mem_V hlim hA hμV), hJ0⟩
  let Z := ZFSet.sep (fun y => ∃ x ∈ μ.toZFSet, J.ap x = y) μ.toZFSet
  have inZ : ∀ x ∈ μ.toZFSet, J.ap x ∈ Z := fun x hx =>
    ZFSet.mem_sep.2 ⟨hfix ▸ (J.mem_iff (hsub hx) hμX).2 hx, x, hx, rfl⟩
  have hJ' : JonssonIn (Set.univ : ZFClass.{u}) ZFSet.omega (J.ap F) μ.toZFSet := hJF
  have key := hJ'.2 Z trivial ZFSet.sep_subset (funcGraph μ.toZFSet J.ap) trivial
    ⟨funcGraph_isFunc inZ, fun a ha b hb y _ h1 h2 => J.ap_inj (hsub ha) (hsub hb)
      ((graphMem_funcGraph.1 h1).2.trans (graphMem_funcGraph.1 h2).2.symm)⟩ ?_
    ((toZFSet_mem_iff _ _).2 hκμ)
  · obtain ⟨_, x, hx, e⟩ := ZFSet.mem_sep.1 key
    obtain ⟨x, hxμ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
    rw [(J.ap_below hμX hfix hxμ (ord_sub x hxμ)).1] at e
    have e := Ordinal.toZFSet_injective e
    rcases lt_trichotomy x κ with l | rfl | l
    · exact hmin x ⟨hxμ, e ▸ l⟩ |>.not_gt l
    · exact hκ.ne e.symm
    · exact (l.trans_le (J.le_ord hμX hfix ord_sub x hxμ)).ne' e
  · intro t _ ht y hy hty
    have htA : t ∈ assignments Z := ZFSet.mem_funs.2 ht
    choose f hf hfe using fun i => (ZFSet.mem_sep.1 (seqValue_mem htA i)).2
    have hfA := encodeSeq_mem hf
    have hfX := hseq hfA
    have hS : ExpressedIn (V ζ) funRel := hK ⟨2, funRel⟩ (by simp [kunenRels])
    have hV : ExpressedIn (V ζ) valueRel := hK ⟨3, valueRel⟩ (by simp [kunenRels])
    have himg : J.ap (encodeSeq f) ∈ assignments μ.toZFSet := by
      have := (J.map_rel2 hS hfX hw hμX).2 (ZFSet.mem_funs.1 hfA)
      rw [hwf, hfix] at this
      exact ZFSet.mem_funs.2 this
    have htμ : t ∈ assignments μ.toZFSet :=
      encodeSeq_seqValue htA ▸ encodeSeq_mem fun i => (ZFSet.mem_sep.1 (seqValue_mem htA i)).1
    have eq : J.ap (encodeSeq f) = t := assignments_ext himg htμ fun i => by
      have := (J.map_graph hG hfX (hnat i) (hsub (hf i))).2 (graphMem_encodeSeq.2 rfl)
      rw [J.ap_nat hK hw hwf hnat i, hfe i] at this
      exact (graphMem_iff_seqValue himg i).1 this
    obtain ⟨v, hvX, hv⟩ := J.witness_map hV (a := ![F, encodeSeq f, μ.toZFSet])
      (fun i => match i with | 0 => hFX | 1 => hfX | 2 => hμX)
      ⟨y, V_transitive hμV hy, by
        change y ∈ J.ap μ.toZFSet ∧ GraphMem (J.ap F) (J.ap (encodeSeq f)) y
        rw [hfix, eq]; exact ⟨hy, hty⟩⟩
    have hvμ : v ∈ μ.toZFSet := hv.1
    have h1 : J.ap v ∈ μ.toZFSet := (ZFSet.mem_sep.1 (inZ v hvμ)).1
    have h2 := (J.map_graph hG hFX hfX (hsub hvμ)).2 hv.2
    rw [eq] at h2
    exact hJ'.1 t trivial _ h1 y hy h2 hty ▸ inZ v hvμ
end ImOdLc
