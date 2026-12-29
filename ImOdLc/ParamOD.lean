module

public import ImOdLc.Relativization
public import ImOdLc.Kunen

/-!
# Parameterized ordinal definability

The classes `OD_Γ` and `HOD_Γ` of Section 2.4 of Aguilera–Bagaria–Lücke. The elements of
`OD_{x}` are exactly the unique values at `x` of ordinal definable relations. Ordering them
by the least coded name of such a relation gives a well-ordering of `OD_{x}`, and hence of
`HOD_{x}`, definable from the parameter `x` alone.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc

/-- The class whose only member is `p`. -/
def singleParam (p : ZFSet.{u}) : ZFClass.{u} := {z | z = p}

/-- The class of members of `V_λ`. -/
def rankParams (lam : Ordinal.{u}) : ZFClass.{u} := {z | z ∈ (V lam : ZFSet.{u})}

theorem mem_HODWith {Γ : ZFClass.{u}} {x : ZFSet.{u}} :
    x ∈ HODWith Γ ↔ x ∈ ODWith Γ ∧ ∀ y ∈ x, y ∈ HODWith Γ := ZFSet.hereditarily_iff

theorem HODWith_transClosure_sub {Γ : ZFClass.{u}} {x : ZFSet.{u}} (h : x ∈ HODWith Γ) :
    ∀ y ∈ transClosure x, y ∈ ODWith Γ := by
  have aux : ∀ n : ℕ, ∀ y ∈ iteratedUnion x n, ZFSet.Hereditarily (fun y => y ∈ ODWith Γ) y := by
    intro n
    induction n with
    | zero => exact fun y hy => ZFSet.Hereditarily.mem h hy
    | succ n ih =>
      intro y hy
      obtain ⟨z, hz, hyz⟩ := ZFSet.mem_sUnion.1 hy
      exact (ih z hz).mem hyz
  intro y hy
  obtain ⟨n, hn⟩ := mem_transClosure.1 hy
  exact (aux n y hn).self

theorem HODWith_of {Γ : ZFClass.{u}} {x t : ZFSet.{u}} (hx : x ∈ ODWith Γ) (ht : t.IsTransitive)
    (hs : x ⊆ t) (ho : ∀ y ∈ t, y ∈ ODWith Γ) : x ∈ HODWith Γ := by
  have aux : ∀ z ∈ t, z ∈ HODWith Γ := by
    intro z
    induction z using ZFSet.inductionOn with
    | h z ih => exact fun hz => mem_HODWith.2 ⟨ho z hz, fun y hy => ih y hy (ht z hz hy)⟩
  exact mem_HODWith.2 ⟨hx, fun y hy => aux y (hs hy)⟩

/-- A set uniquely defined in the universe by a formula from ordinals and members of `Γ`
belongs to `OD_Γ`. -/
theorem ODWith_of_formula {Γ : ZFClass.{u}} {n : ℕ} (φ : SetFormula (Option (Fin n)))
    (p : Fin n → ZFSet.{u}) (hp : ∀ i, (p i).IsOrdinal ∨ p i ∈ Γ) {x : ZFSet.{u}}
    (hx : ∀ y, φ.Realize (univElem ∘ assign y p) ↔ y = x) : x ∈ ODWith Γ := by
  let b : ULift.{u} (Option (Fin n)) → Ordinal.{u} := fun i => (assign x p i.down).rank
  obtain ⟨θ, hθ, _, hr⟩ := hierarchy_reflection_single V_isHierarchy.{u} φ (⨆ i, b i)
  have hin : ∀ i, assign x p i ∈ (V θ : ZFSet.{u}) := fun i =>
    mem_V_iff.2 ((Ordinal.le_iSup b ⟨i⟩).trans_lt hθ)
  let a : Fin n → ↥(V θ : ZFSet.{u}) := fun i => ⟨p i, hin (some i)⟩
  refine ⟨θ, n, φ, a, hp, hin none, fun y => ?_⟩
  have h := hr (assign y a)
  rw [show V_isHierarchy.incl θ ∘ assign y a = univElem ∘ assign y.1 p by
    funext i; cases i <;> rfl] at h
  exact h.symm.trans (hx y.1)

theorem ODWith_of_def {Γ : ZFClass.{u}} {n : ℕ} (p : Fin n → ZFSet.{u})
    (hp : ∀ i, (p i).IsOrdinal ∨ p i ∈ Γ) {x : ZFSet.{u}} (R : VRel.{u} n) (hR : R.Definable)
    (hx : ∀ y, R y p ↔ y = x) : x ∈ ODWith Γ := by
  obtain ⟨φ, hφ⟩ := VDef.formula hR
  exact ODWith_of_formula φ p hp fun y => (hφ _).trans (hx y)

/-! ## Names relative to a parameter -/

/-- `y` is the unique value of the relation `F` at `p`. -/
def UniqueVal (D : ZFClass.{u}) (F p y : ZFSet.{u}) : Prop :=
  GraphMem F p y ∧ ∀ z ∈ D, GraphMem F p z → z = y

/-- The global name `g` names, relative to the parameter `p`, the set `y`. -/
def PNames (D : ZFClass.{u}) (p g y : ZFSet.{u}) : Prop :=
  ∃ F ∈ D, GNames D g F ∧ UniqueVal D F p y

/-- Internal membership in `OD_{p}`. -/
def PODDef (D : ZFClass.{u}) (p y : ZFSet.{u}) : Prop := ∃ g ∈ D, PNames D p g y

/-- Internal membership in `HOD_{p}`. -/
def PHODDef (D : ZFClass.{u}) (p y : ZFSet.{u}) : Prop :=
  PODDef D p y ∧ ∃ T ∈ D, T.IsTransitive ∧ y ⊆ T ∧ ∀ z ∈ T, PODDef D p z

/-- The internal well-ordering of `OD_{p}`. -/
def PODLT (D : ZFClass.{u}) (p y z : ZFSet.{u}) : Prop :=
  ∃ g ∈ D, PNames D p g y ∧ ∀ g' ∈ D, PNames D p g' z → GLT D g g'

abbrev Univ : ZFClass.{u} := Set.univ

namespace UniformDef
variable {α : Type}

theorem uniqueVal (F p y : α) : UniformDef (InV.{u})
    (fun D (a : α → ZFSet.{u}) => UniqueVal D (a F) (a p) (a y)) := by
  unfold UniqueVal; definability

set_option maxHeartbeats 2000000 in
theorem pNames (p g y : α) : UniformDef (InV.{u})
    (fun D (a : α → ZFSet.{u}) => PNames D (a p) (a g) (a y)) := by
  unfold PNames; definability

set_option maxHeartbeats 2000000 in
theorem pODDef (p y : α) : UniformDef (InV.{u})
    (fun D (a : α → ZFSet.{u}) => PODDef D (a p) (a y)) := by
  unfold PODDef; definability

set_option maxHeartbeats 4000000 in
theorem pHODDef (p y : α) : UniformDef (InV.{u})
    (fun D (a : α → ZFSet.{u}) => PHODDef D (a p) (a y)) := by
  unfold PHODDef; definability

set_option maxHeartbeats 4000000 in
theorem pODLT (p y z : α) : UniformDef (InV.{u})
    (fun D (a : α → ZFSet.{u}) => PODLT D (a p) (a y) (a z)) := by
  unfold PODLT; definability

end UniformDef

/-- External form of `PNames`. -/
def PNamesE (p g y : ZFSet.{u}) : Prop :=
  ∃ F, GNamesE g F ∧ UniqueVal (Univ : ZFClass.{u}) F p y

theorem GNamesE.func {g x y : ZFSet.{u}} (h : GNamesE g x) (k : GNamesE g y) : x = y := by
  obtain ⟨β, c, e, _, d⟩ := h
  obtain ⟨β', c', e', _, d'⟩ := k
  obtain ⟨e1, rfl⟩ := ZFSet.pair_inj.1 (e.symm.trans e')
  obtain rfl := Ordinal.toZFSet_injective e1
  exact ZFSet.singleton_injective (d.symm.trans d')

theorem PNamesE.func {p g x y : ZFSet.{u}} (h : PNamesE p g x) (k : PNamesE p g y) : x = y := by
  obtain ⟨F, n, v, _⟩ := h
  obtain ⟨F', n', _, u⟩ := k
  obtain rfl := n.func n'
  exact u x trivial v

theorem pNames_iff {p g y : ZFSet.{u}} : PNames (Univ : ZFClass.{u}) p g y ↔ PNamesE p g y :=
  ⟨fun ⟨F, _, n, v⟩ => ⟨F, gNames_iff.1 n, v⟩, fun ⟨F, n, v⟩ => ⟨F, trivial, gNames_iff.2 n, v⟩⟩

theorem pODDef_iff {p y : ZFSet.{u}} :
    PODDef (Univ : ZFClass.{u}) p y ↔ ∃ g, PNamesE p g y :=
  ⟨fun ⟨g, _, n⟩ => ⟨g, pNames_iff.1 n⟩, fun ⟨g, n⟩ => ⟨g, trivial, pNames_iff.2 n⟩⟩

theorem pODLT_wo {p : ZFSet.{u}} {G : ZFSet.{u} → Prop} (hG : ∀ y, G y → ∃ g, PNamesE p g y) :
    WellOrders G (PODLT (Univ : ZFClass.{u}) p) := by
  have code : ∀ {g y}, PNamesE p g y → IsGName g := fun ⟨_, n, _⟩ => n.code
  refine (WellOrders.gnames.minLT (E := PNamesE p) (fun _ _ _ _ => PNamesE.func)
    fun y hy => let ⟨g, n⟩ := hG y hy; ⟨g, code n, n⟩).congr fun y z _ _ => ?_
  constructor
  · rintro ⟨g, hg, n, l⟩
    refine ⟨g, trivial, pNames_iff.2 n, fun g' _ m => ?_⟩
    have m := pNames_iff.1 m
    exact (gLT_iff hg (code m)).2 (l g' (code m) m)
  · rintro ⟨g, _, n, l⟩
    have n := pNames_iff.1 n
    exact ⟨g, code n, n, fun g' _ m => (gLT_iff (code n) (code m)).1
      (l g' trivial (pNames_iff.2 m))⟩

/-- Relations computable from an ordinal definable set give parameterized names. -/
theorem pNamesE_of_OD {p F y : ZFSet.{u}} (hF : F ∈ OD)
    (h : UniqueVal (Univ : ZFClass.{u}) F p y) : PODDef (Univ : ZFClass.{u}) p y :=
  pODDef_iff.2 (let ⟨g, n⟩ := exists_gName hF; ⟨g, F, n, h⟩)


/-- The subset of an ordinal definable set cut out by a definable property is ordinal
definable. -/
theorem OD_sep {n : ℕ} (p : Fin n → ZFSet.{u}) (hp : ∀ i, p i ∈ OD) {x : ZFSet.{u}} (hx : x ∈ OD)
    (R : VRel.{u} n) (hR : R.Definable) : ZFSet.sep (fun z => R z p) x ∈ OD := by
  let idx : Option (Fin n) → Option (Fin (n + 1)) ⊕ Unit :=
    assign (.inr ()) fun i => .inl (some i.succ)
  have hS : VDef fun v : Option (Fin (n + 1)) ⊕ Unit → ZFSet.{u} =>
      R (v (.inr ())) fun i => v (.inl (some i.succ)) := VDef.sub idx hR
  exact OD_of_def (Fin.cons x p) (some_assign_mem (P := (· ∈ OD)) hx hp)
    (fun v => CutOut (Set.univ : ZFClass.{u}) (v (some 0))
      (fun z => R z fun i => v (some i.succ)) (v none))
    (VDef.of (P := fun D (v : Option (Fin (n + 1)) → ZFSet.{u}) =>
        ∀ z ∈ D, z ∈ v none ↔ z ∈ v (some 0) ∧ R z fun i => v (some i.succ))
      (UniformDef.forall_of (UniformDef.iff (by definability)
        (UniformDef.and (by definability) hS))))
    fun _ => cutOut_iff

/-- The graph on `U × W` of a definable relation is ordinal definable. -/
theorem OD_rel {n : ℕ} (p : Fin n → ZFSet.{u}) (hp : ∀ i, p i ∈ OD) {U W : ZFSet.{u}}
    (hU : U ∈ OD) (hW : W ∈ OD)
    (S : ZFSet.{u} → ZFSet.{u} → (Fin n → ZFSet.{u}) → Prop)
    (hS : VDef fun v : Option (Fin n) ⊕ Fin 2 → ZFSet.{u} =>
      S (v (.inr 0)) (v (.inr 1)) fun i => v (.inl (some i))) :
    ZFSet.pairSep (fun x y => S x y p) U W ∈ OD := by
  have hpair : VDef.{u} fun v : Option (Fin n) ⊕ Fin 2 → ZFSet.{u} =>
      v (.inl none) = ZFSet.pair (v (.inr 0)) (v (.inr 1)) := UniformDef.orderedPair _ _ _
  have := OD_sep p hp (OD_prod hU hW)
    (fun z a => ∃ w : Fin 2 → ZFSet.{u}, z = ZFSet.pair (w 0) (w 1) ∧ S (w 0) (w 1) a)
    (VDef.exs (hpair.and hS))
  convert this using 1
  ext z
  rw [ZFSet.mem_sep, ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x, hx, y, hy, rfl, s⟩
    exact ⟨mem_prod_pair hx hy, ![x, y], rfl, s⟩
  · rintro ⟨hz, w, rfl, s⟩
    obtain ⟨hx, hy⟩ := ZFSet.pair_mem_prod.1 hz
    exact ⟨_, hx, _, hy, rfl, s⟩

/-- The translated relation: from input `x` and the ordinal parameters derive the slot values
`t`, then evaluate `φ` at `y` inside the stage `a 0`. -/
def Translated {n : ℕ} (φ : SetFormula (Option (Fin n)))
    (slot : Fin n → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (x y : ZFSet.{u}) (a : Fin (n + 1) → ZFSet.{u}) : Prop :=
  ∃ t : Fin n → ZFSet.{u}, (∀ i, slot i x (a i.succ) (t i)) ∧ CSat (asClass (a 0)) φ (assign y t)



theorem translated_def {n : ℕ} (φ : SetFormula (Option (Fin n)))
    (slot : Fin n → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (hslot : ∀ i, VDef fun v : Fin 3 → ZFSet.{u} => slot i (v 0) (v 1) (v 2)) :
    VDef fun v : Option (Fin (n + 1)) ⊕ Fin 2 → ZFSet.{u} =>
      Translated φ slot (v (.inr 0)) (v (.inr 1)) fun i => v (.inl (some i)) := by
  let T := (Option (Fin (n + 1)) ⊕ Fin 2) ⊕ Fin n
  have h1 : VDef fun v : T → ZFSet.{u} =>
      ∀ i, slot i (v (.inl (.inr 0))) (v (.inl (.inl (some i.succ)))) (v (.inr i)) :=
    VDef.allFin fun i => VDef.sub (R := fun v : Fin 3 → ZFSet.{u} => slot i (v 0) (v 1) (v 2))
      (![Sum.inl (Sum.inr 0), Sum.inl (Sum.inl (some i.succ)), Sum.inr i] : Fin 3 → T) (hslot i)
  have h2 := vdef_innerSat.{u} (α := Option (Fin n)) (β := T)
    (assign (Sum.inl (Sum.inr 1)) Sum.inr) (Sum.inl (Sum.inl (some 0))) φ
  refine (VDef.exs (β := Fin n) (h1.and h2)).congr' fun v => exists_congr fun t =>
    and_congr_right fun _ => ?_
  unfold InnerSat
  rw [show ((Sum.elim v t : T → ZFSet.{u}) ∘ assign (Sum.inl (Sum.inr 1)) Sum.inr :
    Option (Fin n) → ZFSet.{u}) = assign (v (.inr 1)) t by funext i; cases i <;> rfl]
  rfl

/-- A generic translation. Suppose `x` is defined over `V_α` and every parameter of its
description can be recovered from one input `q` and an ordinal by a definable slot rule. Then `x` has
a name relative to `q`. -/
theorem pODDef_of_slots {α : Ordinal.{u}} {n : ℕ} (φ : SetFormula (Option (Fin n)))
    (a : Fin n → ↥(V α : ZFSet.{u})) {x q : ZFSet.{u}} (hx : x ∈ (V α : ZFSet.{u}))
    (hd : ∀ y : ↥(V α : ZFSet.{u}), Satisfies (V α) φ (assign y a) ↔ y.1 = x)
    (o : Fin n → Ordinal.{u}) (slot : Fin n → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (hslot : ∀ i, VDef fun v : Fin 3 → ZFSet.{u} => slot i (v 0) (v 1) (v 2))
    (hs : ∀ i t, slot i q (o i).toZFSet t ↔ t = (a i).1) :
    PODDef (Univ : ZFClass.{u}) q x := by
  let par : Fin (n + 1) → ZFSet.{u} := Fin.cons (V α) fun i => (o i).toZFSet
  have hq : q ∈ (V (q.rank + 1) : ZFSet.{u}) := mem_V_iff.2 (lt_add_one _)
  have hOD := OD_rel par (some_assign_mem (P := (· ∈ OD)) (V_mem_OD α)
    fun i => ordinal_mem_OD (o i)) (V_mem_OD (q.rank + 1)) (V_mem_OD α) (Translated φ slot) (translated_def φ slot hslot)
  have key : ∀ y (hy : y ∈ (V α : ZFSet.{u})), Translated φ slot q y par ↔ y = x := by
    intro y hy
    have r : CSat (asClass (V α : ZFSet.{u})) φ (assign y fun i => (a i).1) ↔ y = x := by
      rw [← hd ⟨y, hy⟩, Satisfies, ← csat_asClass,
        show (fun i => (assign (⟨y, hy⟩ : ↥(V α : ZFSet.{u})) a i).1) =
          assign y fun i => (a i).1 by funext i; cases i <;> rfl]
    refine ⟨fun ⟨t, ht, c⟩ => ?_, fun h => ⟨fun i => (a i).1, fun i => (hs i _).2 rfl, r.2 h⟩⟩
    obtain rfl : t = fun i => (a i).1 := funext fun i => (hs i _).1 (ht i)
    exact r.1 c
  refine pNamesE_of_OD hOD ⟨graphMem_pairSep'.2 ⟨hq, hx, (key x hx).2 rfl⟩, fun z _ g => ?_⟩
  obtain ⟨_, hz, t⟩ := graphMem_pairSep'.1 g
  exact (key z hz).1 t

/-- Translation in which non-ordinal parameters are recovered from `q` by one rule `get'`. -/
theorem pODDef_of_desc {α : Ordinal.{u}} {n : ℕ} (φ : SetFormula (Option (Fin n)))
    (a : Fin n → ↥(V α : ZFSet.{u})) {x q : ZFSet.{u}} (hx : x ∈ (V α : ZFSet.{u}))
    (hd : ∀ y : ↥(V α : ZFSet.{u}), Satisfies (V α) φ (assign y a) ↔ y.1 = x)
    (get' : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (hget : VDef fun v : Fin 3 → ZFSet.{u} => get' (v 0) (v 1) (v 2))
    (hs : ∀ i : Fin n, (a i).1.IsOrdinal ∨
      ∀ t, get' q ((i.1 : Ordinal.{u})).toZFSet t ↔ t = (a i).1) :
    PODDef (Univ : ZFClass.{u}) q x := by
  classical
  refine pODDef_of_slots (q := q) φ a hx hd
    (fun i => if (a i).1.IsOrdinal then (a i).1.rank else (i.1 : Ordinal.{u}))
    (fun i x o t => if (a i).1.IsOrdinal then t = o else get' x o t) (fun i => ?_)
    fun i t => ?_
  · by_cases h : (a i).1.IsOrdinal
    · simp only [h, ite_true]; exact VDef.eq 2 1
    · simp only [h, ite_false]; exact hget
  · by_cases h : (a i).1.IsOrdinal
    · simp only [h, ite_true, h.toZFSet_rank_eq]
    · simp only [h, ite_false]; exact (hs i).resolve_left h t

/-- `y` is the unique value at `a 2` of the relation with ordinal coordinates `a 0`, `a 1`. -/
def ParamVal (D : ZFClass.{u}) (b i p y : ZFSet.{u}) : Prop :=
  ∃ F ∈ D, ODNth D b i F ∧ UniqueVal D F p y

set_option maxHeartbeats 4000000 in
theorem UniformDef.paramVal {α : Type} (b i p y : α) : UniformDef (InV.{u})
    (fun D (a : α → ZFSet.{u}) => ParamVal D (a b) (a i) (a p) (a y)) := by
  unfold ParamVal; definability

/-- Every set with a name relative to `p` lies in `OD_{p}`. -/
theorem mem_ODWith_of_pODDef {p x : ZFSet.{u}} (hx : PODDef (Univ : ZFClass.{u}) p x) :
    x ∈ ODWith (singleParam p) := by
  obtain ⟨g, F, n, v, u⟩ := pODDef_iff.1 hx
  obtain ⟨β, i, hi⟩ := n.odNth
  refine ODWith_of_def ![β.toZFSet, i.toZFSet, p] (fun k => match k with
    | 0 => Or.inl (ZFSet.isOrdinal_toZFSet _) | 1 => Or.inl (ZFSet.isOrdinal_toZFSet _)
    | 2 => Or.inr rfl) (fun y a => ParamVal (Univ : ZFClass.{u}) (a 0) (a 1) (a 2) y)
    (VDef.of (UniformDef.paramVal (some 0) (some 1) (some 2) none)) fun y => ⟨?_, ?_⟩
  · rintro ⟨G, _, h, k, _⟩
    obtain rfl : G = F := (hi G).1 h
    exact u y trivial k
  · rintro rfl
    exact ⟨F, trivial, (hi F).2 rfl, v, u⟩

/-- The internal definition of `OD_{p}` is correct. -/
theorem pODDef_iff_mem {p x : ZFSet.{u}} :
    PODDef (Univ : ZFClass.{u}) p x ↔ x ∈ ODWith (singleParam p) := by
  refine ⟨mem_ODWith_of_pODDef, ?_⟩
  rintro ⟨α, n, φ, a, hp, hx, hd⟩
  exact pODDef_of_desc φ a hx hd (fun q _ t => t = q) (VDef.eq 2 0)
    fun i => (hp i).imp id fun e t => by rw [show (a i).1 = p from e]

/-- The internal definition of `HOD_{p}` is correct. -/
theorem pHODDef_iff {p x : ZFSet.{u}} :
    PHODDef (Univ : ZFClass.{u}) p x ↔ x ∈ HODWith (singleParam p) :=
  ⟨fun ⟨h, _, _, hT, hs, ho⟩ => HODWith_of (mem_ODWith_of_pODDef h) hT hs
      fun y hy => mem_ODWith_of_pODDef (ho y hy),
    fun h => ⟨pODDef_iff_mem.2 (mem_HODWith.1 h).1, _, trivial, transClosure_transitive x,
      subset_transClosure x, fun y hy => pODDef_iff_mem.2 (HODWith_transClosure_sub h y hy)⟩⟩

/-- The canonical well-ordering of `HOD_{p}` used in the proof of Theorem 2.10 of
Aguilera–Bagaria–Lücke. -/
def hodWithOrder (p : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} → Prop := PODLT (Univ : ZFClass.{u}) p

theorem hodWithOrder_wo (p : ZFSet.{u}) :
    WellOrders (· ∈ HODWith (singleParam p)) (hodWithOrder p) :=
  pODLT_wo fun _ h => pODDef_iff.1 (pODDef_iff_mem.2 (mem_HODWith.1 h).1)

/-- The canonical well-ordering of `HOD_{p}` is definable from the parameter `p`. -/
theorem hodWithOrder_definable : VRel.Definable.{u} (n := 2)
    fun y a => hodWithOrder (a 0) y (a 1) := VDef.of (UniformDef.pODLT (some 0) none (some 1))

/-! ## Reducing `OD_{V_λ}` to `OD_{x}` -/

/-- A finite tuple of members of a limit stage `V_λ`, `λ > ω`, is coded by one member. -/
theorem exists_bundle {lam : Ordinal.{u}} (hl : IsLimitOrd lam) (hω : Ordinal.omega0 < lam)
    : ∀ (n : ℕ) (f : ℕ → ZFSet.{u}), (∀ k < n, f k ∈ (V lam : ZFSet.{u})) →
      (∀ k, n ≤ k → f k = (∅ : ZFSet.{u})) → encodeSeq f ∈ (V lam : ZFSet.{u}) := by
  have bound : ∀ (n : ℕ) (f : ℕ → ZFSet.{u}), (∀ k < n, f k ∈ (V lam : ZFSet.{u})) →
      ∃ β < lam, Ordinal.omega0 ≤ β ∧ ∀ k < n, f k ∈ (V β : ZFSet.{u}) := by
    intro n
    induction n with
    | zero => exact fun _ _ => ⟨_, hω, le_rfl, fun k h => absurd h k.not_lt_zero⟩
    | succ n ih =>
      intro f hf
      obtain ⟨β, hβ, hw, hb⟩ := ih f fun k h => hf k (h.trans n.lt_succ_self)
      have hn : (f n).rank + 1 < lam := hl.2 _ (mem_V_iff.1 (hf n n.lt_succ_self))
      refine ⟨max β ((f n).rank + 1), max_lt hβ hn, hw.trans (le_max_left _ _), fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      · exact V_mono (le_max_left _ _) (hb k h)
      · exact V_mono (le_max_right _ _) (mem_V_iff.2 (lt_add_one _))
  intro n f hf hz
  obtain ⟨β, hβ, hw, hb⟩ := bound n f hf
  have ha : assignments (V β) ∈ (V lam : ZFSet.{u}) :=
    (closedClass_V hl).funs (by rw [← toZFSet_omega0]; exact toZFSet_mem_V_iff.2 hω)
      (V_mem_V_iff.2 hβ)
  refine V_transitive ha (encodeSeq_mem fun k => ?_)
  by_cases h : k < n
  · exact hb k h
  · rw [hz k (not_lt.1 h)]; exact mem_V_iff.2 (by simpa using Ordinal.omega0_pos.trans_le hw)

/-- The first step of the proof of Theorem 2.10 of Aguilera–Bagaria–Lücke: every set in
`OD_{V_λ}`, for a limit `λ > ω`, lies in `OD_{q}` for a single `q ∈ V_λ`. -/
theorem exists_single_param {lam : Ordinal.{u}} (hl : IsLimitOrd lam)
    (hω : Ordinal.omega0 < lam) {x : ZFSet.{u}} (hx : x ∈ ODWith (rankParams lam)) :
    ∃ q ∈ (V lam : ZFSet.{u}), x ∈ ODWith (singleParam q) := by
  classical
  obtain ⟨α, n, φ, a, hp, hx, hd⟩ := hx
  let f : ℕ → ZFSet.{u} := fun k =>
    if h : k < n then (if (a ⟨k, h⟩).1.IsOrdinal then ∅ else (a ⟨k, h⟩).1) else ∅
  refine ⟨encodeSeq f, exists_bundle hl hω n f (fun k hk => ?_) fun k hk => ?_,
    mem_ODWith_of_pODDef (pODDef_of_desc φ a hx hd GraphMem (UniformDef.graphMem 0 1 2)
      fun i => ?_)⟩
  · simp only [f, hk, dite_true]
    split_ifs with o
    · exact limit_empty_mem hl
    · exact (hp _).resolve_left o
  · simp only [f, not_lt.2 hk, dite_false]
  · by_cases o : (a i).1.IsOrdinal
    · exact Or.inl o
    · have e : f i.1 = (a i).1 := by simp only [f, i.2, o, dite_true, ite_false]
      exact Or.inr fun t => (graphMem_encodeSeq (f := f) (i := i.1)).trans (by rw [e, eq_comm])

end ImOdLc
