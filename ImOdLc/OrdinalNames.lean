module

public import ImOdLc.CodeOrder
public import ImOdLc.OrdinalDefinable

/-!
# Internal naming and ordering of ordinal definable sets

The cumulative hierarchy and the evaluation of coded descriptions with ordinal parameters
are expressed by first-order formulas. This makes ordinal definability itself definable,
gives a definable enumeration of the ordinal definable sets by ordinals, and shows that
every ordinal definable set is definable over the whole universe.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc


/-- Collections consisting of the universe alone. -/
abbrev InV : ZFClass.{u} → Prop := OnlyClass Set.univ

instance : ClosedCollection (InV.{u}) where
  transitive := fun e => e ▸ closedClass_univ.1
  closed := fun e => e ▸ closedClass_univ

theorem vSpec : RecSpec (V : Ordinal.{u} → ZFSet.{u}) (HierStep fun v w => w = ZFSet.powerset v) :=
  hierStep_spec V_zero V_add_one (G := ZFSet.powerset) (fun α h z => by
    rw [V_limit h, ZFSet.mem_iUnion]
    exact ⟨fun ⟨β, h⟩ => ⟨β.1, β.2, h⟩, fun ⟨β, hβ, h⟩ => ⟨⟨β, hβ⟩, h⟩⟩)
    (fun _ _ h => h) (fun _ => rfl)

/-- W is the stage V_b. -/
def VCert (D : ZFClass.{u}) (b W : ZFSet.{u}) : Prop :=
  Certified D (HierStep fun v w => w = ZFSet.powerset v) b W

theorem vCert_iff {b W : ZFSet.{u}} :
    VCert (Set.univ : ZFClass.{u}) b W ↔ ∃ β : Ordinal.{u}, b = β.toZFSet ∧ W = V β :=
  ⟨vSpec.certified_sound, fun ⟨_, e1, e2⟩ => e1 ▸ e2 ▸ vSpec.certified trivial⟩

theorem vCert (β : Ordinal.{u}) : VCert (Set.univ : ZFClass.{u}) β.toZFSet (V β) :=
  vSpec.certified trivial

theorem ord_sub_V (β : Ordinal.{u}) : β.toZFSet ⊆ (V β : ZFSet.{u}) := fun _ h => by
  obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 h; exact toZFSet_mem_V_iff.2 hγ

theorem seqCert_univ (M : ZFSet.{u}) :
    SeqCert (Set.univ : ZFClass.{u}) ZFSet.omega M (finSeqs M) := by
  have := (seqSpec M).certified (C := Set.univ) (β := Ordinal.omega0) trivial
  rwa [toZFSet_omega0] at this

theorem seqCert_sound {D : ZFClass.{u}} {M A : ZFSet.{u}} (h : SeqCert D ZFSet.omega M A) :
    A = finSeqs M := by
  have h' : Certified D (HierStep (SeqSuccDef ZFSet.omega M)) Ordinal.omega0.toZFSet A := by
    rw [toZFSet_omega0]; exact h
  exact (seqSpec M).certified_at h'

def IsInstrs (w I : ZFSet.{u}) : Prop :=
  ∀ c, c ∈ I ↔ ∃ o ∈ w, ∃ a ∈ w, ∃ b ∈ w, CodeIs c o a b

theorem isInstrs_iff {I : ZFSet.{u}} : IsInstrs ZFSet.omega I ↔ I = instrSet :=
  ext_iff fun _ => by rw [mem_instrSet, ← isInstrCode_iff]; simp only [codeIs_iff, IsInstrCode]

/-- The membership relation on b. -/
noncomputable def memRel (b : ZFSet.{u}) : ZFSet.{u} := ZFSet.pairSep (· ∈ ·) b b

theorem mem_memRel {b p : ZFSet.{u}} :
    p ∈ memRel b ↔ ∃ x ∈ b, ∃ y ∈ b, p = ZFSet.pair x y ∧ x ∈ y := ZFSet.mem_pairSep

theorem memRel_apply {b x y : ZFSet.{u}} (hx : x ∈ b) (hy : y ∈ b) :
    GraphMem (memRel b) x y ↔ x ∈ y := by
  rw [GraphMem, mem_memRel]
  exact ⟨fun ⟨_, _, _, _, e, h⟩ => by obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e; exact h,
    fun h => ⟨x, hx, y, hy, rfl, h⟩⟩

def RelIs (R b : ZFSet.{u}) (r : ZFSet.{u} → ZFSet.{u} → Prop) : Prop :=
  ∀ p, p ∈ R ↔ ∃ x ∈ b, ∃ y ∈ b, p = ZFSet.pair x y ∧ r x y

theorem memRel_wo {b : ZFSet.{u}} (hb : b.IsOrdinal) : WellOrders (· ∈ b) (GraphMem (memRel b)) :=
  (WellOrders.ord fun _ h => hb.mem h).congr fun _ _ hx hy => (memRel_apply hx hy).symm


/-- The frame for evaluating codes at stage b. -/
def Frame (D : ZFClass.{u}) (w I b M A R : ZFSet.{u}) : Prop :=
  w = ZFSet.omega ∧ IsInstrs w I ∧ VCert D b M ∧ SeqCert D w M A ∧ RelIs R b (· ∈ ·)

/-- The global name (b, c) denotes x. -/
def GNames (D : ZFClass.{u}) (g x : ZFSet.{u}) : Prop :=
  ∃ b ∈ D, ∃ c ∈ D, g = ZFSet.pair b c ∧
    ∃ w ∈ D, ∃ I ∈ D, ∃ M ∈ D, ∃ A ∈ D, ∃ R ∈ D, Frame D w I b M A R ∧ Names D w I A M b c x

/-- Order of global names. -/
def GLT (D : ZFClass.{u}) (g g' : ZFSet.{u}) : Prop :=
  ∃ b ∈ D, ∃ c ∈ D, g = ZFSet.pair b c ∧ ∃ b' ∈ D, ∃ c' ∈ D, g' = ZFSet.pair b' c' ∧
    (b ∈ b' ∨ (b = b' ∧ ∃ w ∈ D, w = ZFSet.omega ∧ ∃ I ∈ D, IsInstrs w I ∧
      ∃ R ∈ D, RelIs R b (· ∈ ·) ∧ CodeLT D w I b R c c'))

/-- The internal definable well-ordering of OD. -/
def GODLT (D : ZFClass.{u}) (x y : ZFSet.{u}) : Prop :=
  ∃ g ∈ D, GNames D g x ∧ ∀ g' ∈ D, GNames D g' y → GLT D g g'

def ODDef (D : ZFClass.{u}) (x : ZFSet.{u}) : Prop := ∃ g ∈ D, GNames D g x

/-! External counterparts. -/

def IsGName (g : ZFSet.{u}) : Prop :=
  ∃ (β : Ordinal.{u}) (c : ZFSet.{u}), g = ZFSet.pair β.toZFSet c ∧ IsCode instrSet β.toZFSet c

def GNamesE (g x : ZFSet.{u}) : Prop :=
  ∃ (β : Ordinal.{u}) (c : ZFSet.{u}), g = ZFSet.pair β.toZFSet c ∧
    IsCode instrSet β.toZFSet c ∧ decode (V β) c = {x}

def gOrder (g g' : ZFSet.{u}) : Prop :=
  LexComb fstOf (· ∈ ·) (fun g g' => codeOrder (fstOf g) (memRel (fstOf g)) (sndOf g) (sndOf g')) g g'

def gODOrder : ZFSet.{u} → ZFSet.{u} → Prop := MinLT IsGName gOrder GNamesE

theorem relIs_iff {R b : ZFSet.{u}} : RelIs R b (· ∈ ·) ↔ R = memRel b :=
  ext_iff fun _ => mem_memRel

theorem frame_iff {w I b M A R : ZFSet.{u}} : Frame (Set.univ : ZFClass.{u}) w I b M A R ↔
    w = ZFSet.omega ∧ I = instrSet ∧ (∃ β : Ordinal.{u}, b = β.toZFSet ∧ M = V β) ∧
      A = finSeqs M ∧ R = memRel b := by
  constructor
  · rintro ⟨rfl, i, v, s, r⟩
    exact ⟨rfl, isInstrs_iff.1 i, vCert_iff.1 v, seqCert_sound s, relIs_iff.1 r⟩
  · rintro ⟨rfl, rfl, v, rfl, rfl⟩
    exact ⟨rfl, isInstrs_iff.2 rfl, vCert_iff.2 v, seqCert_univ M, relIs_iff.2 rfl⟩

theorem gNamesLive (β : Ordinal.{u}) :
    NamesLive (Set.univ : ZFClass.{u}) β.toZFSet
      (Names (Set.univ : ZFClass.{u}) ZFSet.omega instrSet (finSeqs (V β)) (V β) β.toZFSet)
      (fun c x => decode (V β) c = {x}) :=
  namesLive_names (codesLive_univ (ord_sub_V β)) fun _ _ => trivial

theorem GNamesE.code {g x : ZFSet.{u}} (h : GNamesE g x) : IsGName g :=
  let ⟨β, c, e, hc, _⟩ := h; ⟨β, c, e, hc⟩

theorem gNames_iff {g x : ZFSet.{u}} : GNames (Set.univ : ZFClass.{u}) g x ↔ GNamesE g x := by
  constructor
  · rintro ⟨b, _, c, _, rfl, w, _, I, _, M, _, A, _, R, _, fr, nm⟩
    obtain ⟨rfl, rfl, ⟨β, rfl, rfl⟩, rfl, rfl⟩ := frame_iff.1 fr
    exact ⟨β, c, rfl, (gNamesLive β).1 c trivial x nm⟩
  · rintro ⟨β, c, rfl, hc, e⟩
    exact ⟨_, trivial, c, trivial, rfl, _, trivial, _, trivial, _, trivial, _, trivial, _, trivial,
      frame_iff.2 ⟨rfl, rfl, ⟨β, rfl, rfl⟩, rfl, rfl⟩, (gNamesLive β).2 c x hc e⟩

theorem gLT_iff {g g' : ZFSet.{u}} (h : IsGName g) (h' : IsGName g') :
    GLT (Set.univ : ZFClass.{u}) g g' ↔ gOrder g g' := by
  obtain ⟨β, c, rfl, hc⟩ := h
  obtain ⟨β', c', rfl, hc'⟩ := h'
  have live := codesLive_univ (ord_sub_V β)
  simp only [gOrder, LexComb, fstOf_pair, sndOf_pair]
  constructor
  · rintro ⟨_, _, _, _, e, _, _, _, _, e', r⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e'
    refine r.imp id ?_
    rintro ⟨eb, _, _, rfl, _, _, i, _, _, rel, lt⟩
    obtain rfl := Ordinal.toZFSet_injective eb
    rw [isInstrs_iff.1 i, relIs_iff.1 rel] at lt
    exact ⟨rfl, (codeLT_iff live hc hc').1 lt⟩
  · refine fun r => ⟨_, trivial, _, trivial, rfl, _, trivial, _, trivial, rfl, r.imp id ?_⟩
    rintro ⟨eb, lt⟩
    obtain rfl := Ordinal.toZFSet_injective eb
    exact ⟨rfl, _, trivial, rfl, _, trivial, isInstrs_iff.2 rfl, _, trivial, relIs_iff.2 rfl,
      (codeLT_iff live hc hc').2 lt⟩

theorem gODLT_iff {x y : ZFSet.{u}} : GODLT (Set.univ : ZFClass.{u}) x y ↔ gODOrder x y := by
  constructor
  · rintro ⟨g, _, n, l⟩
    have n := gNames_iff.1 n
    exact ⟨g, n.code, n, fun g' _ m => (gLT_iff n.code m.code).1 (l g' trivial (gNames_iff.2 m))⟩
  · rintro ⟨g, hg, n, l⟩
    refine ⟨g, trivial, gNames_iff.2 n, fun g' _ m => ?_⟩
    have m := gNames_iff.1 m
    exact (gLT_iff hg m.code).2 (l g' m.code m)

theorem WellOrders.gnames : WellOrders (IsGName : ZFSet.{u} → Prop) gOrder := by
  have o : WellOrders (fun b : ZFSet.{u} => b.IsOrdinal) (· ∈ ·) := WellOrders.ord fun _ h => h
  refine o.lex (p := fstOf) (fun g ⟨β, c, e, _⟩ => by
    rw [e, fstOf_pair]; exact ZFSet.isOrdinal_toZFSet β) fun b hb => ?_
  obtain ⟨β, rfl⟩ := exists_ord hb
  have inv : ∀ g, IsGName g ∧ fstOf g = β.toZFSet →
      g = ZFSet.pair β.toZFSet (sndOf g) ∧ IsCode instrSet β.toZFSet (sndOf g) := by
    rintro _ ⟨⟨γ, c, rfl, hc⟩, e⟩
    rw [fstOf_pair] at e; rw [← e, sndOf_pair]; exact ⟨rfl, hc⟩
  exact ((WellOrders.codes (memRel_wo (ZFSet.isOrdinal_toZFSet β))).pull (p := sndOf)
    (fun g hg => (inv g hg).2) fun g g' h h' e => by rw [(inv g h).1, (inv g' h').1, e]).congr
    fun g _ h _ => by rw [h.2]

theorem gODOrder_wo {G : ZFSet.{u} → Prop} (hG : ∀ x, G x → ∃ g, GNamesE g x) :
    WellOrders G gODOrder :=
  WellOrders.gnames.minLT (fun g x y _ ⟨β, c, e, _, d⟩ ⟨β', c', e', _, d'⟩ => by
      obtain ⟨e1, rfl⟩ := ZFSet.pair_inj.1 (e.symm.trans e')
      obtain rfl := Ordinal.toZFSet_injective e1
      exact ZFSet.singleton_injective (d.symm.trans d'))
    fun x hx => let ⟨g, h⟩ := hG x hx; ⟨g, h.code, h⟩

/-- Every ordinal definable set has a global name. -/
theorem exists_gName {x : ZFSet.{u}} (hx : x ∈ OD) : ∃ g, GNamesE g x := by
  obtain ⟨α, n, φ, β, hβ, hxV, hd⟩ := mem_OD.1 hx
  have hpos : (0 : Ordinal.{u}) < α := lt_of_le_of_lt zero_le (mem_V_iff.1 hxV)
  obtain ⟨c, hc, e⟩ := exists_IsCode (M := V α) (B := α.toZFSet) φ (ordinalParams β hβ)
    (fun i => (toZFSet_mem_iff _ _).2 (hβ i)) ((toZFSet_mem_iff _ _).2 hpos) (ord_sub_V α)
  refine ⟨_, α, c, rfl, hc, ZFSet.ext fun y => ?_⟩
  rw [e, definableSubset_eq, ZFSet.mem_sep, ZFSet.mem_singleton]
  exact ⟨fun ⟨_, h, s⟩ => (hd ⟨y, h⟩).1 s, fun e' => e' ▸ ⟨hxV, hxV, (hd ⟨x, hxV⟩).2 rfl⟩⟩

namespace UniformDef
variable {𝒞 : ZFClass.{u} → Prop} [TransitiveCollection 𝒞] {α : Type}

theorem isInstrs (w I : α) : UniformDef 𝒞 (fun _ (a' : α → ZFSet.{u}) =>
    IsInstrs (a' w) (a' I)) := by
  refine congr (P := fun _ a => (∀ c ∈ a I, ∃ o ∈ a w, ∃ x ∈ a w, ∃ y ∈ a w, CodeIs c o x y) ∧
      ∀ o ∈ a w, ∀ x ∈ a w, ∀ y ∈ a w, ∃ c ∈ a I, CodeIs c o x y) ?_ ?_
  · definability
  · intro D _ a _
    constructor
    · rintro ⟨h1, h2⟩ c
      refine ⟨h1 c, ?_⟩
      rintro ⟨o, ho, x, hx, y, hy, e⟩
      obtain ⟨c', hc, e'⟩ := h2 o ho x hx y hy
      rwa [(codeIs_iff.1 e).trans (codeIs_iff.1 e').symm]
    · intro h
      exact ⟨fun c => (h c).1, fun o ho x hx y hy =>
        ⟨_, (h _).2 ⟨o, ho, x, hx, y, hy, codeIs_iff.2 rfl⟩, codeIs_iff.2 rfl⟩⟩

theorem memRelIs (R b : α) : UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) =>
    RelIs (a R) (a b) (· ∈ ·)) := by
  refine congr (P := fun _ a => (∀ p ∈ a R, ∃ x ∈ a b, ∃ y ∈ a b, p = ZFSet.pair x y ∧ x ∈ y) ∧
    ∀ x ∈ a b, ∀ y ∈ a b, x ∈ y → GraphMem (a R) x y) (by definability) fun _ _ _ _ => ?_
  exact ⟨fun ⟨h1, h2⟩ p => ⟨h1 p, fun ⟨x, hx, y, hy, e, h⟩ => e ▸ h2 x hx y hy h⟩,
    fun h => ⟨fun p => (h p).1, fun x hx y hy g => (h _).2 ⟨x, hx, y, hy, rfl, g⟩⟩⟩

end UniformDef
namespace UniformDef
variable {𝒞 : ZFClass.{u} → Prop} [ClosedCollection 𝒞] {α : Type}

theorem vCertD (b w : α) : UniformDef 𝒞 (fun D (a : α → ZFSet.{u}) =>
    VCert D (a b) (a w)) :=
  hierCertified (S := fun _ _ v w => w = ZFSet.powerset v) b w (fun _ v w => powerset w v)

theorem frame (w I b M A R : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    Frame D (a' w) (a' I) (a' b) (a' M) (a' A) (a' R)) := by
  unfold Frame; definability

set_option maxHeartbeats 2000000 in
theorem gNames (g x : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    GNames D (a' g) (a' x)) := by
  unfold GNames; definability

theorem gLT (g g2 : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    GLT D (a' g) (a' g2)) := by
  unfold GLT; definability

set_option maxHeartbeats 2000000 in
theorem gODLT (x y : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    GODLT D (a' x) (a' y)) := by
  unfold GODLT; definability

set_option maxHeartbeats 2000000 in
theorem odIn (x : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    ODDef D (a' x)) := by
  unfold ODDef; definability



end UniformDef


/-- Sets named at a stage below b. -/
def NamedBelow (D : ZFClass.{u}) (b x : ZFSet.{u}) : Prop :=
  ∃ b' ∈ b, ∃ c ∈ D, ∃ g ∈ D, g = ZFSet.pair b' c ∧ GNames D g x

def ODN (D : ZFClass.{u}) (b X : ZFSet.{u}) : Prop := ∀ x ∈ D, x ∈ X ↔ NamedBelow D b x

/-- e enumerates X increasingly with respect to r from the ordinal o. -/
def IsEnum (r : ZFSet.{u} → ZFSet.{u} → Prop) (X o e : ZFSet.{u}) : Prop :=
  o.IsOrdinal ∧ ZFSet.IsFunc o X e ∧ (∀ x ∈ X, ∃ i ∈ o, GraphMem e i x) ∧
    ∀ i ∈ o, ∀ j ∈ i, ∀ x ∈ X, ∀ y ∈ X, GraphMem e j x → GraphMem e i y → r x y

section
variable {r : ZFSet.{u} → ZFSet.{u} → Prop} {X : ZFSet.{u}}

noncomputable abbrev at' (e : ZFSet.{u}) (i : Ordinal.{u}) : ZFSet.{u} := funcValue e i.toZFSet

theorem IsEnum.mem {δ i : Ordinal.{u}} {e : ZFSet.{u}} (h : IsEnum r X δ.toZFSet e) (hi : i < δ) :
    at' e i ∈ X := funcValue_mem h.2.1 ((toZFSet_mem_iff _ _).2 hi)

theorem IsEnum.lt {δ i j : Ordinal.{u}} {e : ZFSet.{u}} (h : IsEnum r X δ.toZFSet e)
    (hij : i < j) (hj : j < δ) : r (at' e i) (at' e j) :=
  h.2.2.2 _ ((toZFSet_mem_iff _ _).2 hj) _ ((toZFSet_mem_iff _ _).2 hij) _ (h.mem (hij.trans hj))
    _ (h.mem hj) (funcValue_graph h.2.1 ((toZFSet_mem_iff _ _).2 (hij.trans hj)))
    (funcValue_graph h.2.1 ((toZFSet_mem_iff _ _).2 hj))

theorem IsEnum.surj {δ : Ordinal.{u}} {e x : ZFSet.{u}} (h : IsEnum r X δ.toZFSet e) (hx : x ∈ X) :
    ∃ i < δ, at' e i = x := by
  obtain ⟨_, hi, g⟩ := h.2.2.1 x hx
  obtain ⟨i, hiδ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hi
  exact ⟨i, hiδ, funcValue_eq h.2.1 g⟩

theorem IsEnum.inj {δ i j : Ordinal.{u}} {e : ZFSet.{u}} (h : IsEnum r X δ.toZFSet e)
    (wo : WellOrders (· ∈ X) r) (hi : i < δ) (hj : j < δ) (eq : at' e i = at' e j) : i = j := by
  rcases lt_trichotomy i j with l | l | l
  · have c := h.lt l hj; rw [eq] at c; exact (wo.asymm (h.mem hj) (h.mem hj) c c).elim
  · exact l
  · have c := h.lt l hi; rw [eq] at c; exact (wo.asymm (h.mem hj) (h.mem hj) c c).elim

/-- Increasing enumerations of a well-ordered set are unique. -/
theorem IsEnum.unique {δ δ' : Ordinal.{u}} {e e' : ZFSet.{u}} (h : IsEnum r X δ.toZFSet e)
    (h' : IsEnum r X δ'.toZFSet e') (wo : WellOrders (· ∈ X) r) (i : Ordinal.{u}) (hi : i < δ) :
    i < δ' ∧ at' e i = at' e' i := by
  induction i using Ordinal.lt_wf.induction with
  | ind i ih =>
    obtain ⟨j, hj, vj⟩ := h'.surj (h.mem hi)
    rcases lt_trichotomy j i with l | rfl | g
    · exact absurd (h.inj wo (l.trans hi) hi ((ih j l (l.trans hi)).2.trans vj)) l.ne
    · exact ⟨hj, vj.symm⟩
    · obtain ⟨k, hk, vk⟩ := h.surj (h'.mem (g.trans hj))
      rcases lt_trichotomy k i with l | rfl | g'
      · exact absurd (h'.inj wo (l.trans (g.trans hj)) (g.trans hj)
          ((ih k l (l.trans hi)).2.symm.trans vk)) l.ne
      · exact ⟨g.trans hj, vk⟩
      · have c := h'.lt g hj
        rw [← vk, vj] at c
        exact (wo.asymm (h.mem hk) (h.mem hi) c (h.lt g' hk)).elim

/-- Every well-ordered set has an increasing enumeration. -/
theorem WellOrders.exists_enum (wo : WellOrders (· ∈ X) r) :
    ∃ (δ : Ordinal.{u}) (e : ZFSet.{u}), IsEnum r X δ.toZFSet e := by
  classical
  let E := (equivShrink (↥X)).symm
  let s : Shrink.{u} (↥X) → Shrink.{u} (↥X) → Prop := fun x y => r (E x).1 (E y).1
  have : IsTrans _ s := ⟨fun x y z => wo.trans (E x).2 (E y).2 (E z).2⟩
  have wf : WellFounded s := ⟨fun x => by
    by_contra hn
    obtain ⟨m, hm, ⟨nm, l⟩⟩ : ∃ m, m ∈ X ∧ (∃ a, (E a).1 = m ∧ ¬ Acc s a) ∧
        ∀ y ∈ X, (∃ a, (E a).1 = y ∧ ¬ Acc s a) → ¬ r y m :=
      wo.least (fun z => ∃ a, (E a).1 = z ∧ ¬ Acc s a) ⟨_, (E x).2, x, rfl, hn⟩
    obtain ⟨a, rfl, nm⟩ := nm
    exact nm ⟨_, fun y c => by_contra fun n => l _ (E y).2 ⟨y, rfl, n⟩ c⟩⟩
  have : IsWellOrder _ s := {
    wf := wf
    trichotomous := fun x y a b => E.injective (Subtype.ext
      (((wo.total (E x).2 (E y).2).resolve_left a).resolve_right b)) }
  let f := fun i : Ordinal.{u} => if h : i < Ordinal.type s then (E (Ordinal.enum s ⟨i, h⟩)).1 else ∅
  have fv : ∀ i h a, (a = Ordinal.enum s ⟨i, h⟩) → f i = (E a).1 := by
    rintro i h _ rfl; exact dite_eq_left h
  refine ⟨Ordinal.type s, ordGraph f (Ordinal.type s), ZFSet.isOrdinal_toZFSet _, funcGraph_isFunc ?_, ?_, ?_⟩
  · intro i hi0
    obtain ⟨i, hiδ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hi0
    rw [ordFun_toZFSet, fv i hiδ _ rfl]; exact (E _).2
  · intro x hx
    have h := Ordinal.typein_lt_type s (E.symm ⟨x, hx⟩)
    refine ⟨_, (toZFSet_mem_iff _ _).2 h, (graphMem_ordGraph_at h _).2 ?_⟩
    rw [fv _ h (E.symm ⟨x, hx⟩) (Ordinal.enum_typein s _).symm, E.apply_symm_apply]
  · intro i hi j hj x _ y _ gx gy
    obtain ⟨i, hiδ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hi
    obtain ⟨j, hji, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hj
    have hjδ := hji.trans hiδ
    rw [(graphMem_ordGraph_at hiδ _).1 gy, (graphMem_ordGraph_at hjδ _).1 gx, fv i hiδ _ rfl,
      fv j hjδ _ rfl]
    exact (Ordinal.enum_lt_enum (r := s) (o₁ := ⟨j, hjδ⟩) (o₂ := ⟨i, hiδ⟩)).2 hji

/-- x is the γ-th entry of the increasing enumeration of X. -/
def NthIn (D : ZFClass.{u}) (r : ZFSet.{u} → ZFSet.{u} → Prop) (X γ x : ZFSet.{u}) : Prop :=
  ∃ o ∈ D, ∃ e ∈ D, IsEnum r X o e ∧ γ ∈ o ∧ GraphMem e γ x

theorem nthIn_unique {D : ZFClass.{u}} (wo : WellOrders (· ∈ X) r) {γ x y : ZFSet.{u}}
    (h : NthIn D r X γ x) (h' : NthIn D r X γ y) : x = y := by
  obtain ⟨_, _, e, _, he, hγ, g⟩ := h
  obtain ⟨_, _, e', _, he', _, g'⟩ := h'
  obtain ⟨δ, rfl⟩ := exists_ord he.1
  obtain ⟨δ', rfl⟩ := exists_ord he'.1
  obtain ⟨i, hi, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hγ
  exact (funcValue_eq he.2.1 g).symm.trans ((he.unique he' wo i hi).2.trans (funcValue_eq he'.2.1 g'))

theorem exists_nthIn (wo : WellOrders (· ∈ X) r) {x : ZFSet.{u}} (hx : x ∈ X) :
    ∃ i : Ordinal.{u}, NthIn (Set.univ : ZFClass.{u}) r X i.toZFSet x := by
  obtain ⟨δ, e, h⟩ := wo.exists_enum
  obtain ⟨i, hi, g⟩ := h.2.2.1 x hx
  obtain ⟨i, _, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hi
  exact ⟨i, _, trivial, e, trivial, h, hi, g⟩

end


theorem csat_univ {α : Type} (φ : SetFormula α) (a : α → ZFSet.{u}) :
    CSat (Set.univ : ZFClass.{u}) φ a ↔ φ.Realize (fun i => univElem (a i)) :=
  csat_eq_realize (fun _ => trivial) φ

theorem isGloballyOD_of {n : ℕ} {P : ZFClass.{u} → (Option (Fin n) → ZFSet.{u}) → Prop}
    (h : UniformDef InV P) (β : Fin n → Ordinal.{u}) {x : ZFSet.{u}}
    (hx : ∀ y, P Set.univ (assign y fun i => (β i).toZFSet) ↔ y = x) : IsGloballyOD x := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨n, φ, β, fun y => ?_⟩
  have := (csat_univ φ (assign y fun i => (β i).toZFSet)).symm.trans
    ((hφ _ rfl _ fun _ => trivial).trans (hx y))
  rwa [show (fun i => univElem (assign y (fun i => (β i).toZFSet) i)) =
    assign (univElem y) (fun i => univElem (β i).toZFSet) from funext fun i => by cases i <;> rfl]
    at this

/-- A generic form: the γ-th element of X, where X is singled out in V. -/
def ODNth (D : ZFClass.{u}) (b γ x : ZFSet.{u}) : Prop :=
  ∃ X ∈ D, ODN D b X ∧ NthIn D (GODLT D) X γ x

noncomputable def odBelow (β : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (NamedBelow (Set.univ : ZFClass.{u}) β.toZFSet) (V β)

theorem namedBelow_sub {β : Ordinal.{u}} {x : ZFSet.{u}}
    (h : NamedBelow (Set.univ : ZFClass.{u}) β.toZFSet x) : ∃ g, GNamesE g x ∧ x ∈ (V β : ZFSet.{u}) := by
  obtain ⟨b, hb, c, _, g, _, rfl, n⟩ := h
  have n := gNames_iff.1 n
  obtain ⟨γ, c', e, _, d⟩ := id n
  obtain ⟨rfl, _⟩ := ZFSet.pair_inj.1 e
  have : x ∈ decode (V γ) c' := d ▸ (ZFSet.mem_singleton.2 rfl)
  exact ⟨_, n, V_mono ((toZFSet_mem_iff _ _).1 hb).le (show x ∈ (V γ : ZFSet.{u}) by unfold decode project at this; exact (ZFSet.mem_sep.1 this).1)⟩

theorem gODLT_wo {X : ZFSet.{u}} (h : ∀ x ∈ X, ∃ g, GNamesE g x) :
    WellOrders (· ∈ X) (GODLT (Set.univ : ZFClass.{u})) :=
  (gODOrder_wo h).congr fun _ _ _ _ => gODLT_iff.symm

theorem odBelow_wo (β : Ordinal.{u}) :
    WellOrders (· ∈ odBelow β) (GODLT (Set.univ : ZFClass.{u})) :=
  gODLT_wo fun _ hx => (namedBelow_sub (ZFSet.mem_sep.1 hx).2).imp fun _ => And.left

theorem oDN_iff {β : Ordinal.{u}} {X : ZFSet.{u}} :
    ODN (Set.univ : ZFClass.{u}) β.toZFSet X ↔ X = odBelow β := by
  have := ext_iff (w := X) (g := odBelow β) (P := NamedBelow (Set.univ : ZFClass.{u}) β.toZFSet)
    fun x => ZFSet.mem_sep.trans (and_iff_right_of_imp fun h => (namedBelow_sub h).choose_spec.2)
  exact Iff.trans ⟨fun h x => h x trivial, fun h x _ => h x⟩ this

theorem GNamesE.odNth {g x : ZFSet.{u}} (h : GNamesE g x) :
    ∃ β i : Ordinal.{u}, ∀ y, ODNth (Set.univ : ZFClass.{u}) β.toZFSet i.toZFSet y ↔ y = x := by
  obtain ⟨γ, c, rfl, n⟩ := h
  have hx : x ∈ odBelow (γ + 1) := ZFSet.mem_sep.2 (by
    have nb : NamedBelow (Set.univ : ZFClass.{u}) (γ + 1).toZFSet x :=
      ⟨_, self_mem_succ γ, c, trivial, _, trivial, rfl, gNames_iff.2 ⟨γ, c, rfl, n⟩⟩
    exact ⟨(namedBelow_sub nb).choose_spec.2, nb⟩)
  obtain ⟨i, hi⟩ := exists_nthIn (odBelow_wo (γ + 1)) hx
  refine ⟨γ + 1, i, fun y => ⟨?_, fun e => e ▸ ⟨_, trivial, oDN_iff.2 rfl, hi⟩⟩⟩
  rintro ⟨_, _, hX, hy⟩
  rw [oDN_iff.1 hX] at hy
  exact nthIn_unique (odBelow_wo _) hy hi

namespace UniformDef
variable {𝒞 : ZFClass.{u} → Prop} [ClosedCollection 𝒞] {α : Type}

theorem namedBelow (b x : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    NamedBelow D (a' b) (a' x)) := by
  unfold NamedBelow; definability

theorem oDN (b X : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    ODN D (a' b) (a' X)) := by
  unfold ODN; definability

theorem nthInG (X γ x : α) : UniformDef 𝒞 (fun D (a : α → ZFSet.{u}) =>
    NthIn D (GODLT D) (a X) (a γ) (a x)) := by
  unfold NthIn IsEnum; definability

theorem odNth (b γ x : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    ODNth D (a' b) (a' γ) (a' x)) := by
  unfold ODNth; definability

end UniformDef

/-- Every set with a global name is globally ordinal definable. -/
theorem GNamesE.globally {g x : ZFSet.{u}} (h : GNamesE g x) : IsGloballyOD x := by
  obtain ⟨β, i, hi⟩ := h.odNth
  exact isGloballyOD_of (P := fun D v => ODNth D (v (some 0)) (v (some 1)) (v none))
    (UniformDef.odNth _ _ _) ![β, i] hi

/-- Every ordinal definable set is definable over the whole universe from ordinals. -/
theorem isGloballyOD_of_mem_OD {x : ZFSet.{u}} (hx : x ∈ OD) : IsGloballyOD x :=
  (exists_gName hx).choose_spec.globally

theorem odIn_iff {x : ZFSet.{u}} : ODDef (Set.univ : ZFClass.{u}) x ↔ x ∈ OD :=
  ⟨fun ⟨_, _, n⟩ => (gNames_iff.1 n).globally.mem_OD,
    fun h => (exists_gName h).imp fun _ n => ⟨trivial, gNames_iff.2 n⟩⟩

end ImOdLc
