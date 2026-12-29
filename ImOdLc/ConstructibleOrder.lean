module

public import ImOdLc.HODModel

/-!
# An internal well-ordering of L

Each stage of L carries a well-ordering computed recursively and certified inside any inner
model: earlier elements precede later ones, and elements appearing together are ordered by
their least coded descriptions. This yields L ⊆ HOD and internal choice in L.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc

/-- Finite graphs of members of C lie in C. -/
theorem ModelsZFClass.finGraph {C : ZFClass.{u}} (hC : ModelsZFClass C)
    (ho : (ZFSet.omega : ZFSet.{u}) ∈ C) {B f : ZFSet.{u}} (hB : B ∈ C) {n : ℕ}
    (hf : ZFSet.IsFunc (natSet n) B f) : f ∈ C := by
  have key : ∀ m ≤ n, ordGraph (fun β => funcValue f β.toZFSet) m ∈ C := by
    intro m
    induction m with
    | zero =>
      intro _
      convert hC.empty
      ext p
      simp [ordGraph, funcGraph]
    | succ m ih =>
      intro hm
      rw [Nat.cast_succ]
      have hmem : (natSet m : ZFSet.{u}) ∈ natSet n := natSet_mem.2 hm
      exact hC.ordGraph_succ (hC.transitive _ ho _ (natSet_mem_omega m)) (ih (Nat.le_of_succ_le hm))
        (hC.transitive _ hB _ (funcValue_mem hf hmem))
  have e : f = ordGraph (fun β => funcValue f β.toZFSet) n := by
    refine ext_func hf (funcGraph_isFunc fun z hz => ?_) fun z hz => ?_
    · obtain ⟨β, _, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hz
      rw [ordFun_toZFSet]; exact funcValue_mem hf hz
    · rw [show funcValue (ordGraph (fun β => funcValue f β.toZFSet) n) z = _ from
        funcValue_funcGraph (x := (n : Ordinal.{u}).toZFSet) _ hz, ordFun]
      obtain ⟨β, _, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hz
      simp
  rw [e]; exact key n le_rfl

theorem ModelsZFClass.instrSet_mem {C : ZFClass.{u}} (hC : ModelsZFClass C)
    (ho : (ZFSet.omega : ZFSet.{u}) ∈ C) : (instrSet : ZFSet.{u}) ∈ C := by
  have := hC.transitiveCollection
  have s := isInstrs_iff.2 (rfl : (instrSet : ZFSet.{u}) = instrSet)
  refine hC.sepEq _ (par1 ho) (hC.prod ho (hC.prod ho ho))
    (fun v => ∃ o ∈ v (some 0), ∃ a ∈ v (some 0), ∃ b ∈ v (some 0), CodeIs (v none) o a b)
    (by definability) (fun c _ => (s c).symm) fun c hc => ?_
  obtain ⟨o, h1, a, h2, b, h3, e⟩ := (s c).1 hc
  rw [codeIs_iff.1 e]; exact mem_prod_pair h1 (mem_prod_pair h2 h3)

theorem ModelsZFClass.codesLive {C : ZFClass.{u}} (hC : ModelsZFClass C)
    (ho : (ZFSet.omega : ZFSet.{u}) ∈ C) {M : ZFSet.{u}} (hM : M ∈ C) (hA : finSeqs M ∈ C) :
    CodesLive C M M := by
  refine ⟨hC.transitive, fun _ h => h, fun c hc => ?_⟩
  obtain ⟨k, n, hk, hn⟩ := hc.idx
  obtain ⟨e, hP, hq⟩ := hc.spec hk
  have o := fun j => hC.transitive _ ho _ (natSet_mem_omega j)
  have p1 := hC.finGraph ho (hC.instrSet_mem ho) hP
  have p2 : cQ c ∈ C := hC.finGraph ho hM (hn ▸ hq.2)
  refine ⟨?_, fun j _ => ?_⟩
  · rw [e, hk, hn]
    exact hC.orderedPair p1 (hC.orderedPair (o k) (hC.orderedPair (o n) p2))
  · exact (hC.evalComputed ho hA hM p1 j).1


/-- Local order on the elements newly appearing after M. -/
def locOrder (M R : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} → Prop :=
  MinLT (IsCode instrSet M) (codeOrder M R) (fun c y => y = decode M c)

/-- The successor clause. -/
def SuccLT (M N R : ZFSet.{u}) (loc : ZFSet.{u} → ZFSet.{u} → Prop) (x y : ZFSet.{u}) : Prop :=
  GraphMem R x y ∨ (¬ y ∈ M ∧ y ∈ N ∧ (x ∈ M ∨ (x ∈ N ∧ loc x y)))

noncomputable def succOrder (M R : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pairSep (SuccLT M (Def M) R (locOrder M R)) (Def M) (Def M)

/-- The well-ordering of L_α, as a set of pairs. -/
noncomputable def lOrderAt (α : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn (motive := fun _ => ZFSet.{u}) α ∅ (fun β R => succOrder (Lstage β) R)
    (fun β _ ih => ZFSet.iUnion (fun γ : Set.Iio β => ih γ.1 γ.2))

theorem lOrderAt_zero : (lOrderAt 0 : ZFSet.{u}) = ∅ := by simp [lOrderAt]

theorem lOrderAt_succ (α : Ordinal.{u}) : lOrderAt (α + 1) = succOrder (Lstage α) (lOrderAt α) := by
  simp [lOrderAt]

theorem mem_lOrderAt_limit {α : Ordinal.{u}} (hα : IsLimitOrd α) (p : ZFSet.{u}) :
    p ∈ lOrderAt α ↔ ∃ β < α, p ∈ lOrderAt β := by
  unfold lOrderAt
  rw [Ordinal.limitRecOn_limit _ _ _ _ ((isLimitOrd_iff_isSuccLimit α).1 hα), ZFSet.mem_iUnion]
  exact ⟨fun ⟨β, h⟩ => ⟨β.1, β.2, h⟩, fun ⟨β, hβ, h⟩ => ⟨⟨β, hβ⟩, h⟩⟩

theorem graphMem_pairSep {r : ZFSet.{u} → ZFSet.{u} → Prop} {N x y : ZFSet.{u}} :
    GraphMem (ZFSet.pairSep r N N) x y ↔ x ∈ N ∧ y ∈ N ∧ r x y := by
  rw [GraphMem, ZFSet.mem_pairSep]
  refine ⟨?_, fun h => ⟨x, h.1, y, h.2.1, rfl, h.2.2⟩⟩
  rintro ⟨_, a, _, b, e, c⟩
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e; exact ⟨a, b, c⟩

theorem loc_code {M y : ZFSet.{u}} (hne : ∃ x, x ∈ M) (hy : y ∈ Def M) :
    ∃ c, IsCode instrSet M c ∧ y = decode M c := by
  obtain ⟨x0, h0⟩ := hne
  obtain ⟨n, φ, a, rfl⟩ := mem_Def.1 hy
  obtain ⟨c, hc, e⟩ := exists_IsCode (B := M) φ a (fun i => (a i).2) h0 fun _ h => h
  exact ⟨c, hc, e.symm⟩

theorem loc_wo {M R : ZFSet.{u}} (wo : WellOrders (· ∈ M) (GraphMem R)) :
    WellOrders (fun y => y ∈ Def M ∧ ¬ y ∈ M) (locOrder M R) := by
  by_cases hne : ∃ x, x ∈ M
  · exact (WellOrders.codes wo).minLT (fun _ _ _ _ a b => a.trans b.symm) fun _ h => loc_code hne h.1
  have emp : ∀ y ∈ Def M, y = ∅ := fun y hy => ZFSet.ext fun z =>
    ⟨fun h => (hne ⟨z, subset_of_mem_Def hy h⟩).elim, fun h => (ZFSet.notMem_empty z h).elim⟩
  have same : ∀ x y, x ∈ Def M → y ∈ Def M → x = y := fun x y a b => (emp x a).trans (emp y b).symm
  have nl : ∀ {x y}, x ∈ Def M → y ∈ Def M → ¬ locOrder M R x y := by
    rintro x y a b ⟨c, hc, e, l⟩
    exact (WellOrders.codes wo).asymm hc hc (l c hc (same y x b a ▸ e)) (l c hc (same y x b a ▸ e))
  exact ⟨fun a b _ g => (nl a.1 b.1 g).elim, fun a b g => (nl a.1 b.1 g).elim,
    fun a b => Or.inr (Or.inl (same _ _ a.1 b.1)),
    fun _ ⟨x, hx, hs⟩ => ⟨x, hx, hs, fun _ hy _ => nl hy.1 hx.1⟩⟩


/-- Properties of the ordering on a stage. -/
structure OrderOn (M R : ZFSet.{u}) : Prop where
  wo : WellOrders (· ∈ M) (GraphMem R)
  sub : ∀ {x y}, GraphMem R x y → x ∈ M ∧ y ∈ M
  rel : ∀ p ∈ R, ∃ x ∈ M, ∃ y ∈ M, p = ZFSet.pair x y

theorem graphMem_succOrder {M R x y : ZFSet.{u}} (hT : M.IsTransitive) (h : OrderOn M R) :
    GraphMem (succOrder M R) x y ↔ SuccLT M (Def M) R (locOrder M R) x y := by
  rw [succOrder, graphMem_pairSep]
  refine ⟨fun g => g.2.2, fun g => ⟨?_, ?_, g⟩⟩
  · rcases g with g | ⟨_, _, g | ⟨g, _⟩⟩
    exacts [subset_Def hT (h.sub g).1, subset_Def hT g, g]
  · exact g.elim (fun g => subset_Def hT (h.sub g).2) fun g => g.2.1

theorem WellOrders.append {A B : ZFSet.{u} → Prop} {r s : ZFSet.{u} → ZFSet.{u} → Prop}
    (hA : WellOrders A r) (hB : WellOrders B s) (disj : ∀ x, A x → ¬ B x)
    (ra : ∀ {x y}, r x y → A x ∧ A y) :
    WellOrders (fun x => A x ∨ B x) (fun x y => r x y ∨ (B y ∧ (A x ∨ (B x ∧ s x y)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x y z _ _ _ (g | ⟨by1, g⟩) (g' | ⟨bz, g'⟩)
    · exact Or.inl (hA.trans (ra g).1 (ra g).2 (ra g').2 g g')
    · exact Or.inr ⟨bz, Or.inl (ra g).1⟩
    · exact (disj _ (ra g').1 by1).elim
    · refine Or.inr ⟨bz, g.imp id fun ⟨bx, s1⟩ => ⟨bx, ?_⟩⟩
      exact hB.trans bx by1 bz s1 (g'.resolve_left fun a => disj _ a by1).2
  · rintro x y _ _ (g | ⟨by1, g⟩) (g' | ⟨bx, g'⟩)
    · exact hA.asymm (ra g).1 (ra g).2 g g'
    · exact disj _ (ra g).1 bx
    · exact disj _ (ra g').1 by1
    · have s1 := (g.resolve_left fun a => disj _ a bx).2
      exact hB.asymm bx by1 s1 (g'.resolve_left fun a => disj _ a by1).2
  · rintro x y (a | a) (b | b)
    · exact (hA.total a b).imp Or.inl (Or.imp_right Or.inl)
    · exact Or.inl (Or.inr ⟨b, Or.inl a⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨a, Or.inl b⟩))
    · exact (hB.total a b).imp (fun g => Or.inr ⟨b, Or.inr ⟨a, g⟩⟩)
        (Or.imp_right fun g => Or.inr ⟨a, Or.inr ⟨b, g⟩⟩)
  · intro S ⟨x, hx, hs⟩
    by_cases e : ∃ x, A x ∧ S x
    · obtain ⟨m, hm, hsm, l⟩ := hA.least S e
      refine ⟨m, Or.inl hm, hsm, ?_⟩
      rintro y _ hy (g | ⟨g, _⟩)
      · exact l y (ra g).1 hy g
      · exact disj _ hm g
    · obtain ⟨m, hm, hsm, l⟩ := hB.least S ⟨x, hx.resolve_left fun a => e ⟨x, a, hs⟩, hs⟩
      refine ⟨m, Or.inr hm, hsm, ?_⟩
      rintro y _ hy (g | ⟨_, g | ⟨by1, g⟩⟩)
      · exact e ⟨y, (ra g).1, hy⟩
      · exact e ⟨y, g, hy⟩
      · exact l y by1 hy g

theorem OrderOn.succ {M R : ZFSet.{u}} (hT : M.IsTransitive) (h : OrderOn M R) :
    OrderOn (Def M) (succOrder M R) := by
  have wo := (h.wo.append (B := fun y => y ∈ Def M ∧ ¬ y ∈ M) (loc_wo h.wo)
    (fun _ a b => b.2 a) h.sub).mono (K' := (· ∈ Def M)) fun x hx =>
      (em (x ∈ M)).imp id fun n => ⟨hx, n⟩
  refine ⟨wo.congr fun x y hx hy => ?_, fun g => (graphMem_pairSep.1 g).imp_right And.left,
    fun p hp => (ZFSet.mem_pairSep.1 hp).imp fun _ a => ⟨a.1, a.2.imp fun _ b => ⟨b.1, b.2.1⟩⟩⟩
  rw [graphMem_succOrder hT h, SuccLT]
  simp only [hx, hy, true_and]; tauto


/-- Below α, the orderings extend each other as initial segments. -/
def Extends (α β : Ordinal.{u}) : Prop :=
  ∀ x y, y ∈ Lstage α → (GraphMem (lOrderAt β) x y ↔ GraphMem (lOrderAt α) x y)

theorem extends_succ {α : Ordinal.{u}} (h : OrderOn (Lstage α) (lOrderAt α)) :
    Extends α (α + 1) := fun x y hy => by
  rw [lOrderAt_succ, graphMem_succOrder (Lstage_transitive α) h, SuccLT]; simp [hy]

/-- The end-extension property of the full hierarchy below a given bound. -/
theorem lOrderAt_good (α : Ordinal.{u}) :
    OrderOn (Lstage α) (lOrderAt α) ∧ ∀ β ≤ α, Extends β α := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    refine ⟨?_, fun β hβ => by rw [nonpos_iff_eq_zero.1 hβ]; exact fun _ _ _ => Iff.rfl⟩
    rw [Lstage_zero, lOrderAt_zero]
    exact ⟨WellOrders.empty ZFSet.notMem_empty, fun g => (ZFSet.notMem_empty _ g).elim,
      fun p g => (ZFSet.notMem_empty _ g).elim⟩
  | add_one α ih =>
    refine ⟨?_, fun β hβ => ?_⟩
    · rw [Lstage_add_one, lOrderAt_succ]; exact ih.1.succ (Lstage_transitive α)
    · by_cases e : β = α + 1
      · rw [e]; exact fun _ _ _ => Iff.rfl
      · have l := (Order.lt_add_one_iff).1 (lt_of_le_of_ne hβ e)
        exact fun x y hy => (extends_succ ih.1 x y (Lstage_mono l hy)).trans (ih.2 β l x y hy)
  | limit α hl ih =>
    have hl' := (isLimitOrd_iff_isSuccLimit α).2 hl
    have common : ∀ {β γ : Ordinal.{u}}, β ≤ γ → γ < α → Extends β γ :=
      fun h1 h2 => (ih _ h2).2 _ h1
    have gm : ∀ x y, GraphMem (lOrderAt α) x y ↔ ∃ β < α, GraphMem (lOrderAt β) x y :=
      fun _ _ => mem_lOrderAt_limit hl' _
    have ext : ∀ β < α, Extends β α := by
      intro β hβ x y hy
      rw [gm]
      refine ⟨?_, fun g => ⟨β, hβ, g⟩⟩
      rintro ⟨γ, hγ, g⟩
      rcases le_total β γ with l | l
      · exact (common l hγ x y hy).1 g
      · exact (common l hβ x y (((ih γ hγ).1).sub g).2).2 g
    have mem := fun (x : ZFSet.{u}) => mem_Lstage_limit hl' (x := x)
    have two : ∀ {x y}, x ∈ Lstage α → y ∈ Lstage α →
        ∃ β < α, x ∈ Lstage β ∧ y ∈ Lstage β := fun hx hy => by
      obtain ⟨β, hβ, a⟩ := (mem _).1 hx
      obtain ⟨γ, hγ, b⟩ := (mem _).1 hy
      exact ⟨max β γ, max_lt hβ hγ, Lstage_mono (le_max_left _ _) a, Lstage_mono (le_max_right _ _) b⟩
    have sub : ∀ {x y}, GraphMem (lOrderAt α) x y → x ∈ Lstage α ∧ y ∈ Lstage α := fun g => by
      obtain ⟨β, hβ, g⟩ := (gm _ _).1 g
      have := (ih β hβ).1.sub g
      exact ⟨Lstage_mono hβ.le this.1, Lstage_mono hβ.le this.2⟩
    refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, sub, ?_⟩, fun β hβ => ?_⟩
    · intro x y z hx hy hz g1 g2
      obtain ⟨β, hβ, a, b⟩ := two hx hz
      have c := ((ih β hβ).1.sub ((ext β hβ y z b).1 g2)).1
      exact (ext β hβ x z b).2 ((ih β hβ).1.wo.trans a c b ((ext β hβ x y c).1 g1) ((ext β hβ y z b).1 g2))
    · intro x y hx hy g1 g2
      obtain ⟨β, hβ, a, b⟩ := two hx hy
      exact (ih β hβ).1.wo.asymm a b ((ext β hβ x y b).1 g1) ((ext β hβ y x a).1 g2)
    · intro x y hx hy
      obtain ⟨β, hβ, a, b⟩ := two hx hy
      exact ((ih β hβ).1.wo.total a b).imp (ext β hβ x y b).2 (Or.imp_right (ext β hβ y x a).2)
    · rintro S ⟨x, hx, hs⟩
      obtain ⟨β, hβ, a⟩ := (mem x).1 hx
      obtain ⟨m, hm, hsm, l⟩ := (ih β hβ).1.wo.least S ⟨x, a, hs⟩
      refine ⟨m, Lstage_mono hβ.le hm, hsm, fun y _ hy g => ?_⟩
      have g := (ext β hβ y m hm).1 g
      exact l y ((ih β hβ).1.sub g).1 hy g
    · intro p hp
      obtain ⟨β, hβ, hp⟩ := (mem_lOrderAt_limit hl' p).1 hp
      obtain ⟨x, a, y, b, e⟩ := (ih β hβ).1.rel p hp
      exact ⟨x, Lstage_mono hβ.le a, y, Lstage_mono hβ.le b, e⟩
    · exact hβ.lt_or_eq.elim (ext β) fun e => e ▸ fun _ _ _ => Iff.rfl


/-- Inner models: class models of ZF containing all ordinals. -/
def IsInnerModel (C : ZFClass.{u}) : Prop := ModelsZFClass C ∧ ∀ α : Ordinal.{u}, α.toZFSet ∈ C

instance : TransitiveCollection (IsInnerModel.{u}) := ⟨fun h => h.1.transitive⟩

theorem stageCert_inner {C : ZFClass.{u}} (hC : IsInnerModel C) (α : Ordinal.{u}) :
    StageCert C α.toZFSet (Lstage α) := (hC.1.stageComputed hC.2 α).1.cert

theorem omega_inner {C : ZFClass.{u}} (hC : IsInnerModel C) : (ZFSet.omega : ZFSet.{u}) ∈ C :=
  toZFSet_omega0 ▸ hC.2 Ordinal.omega0

/-- Evaluating the successor clause inside D. -/
def SuccIn (D : ZFClass.{u}) (w I A M R x y : ZFSet.{u}) : Prop :=
  GraphMem R x y ∨ (¬ y ∈ M ∧ (x ∈ M ∨ DecLT D w I A M M R x y))

def SuccOrderIn (D : ZFClass.{u}) (w I A M N R W : ZFSet.{u}) : Prop :=
  (∀ p ∈ W, ∃ x ∈ N, ∃ y ∈ N, p = ZFSet.pair x y ∧ SuccIn D w I A M R x y) ∧
    ∀ x ∈ N, ∀ y ∈ N, SuccIn D w I A M R x y → GraphMem W x y

def OrderSucc (D : ZFClass.{u}) (M R W : ZFSet.{u}) : Prop :=
  ∃ w ∈ D, w = ZFSet.omega ∧ ∃ I ∈ D, IsInstrs w I ∧ ∃ A ∈ D, SeqCert D w M A ∧
    ∃ N ∈ D, DefCert D M N ∧ SuccOrderIn D w I A M N R W


theorem succIn_iff {C : ZFClass.{u}} {M R x y : ZFSet.{u}} (live : CodesLive C M M)
    (hx : x ∈ Def M) (hy : y ∈ Def M) :
    SuccIn C ZFSet.omega instrSet (finSeqs M) M R x y ↔ SuccLT M (Def M) R (locOrder M R) x y := by
  rw [SuccIn, DecLT, namedLT_iff live (namesLive_decodes live), SuccLT, locOrder]
  simp [hx, hy]

theorem succOrderIn_iff {C : ZFClass.{u}} {M R W : ZFSet.{u}} (live : CodesLive C M M) :
    SuccOrderIn C ZFSet.omega instrSet (finSeqs M) M (Def M) R W ↔ W = succOrder M R := by
  constructor
  · rintro ⟨h1, h2⟩
    ext p
    rw [succOrder, ZFSet.mem_pairSep]
    constructor
    · intro hp
      obtain ⟨x, hx, y, hy, e, g⟩ := h1 p hp
      exact ⟨x, hx, y, hy, e, (succIn_iff live hx hy).1 g⟩
    · rintro ⟨x, hx, y, hy, rfl, g⟩
      exact h2 x hx y hy ((succIn_iff live hx hy).2 g)
  · rintro rfl
    exact ⟨fun p hp => let ⟨x, hx, y, hy, e, g⟩ := ZFSet.mem_pairSep.1 hp
      ⟨x, hx, y, hy, e, (succIn_iff live hx hy).2 g⟩,
      fun x hx y hy g => graphMem_pairSep.2 ⟨hx, hy, (succIn_iff live hx hy).1 g⟩⟩

theorem IsInnerModel.live {C : ZFClass.{u}} (hC : IsInnerModel C) {M : ZFSet.{u}} (hM : M ∈ C) :
    CodesLive C M M := hC.1.codesLive (omega_inner hC) hM (hC.1.seqComputed (omega_inner hC) hM).2

theorem orderSucc_iff {C : ZFClass.{u}} (hC : IsInnerModel C) {M R W : ZFSet.{u}} (hM : M ∈ C) :
    OrderSucc C M R W ↔ W = succOrder M R := by
  have ho := omega_inner hC
  obtain ⟨⟨_, hA, _, g, _⟩, hN⟩ := hC.1.defComputed ho hM
  constructor
  · rintro ⟨_, _, rfl, _, _, i, _, _, s, _, _, n, o⟩
    rw [isInstrs_iff.1 i, seqCert_sound s, n.sound] at o
    exact (succOrderIn_iff (hC.live hM)).1 o
  · intro e
    obtain ⟨d, _⟩ := hC.1.defComputed ho hM
    have s := (seqSpec M).certified g
    rw [toZFSet_omega0] at s
    exact ⟨_, ho, rfl, _, hC.1.instrSet_mem ho, isInstrs_iff.2 rfl, _, hA, s, _, hN, d.cert,
      (succOrderIn_iff (hC.live hM)).2 e⟩


def OrderStep (D : ZFClass.{u}) (f c w : ZFSet.{u}) : Prop :=
  (c = ∅ ∧ w = ∅) ∨
    (∃ b ∈ c, c = insert b b ∧ ∃ v, GraphMem f b v ∧ ∃ M ∈ D, StageCert D b M ∧
      OrderSucc D M v w) ∨
    (IsLimitSet c ∧ IsPrevUnion f c w)

theorem prevUnion_iff {β : Ordinal.{u}} {f w : ZFSet.{u}} (hl : IsLimitOrd β)
    (ih : ∀ γ < β, ∀ v, GraphMem f γ.toZFSet v ↔ v = lOrderAt γ) :
    IsPrevUnion f β.toZFSet w ↔ w = lOrderAt β := by
  refine ext_iff fun z => ?_
  rw [mem_lOrderAt_limit hl]
  constructor
  · rintro ⟨γ, hγ, hz⟩; exact ⟨_, (toZFSet_mem_iff _ _).2 hγ, _, (ih γ hγ _).2 rfl, hz⟩
  · rintro ⟨_, hb, v, g, hz⟩
    obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hb
    rw [(ih γ hγ v).1 g] at hz; exact ⟨γ, hγ, hz⟩

theorem orderSpec {C : ZFClass.{u}} (hC : IsInnerModel C) : RecSpec lOrderAt (OrderStep C) where
  sound f β w ih hr := by
    rcases hr with ⟨hc, rfl⟩ | ⟨b, hb, hc, v, g, M, hM, st, o⟩ | ⟨hl, hu⟩
    · rw [Ordinal.toZFSet_injective (hc.trans Ordinal.toZFSet_zero.symm), lOrderAt_zero]
    · obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hb
      rw [← toZFSet_succ] at hc
      rw [Ordinal.toZFSet_injective hc, lOrderAt_succ]
      rwa [(ih γ hγ v).1 g, st.sound_at, orderSucc_iff hC (st.sound_at ▸ hM)] at o
    · exact (prevUnion_iff ((isLimitSet_toZFSet β).1 hl) ih).1 hu
  complete β f ih := by
    rcases ordinal_zero_or_succ_or_limit β with rfl | ⟨γ, rfl⟩ | hβ
    · exact Or.inl ⟨Ordinal.toZFSet_zero, lOrderAt_zero⟩
    · have hM := (hC.1.stageComputed hC.2 γ).2
      exact Or.inr (Or.inl ⟨_, self_mem_succ γ, toZFSet_succ γ, _, (ih γ (lt_add_one _) _).2 rfl,
        _, hM, stageCert_inner hC γ, (orderSucc_iff hC hM).2 (lOrderAt_succ γ)⟩)
    · exact Or.inr (Or.inr ⟨(isLimitSet_toZFSet β).2 hβ, (prevUnion_iff hβ ih).2 rfl⟩)

def OrderCert (D : ZFClass.{u}) (b W : ZFSet.{u}) : Prop := Certified D (OrderStep D) b W

namespace UniformDef
variable {𝒞 : ZFClass.{u} → Prop} [TransitiveCollection 𝒞] {α : Type}

theorem succIn (w I A M R x y : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    SuccIn D (a' w) (a' I) (a' A) (a' M) (a' R) (a' x) (a' y)) := by
  unfold SuccIn; definability

set_option maxHeartbeats 4000000 in
theorem succOrderIn (w I A M N R W : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    SuccOrderIn D (a' w) (a' I) (a' A) (a' M) (a' N) (a' R) (a' W)) := by
  unfold SuccOrderIn; definability

set_option maxHeartbeats 4000000 in
theorem orderSucc (M R W : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    OrderSucc D (a' M) (a' R) (a' W)) := by
  unfold OrderSucc; definability

set_option maxHeartbeats 4000000 in
theorem orderStep (f c w : α) : UniformDef 𝒞 (fun D (a : α → ZFSet.{u}) =>
    OrderStep D (a f) (a c) (a w)) := by
  refine congr (P := fun D a => (a c = ∅ ∧ a w = ∅) ∨
    (∃ b ∈ a c, a c = insert b b ∧ ∃ v ∈ D, GraphMem (a f) b v ∧ ∃ M ∈ D, StageCert D b M ∧
      OrderSucc D M v (a w)) ∨
    (IsLimitSet (a c) ∧ IsPrevUnion (a f) (a c) (a w))) (by definability) fun D hD a ha => ?_
  refine or_congr_right (or_congr_left (exists_congr fun b => and_congr_right fun _ =>
    and_congr_right fun _ => ex_in fun v hv => ?_))
  exact (pair_components_mem (TransitiveCollection.transitive hD) (ha f) hv.1).2

theorem orderCert (b w : α) : UniformDef 𝒞 (fun D (a : α → ZFSet.{u}) =>
    OrderCert D (a b) (a w)) :=
  certified (R := fun D _ => OrderStep D) b w (orderStep _ _ _)

end UniformDef


theorem par6 {C : ZFClass.{u}} {a b c d e f : ZFSet.{u}} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (hd : d ∈ C) (he : e ∈ C) (hf : f ∈ C) : ∀ i, (![a, b, c, d, e, f] : Fin 6 → _) i ∈ C :=
  fun i => match i with | 0 => ha | 1 => hb | 2 => hc | 3 => hd | 4 => he | 5 => hf

def SuccPairIn (D : ZFClass.{u}) (w I A M N R p : ZFSet.{u}) : Prop :=
  ∃ x ∈ N, ∃ y ∈ N, p = ZFSet.pair x y ∧ SuccIn D w I A M R x y

set_option maxHeartbeats 4000000 in
theorem UniformDef.succPairIn {𝒞 : ZFClass.{u} → Prop} [TransitiveCollection 𝒞] {α : Type}
    (w I A M N R p : α) : UniformDef 𝒞 (fun D (a : α → ZFSet.{u}) =>
      SuccPairIn D (a w) (a I) (a A) (a M) (a N) (a R) (a p)) := by
  unfold SuccPairIn; definability

theorem IsInnerModel.succOrder_mem {C : ZFClass.{u}} (hC : IsInnerModel C) {M R : ZFSet.{u}}
    (hM : M ∈ C) (hR : R ∈ C) : succOrder M R ∈ C := by
  have ho := omega_inner hC
  have hA := (hC.1.seqComputed ho hM).2
  have hN := (hC.1.defComputed ho hM).2
  refine hC.1.sepEq _ (par6 ho (hC.1.instrSet_mem ho) hA hM hN hR) (hC.1.prod hN hN) _
    ((UniformDef.succPairIn (𝒞 := IsInnerModel) (α := Option (Fin 6)) (some 0) (some 1) (some 2)
      (some 3) (some 4) (some 5) none).toOnly hC)
    (fun z _ => ?_) (fun z hz => ?_)
  · rw [succOrder, ZFSet.mem_pairSep]
    exact exists_congr fun x => and_congr_right fun hx => exists_congr fun y =>
      and_congr_right fun hy => and_congr_right fun _ => succIn_iff (hC.live hM) hx hy
  · obtain ⟨x, hx, y, hy, rfl, _⟩ := ZFSet.mem_pairSep.1 hz
    exact mem_prod_pair hx hy


theorem IsInnerModel.orderComputed {C : ZFClass.{u}} (hC : IsInnerModel C) (α : Ordinal.{u}) :
    OrderCert C α.toZFSet (lOrderAt α) ∧ lOrderAt α ∈ C := by
  have hs := orderSpec hC
  obtain ⟨g, v⟩ := hC.1.recursionTo (F := lOrderAt) α (fun β _ => hC.2 β)
    (Fin.elim0 : Fin 0 → ZFSet.{u}) (fun i => i.elim0)
    (fun D w => OrderCert D (w none) (w (some 0))) (UniformDef.orderCert none (some 0) |>.mono
      (𝒞 := IsInnerModel) fun _ (e : _ = C) => e ▸ hC)
    (fun _ _ _ h => hs.certified_at h) (fun _ _ h _ => hs.certified h)
    (fun β _ hg ih => hier_cases (F := lOrderAt) (Q := (· ∈ C)) hC.1.empty lOrderAt_zero
      (fun γ e => by
        subst e; rw [lOrderAt_succ]
        exact hC.succOrder_mem (hC.1.stageComputed hC.2 γ).2 (ih γ (lt_add_one γ)))
      (fun hl => hC.1.prevUnion (hC.2 β) _ hg (mem_lOrderAt_limit hl)))
  exact ⟨hs.certified g, v⟩


/-! ## Consequences -/

theorem univ_innerModel : IsInnerModel (Set.univ : ZFClass.{u}) :=
  ⟨{ transitive := fun _ _ _ _ => trivial
     extensionality := fun _ _ _ _ h => ZFSet.ext fun z => h z trivial
     empty := trivial
     pairing := fun _ _ _ _ => trivial
     union := fun _ _ => trivial
     powerset := fun x _ => ⟨ZFSet.powerset x, trivial, fun _ => ZFSet.mem_powerset.trans
       (and_iff_right trivial).symm⟩
     infinity := ⟨ZFSet.omega, trivial, ZFSet.omega_zero, fun _ => ZFSet.omega_succ⟩
     foundation := classFoundation fun _ _ _ _ => trivial
     separation := fun _ _ _ _ _ => trivial
     replacement := fun _ _ _ x _ hR => (exists_image_set x _ hR).imp fun _ h => ⟨trivial,
       fun w => (h w).trans ⟨fun ⟨z, hz, _, r⟩ => ⟨trivial, z, hz, r⟩,
         fun ⟨_, z, hz, r⟩ => ⟨z, hz, trivial, r⟩⟩⟩ },
    fun _ => trivial⟩

theorem L_innerModel : IsInnerModel (L : ZFClass.{u}) := ⟨L_modelsZF, ordinal_mem_L⟩

theorem IsInnerModel.orderCert_iff {C : ZFClass.{u}} (hC : IsInnerModel C) (α : Ordinal.{u})
    (W : ZFSet.{u}) : OrderCert C α.toZFSet W ↔ W = lOrderAt α :=
  ⟨(orderSpec hC).certified_at, fun e => e ▸ (hC.orderComputed α).1⟩

/-- x is the γ-th constructible set in the ordering of L_b. -/
def LNth (D : ZFClass.{u}) (b γ x : ZFSet.{u}) : Prop :=
  ∃ M ∈ D, StageCert D b M ∧ ∃ R ∈ D, OrderCert D b R ∧ NthIn D (GraphMem R) M γ x

theorem UniformDef.lNth {𝒞 : ZFClass.{u} → Prop} [TransitiveCollection 𝒞] {α : Type}
    (b γ x : α) : UniformDef 𝒞 (fun D (a : α → ZFSet.{u}) => LNth D (a b) (a γ) (a x)) := by
  unfold LNth NthIn IsEnum; definability

/-- Every constructible set is ordinal definable. -/
theorem L_subset_OD : (L : ZFClass.{u}) ⊆ OD := by
  rintro x ⟨α, hx⟩
  have wo := (lOrderAt_good α).1.wo
  have U := univ_innerModel.{u}
  obtain ⟨i, hi⟩ := exists_nthIn wo hx
  refine (isGloballyOD_of (P := fun D v => LNth D (v (some 0)) (v (some 1)) (v none))
    (UniformDef.lNth _ _ _) ![α, i] fun y => ⟨?_, ?_⟩).mem_OD
  · rintro ⟨_, _, st, _, _, o, n⟩
    rw [st.sound_at, (U.orderCert_iff α _).1 o] at n
    exact nthIn_unique wo n hi
  · rintro rfl
    exact ⟨_, trivial, (stageComputed_univ α).cert, _, trivial, (U.orderComputed α).1, hi⟩

/-- L is contained in HOD. -/
theorem L_subset_HOD : (L : ZFClass.{u}) ⊆ HOD := L_subset_HOD_of_subset_OD L_subset_OD


/-- The ordering of each stage of L is a well-ordering and is itself a set in L. -/
theorem lOrderAt_mem_L (α : Ordinal.{u}) :
    lOrderAt α ∈ (L : ZFClass.{u}) ∧ WellOrders (· ∈ (Lstage α : ZFSet.{u})) (GraphMem (lOrderAt α)) :=
  ⟨(L_innerModel.orderComputed α).2, (lOrderAt_good α).1.wo⟩

/-- Choice holds in L, witnessed by a choice function inside L. -/
theorem L_choice {x : ZFSet.{u}} (hx : x ∈ L) : ∃ f ∈ (L : ZFClass.{u}), IsChoiceFunction x f := by
  have hxL := hx
  obtain ⟨α, hα⟩ := hx
  obtain ⟨hR, wo⟩ := lOrderAt_mem_L α
  have hT := Lstage_transitive α
  have hK : ∀ y ∈ x, ∀ z ∈ y, z ∈ (Lstage α : ZFSet.{u}) := fun y hy z hz => hT y (hT x hα hy) hz
  have ch := wo.leastChoice hK
  refine ⟨_, ?_, ch⟩
  refine L_modelsZF.sepEq _ (par2 (C := L) hxL hR) (L_modelsZF.prod hxL (L_union hxL))
    (fun v => LeastPair (GraphMem (v (some 1))) (v (some 0)) (v none))
    (by unfold LeastPair IsLeastIn; definability) (fun _ _ => mem_leastChoice.symm) fun p hp => ?_
  obtain ⟨y, hy, z, hz, rfl⟩ := ch.1 p hp
  exact mem_prod_pair hy (ZFSet.mem_sUnion.2 ⟨y, hy, hz⟩)

/-- L satisfies all axioms of ZFC. -/
theorem L_modelsZFC : ModelsZFCClass (L : ZFClass.{u}) := ⟨L_modelsZF, fun _ => L_choice⟩

/-- If V = L, every set has a choice function that is itself a set, selecting least elements
in the constructible order. -/
theorem VEqualsL_internal_choice (h : VEqualsL.{u}) (x : ZFSet.{u}) :
    ∃ (α : Ordinal.{u}) (f : ZFSet.{u}), x ∈ Lstage α ∧ IsChoiceFunction x f ∧
      ∀ y z, ZFSet.pair y z ∈ f → ∀ w ∈ y, ¬ GraphMem (lOrderAt α) w z := by
  obtain ⟨α, hα⟩ := h x
  have hT := Lstage_transitive α
  refine ⟨α, _, hα, (lOrderAt_good α).1.wo.leastChoice fun y hy z hz => hT y (hT x hα hy) hz,
    fun y z g => ?_⟩
  obtain ⟨_, _, _, _, e, l⟩ := mem_leastChoice.1 g
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
  exact l.2

end ImOdLc
