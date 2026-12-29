module

public import ImOdLc.FormulaCodes

/-!
# Well-orderings induced by codes

Descriptions consisting of a coded formula and a finite sequence of parameters are
well-ordered lexicographically. Comparing sets by their least descriptions yields a
well-ordering that can be expressed inside a class model.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc



/-- r well-orders the members of K. -/
structure WellOrders (K : ZFSet.{u} → Prop) (r : ZFSet.{u} → ZFSet.{u} → Prop) : Prop where
  trans : ∀ {x y z}, K x → K y → K z → r x y → r y z → r x z
  asymm : ∀ {x y}, K x → K y → r x y → ¬ r y x
  total : ∀ {x y}, K x → K y → r x y ∨ x = y ∨ r y x
  least : ∀ S : ZFSet.{u} → Prop, (∃ x, K x ∧ S x) →
    ∃ x, K x ∧ S x ∧ ∀ y, K y → S y → ¬ r y x

namespace WellOrders
variable {K : ZFSet.{u} → Prop} {r : ZFSet.{u} → ZFSet.{u} → Prop}

theorem trans' (h : WellOrders K r) {x y z : ZFSet.{u}} (hx : K x) (hy : K y) (hz : K z)
    (a : x = y ∨ r x y) (b : r y z) : r x z := a.elim (fun e => e ▸ b) (fun a => h.trans hx hy hz a b)

/-- The empty class is well-ordered. -/
theorem empty (h : ∀ x, ¬ K x) : WellOrders K r :=
  ⟨fun hx => (h _ hx).elim, fun hx => (h _ hx).elim, fun hx => (h _ hx).elim,
    fun _ ⟨x, hx, _⟩ => (h x hx).elim⟩

theorem congr {r' : ZFSet.{u} → ZFSet.{u} → Prop}
    (h : WellOrders K r) (e : ∀ x y, K x → K y → (r x y ↔ r' x y)) : WellOrders K r' :=
  ⟨fun hx hy hz a b => (e _ _ hx hz).1 (h.trans hx hy hz ((e _ _ hx hy).2 a) ((e _ _ hy hz).2 b)),
   fun hx hy a b => h.asymm hx hy ((e _ _ hx hy).2 a) ((e _ _ hy hx).2 b),
   fun hx hy => (h.total hx hy).imp (e _ _ hx hy).1 (Or.imp_right (e _ _ hy hx).1),
   fun S hS => by
    obtain ⟨x, hx, hs, l⟩ := h.least S hS
    exact ⟨x, hx, hs, fun y hy hsy g => l y hy hsy ((e _ _ hy hx).2 g)⟩⟩

theorem mono {K' : ZFSet.{u} → Prop} (h : WellOrders K r) (s : ∀ x, K' x → K x) :
    WellOrders K' r :=
  ⟨fun hx hy hz => h.trans (s _ hx) (s _ hy) (s _ hz), fun hx hy => h.asymm (s _ hx) (s _ hy),
   fun hx hy => h.total (s _ hx) (s _ hy), fun S ⟨x, hx, hs⟩ => by
    obtain ⟨m, _, ⟨hm, hsm⟩, l⟩ := h.least (fun z => K' z ∧ S z) ⟨x, s _ hx, hx, hs⟩
    exact ⟨m, hm, hsm, fun y hy hsy => l y (s _ hy) ⟨hy, hsy⟩⟩⟩

/-- The membership order on ordinals. -/
theorem ord (hK : ∀ x, K x → x.IsOrdinal) : WellOrders K (· ∈ ·) := by
  refine ⟨fun _ _ hz a b => (hK _ hz).isTransitive _ b a, fun _ _ a b => ZFSet.mem_asymm a b,
    fun hx hy => ZFSet.IsOrdinal.mem_trichotomous (hK _ hx) (hK _ hy), ?_⟩
  rintro S ⟨x, hx, hs⟩
  induction x using ZFSet.inductionOn with
  | h x ih =>
    by_cases hm : ∃ y ∈ x, K y ∧ S y
    · obtain ⟨y, hyx, hy, hsy⟩ := hm; exact ih y hyx hy hsy
    · exact ⟨x, hx, hs, fun y hy hsy g => hm ⟨y, g, hy, hsy⟩⟩

end WellOrders

/-- Lexicographic combination: compare by p under r₁, breaking ties by r₂. -/
def LexComb (p : ZFSet.{u} → ZFSet.{u}) (r₁ r₂ : ZFSet.{u} → ZFSet.{u} → Prop)
    (x y : ZFSet.{u}) : Prop :=
  r₁ (p x) (p y) ∨ (p x = p y ∧ r₂ x y)

theorem WellOrders.lex {K K₁ : ZFSet.{u} → Prop} {p : ZFSet.{u} → ZFSet.{u}}
    {r₁ r₂ : ZFSet.{u} → ZFSet.{u} → Prop} (h₁ : WellOrders K₁ r₁) (hp : ∀ x, K x → K₁ (p x))
    (h₂ : ∀ a, K₁ a → WellOrders (fun x => K x ∧ p x = a) r₂) :
    WellOrders K (LexComb p r₁ r₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x y z hx hy hz (a | ⟨e, a⟩) (b | ⟨e', b⟩)
    · exact Or.inl (h₁.trans (hp _ hx) (hp _ hy) (hp _ hz) a b)
    · exact Or.inl (e' ▸ a)
    · exact Or.inl (e ▸ b)
    · exact Or.inr ⟨e.trans e', (h₂ _ (hp _ hx)).trans ⟨hx, rfl⟩ ⟨hy, e.symm⟩
        ⟨hz, (e.trans e').symm⟩ a b⟩
  · intro x y hx hy A B
    have irr : ∀ {x}, K₁ x → ¬ r₁ x x := fun hx g => h₁.asymm hx hx g g
    rcases A with a | ⟨e, a⟩ <;> rcases B with b | ⟨e2, b⟩
    · exact h₁.asymm (hp _ hx) (hp _ hy) a b
    · exact irr (hp _ hx) (e2 ▸ a)
    · exact irr (hp _ hx) (e ▸ b)
    · exact (h₂ _ (hp _ hx)).asymm ⟨hx, rfl⟩ ⟨hy, e.symm⟩ a b
  · intro x y hx hy
    rcases h₁.total (hp _ hx) (hp _ hy) with a | e | a
    · exact Or.inl (Or.inl a)
    · exact ((h₂ _ (hp _ hx)).total ⟨hx, rfl⟩ ⟨hy, e.symm⟩).imp (Or.inr ∘ And.intro e)
        (Or.imp_right (Or.inr ∘ And.intro e.symm))
    · exact Or.inr (Or.inr (Or.inl a))
  · rintro S ⟨x, hx, hs⟩
    obtain ⟨a, ha, ⟨x', hx', rfl, hs'⟩, l⟩ := h₁.least (fun a => ∃ x, K x ∧ p x = a ∧ S x)
      ⟨_, hp _ hx, x, hx, rfl, hs⟩
    obtain ⟨m, ⟨hm, e⟩, hsm, l2⟩ := (h₂ _ ha).least S ⟨x', ⟨hx', rfl⟩, hs'⟩
    refine ⟨m, hm, hsm, ?_⟩
    rintro y hy hsy (g | ⟨e', g⟩)
    · exact l _ (hp _ hy) ⟨y, hy, rfl, hsy⟩ (e ▸ g)
    · exact l2 y ⟨hy, e'.trans e⟩ hsy g

/-- Pull back a well-ordering along an injective map. -/
theorem WellOrders.pull {K K₁ : ZFSet.{u} → Prop} {p : ZFSet.{u} → ZFSet.{u}}
    {r₁ : ZFSet.{u} → ZFSet.{u} → Prop} (h₁ : WellOrders K₁ r₁) (hp : ∀ x, K x → K₁ (p x))
    (inj : ∀ x y, K x → K y → p x = p y → x = y) : WellOrders K (fun x y => r₁ (p x) (p y)) := by
  have := h₁.lex (r₂ := fun _ _ => False) hp fun _ _ =>
    ⟨fun _ _ _ a => a.elim, fun _ _ a => a.elim, fun ⟨hx, e⟩ ⟨hy, e'⟩ => Or.inr (Or.inl (inj _ _ hx hy
      (e.trans e'.symm))), fun _ ⟨x, hx, hs⟩ => ⟨x, hx, hs, fun _ _ _ => id⟩⟩
  exact this.congr fun _ _ _ _ => or_iff_left fun h => h.2


/-- Comparing objects by their r-least codes. -/
def MinLT (K : ZFSet.{u} → Prop) (r E : ZFSet.{u} → ZFSet.{u} → Prop) (x y : ZFSet.{u}) : Prop :=
  ∃ c, K c ∧ E c x ∧ ∀ c', K c' → E c' y → r c c'

/-- c is an r-least code of x. -/
def IsMinCode (K : ZFSet.{u} → Prop) (r E : ZFSet.{u} → ZFSet.{u} → Prop) (c x : ZFSet.{u}) : Prop :=
  K c ∧ E c x ∧ ∀ c', K c' → E c' x → ¬ r c' c

/-- A functional decoding on K with values satisfying G induces a well-ordering of the image. -/
theorem WellOrders.minLT {K G : ZFSet.{u} → Prop} {r E : ZFSet.{u} → ZFSet.{u} → Prop}
    (h : WellOrders K r) (fun' : ∀ c x y, K c → E c x → E c y → x = y)
    (surj : ∀ x, G x → ∃ c, K c ∧ E c x) : WellOrders G (MinLT K r E) := by
  classical
  have ex : ∀ x, G x → ∃ c, IsMinCode K r E c x := fun x hx => by
    obtain ⟨c, hc, hcx⟩ := surj x hx
    exact (h.least (E · x) ⟨c, hc, hcx⟩)
  choose! m hm using ex
  have o : WellOrders G (fun x y => r (m x) (m y)) := h.pull (fun x hx => (hm x hx).1)
    fun x y hx hy e => fun' _ x y (hm x hx).1 (hm x hx).2.1 (e ▸ (hm y hy).2.1)
  refine o.congr fun x y hx hy => ⟨fun g => ⟨m x, (hm x hx).1, (hm x hx).2.1, fun c hc hcy => ?_⟩, ?_⟩
  · rcases h.total (hm y hy).1 hc with g2 | e | g2
    · exact h.trans (hm x hx).1 (hm y hy).1 hc g g2
    · exact e ▸ g
    · exact ((hm y hy).2.2 c hc hcy g2).elim
  · rintro ⟨c, hc, hcx, l⟩
    have g := l _ (hm y hy).1 (hm y hy).2.1
    rcases h.total (hm x hx).1 hc with g2 | e | g2
    · exact h.trans (hm x hx).1 hc (hm y hy).1 g2 g
    · exact e ▸ g
    · exact ((hm x hx).2.2 c hc hcx g2).elim

/-- Strict lexicographic order of functions on n, with values in B. -/
def SeqLT (r : ZFSet.{u} → ZFSet.{u} → Prop) (B n f g : ZFSet.{u}) : Prop :=
  ∃ i ∈ n, (∀ j ∈ i, ∃ a ∈ B, GraphMem f j a ∧ GraphMem g j a) ∧
    ∃ a ∈ B, ∃ b ∈ B, GraphMem f i a ∧ GraphMem g i b ∧ r a b


theorem graphMem_iff_val {B n f i a : ZFSet.{u}} (hf : ZFSet.IsFunc n B f) (hi : i ∈ n) :
    GraphMem f i a ↔ funcValue f i = a := ⟨funcValue_eq hf, fun e => e ▸ funcValue_graph hf hi⟩

theorem ext_func {B n f g : ZFSet.{u}} (hf : ZFSet.IsFunc n B f) (hg : ZFSet.IsFunc n B g)
    (e : ∀ i ∈ n, funcValue f i = funcValue g i) : f = g := by
  rw [← funcGraph_funcValue hf, ← funcGraph_funcValue hg]
  unfold funcGraph; congr 1; funext i; rw [e i.1 i.2]

/-- Equality of two sequences below position m. -/
def SameBelow (m : ℕ) (f g : ZFSet.{u}) : Prop := ∀ j < m, funcValue f (natSet j) = funcValue g (natSet j)

theorem seqLT_iff {r : ZFSet.{u} → ZFSet.{u} → Prop} {B f g : ZFSet.{u}} {n : ℕ}
    (hf : ZFSet.IsFunc (natSet n) B f) (hg : ZFSet.IsFunc (natSet n) B g) :
    SeqLT r B (natSet n) f g ↔
      ∃ i < n, SameBelow i f g ∧ r (funcValue f (natSet i)) (funcValue g (natSet i)) := by
  constructor
  · rintro ⟨_, hi, hs, a, _, b, _, ga, gb, hab⟩
    obtain ⟨i, hin, rfl⟩ := mem_natSet hi
    refine ⟨i, hin, fun j hj => ?_, ?_⟩
    · obtain ⟨c, _, g1, g2⟩ := hs _ (natSet_mem.2 hj)
      exact (funcValue_eq hf g1).trans (funcValue_eq hg g2).symm
    · rwa [funcValue_eq hf ga, funcValue_eq hg gb]
  · rintro ⟨i, hin, hs, hab⟩
    have hi := natSet_mem.{u}.2 hin
    refine ⟨_, hi, fun j hj => ?_, _, funcValue_mem hf hi, _, funcValue_mem hg hi,
      funcValue_graph hf hi, funcValue_graph hg hi, hab⟩
    obtain ⟨j, hj', rfl⟩ := mem_natSet hj
    have hjn := natSet_mem.{u}.2 (hj'.trans hin)
    exact ⟨_, funcValue_mem hf hjn, funcValue_graph hf hjn,
      (graphMem_iff_val hg hjn).2 (hs j hj').symm⟩

theorem WellOrders.seq {r : ZFSet.{u} → ZFSet.{u} → Prop} {B : ZFSet.{u}}
    (h : WellOrders (· ∈ B) r) (n : ℕ) :
    WellOrders (ZFSet.IsFunc (natSet n) B) (SeqLT r B (natSet n)) := by
  let F := ZFSet.IsFunc (natSet n : ZFSet.{u}) B
  let val := fun (f : ZFSet.{u}) (j : ℕ) => funcValue f (natSet j)
  have key : ∀ t ≤ n, ∀ f₀ : ZFSet.{u}, WellOrders (fun f => F f ∧ SameBelow (n - t) f₀ f)
      (fun f g => ∃ i, n - t ≤ i ∧ i < n ∧ SameBelow i f g ∧ r (val f i) (val g i)) := by
    intro t
    induction t with
    | zero =>
      intro _ f₀
      refine ⟨fun _ _ _ ⟨i, a, b, _⟩ => absurd (a.trans_lt b) (lt_irrefl _),
        fun _ _ ⟨i, a, b, _⟩ => absurd (a.trans_lt b) (lt_irrefl _), ?_,
        fun _ ⟨x, hx, hs⟩ => ⟨x, hx, hs, fun _ _ _ ⟨i, a, b, _⟩ => absurd (a.trans_lt b) (lt_irrefl _)⟩⟩
      rintro f g ⟨hf, sf⟩ ⟨hg, sg⟩
      refine Or.inr (Or.inl (ext_func hf hg fun i hi => ?_))
      obtain ⟨j, hj, rfl⟩ := mem_natSet hi
      exact (sf j hj).symm.trans (sg j hj)
    | succ t ih =>
      intro ht f₀
      have e : n - t = n - (t + 1) + 1 := by omega
      have ih' := ih (by omega)
      rw [e] at ih'
      generalize n - (t + 1) = m at *
      have hm : m < n := by omega
      let K := fun f => F f ∧ SameBelow m f₀ f
      have hv : ∀ f, K f → val f m ∈ B := fun f hf => funcValue_mem hf.1 (natSet_mem.2 hm)
      have o := h.lex (K := K) (p := fun f => val f m)
        (r₂ := fun f g => ∃ i, m + 1 ≤ i ∧ i < n ∧ SameBelow i f g ∧ r (val f i) (val g i)) hv
        fun a _ => by
          by_cases ex : ∃ f₁, K f₁ ∧ val f₁ m = a
          · obtain ⟨f₁, hf₁, rfl⟩ := ex
            have eqv : (fun x => K x ∧ val x m = val f₁ m) = fun f => F f ∧ SameBelow (m + 1) f₁ f := by
              funext f; apply propext
              constructor
              · rintro ⟨⟨hf, sf⟩, ef⟩
                refine ⟨hf, fun j hj => ?_⟩
                rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj | rfl
                · exact (hf₁.2 j hj).symm.trans (sf j hj)
                · exact ef.symm
              · rintro ⟨hf, sf⟩
                exact ⟨⟨hf, fun j hj => (hf₁.2 j hj).trans (sf j (by omega))⟩, (sf m (by omega)).symm⟩
            rw [eqv]; exact ih' f₁
          · exact WellOrders.empty fun f hf => ex ⟨f, hf⟩
      refine o.congr ?_
      rintro f g ⟨hf, sf⟩ ⟨hg, sg⟩
      have pre : SameBelow m f g := fun j hj => (sf j hj).symm.trans (sg j hj)
      constructor
      · rintro (lt | ⟨eq, i, a, b⟩)
        · exact ⟨m, le_rfl, hm, pre, lt⟩
        · exact ⟨i, by omega, b⟩
      · rintro ⟨i, a, b, s, lt⟩
        rcases a.lt_or_eq with a | rfl
        · exact Or.inr ⟨s m a, i, a, b, s, lt⟩
        · exact Or.inl lt
  have o := (key n le_rfl ∅).mono fun f (hf : F f) => ⟨hf, fun j hj => absurd hj (by omega)⟩
  exact o.congr fun f g hf hg => by
    rw [seqLT_iff hf hg]; simp [val]


/-- Lexicographic order of two triples of natural numbers. -/
def TripleLT (o a b o' a' b' : ZFSet.{u}) : Prop :=
  o ∈ o' ∨ (o = o' ∧ (a ∈ a' ∨ (a = a' ∧ b ∈ b')))

def InstrLT (w c c' : ZFSet.{u}) : Prop :=
  ∃ o ∈ w, ∃ a ∈ w, ∃ b ∈ w, CodeIs c o a b ∧
    ∃ o' ∈ w, ∃ a' ∈ w, ∃ b' ∈ w, CodeIs c' o' a' b' ∧ TripleLT o a b o' a' b'

/-- The set of all instruction codes. -/
noncomputable def instrSet : ZFSet.{u} :=
  ZFSet.range fun t : ULift.{u} (ℕ × ℕ × ℕ) => Instr.enc ⟨t.down.1, t.down.2.1, t.down.2.2⟩

theorem mem_instrSet {c : ZFSet.{u}} : c ∈ instrSet ↔ ∃ t : Instr, c = t.enc := by
  rw [instrSet, ZFSet.mem_range]
  exact ⟨fun ⟨t, e⟩ => ⟨_, e.symm⟩, fun ⟨t, e⟩ => ⟨⟨t.op, t.a, t.b⟩, e.symm⟩⟩

theorem codeIs_enc {t : Instr} {o a b : ZFSet.{u}} :
    CodeIs t.enc o a b ↔ natSet t.op = o ∧ natSet t.a = a ∧ natSet t.b = b := by
  rw [codeIs_iff, Instr.enc, ZFSet.pair_inj, ZFSet.pair_inj]

theorem codeIs_of (t : Instr) :
    CodeIs t.enc (natSet t.op : ZFSet.{u}) (natSet t.a) (natSet t.b) := codeIs_iff.2 rfl

theorem omega_wo : WellOrders (· ∈ (ZFSet.omega : ZFSet.{u})) (· ∈ ·) :=
  WellOrders.ord fun _ h => by obtain ⟨n, rfl⟩ := mem_omega_iff.1 h; exact ZFSet.isOrdinal_toZFSet _

theorem WellOrders.instr : WellOrders (· ∈ (instrSet : ZFSet.{u})) (InstrLT ZFSet.omega) := by
  let pr := fun (s : Instr → ℕ) (c : ZFSet.{u}) => (natSet (s (Instr.dec c)) : ZFSet.{u})
  have pm : ∀ s c, pr s c ∈ ZFSet.omega := fun s c => natSet_mem_omega _
  let K := (· ∈ (instrSet : ZFSet.{u}))
  have o := omega_wo.lex (K := K) (p := pr Instr.op)
    (r₂ := LexComb (pr Instr.a) (· ∈ ·) (fun c c' => pr Instr.b c ∈ pr Instr.b c'))
    (fun c _ => pm _ c) fun o _ => omega_wo.lex (fun c _ => pm _ c) fun a _ =>
      omega_wo.pull (fun c _ => pm _ c) fun c c' hc hc' e => by
        obtain ⟨t, rfl⟩ := mem_instrSet.1 hc.1.1
        obtain ⟨t', rfl⟩ := mem_instrSet.1 hc'.1.1
        have e1 := hc.1.2.trans hc'.1.2.symm
        have e2 := hc.2.trans hc'.2.symm
        simp only [pr, Instr.dec_enc, natSet_inj] at e e1 e2
        obtain ⟨_, _, _⟩ := t; obtain ⟨_, _, _⟩ := t'
        dsimp only at e e1 e2; rw [e, e1, e2]
  refine o.congr fun c c' hc hc' => ?_
  obtain ⟨t, rfl⟩ := mem_instrSet.1 hc
  obtain ⟨t', rfl⟩ := mem_instrSet.1 hc'
  simp only [InstrLT, codeIs_enc]
  constructor
  · intro g
    refine ⟨_, natSet_mem_omega _, _, natSet_mem_omega _, _, natSet_mem_omega _, ⟨rfl, rfl, rfl⟩,
      _, natSet_mem_omega _, _, natSet_mem_omega _, _, natSet_mem_omega _, ⟨rfl, rfl, rfl⟩, ?_⟩
    unfold LexComb at g; simp only [pr, Instr.dec_enc] at g; exact g
  · rintro ⟨_, _, _, _, _, _, ⟨rfl, rfl, rfl⟩, _, _, _, _, _, _, ⟨rfl, rfl, rfl⟩, g⟩
    unfold LexComb; simp only [pr, Instr.dec_enc]; exact g


/-! ## Codes -/

/-- A code consists of a program P, an output position k, and parameters q on domain d. -/
noncomputable abbrev mkCode (P k d q : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair P (ZFSet.pair k (ZFSet.pair d q))

noncomputable def fstOf (c : ZFSet.{u}) : ZFSet.{u} :=
  open Classical in if h : ∃ x y, c = ZFSet.pair x y then h.choose else ∅

noncomputable def sndOf (c : ZFSet.{u}) : ZFSet.{u} :=
  open Classical in if h : ∃ y x, c = ZFSet.pair x y then h.choose else ∅

@[simp] theorem fstOf_pair (x y : ZFSet.{u}) : fstOf (ZFSet.pair x y) = x := by
  have h : ∃ x' y', ZFSet.pair x y = ZFSet.pair x' y' := ⟨x, y, rfl⟩
  rw [fstOf, dite_eq_left h]; exact (ZFSet.pair_inj.1 h.choose_spec.choose_spec).1.symm

@[simp] theorem sndOf_pair (x y : ZFSet.{u}) : sndOf (ZFSet.pair x y) = y := by
  have h : ∃ y' x', ZFSet.pair x y = ZFSet.pair x' y' := ⟨y, x, rfl⟩
  rw [sndOf, dite_eq_left h]; exact (ZFSet.pair_inj.1 h.choose_spec.choose_spec).2.symm

noncomputable abbrev cP (c : ZFSet.{u}) := fstOf c
noncomputable abbrev cK (c : ZFSet.{u}) := fstOf (sndOf c)
noncomputable abbrev cD (c : ZFSet.{u}) := fstOf (sndOf (sndOf c))
noncomputable abbrev cQ (c : ZFSet.{u}) := sndOf (sndOf (sndOf c))

/-- The components of a valid code built from instructions I with parameters in B. -/
def CodeParts (D : ZFClass.{u}) (w I B c P k d q : ZFSet.{u}) : Prop :=
  ∃ r ∈ D, c = ZFSet.pair P r ∧ ∃ r' ∈ D, r = ZFSet.pair k r' ∧ r' = ZFSet.pair d q ∧
    k ∈ w ∧ d ∈ w ∧ (∃ l ∈ w, l = insert k k ∧ ZFSet.IsFunc l I P) ∧ ZFSet.IsFunc d B q

/-- The relation "c decodes in D to the set y". -/
def Decodes (D : ZFClass.{u}) (w I A M B c y : ZFSet.{u}) : Prop :=
  ∃ P ∈ D, ∃ k ∈ w, ∃ d ∈ w, ∃ q ∈ D, CodeParts D w I B c P k d q ∧
    ∃ S ∈ D, EvalCert D w A M P k S ∧ ProjWith w M d q S y

/-- Shortlex order on programs. -/
def ProgLT (w I k P k' P' : ZFSet.{u}) : Prop :=
  k ∈ k' ∨ (k = k' ∧ ∃ l ∈ w, l = insert k k ∧
    ∃ i ∈ l, (∀ j ∈ i, ∃ a ∈ I, GraphMem P j a ∧ GraphMem P' j a) ∧
      ∃ a ∈ I, ∃ b ∈ I, GraphMem P i a ∧ GraphMem P' i b ∧ InstrLT w a b)

/-- Shortlex order on parameter sequences, where R orders the parameters. -/
def ParLT (B R d q d' q' : ZFSet.{u}) : Prop :=
  d ∈ d' ∨ (d = d' ∧ SeqLT (GraphMem R) B d q q')

/-- Order of codes: parameters first, then programs. -/
def CodeLT (D : ZFClass.{u}) (w I B R c c' : ZFSet.{u}) : Prop :=
  ∃ P ∈ D, ∃ k ∈ w, ∃ d ∈ w, ∃ q ∈ D, CodeParts D w I B c P k d q ∧
  ∃ P' ∈ D, ∃ k' ∈ w, ∃ d' ∈ w, ∃ q' ∈ D, CodeParts D w I B c' P' k' d' q' ∧
    (ParLT B R d q d' q' ∨ (d = d' ∧ q = q' ∧ ProgLT w I k P k' P'))


/-- External notion of a valid code. -/
def IsCode (I B c : ZFSet.{u}) : Prop :=
  ∃ P k d q, c = mkCode P k d q ∧ k ∈ ZFSet.omega ∧ d ∈ ZFSet.omega ∧
    (∃ l ∈ (ZFSet.omega : ZFSet.{u}), l = insert k k ∧ ZFSet.IsFunc l I P) ∧ ZFSet.IsFunc d B q

theorem pair_sub_mem {D : ZFClass.{u}} (hD : ClassTransitive D) {x y : ZFSet.{u}}
    (h : ZFSet.pair x y ∈ D) : x ∈ D ∧ y ∈ D := by
  obtain ⟨r, hr, hx⟩ := fst_in_pair x y
  obtain ⟨r', hr', hy⟩ := snd_in_pair x y
  exact ⟨hD _ (hD _ h _ hr) _ hx, hD _ (hD _ h _ hr') _ hy⟩

theorem codeParts_iff {D : ZFClass.{u}} (hD : ClassTransitive D) {I B c P k d q : ZFSet.{u}}
    (hc : c ∈ D) : CodeParts D ZFSet.omega I B c P k d q ↔
      IsCode I B c ∧ P = cP c ∧ k = cK c ∧ d = cD c ∧ q = cQ c := by
  constructor
  · rintro ⟨_, _, rfl, _, _, rfl, rfl, h⟩
    exact ⟨⟨_, _, _, _, rfl, h⟩, by simp only [cP, cK, cD, cQ, fstOf_pair, sndOf_pair, and_self]⟩
  · rintro ⟨⟨P', k', d', q', rfl, h⟩, rfl, rfl, rfl, rfl⟩
    simp only [cP, cK, cD, cQ, mkCode, fstOf_pair, sndOf_pair]
    have h1 := (pair_sub_mem hD hc).2
    exact ⟨_, h1, rfl, _, (pair_sub_mem hD h1).2, rfl, rfl, h⟩

/-- The subset of M denoted by a code. -/
noncomputable def decode (M c : ZFSet.{u}) : ZFSet.{u} :=
  project M (cD c) (cQ c) (evalAt (finSeqs M) M (cP c) (cK c).rank.card.toNat)

theorem isParams_mono {M B d q : ZFSet.{u}} (hB : B ⊆ M) (h : IsParams B d q) : IsParams M d q :=
  ⟨h.1, fun _ hp => by
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.1 (h.2.1 hp); exact mem_prod_pair ha (hB hb), h.2.2⟩

/-- Facts about the components of a valid code. -/
theorem IsCode.spec {I B c : ZFSet.{u}} (h : IsCode I B c) {k : ℕ}
    (hk : cK c = natSet k) :
    c = mkCode (cP c) (cK c) (cD c) (cQ c) ∧ ZFSet.IsFunc (natSet (k + 1)) I (cP c) ∧
      IsParams B (cD c) (cQ c) := by
  obtain ⟨P, k', d, q, rfl, _, hd, ⟨l, _, rfl, hl⟩, hq⟩ := h
  simp only [cP, cK, cD, cQ, mkCode, fstOf_pair, sndOf_pair] at hk ⊢
  subst hk
  exact ⟨trivial, by rwa [natSet_succ], hd, hq⟩

theorem IsCode.idx {I B c : ZFSet.{u}} (h : IsCode I B c) :
    ∃ k n : ℕ, cK c = natSet k ∧ cD c = natSet n := by
  obtain ⟨P, k', d, q, rfl, hk, hd, _⟩ := h
  obtain ⟨k, rfl⟩ := mem_omega_iff.1 hk
  obtain ⟨n, rfl⟩ := mem_omega_iff.1 hd
  exact ⟨k, n, by simp only [cK, fstOf_pair, sndOf_pair], by simp only [cD, fstOf_pair, sndOf_pair]⟩

/-- D can evaluate every valid code with parameters in B. -/
def CodesLive (D : ZFClass.{u}) (M B : ZFSet.{u}) : Prop :=
  ClassTransitive D ∧ B ⊆ M ∧ ∀ c, IsCode instrSet B c → c ∈ D ∧
    ∀ k : ℕ, cK c = natSet k →
      EvalCert D ZFSet.omega (finSeqs M) M (cP c) (natSet k) (evalAt (finSeqs M) M (cP c) k)

theorem decodes_sound {D : ZFClass.{u}} (hD : ClassTransitive D) {M B c y : ZFSet.{u}}
    (hB : B ⊆ M) (hc : c ∈ D)
    (h : Decodes D ZFSet.omega instrSet (finSeqs M) M B c y) :
    IsCode instrSet B c ∧ y = decode M c := by
  obtain ⟨P, hP, k', _, d, _, q, _, hp, S, _, hS, hy⟩ := h
  obtain ⟨hcode, rfl, rfl, rfl, rfl⟩ := (codeParts_iff hD hc).1 hp
  obtain ⟨k, _, hk, _⟩ := hcode.idx
  rw [hk] at hS
  rw [hS.sound hD hP] at hy
  refine ⟨hcode, ?_⟩
  rw [decode, hk, natSet_toNat]
  exact (projWith_iff (isParams_mono hB (hcode.spec hk).2.2)).1 hy

theorem decodes_of {D : ZFClass.{u}} {M B c y : ZFSet.{u}} (L' : CodesLive D M B)
    (hcode : IsCode instrSet B c) (e : y = decode M c) :
    Decodes D ZFSet.omega instrSet (finSeqs M) M B c y := by
  obtain ⟨hD, hB, live⟩ := L'
  obtain ⟨hc, live⟩ := live c hcode
  obtain ⟨k, n, hk, hd⟩ := hcode.idx
  obtain ⟨ec, _, hq⟩ := hcode.spec hk
  have hc' := ec ▸ hc
  obtain ⟨hP, h1⟩ := pair_sub_mem hD hc'
  obtain ⟨_, h2⟩ := pair_sub_mem hD h1
  obtain ⟨_, hqD⟩ := pair_sub_mem hD h2
  have cert := live k hk
  obtain ⟨f, hf, _, g⟩ := id cert
  refine ⟨_, hP, cK c, hk ▸ natSet_mem_omega k, cD c, hq.1, _, hqD,
    (codeParts_iff hD hc).2 ⟨hcode, rfl, rfl, rfl, rfl⟩, _, (pair_components_mem hD hf g).2,
    hk ▸ cert, (projWith_iff (isParams_mono hB hq)).2 ?_⟩
  rw [e, decode, hk, natSet_toNat]


/-- Components of a code lie in any transitive class containing it. -/
theorem IsCode.mem {D : ZFClass.{u}} (hD : ClassTransitive D) {I B c : ZFSet.{u}}
    (h : IsCode I B c) (hc : c ∈ D) : cP c ∈ D ∧ cK c ∈ (ZFSet.omega : ZFSet.{u}) ∧
      cD c ∈ (ZFSet.omega : ZFSet.{u}) ∧ cQ c ∈ D := by
  obtain ⟨k, _, hk, _⟩ := h.idx
  obtain ⟨e, _, hq⟩ := h.spec hk
  obtain ⟨hP, h1⟩ := pair_sub_mem hD (e ▸ hc)
  obtain ⟨_, h2⟩ := pair_sub_mem hD h1
  exact ⟨hP, by rw [hk]; exact natSet_mem_omega k, hq.1, (pair_sub_mem hD h2).2⟩

/-- External form of the order of codes. -/
def codeOrder (B R : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} → Prop :=
  fun c c' => cD c ∈ cD c' ∨ (cD c = cD c' ∧ (SeqLT (GraphMem R) B (cD c) (cQ c) (cQ c') ∨
    (cQ c = cQ c' ∧ (cK c ∈ cK c' ∨ (cK c = cK c' ∧
      SeqLT (InstrLT ZFSet.omega) instrSet (insert (cK c) (cK c)) (cP c) (cP c'))))))

theorem WellOrders.codes {B R : ZFSet.{u}} (hR : WellOrders (· ∈ B) (GraphMem R)) :
    WellOrders (IsCode instrSet B) (codeOrder B R) := by
  let seqP := fun c c' => SeqLT (InstrLT ZFSet.omega) instrSet (insert (cK c : ZFSet.{u}) (cK c))
    (cP c) (cP c')
  let prog := LexComb cK (· ∈ ·) seqP
  let seqQ := fun c c' => SeqLT (GraphMem R) B (cD c) (cQ c) (cQ c')
  have hK := fun c (h : IsCode instrSet B c) => h.idx
  have kmem : ∀ c, IsCode instrSet B c → cK c ∈ (ZFSet.omega : ZFSet.{u}) := fun c h => by
    obtain ⟨k, _, e, _⟩ := hK c h; rw [e]; exact natSet_mem_omega k
  have dmem : ∀ c, IsCode instrSet B c → cD c ∈ (ZFSet.omega : ZFSet.{u}) := fun c h => by
    obtain ⟨_, n, _, e⟩ := hK c h; rw [e]; exact natSet_mem_omega n
  refine WellOrders.congr (r := fun c c' => cD c ∈ cD c' ∨ (cD c = cD c' ∧
    (seqQ c c' ∨ (cQ c = cQ c' ∧ prog c c')))) ?_ fun _ _ _ _ => Iff.rfl
  refine omega_wo.lex (p := cD) (r₂ := fun c c' => seqQ c c' ∨ (cQ c = cQ c' ∧ prog c c'))
    dmem fun d hd => ?_
  obtain ⟨n, rfl⟩ := mem_omega_iff.1 hd
  let K := fun c => IsCode instrSet B c ∧ cD c = natSet n
  have qs : ∀ c, K c → ZFSet.IsFunc (natSet n) B (cQ c) := fun c ⟨h, e⟩ => by
    obtain ⟨k, _, hk, _⟩ := h.idx; rw [← e]; exact (h.spec hk).2.2.2
  refine ((hR.seq n).lex (K := K) (p := cQ) (r₂ := prog) qs fun q _ => ?_).congr
    fun c _ hc _ => by simp only [LexComb, seqQ, hc.2]
  refine omega_wo.lex (K := fun c => K c ∧ cQ c = q) (fun c h => kmem c h.1.1) fun k hk => ?_
  obtain ⟨k, rfl⟩ := mem_omega_iff.1 hk
  let K' := fun c => (K c ∧ cQ c = q) ∧ cK c = natSet k
  have ps : ∀ c, K' c → ZFSet.IsFunc (natSet (k + 1)) instrSet (cP c) := fun c h =>
    (h.1.1.1.spec h.2).2.1
  refine ((WellOrders.instr.seq (k + 1)).pull (K := K') (p := cP) ps fun c c' hc hc' e => ?_).congr
    fun c _ hc _ => by simp only [seqP, hc.2, natSet_succ]
  rw [(hc.1.1.1.spec hc.2).1, (hc'.1.1.1.spec hc'.2).1, e, hc.2, hc'.2, hc.1.1.2, hc'.1.1.2,
    hc.1.2, hc'.1.2]


theorem prog_isFunc {P : Prog} {k : ℕ} (h : P.length = k + 1) :
    ZFSet.IsFunc (natSet (k + 1)) instrSet (P.enc : ZFSet.{u}) := by
  rw [natSet, ← h]
  refine funcGraph_isFunc fun z hz => ?_
  obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hz
  obtain ⟨j, rfl⟩ := nat_of_le hβ.le
  have hj : j < P.length := Nat.cast_lt.1 hβ
  exact mem_instrSet.2 ⟨P[j], by simp [hj]⟩

/-- Every subset of M defined with parameters from a nonempty B ⊆ M has a code. -/
theorem exists_IsCode {M B x0 : ZFSet.{u}} {m : ℕ} (φ : SetFormula (Option (Fin m)))
    (a : Fin m → ↥M) (ha : ∀ i, (a i).1 ∈ B) (h0 : x0 ∈ B) (hB : B ⊆ M) :
    ∃ c, IsCode instrSet B c ∧ decode M c = definableSubset M φ a := by
  obtain ⟨P, k, hP, e⟩ := exists_code φ a (hB h0)
  refine ⟨mkCode P.enc (natSet k) (natSet (m + 1)) (paramSeq a x0),
    ⟨_, _, _, _, rfl, natSet_mem_omega _, natSet_mem_omega _,
      ⟨_, natSet_mem_omega (k + 1), natSet_succ k, prog_isFunc hP⟩,
      funcGraph_isFunc fun _ _ => by split_ifs; exacts [ha _, h0]⟩, ?_⟩
  simpa only [decode, cP, cK, cD, cQ, mkCode, fstOf_pair, sndOf_pair, natSet_toNat] using e

theorem codeLT_iff {D : ZFClass.{u}} {M B R c c' : ZFSet.{u}} (L' : CodesLive D M B)
    (h : IsCode instrSet B c) (h' : IsCode instrSet B c') :
    CodeLT D ZFSet.omega instrSet B R c c' ↔ codeOrder B R c c' := by
  have shape : ∀ {k P k' P'}, k ∈ ZFSet.omega → (ProgLT ZFSet.omega instrSet k P k' P' ↔
      k ∈ k' ∨ (k = k' ∧ SeqLT (InstrLT ZFSet.omega) instrSet (insert k k) P P')) := by
    intro k P k' P' hk
    obtain ⟨k, rfl⟩ := mem_omega_iff.1 hk
    refine or_congr_right (and_congr_right fun _ => ⟨?_, fun g => ⟨_, natSet_mem_omega (k + 1),
      (natSet_succ k), by rw [natSet_succ]; exact g⟩⟩)
    rintro ⟨_, _, rfl, g⟩; exact g
  have sh : ParLT B R (cD c) (cQ c) (cD c') (cQ c') ∨ (cD c = cD c' ∧ cQ c = cQ c' ∧
      ProgLT ZFSet.omega instrSet (cK c) (cP c) (cK c') (cP c')) ↔ codeOrder B R c c' := by
    rw [shape (h.mem L'.1 (L'.2.2 c h).1).2.1, ParLT, codeOrder]; tauto
  rw [← sh]
  have hc := (L'.2.2 c h).1
  have hc' := (L'.2.2 c' h').1
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, p, _, _, _, _, _, _, _, _, p', g⟩
    obtain ⟨_, rfl, rfl, rfl, rfl⟩ := (codeParts_iff L'.1 hc).1 p
    obtain ⟨_, rfl, rfl, rfl, rfl⟩ := (codeParts_iff L'.1 hc').1 p'
    exact g
  · intro g
    obtain ⟨a1, a2, a3, a4⟩ := h.mem L'.1 hc
    obtain ⟨b1, b2, b3, b4⟩ := h'.mem L'.1 hc'
    exact ⟨_, a1, _, a2, _, a3, _, a4, (codeParts_iff L'.1 hc).2 ⟨h, rfl, rfl, rfl, rfl⟩,
      _, b1, _, b2, _, b3, _, b4, (codeParts_iff L'.1 hc').2 ⟨h', rfl, rfl, rfl, rfl⟩, g⟩

/-- Internal comparison by least codes under a naming relation N. -/
def NamedLT (D : ZFClass.{u}) (w I B R : ZFSet.{u}) (N : ZFSet.{u} → ZFSet.{u} → Prop)
    (x y : ZFSet.{u}) : Prop :=
  ∃ c ∈ D, N c x ∧ ∀ c' ∈ D, N c' y → CodeLT D w I B R c c'

/-- Agreement of an internal naming relation with an external one. -/
def NamesLive (D : ZFClass.{u}) (B : ZFSet.{u}) (N E : ZFSet.{u} → ZFSet.{u} → Prop) : Prop :=
  (∀ c ∈ D, ∀ x, N c x → IsCode instrSet B c ∧ E c x) ∧
    ∀ c x, IsCode instrSet B c → E c x → N c x

theorem namesLive_decodes {D : ZFClass.{u}} {M B : ZFSet.{u}} (L' : CodesLive D M B) :
    NamesLive D B (Decodes D ZFSet.omega instrSet (finSeqs M) M B) (fun c y => y = decode M c) :=
  ⟨fun _ hc _ => decodes_sound L'.1 L'.2.1 hc, fun _ _ => decodes_of L'⟩

theorem namedLT_iff {D : ZFClass.{u}} {M B R x y : ZFSet.{u}}
    {N E : ZFSet.{u} → ZFSet.{u} → Prop} (L' : CodesLive D M B) (nm : NamesLive D B N E) :
    NamedLT D ZFSet.omega instrSet B R N x y ↔ MinLT (IsCode instrSet B) (codeOrder B R) E x y := by
  constructor
  · rintro ⟨c, hc, n, l⟩
    obtain ⟨h, e⟩ := nm.1 c hc x n
    exact ⟨c, h, e, fun c' h' e' => (codeLT_iff L' h h').1 (l c' (L'.2.2 c' h').1 (nm.2 _ _ h' e'))⟩
  · rintro ⟨c, h, e, l⟩
    refine ⟨c, (L'.2.2 c h).1, nm.2 _ _ h e, fun c' hc' n => ?_⟩
    obtain ⟨h', e'⟩ := nm.1 c' hc' y n
    exact (codeLT_iff L' h h').2 (l c' h' e')

/-- c uniquely names x as an element of M. -/
def Names (D : ZFClass.{u}) (w I A M B c x : ZFSet.{u}) : Prop :=
  ∃ y ∈ D, Decodes D w I A M B c y ∧ y = {x}

theorem codesLive_univ {M B : ZFSet.{u}} (hB : B ⊆ M) :
    CodesLive (Set.univ : ZFClass.{u}) M B :=
  ⟨fun _ _ _ _ => trivial, hB, fun _ _ => ⟨trivial, fun _ _ =>
    EvalCert.mk' (D := (Set.univ : ZFClass.{u})) (fun _ _ _ _ => trivial) trivial trivial⟩⟩

theorem namesLive_names {D : ZFClass.{u}} {M B : ZFSet.{u}} (L' : CodesLive D M B)
    (hy : ∀ c, IsCode instrSet B c → decode M c ∈ D) :
    NamesLive D B (Names D ZFSet.omega instrSet (finSeqs M) M B) (fun c x => decode M c = {x}) :=
  ⟨fun _ hc _ ⟨_, _, d, e⟩ => let ⟨h, e'⟩ := (namesLive_decodes L').1 _ hc _ d
    ⟨h, Eq.trans e'.symm e⟩, fun c _ h e => ⟨_, hy c h, (namesLive_decodes L').2 c _ h rfl, e⟩⟩

def DecLT (D : ZFClass.{u}) (w I A M B R x y : ZFSet.{u}) : Prop :=
  NamedLT D w I B R (Decodes D w I A M B) x y

def NameLT (D : ZFClass.{u}) (w I A M B R x y : ZFSet.{u}) : Prop :=
  NamedLT D w I B R (Names D w I A M B) x y

namespace UniformDef
variable {𝒞 : ZFClass.{u} → Prop} [TransitiveCollection 𝒞] {α : Type}

omit [TransitiveCollection 𝒞] in
theorem tripleLT (o a b o2 a2 b2 : α) : UniformDef 𝒞 (fun _ (a' : α → ZFSet.{u}) =>
    TripleLT (a' o) (a' a) (a' b) (a' o2) (a' a2) (a' b2)) := by
  unfold TripleLT; definability

theorem instrLT (w c c2 : α) : UniformDef 𝒞 (fun _ (a' : α → ZFSet.{u}) =>
    InstrLT (a' w) (a' c) (a' c2)) := by
  unfold InstrLT; definability

theorem codeParts (w I B c P k d q : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    CodeParts D (a' w) (a' I) (a' B) (a' c) (a' P) (a' k) (a' d) (a' q)) := by
  unfold CodeParts; definability

theorem decodes (w I A M B c y : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    Decodes D (a' w) (a' I) (a' A) (a' M) (a' B) (a' c) (a' y)) := by
  unfold Decodes; definability

theorem progLT (w I k P k2 P2 : α) : UniformDef 𝒞 (fun _ (a' : α → ZFSet.{u}) =>
    ProgLT (a' w) (a' I) (a' k) (a' P) (a' k2) (a' P2)) := by
  unfold ProgLT; definability

theorem parLT (B R d q d2 q2 : α) : UniformDef 𝒞 (fun _ (a' : α → ZFSet.{u}) =>
    ParLT (a' B) (a' R) (a' d) (a' q) (a' d2) (a' q2)) := by
  unfold ParLT SeqLT; definability

theorem codeLTD (w I B R c c2 : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    CodeLT D (a' w) (a' I) (a' B) (a' R) (a' c) (a' c2)) := by
  unfold CodeLT; definability

theorem names (w I A M B c x : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    Names D (a' w) (a' I) (a' A) (a' M) (a' B) (a' c) (a' x)) := by
  unfold Names; definability

theorem decLT (w I A M B R x y : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    DecLT D (a' w) (a' I) (a' A) (a' M) (a' B) (a' R) (a' x) (a' y)) := by
  unfold DecLT NamedLT; definability

theorem nameLT (w I A M B R x y : α) : UniformDef 𝒞 (fun D (a' : α → ZFSet.{u}) =>
    NameLT D (a' w) (a' I) (a' A) (a' M) (a' B) (a' R) (a' x) (a' y)) := by
  unfold NameLT NamedLT; definability

end UniformDef

end ImOdLc
