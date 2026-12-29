module

public import ImOdLc.ParamOD

/-!
# Internal characterization of elementary embeddings

The existence of an elementary embedding `j : X → M` from an elementary substructure
`X ≺ M` is expressed by a first-order formula, as required implicitly by the proof of
Lemma 2.3 of Aguilera–Bagaria–Lücke. The characterization combines the Tarski–Vaught
test over a family of parameter-free definable sets of assignments with the requirement
that `j` be an isomorphism of `X` onto its range.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc


/-! ## Internal predicates -/

/-- `A` is the set of functions from `o` to `M`. -/
def FunsIs (D : ZFClass.{u}) (o M A : ZFSet.{u}) : Prop :=
  ∀ s ∈ D, s ∈ A ↔ ZFSet.IsFunc o M s

/-- `G` contains the parameter-free atomic sets of assignments over `M` and is closed under
the logical operations. -/
def LogicClosed (o A M G : ZFSet.{u}) : Prop :=
  (∀ S ∈ G, S ⊆ A) ∧ (∀ i ∈ o, ∀ j ∈ o, ∃ U ∈ G, AtomMem A M i j U) ∧
  (∀ i ∈ o, ∀ j ∈ o, ∃ U ∈ G, AtomEq A M i j U) ∧
  (∀ S ∈ G, ∃ U ∈ G, U = A \ S) ∧
  (∀ S ∈ G, ∀ T ∈ G, ∃ U ∈ G, U = S ∪ T) ∧
  ∀ S ∈ G, ∀ i ∈ o, ∃ U ∈ G, QuantDef o A S i U

/-- The Tarski–Vaught test for assignments in `B` and sets of assignments in `G`. -/
def VaughtTest (o B G : ZFSet.{u}) : Prop :=
  ∀ S ∈ G, ∀ s ∈ B, ∀ i ∈ o, (∃ t ∈ S, AgreeOn o s t i) → ∃ t ∈ S, t ∈ B ∧ AgreeOn o s t i

/-- `f` is an isomorphism from `(X, ∈)` onto `(Y, ∈)`. -/
def IsoOnto (f X Y : ZFSet.{u}) : Prop :=
  ZFSet.IsFunc X Y f ∧ (∀ y ∈ Y, ∃ x ∈ X, GraphMem f x y) ∧
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ Y, ∀ d ∈ Y, GraphMem f a c → GraphMem f b d →
    (a = b ↔ c = d) ∧ (a ∈ b ↔ c ∈ d)

/-- Internal statement that `f` is an elementary embedding from an elementary
substructure `X` of `M` into `M`. -/
def SubEmbIn (D : ZFClass.{u}) (X M f : ZFSet.{u}) : Prop :=
  X ⊆ M ∧ ∃ o ∈ D, o = ZFSet.omega ∧ ∃ A ∈ D, FunsIs D o M A ∧ ∃ G ∈ D, LogicClosed o A M G ∧
    ∃ Y ∈ D, Y ⊆ M ∧ IsoOnto f X Y ∧
    ∃ B ∈ D, FunsIs D o X B ∧ VaughtTest o B G ∧ ∃ B' ∈ D, FunsIs D o Y B' ∧ VaughtTest o B' G

namespace UniformDef
variable {α : Type}

theorem funsIs (o M A : α) : UniformDef (InV.{u})
    (fun D (a : α → ZFSet.{u}) => FunsIs D (a o) (a M) (a A)) := by unfold FunsIs; definability

set_option maxHeartbeats 2000000 in
theorem logicClosed (o A M G : α) : UniformDef (InV.{u})
    (fun _ (a : α → ZFSet.{u}) => LogicClosed (a o) (a A) (a M) (a G)) := by
  unfold LogicClosed; definability

theorem vaughtTest (o B G : α) : UniformDef (InV.{u})
    (fun _ (a : α → ZFSet.{u}) => VaughtTest (a o) (a B) (a G)) := by
  unfold VaughtTest; definability

theorem isoOnto (f X Y : α) : UniformDef (InV.{u})
    (fun _ (a : α → ZFSet.{u}) => IsoOnto (a f) (a X) (a Y)) := by unfold IsoOnto; definability

set_option maxHeartbeats 2000000 in
theorem subEmbIn (X M f : α) : UniformDef (InV.{u})
    (fun D (a : α → ZFSet.{u}) => SubEmbIn D (a X) (a M) (a f)) := by
  unfold SubEmbIn; definability

end UniformDef

/-! ## Semantics on sequences -/

/-- The code of a sequence. -/
noncomputable def seqCode {N : ZFSet.{u}} (σ : ℕ → ↥N) : ZFSet.{u} := encodeSeq fun k => (σ k).1

theorem seqCode_mem {N M : ZFSet.{u}} (h : N ⊆ M) (σ : ℕ → ↥N) : seqCode σ ∈ assignments M :=
  encodeSeq_mem fun k => h (σ k).2

theorem seqValue_seqCode {N : ZFSet.{u}} (σ : ℕ → ↥N) (k : ℕ) : seqValue (seqCode σ) k = (σ k).1 :=
  seqValue_encodeSeq (M := N) (f := fun k => (σ k).1) (fun k => (σ k).2) k

/-- The sequence coded by an assignment. -/
noncomputable def codeSeq {N s : ZFSet.{u}} (hs : s ∈ assignments N) (k : ℕ) : ↥N :=
  ⟨seqValue s k, seqValue_mem hs k⟩

theorem seqCode_codeSeq {N s : ZFSet.{u}} (hs : s ∈ assignments N) : seqCode (codeSeq hs) = s :=
  encodeSeq_seqValue hs

theorem seqCode_comp {N M : ZFSet.{u}} (g : ↥N → ↥M) (hg : ∀ x, (g x).1 = x.1) (σ : ℕ → ↥N) :
    seqCode (g ∘ σ) = seqCode σ := congrArg encodeSeq (funext fun k => hg (σ k))

theorem agree_seqCode {N P M : ZFSet.{u}} (hN : N ⊆ M) (hP : P ⊆ M) (σ : ℕ → ↥N) (τ : ℕ → ↥P)
    (i : ℕ) : AgreeOn ZFSet.omega (seqCode σ) (seqCode τ) (natSet i) ↔
      ∀ k, k ≠ i → (σ k).1 = (τ k).1 := by
  have := agreeExcept_iff (seqCode_mem hN σ) (seqCode_mem hP τ) i
  simp only [seqValue_seqCode] at this
  exact this

/-- `S` is the set of sequences in `N` satisfying `P`. -/
def Holds (N S : ZFSet.{u}) (P : (ℕ → ↥N) → Prop) : Prop := ∀ σ, seqCode σ ∈ S ↔ P σ

theorem atomHolds {M : ZFSet.{u}} {i j : ℕ} {r : ZFSet.{u} → ZFSet.{u} → Prop} {U : ZFSet.{u}}
    (h : HasMem U fun s => s ∈ assignments M ∧
      ∃ x ∈ M, ∃ y ∈ M, GraphMem s (natSet i) x ∧ GraphMem s (natSet j) y ∧ r x y) :
    Holds M U fun σ => r (σ i).1 (σ j).1 := fun σ => by
  have hm := seqCode_mem (le_refl M) σ
  rw [h]
  simp only [hm, true_and]
  simp only [seqCode, graphMem_encodeSeq]
  refine ⟨?_, fun k => ⟨_, (σ i).2, _, (σ j).2, rfl, rfl, k⟩⟩
  rintro ⟨_, _, _, _, rfl, rfl, k⟩; exact k

theorem upd_self {T : Type*} (σ : ℕ → T) (i : ℕ) (x : T) : updateSeq σ i x i = x := ite_eq_left rfl
theorem upd_ne {T : Type*} (σ : ℕ → T) {i k : ℕ} (x : T) (h : k ≠ i) :
    updateSeq σ i x k = σ k := ite_eq_right h

/-- An existential witness in a set `S ⊆ assignments M` read off in terms of updates. -/
theorem exists_agree_iff {M S : ZFSet.{u}} (hS : S ⊆ assignments M) (σ : ℕ → ↥M) (i : ℕ) :
    (∃ t ∈ S, AgreeOn ZFSet.omega (seqCode σ) t (natSet i)) ↔
      ∃ x, seqCode (updateSeq σ i x) ∈ S := by
  constructor
  · rintro ⟨t, ht, ag⟩
    have htA := hS ht
    rw [← seqCode_codeSeq htA, agree_seqCode le_rfl le_rfl] at ag
    refine ⟨codeSeq htA i, ?_⟩
    rw [show updateSeq σ i (codeSeq htA i) = codeSeq htA from funext fun k => by
      by_cases e : k = i
      · rw [e, upd_self]
      · rw [upd_ne _ _ e]; exact Subtype.ext (ag k e), seqCode_codeSeq]
    exact ht
  · rintro ⟨x, hx⟩
    exact ⟨_, hx, (agree_seqCode le_rfl le_rfl _ _ _).2 fun k e => by rw [upd_ne _ _ e]⟩

section
variable {M G S T : ZFSet.{u}} {P Q : (ℕ → ↥M) → Prop}
  (hG : LogicClosed ZFSet.omega (assignments M) M G)
include hG

theorem LogicClosed.neg (hS : S ∈ G) (h : Holds M S P) :
    ∃ U ∈ G, Holds M U fun σ => ¬ P σ :=
  let ⟨U, hU, e⟩ := hG.2.2.2.1 S hS
  ⟨U, hU, fun σ => by
    rw [e, ZFSet.mem_sdiff, h σ]; exact and_iff_right (seqCode_mem le_rfl σ)⟩

theorem LogicClosed.disj (hS : S ∈ G) (hT : T ∈ G) (h : Holds M S P) (k : Holds M T Q) :
    ∃ U ∈ G, Holds M U fun σ => P σ ∨ Q σ :=
  let ⟨U, hU, e⟩ := hG.2.2.2.2.1 S hS T hT
  ⟨U, hU, fun σ => by rw [e, ZFSet.mem_union, h σ, k σ]⟩

end

/-- `S ⊆ assignments M` and `S` is exactly the set of sequences satisfying `P`. -/
theorem quantHolds {M S U : ZFSet.{u}} {P : (ℕ → ↥M) → Prop} (hS : S ⊆ assignments M)
    (h : Holds M S P) {i : ℕ} (hU : QuantDef ZFSet.omega (assignments M) S (natSet i) U) :
    Holds M U fun σ => ∃ x, P (updateSeq σ i x) := fun σ => by
  exact (hU _).trans ((and_iff_right (seqCode_mem le_rfl σ)).trans
    ((exists_agree_iff hS σ i).trans (exists_congr fun _ => h _)))

/-- The Tarski–Vaught condition for a map along all members of a family G. -/
def VaughtFor {X M : ZFSet.{u}} (g : ↥X → ↥M) (S : ZFSet.{u}) : Prop :=
  ∀ (σ : ℕ → ↥X) (i : ℕ), (∃ x, seqCode (updateSeq (g ∘ σ) i x) ∈ S) →
    ∃ y, seqCode (updateSeq (g ∘ σ) i (g y)) ∈ S

/-- Variables of a formula are placed at indices; bound variables start at b. -/
def slotIdx {α : Type} (ρ : α → ℕ) (b : ℕ) {l : ℕ} : α ⊕ Fin l → ℕ :=
  Sum.elim ρ fun j => b + j.1

theorem realize_upd {T : Type*} [setLanguage.Structure T] {α : Type} (ρ : α → ℕ) {b l : ℕ}
    (hρ : ∀ a, ρ a < b) (φ : setLanguage.BoundedFormula α (l + 1)) (σ : ℕ → T) (x : T) :
    φ.Realize (fun a => updateSeq σ (b + l) x (ρ a)) (fun j => updateSeq σ (b + l) x (b + j.1)) ↔
      φ.Realize (fun a => σ (ρ a)) (Fin.snoc (fun j => σ (b + j.1)) x) := by
  rw [show (fun a => updateSeq σ (b + l) x (ρ a)) = (fun a => σ (ρ a)) from
      funext fun a => upd_ne _ _ (by have := hρ a; omega),
    show (fun j : Fin (l + 1) => updateSeq σ (b + l) x (b + j.1)) =
      Fin.snoc (fun j : Fin l => σ (b + j.1)) x from funext fun j => by
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [Fin.snoc_last]; exact upd_self _ _ _
      · rw [Fin.snoc_castSucc]; exact upd_ne _ _ (by have := k.2; simp only [Fin.val_castSucc]; omega)]

theorem slot_val {T : Type*} {α : Type} (ρ : α → ℕ) (b : ℕ) {l : ℕ} (σ : ℕ → T) (a : α ⊕ Fin l) :
    Sum.elim (fun a => σ (ρ a)) (fun j : Fin l => σ (b + j.1)) a = σ (slotIdx ρ b a) := by
  cases a <;> rfl

theorem comp_upd {T T' : Type*} (g : T → T') (σ : ℕ → T) (i : ℕ) (x : T) :
    g ∘ updateSeq σ i x = updateSeq (g ∘ σ) i (g x) := funext fun m => by
  by_cases e : m = i
  · rw [e, Function.comp_apply, upd_self, upd_self]
  · rw [Function.comp_apply, upd_ne _ _ e, upd_ne _ _ e]; rfl

/-- Satisfaction of a formula along a sequence. -/
abbrev AlongSeq {T : Type*} [setLanguage.Structure T] {α : Type} (ρ : α → ℕ) (b : ℕ) {l : ℕ}
    (φ : setLanguage.BoundedFormula α l) (σ : ℕ → T) : Prop :=
  φ.Realize (fun a => σ (ρ a)) fun j => σ (b + j.1)

/-- Every formula is represented in a closed family, and an atomic embedding satisfying the
Tarski–Vaught test on that family is elementary. -/
theorem formula_holds {X M G : ZFSet.{u}} (hG : LogicClosed ZFSet.omega (assignments M) M G)
    (g : ↥X → ↥M) (hV : ∀ S ∈ G, VaughtFor g S) (hinj : Function.Injective g)
    (hmem : ∀ x y, (g x).1 ∈ (g y).1 ↔ x.1 ∈ y.1)
    {α : Type} (ρ : α → ℕ) (b : ℕ) (hρ : ∀ a, ρ a < b) {l : ℕ}
    (φ : setLanguage.BoundedFormula α l) :
    (∃ S ∈ G, Holds M S (AlongSeq ρ b φ)) ∧
    ∀ σ : ℕ → ↥X, AlongSeq ρ b φ (g ∘ σ) ↔ AlongSeq ρ b φ σ := by
  induction φ with
  | falsum =>
    obtain ⟨U, hU, -⟩ := hG.2.1 _ (natSet_mem_omega 0) _ (natSet_mem_omega 0)
    obtain ⟨W, hW, e⟩ := hG.2.2.2.1 U hU
    obtain ⟨Z, hZ, e'⟩ := hG.2.2.2.2.1 U hU W hW
    obtain ⟨F, hF, h⟩ := hG.neg (P := fun _ => True) hZ fun σ => by
      rw [e', e]; simp only [ZFSet.mem_union, ZFSet.mem_sdiff, iff_true]
      exact (em _).imp id fun n => ⟨seqCode_mem le_rfl σ, n⟩
    exact ⟨⟨F, hF, fun σ => (h σ).trans (by simp [AlongSeq, BoundedFormula.Realize])⟩,
      fun _ => Iff.rfl⟩
  | equal t₁ t₂ =>
    obtain ⟨a, rfl⟩ := term_eq_var t₁; obtain ⟨c, rfl⟩ := term_eq_var t₂
    obtain ⟨U, hU, h⟩ := hG.2.2.1 _ (natSet_mem_omega (slotIdx ρ b a)) _
      (natSet_mem_omega (slotIdx ρ b c))
    have := atomHolds (r := (· = ·)) h
    refine ⟨⟨U, hU, fun τ => (this τ).trans ?_⟩, fun σ => ?_⟩
    · simp only [AlongSeq, BoundedFormula.Realize, Term.realize_var, slot_val, Subtype.ext_iff]
    · simp only [AlongSeq, BoundedFormula.Realize, Term.realize_var, slot_val]
      exact hinj.eq_iff
  | rel R ts =>
    cases R
    obtain ⟨a, ha⟩ := term_eq_var (ts 0); obtain ⟨c, hc⟩ := term_eq_var (ts 1)
    obtain ⟨U, hU, h⟩ := hG.2.1 _ (natSet_mem_omega (slotIdx ρ b a)) _
      (natSet_mem_omega (slotIdx ρ b c))
    have := atomHolds (r := (· ∈ ·)) h
    refine ⟨⟨U, hU, fun τ => (this τ).trans ?_⟩, fun σ => ?_⟩
    · change _ ↔ ((ts 0).realize (Sum.elim (fun a => τ (ρ a)) fun j => τ (b + j.1))).1 ∈
        ((ts 1).realize (Sum.elim (fun a => τ (ρ a)) fun j => τ (b + j.1))).1
      rw [ha, hc, Term.realize_var, Term.realize_var, slot_val, slot_val]
    · let t := g ∘ σ
      change ((ts 0).realize (Sum.elim (fun a => t (ρ a)) fun j => t (b + j.1))).1 ∈
        ((ts 1).realize (Sum.elim (fun a => t (ρ a)) fun j => t (b + j.1))).1 ↔
        ((ts 0).realize (Sum.elim (fun a => σ (ρ a)) fun j => σ (b + j.1))).1 ∈
        ((ts 1).realize (Sum.elim (fun a => σ (ρ a)) fun j => σ (b + j.1))).1
      rw [ha, hc]; simp only [Term.realize_var, slot_val]; exact hmem _ _
  | imp φ ψ ih₁ ih₂ =>
    obtain ⟨⟨S, hS, h⟩, e₁⟩ := ih₁
    obtain ⟨⟨T, hT, k⟩, e₂⟩ := ih₂
    obtain ⟨_, hN, n⟩ := hG.neg hS h
    obtain ⟨U, hU, d⟩ := hG.disj hN hT n k
    exact ⟨⟨U, hU, fun τ => (d τ).trans imp_iff_not_or.symm⟩,
      fun σ => imp_congr (e₁ σ) (e₂ σ)⟩
  | @all l φ ih =>
    obtain ⟨⟨S, hS, h⟩, e⟩ := ih
    have ev : ∀ {N : ZFSet.{u}} (τ : ℕ → ↥N) x, AlongSeq ρ b φ (updateSeq τ (b + l) x) ↔
        φ.Realize (fun a => τ (ρ a)) (Fin.snoc (fun j => τ (b + j.1)) x) :=
      fun τ x => realize_upd ρ hρ φ τ x
    obtain ⟨N, hN, n⟩ := hG.neg (P := AlongSeq ρ b φ) hS h
    obtain ⟨E, hE, q⟩ := hG.2.2.2.2.2 N hN _ (natSet_mem_omega (b + l))
    obtain ⟨U, hU, d⟩ := hG.neg hE (quantHolds (hG.1 N hN) n q)
    have step : ∀ σ y, AlongSeq ρ b φ (updateSeq (g ∘ σ) (b + l) (g y)) ↔
        φ.Realize (fun a => σ (ρ a)) (Fin.snoc (fun j => σ (b + j.1)) y) := fun σ y => by
      rw [← comp_upd, e, ev]
    refine ⟨⟨U, hU, fun τ => (d τ).trans ?_⟩, fun σ => ⟨fun k y => ?_, fun k x => ?_⟩⟩
    · simp only [ev]; exact not_exists_not
    · exact (step σ y).1 ((ev _ _).2 (k (g y)))
    · by_contra hx
      obtain ⟨y, hy⟩ := hV N hN σ (b + l) ⟨x, (n _).2 (mt (ev _ _).1 hx)⟩
      exact (n _).1 hy ((step σ y).2 (k y))

/-- Construct an elementary embedding from a closed family and the Tarski–Vaught test. -/
noncomputable def embOfVaught {X M G : ZFSet.{u}} (hX : ∃ x, x ∈ X)
    (hG : LogicClosed ZFSet.omega (assignments M) M G)
    (g : ↥X → ↥M) (hV : ∀ S ∈ G, VaughtFor g S) (hinj : Function.Injective g)
    (hmem : ∀ x y, (g x).1 ∈ (g y).1 ↔ x.1 ∈ y.1) : ElemEmbedding X M where
  toFun := g
  map_formula' n φ a := by
    let σ : ℕ → ↥X := fun k => if h : k < n then a ⟨k, h⟩ else ⟨hX.choose, hX.choose_spec⟩
    have e : (fun i : Fin n => σ i.1) = a := funext fun i => dite_eq_left i.2
    have := (formula_holds hG g hV hinj hmem (fun i : Fin n => i.1) n (fun i => i.2) φ).2 σ
    unfold AlongSeq at this
    rw [e, Subsingleton.elim (fun j : Fin 0 => σ (n + j.1)) default,
      Subsingleton.elim (fun j : Fin 0 => (g ∘ σ) (n + j.1)) default] at this
    rwa [show (fun i : Fin n => (g ∘ σ) i.1) = g ∘ a from funext fun i => congrArg g (congrFun e i)]
      at this

/-! ## Families generated by formulas -/

/-- The assignments in M satisfying a formula without parameters. -/
noncomputable def formSet (M : ZFSet.{u}) (φ : SetFormula ℕ) : ZFSet.{u} :=
  ZFSet.sep (fun s => ∃ hs : s ∈ assignments M, φ.Realize (codeSeq hs)) (assignments M)

theorem holds_formSet (M : ZFSet.{u}) (φ : SetFormula ℕ) :
    Holds M (formSet M φ) fun σ => φ.Realize σ := fun σ => by
  rw [formSet, ZFSet.mem_sep]
  have e : ∀ hs, codeSeq (s := seqCode σ) hs = σ := fun hs =>
    funext fun k => Subtype.ext (seqValue_seqCode σ k)
  exact ⟨fun ⟨_, hs, h⟩ => e hs ▸ h, fun h =>
    ⟨seqCode_mem le_rfl σ, seqCode_mem le_rfl σ, by rw [e]; exact h⟩⟩

theorem eq_formSet {M S : ZFSet.{u}} {φ : SetFormula ℕ} (hS : S ⊆ assignments M)
    (h : Holds M S fun σ => φ.Realize σ) : S = formSet M φ := by
  have gen : ∀ {T : ZFSet.{u}}, T ⊆ assignments M → Holds M T (fun σ => φ.Realize σ) →
      ∀ U ⊆ assignments M, Holds M U (fun σ => φ.Realize σ) → T ⊆ U := fun hT k _ _ k' t ht => by
    have := (k' _).2 ((k (codeSeq (hT ht))).1 (by rwa [seqCode_codeSeq]))
    rwa [seqCode_codeSeq] at this
  have sub : formSet M φ ⊆ assignments M := ZFSet.sep_subset
  exact ZFSet.ext fun _ => ⟨fun ht => gen hS h _ sub (holds_formSet M φ) ht,
    fun ht => gen sub (holds_formSet M φ) _ hS h ht⟩

/-- All sets of assignments defined by a parameter-free formula. -/
noncomputable def formFamily (M : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (fun φ : ULift.{u} (SetFormula ℕ) => formSet M φ.down)

theorem mem_formFamily {M S : ZFSet.{u}} : S ∈ formFamily M ↔ ∃ φ, formSet M φ = S :=
  ⟨fun h => let ⟨φ, e⟩ := ZFSet.mem_range.1 h; ⟨φ.down, e⟩, fun ⟨φ, e⟩ => ZFSet.mem_range.2 ⟨⟨φ⟩, e⟩⟩

theorem sub_formFamily {M S : ZFSet.{u}} (h : S ∈ formFamily M) : S ⊆ assignments M := by
  obtain ⟨φ, rfl⟩ := mem_formFamily.1 h; exact ZFSet.sep_subset

theorem put_form {M S : ZFSet.{u}} (φ : SetFormula ℕ) (hS : S ⊆ assignments M)
    (h : Holds M S fun σ => φ.Realize σ) : S ∈ formFamily M :=
  mem_formFamily.2 ⟨φ, (eq_formSet hS h).symm⟩

/-- Existential quantification over the variable i. -/
noncomputable def exAt (i : ℕ) (φ : SetFormula ℕ) : SetFormula ℕ :=
  exFormula (φ.relabel fun n => if n = i then Sum.inr () else Sum.inl n)

theorem realize_exAt {T : Type*} [setLanguage.Structure T] (i : ℕ) (φ : SetFormula ℕ)
    (σ : ℕ → T) : (exAt i φ).Realize σ ↔ ∃ x, φ.Realize (updateSeq σ i x) := by
  rw [exAt, realize_exFormula]
  refine exists_congr fun x => ?_
  rw [Formula.realize_relabel,
    show (Sum.elim σ (fun _ : Unit => x) ∘ fun n => if n = i then Sum.inr () else Sum.inl n) =
      updateSeq σ i x from funext fun n => (by by_cases e : n = i <;> simp [updateSeq, e])]

theorem formFamily_closed (M : ZFSet.{u}) :
    LogicClosed ZFSet.omega (assignments M) M (formFamily M) := by
  refine ⟨fun _ => sub_formFamily, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨i, rfl⟩ := mem_omega_iff.1 hi; obtain ⟨j, rfl⟩ := mem_omega_iff.1 hj
    let r : ZFSet.{u} → Prop := fun s => ∃ x ∈ M, ∃ y ∈ M,
      GraphMem s (natSet i) x ∧ GraphMem s (natSet j) y ∧ x ∈ y
    have h : AtomMem (assignments M) M (natSet i) (natSet j) (ZFSet.sep r (assignments M)) :=
      fun _ => ZFSet.mem_sep
    exact ⟨_, put_form (memFormula i j) ZFSet.sep_subset fun σ =>
      (atomHolds (r := (· ∈ ·)) h σ).trans (satisfies_mem M i j σ).symm, h⟩
  · intro i hi j hj
    obtain ⟨i, rfl⟩ := mem_omega_iff.1 hi; obtain ⟨j, rfl⟩ := mem_omega_iff.1 hj
    let r : ZFSet.{u} → Prop := fun s => ∃ x ∈ M, ∃ y ∈ M,
      GraphMem s (natSet i) x ∧ GraphMem s (natSet j) y ∧ x = y
    have h : AtomEq (assignments M) M (natSet i) (natSet j) (ZFSet.sep r (assignments M)) :=
      fun _ => ZFSet.mem_sep
    exact ⟨_, put_form (eqFormula i j) ZFSet.sep_subset fun σ =>
      (atomHolds (r := (· = ·)) h σ).trans
        ((realize_eqFormula _ _ _).trans Subtype.ext_iff).symm, h⟩
  · intro S hS
    obtain ⟨φ, rfl⟩ := mem_formFamily.1 hS
    refine ⟨_, put_form φ.not (fun _ h => (ZFSet.mem_sdiff.1 h).1) fun σ => ?_, rfl⟩
    exact ZFSet.mem_sdiff.trans ((and_iff_right (seqCode_mem le_rfl σ)).trans
      ((not_congr (holds_formSet M φ σ)).trans Formula.realize_not.symm))
  · intro S hS T hT
    obtain ⟨φ, rfl⟩ := mem_formFamily.1 hS; obtain ⟨ψ, rfl⟩ := mem_formFamily.1 hT
    refine ⟨_, put_form (φ ⊔ ψ) (fun _ h => (ZFSet.mem_union.1 h).elim
      (fun k => ZFSet.sep_subset k) fun k => ZFSet.sep_subset k) fun σ => ?_, rfl⟩
    exact ZFSet.mem_union.trans ((or_congr (holds_formSet M φ σ) (holds_formSet M ψ σ)).trans
      Formula.realize_sup.symm)
  · intro S hS i hi
    obtain ⟨φ, rfl⟩ := mem_formFamily.1 hS; obtain ⟨i, rfl⟩ := mem_omega_iff.1 hi
    have q : QuantDef ZFSet.omega (assignments M) (formSet M φ) (natSet i)
        (quantifyAssignments M (formSet M φ) (natSet i)) := fun _ => ZFSet.mem_sep
    exact ⟨_, put_form (exAt i φ) ZFSet.sep_subset fun σ =>
      (quantHolds ZFSet.sep_subset (holds_formSet M φ) q σ).trans (realize_exAt i φ σ).symm, q⟩

/-- An elementary embedding satisfies the Tarski–Vaught test for definable sets. -/
theorem vaughtFor_emb {X M S : ZFSet.{u}} (g : ElemEmbedding X M) (hS : S ∈ formFamily M) :
    VaughtFor g S := by
  obtain ⟨φ, rfl⟩ := mem_formFamily.1 hS
  intro σ i ⟨x, hx⟩
  obtain ⟨y, hy⟩ := (realize_exAt i φ σ).1
    ((g.map_formula (exAt i φ) σ).1 ((realize_exAt i φ _).2 ⟨x, (holds_formSet M φ _).1 hx⟩))
  exact ⟨y, (holds_formSet M φ _).2 (comp_upd g σ i y ▸ (g.map_formula φ _).2 hy)⟩
/-! ## Correctness of the internal characterization -/

theorem funsIs_iff {o M A : ZFSet.{u}} :
    FunsIs (Univ : ZFClass.{u}) o M A ↔ A = ZFSet.funs o M :=
  Iff.trans (forall_congr' fun _ => imp_iff_right trivial) (ext_iff fun _ => ZFSet.mem_funs)

section
variable {X M Y : ZFSet.{u}} (g : ↥X → ↥M) (hg : ∀ x, (g x).1 ∈ Y)
  (hs : ∀ y ∈ Y, ∃ x, (g x).1 = y)
include hg

theorem seqCode_mem_range (σ : ℕ → ↥X) : seqCode (g ∘ σ) ∈ assignments Y :=
  encodeSeq_mem fun k => hg (σ k)

omit hg in
include hs in
theorem exists_seq_of_range {t : ZFSet.{u}} (ht : t ∈ assignments Y) :
    ∃ σ : ℕ → ↥X, seqCode (g ∘ σ) = t := by
  choose σ hσ using fun k => hs _ (seqValue_mem ht k)
  exact ⟨σ, (congrArg encodeSeq (funext hσ)).trans (encodeSeq_seqValue ht)⟩

include hs

/-- The Tarski–Vaught test on the range of g is equivalent to VaughtFor g. -/
theorem vaughtTest_iff {G : ZFSet.{u}} (hG : ∀ S ∈ G, S ⊆ assignments M) :
    VaughtTest ZFSet.omega (assignments Y) G ↔ ∀ S ∈ G, VaughtFor g S := by
  constructor
  · rintro h S hS σ i ex
    obtain ⟨t, htS, htB, ag⟩ := h S hS _ (seqCode_mem_range g hg σ) _ (natSet_mem_omega i)
      ((exists_agree_iff (hG S hS) _ _).2 ex)
    obtain ⟨τ, rfl⟩ := exists_seq_of_range g hs htB
    have ag := (agree_seqCode le_rfl le_rfl (g ∘ σ) (g ∘ τ) i).1 ag
    refine ⟨τ i, ?_⟩
    rwa [show updateSeq (g ∘ σ) i (g (τ i)) = g ∘ τ from funext fun k => by
      by_cases e : k = i
      · rw [e, upd_self]; rfl
      · rw [upd_ne _ _ e]; exact Subtype.ext (ag k e)]
  · intro h S hS s hsB i hi ex
    obtain ⟨σ, rfl⟩ := exists_seq_of_range g hs hsB
    obtain ⟨i, rfl⟩ := mem_omega_iff.1 hi
    obtain ⟨y, hy⟩ := h S hS σ i ((exists_agree_iff (hG S hS) _ _).1 ex)
    refine ⟨_, hy, comp_upd g σ i y ▸ seqCode_mem_range g hg _,
      (agree_seqCode le_rfl le_rfl _ _ _).2 fun k e => by rw [upd_ne _ _ e]⟩

end

theorem SubEmb.subEmbIn {X M : ZFSet.{u}} (J : SubEmb X M) :
    SubEmbIn (Univ : ZFClass.{u}) X M (funcGraph X J.ap) := by
  let Y := ZFSet.range fun x : ↥X => (J.emb x).1
  have hXM : X ⊆ M := fun _ => J.subset
  have hY : Y ⊆ M := fun _ h => let ⟨x, e⟩ := ZFSet.mem_range.1 h; e ▸ (J.emb x).2
  have val : ∀ x : ↥X, (J.emb x).1 ∈ Y := fun x => ZFSet.mem_range.2 ⟨x, rfl⟩
  have gv : ∀ {a c}, GraphMem (funcGraph X J.ap) a c → ∃ ha : a ∈ X, (J.emb ⟨a, ha⟩).1 = c :=
    fun h => let ⟨ha, e⟩ := graphMem_funcGraph.1 h; ⟨ha, (J.ap_eq ha).symm.trans e⟩
  have sub : ∀ S ∈ formFamily M, S ⊆ assignments M := fun _ => sub_formFamily
  exact ⟨hXM, _, trivial, rfl, _, trivial, funsIs_iff.2 rfl, _, trivial, formFamily_closed M,
    Y, trivial, hY, ⟨funcGraph_isFunc fun a ha => J.ap_eq ha ▸ val _,
      fun y hy => let ⟨x, e⟩ := ZFSet.mem_range.1 hy
        ⟨x.1, x.2, graphMem_funcGraph.2 ⟨x.2, (J.ap_eq x.2).trans e⟩⟩,
      fun a _ b _ c _ d _ h1 h2 => by
        obtain ⟨ha, rfl⟩ := gv h1; obtain ⟨hb, rfl⟩ := gv h2
        exact ⟨⟨fun q => by subst q; rfl,
          fun q => congrArg Subtype.val (J.emb.injective (Subtype.ext q))⟩, (ElemEmbedding.map_mem J.emb ⟨a, ha⟩ ⟨b, hb⟩).symm⟩⟩,
    _, trivial, funsIs_iff.2 rfl,
    (vaughtTest_iff J.sub.inclusion (fun x => x.2) (fun y hy => ⟨⟨y, hy⟩, rfl⟩) sub).2
      fun _ => vaughtFor_emb _,
    _, trivial, funsIs_iff.2 rfl,
    (vaughtTest_iff J.emb val (fun _ hy => ZFSet.mem_range.1 hy) sub).2
      fun _ => vaughtFor_emb _⟩

theorem SubEmbIn.exists {X M f : ZFSet.{u}} (hX : ∃ x, x ∈ X)
    (h : SubEmbIn (Univ : ZFClass.{u}) X M f) :
    ∃ J : SubEmb X M, ∀ a ∈ X, ∀ c ∈ M, GraphMem f a c ↔ J.ap a = c := by
  obtain ⟨hXM, _, -, rfl, _, -, hA, G, -, hG, Y, -, hY, ⟨hf, surj, iso⟩, _, -, hB, v1, _, -, hB', v2⟩ := h
  obtain rfl := funsIs_iff.1 hA
  obtain rfl : _ = assignments X := funsIs_iff.1 hB
  obtain rfl : _ = assignments Y := funsIs_iff.1 hB'
  let g : ↥X → ↥M := fun x => ⟨funcValue f x.1, hY (funcValue_mem hf x.2)⟩
  let incl : ↥X → ↥M := fun x => ⟨x.1, hXM x.2⟩
  have iso' := fun a b : ↥X => iso a.1 a.2 b.1 b.2 _ (funcValue_mem hf a.2) _
    (funcValue_mem hf b.2) (funcValue_graph hf a.2) (funcValue_graph hf b.2)
  let e := embOfVaught hX hG g ((vaughtTest_iff g (fun x => funcValue_mem hf x.2) (fun y hy =>
    let ⟨x, hx, k⟩ := surj y hy; ⟨⟨x, hx⟩, funcValue_eq hf k⟩) hG.1).1 v2)
    (fun a b c => Subtype.ext ((iso' a b).1.2 (congrArg Subtype.val c))) fun a b => (iso' a b).2.symm
  let i := embOfVaught hX hG incl ((vaughtTest_iff incl (Y := X) (fun x => x.2)
    (fun y hy => ⟨⟨y, hy⟩, rfl⟩) hG.1).1 v1)
    (fun a b c => Subtype.ext (congrArg (fun z : ↥M => z.1) c)) fun _ _ => Iff.rfl
  let J : SubEmb X M := ⟨⟨hXM, fun _ φ a => i.map_formula φ a⟩, e⟩
  refine ⟨J, fun a ha c _ => ?_⟩
  rw [J.ap_eq ha]
  exact ⟨funcValue_eq hf, fun q => by
    have : funcValue f a = c := q
    exact this ▸ funcValue_graph hf ha⟩

end ImOdLc
