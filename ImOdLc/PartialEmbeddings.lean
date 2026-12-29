module

public import ImOdLc.ConstructibleOrder
public import ImOdLc.ModernRefutations

/-!
# Embeddings of elementary substructures

Tools for elementary embeddings `j : X → M` whose domain is a possibly nontransitive
elementary substructure of `M`. Relations definable in the universe are reflected to a
single limit stage of the cumulative hierarchy, where they are preserved by such embeddings.

Aguilera–Bagaria–Lücke choose the stage in the class `C^(n)` of `Σ_n`-correct cardinals.
Here that role is played by a limit stage `V_ζ` reflecting the finitely many relations
used in each argument (`exists_reflecting_stage`).
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc


/-- A binary-shaped relation between one distinguished set and `n` parameters. -/
abbrev VRel (n : ℕ) := ZFSet.{u} → (Fin n → ZFSet.{u}) → Prop

/-- The relation is expressed by a formula in the set model `M`. -/
def ExpressedIn (M : ZFSet.{u}) {n : ℕ} (R : VRel.{u} n) : Prop :=
  ∃ φ : SetFormula (Option (Fin n)), ∀ (y : ↥M) (a : Fin n → ↥M),
    φ.Realize (assign y a) ↔ R y.1 fun i => (a i).1

/-- A relation together with its arity. -/
abbrev AnyVRel := Σ n : ℕ, VRel.{u} n

/-- The relation is definable over the universe. -/
def VRel.Definable {n : ℕ} (R : VRel.{u} n) : Prop :=
  VDef fun v : Option (Fin n) → ZFSet.{u} => R (v none) fun i => v (some i)

/-- Lévy reflection for a finite list of definable relations. This replaces the choice of
a stage `V_ζ` with `ζ ∈ C^(n)` in Section 2 of Aguilera–Bagaria–Lücke. -/
theorem exists_reflecting_stage (Rs : List AnyVRel.{u}) (hRs : ∀ R ∈ Rs, R.2.Definable)
    (α : Ordinal.{u}) :
    ∃ ζ : Ordinal.{u}, α < ζ ∧ IsLimitOrd ζ ∧ ∀ R ∈ Rs, ExpressedIn (V ζ) R.2 := by
  let F : ∀ R : AnyVRel.{u}, ReflFormula := fun R =>
    ⟨R.1, 0, open Classical in if h : ∃ φ : SetFormula (Option (Fin R.1)),
      ∀ a, φ.Realize (univElem ∘ a) ↔ R.2 (a none) fun i => a (some i) then h.choose else ⊥⟩
  obtain ⟨ζ, hζ, hl, hr⟩ := hierarchy_reflection V_isHierarchy.{u} (Rs.map F) α
  refine ⟨ζ, hζ, hl, fun R hR => ?_⟩
  have h : ∃ φ : SetFormula (Option (Fin R.1)),
      ∀ a, φ.Realize (univElem ∘ a) ↔ R.2 (a none) fun i => a (some i) := (hRs R hR).formula
  have hF : F R = ⟨R.1, 0, h.choose⟩ := by simp only [F, dite_eq_left h]
  have := hr ⟨R.1, 0, h.choose⟩ (List.mem_map.2 ⟨R, hR, hF⟩)
  refine ⟨h.choose, fun y a => ?_⟩
  have e1 : V_isHierarchy.incl ζ ∘ assign y a = univElem ∘ assign y.1 fun i => (a i).1 := by
    funext i; cases i <;> rfl
  have t := this (assign y a) default
  rw [e1] at t
  rw [Subsingleton.elim (V_isHierarchy.incl ζ ∘ (default : Fin 0 → ↥(V ζ : ZFSet.{u}))) default]
    at t
  exact t.symm.trans (h.choose_spec _)

/-! ## Embeddings from substructures -/

/-- The image of a set under an embedding, extended by the identity outside the domain. -/
noncomputable def embApp {X M : ZFSet.{u}} (j : ElemEmbedding X M) (x : ZFSet.{u}) : ZFSet.{u} :=
  open Classical in if h : x ∈ X then (j ⟨x, h⟩).1 else x

theorem embApp_of_mem {X M x : ZFSet.{u}} (j : ElemEmbedding X M) (h : x ∈ X) :
    embApp j x = (j ⟨x, h⟩).1 := dite_eq_left h

/-- An elementary embedding of an elementary substructure `X` of `M` into `M`. -/
structure SubEmb (X M : ZFSet.{u}) where
  sub : IsElementarySubstructure X M
  emb : ElemEmbedding X M

namespace SubEmb
variable {X M : ZFSet.{u}} (J : SubEmb X M)

/-- The action of the embedding on sets. -/
noncomputable def ap (x : ZFSet.{u}) : ZFSet.{u} := embApp J.emb x

theorem ap_eq {x : ZFSet.{u}} (h : x ∈ X) : J.ap x = (J.emb ⟨x, h⟩).1 := embApp_of_mem _ h

theorem subset (J : SubEmb X M) {x : ZFSet.{u}} (h : x ∈ X) : x ∈ M :=
  let ⟨h', _⟩ := J.sub; h' h

theorem ap_mem {x : ZFSet.{u}} (h : x ∈ X) : J.ap x ∈ M := by
  rw [J.ap_eq h]; exact (J.emb _).2

theorem mem_iff {x y : ZFSet.{u}} (hx : x ∈ X) (hy : y ∈ X) : J.ap x ∈ J.ap y ↔ x ∈ y := by
  rw [J.ap_eq hx, J.ap_eq hy]; exact J.emb.map_mem _ _

theorem ap_inj {x y : ZFSet.{u}} (hx : x ∈ X) (hy : y ∈ X) (h : J.ap x = J.ap y) : x = y := by
  rw [J.ap_eq hx, J.ap_eq hy] at h
  exact congrArg Subtype.val (J.emb.injective (Subtype.ext h))

theorem map_formula {α : Type*} (φ : SetFormula α) (a : α → ↥X) :
    φ.Realize (J.emb ∘ a) ↔ φ.Realize (J.sub.inclusion ∘ a) :=
  (J.emb.map_formula φ a).trans (J.sub.inclusion.map_formula φ a).symm

variable {n : ℕ} {R : VRel.{u} n}

/-- Relations expressed in `M` are preserved and reflected on `X`. -/
theorem map_rel (hR : ExpressedIn M R) {y : ZFSet.{u}} (hy : y ∈ X) {a : Fin n → ZFSet.{u}}
    (ha : ∀ i, a i ∈ X) : R (J.ap y) (fun i => J.ap (a i)) ↔ R y a := by
  obtain ⟨φ, hφ⟩ := hR
  let b : Fin n → ↥X := fun i => ⟨a i, ha i⟩
  have e : ∀ g : ↥X → ↥M, g ∘ assign ⟨y, hy⟩ b = assign (g ⟨y, hy⟩) (g ∘ b) := fun g => by
    funext i; cases i <;> rfl
  have := J.map_formula φ (assign ⟨y, hy⟩ b)
  rw [e, e, hφ, hφ] at this
  simp only [J.ap_eq hy, J.ap_eq (ha _)]
  exact this

/-- A formula asserting that a relation expressed in `M` has a witness. -/
theorem _root_.ImOdLc.ExpressedIn.ex_formula {M : ZFSet.{u}} {n : ℕ} {R : VRel.{u} n}
    (hR : ExpressedIn M R) : ∃ ψ : SetFormula (Fin n), ∀ c : Fin n → ↥M,
      ψ.Realize c ↔ ∃ q ∈ M, R q fun i => (c i).1 := by
  obtain ⟨φ, hφ⟩ := hR
  refine ⟨Formula.iExs Unit (φ.relabel (assign (Sum.inr ()) Sum.inl)), fun c => ?_⟩
  simp only [Formula.realize_iExs, Formula.realize_relabel]
  have e : ∀ w : Unit → ↥M, Sum.elim c w ∘ assign (Sum.inr ()) Sum.inl = assign (w ()) c :=
    fun w => by funext i; cases i <;> rfl
  simp only [e, hφ]
  exact ⟨fun ⟨w, hw⟩ => ⟨_, (w ()).2, hw⟩, fun ⟨q, hq, h⟩ => ⟨fun _ => ⟨q, hq⟩, h⟩⟩

/-- Witnesses for a relation expressed in `M`, with parameters in `X`, can be found in `X`. -/
theorem witness (J : SubEmb X M) (hR : ExpressedIn M R) {a : Fin n → ZFSet.{u}}
    (ha : ∀ i, a i ∈ X) (h : ∃ y ∈ M, R y a) : ∃ y ∈ X, R y a := by
  obtain ⟨φ, hφ⟩ := hR
  obtain ⟨y, hy, h⟩ := h
  let b : Fin n → ↥X := fun i => ⟨a i, ha i⟩
  let ψ' : SetFormula (Fin n) := Formula.iExs Unit (φ.relabel (assign (Sum.inr ()) Sum.inl))
  have e : ∀ {N : Type (u + 1)} (c : Fin n → N) (w : Unit → N),
      Sum.elim c w ∘ assign (Sum.inr ()) Sum.inl = assign (w ()) c :=
    fun c w => by funext i; cases i <;> rfl
  have h₀ : ψ'.Realize (J.sub.inclusion ∘ b) := by
    simp only [ψ', Formula.realize_iExs, Formula.realize_relabel, e]
    exact ⟨fun _ => ⟨y, hy⟩, (hφ _ _).2 h⟩
  have h₁ : ψ'.Realize b := (ElemEmbedding.map_satisfies J.sub.inclusion ψ' b).1 h₀
  simp only [ψ', Formula.realize_iExs, Formula.realize_relabel, e] at h₁
  obtain ⟨w, hw⟩ := h₁
  have h₂ : φ.Realize (J.sub.inclusion ∘ assign (w ()) b) :=
    (ElemEmbedding.map_satisfies J.sub.inclusion φ _).2 hw
  rw [show J.sub.inclusion ∘ assign (w ()) b =
    assign (J.sub.inclusion (w ())) (J.sub.inclusion ∘ b) by funext i; cases i <;> rfl] at h₂
  exact ⟨(w ()).1, (w ()).2, (hφ _ (J.sub.inclusion ∘ b)).1 h₂⟩

/-- If the images of the parameters have a witness, so do the parameters, inside `X`. -/
theorem witness_map (hR : ExpressedIn M R) {a : Fin n → ZFSet.{u}} (ha : ∀ i, a i ∈ X)
    (h : ∃ y ∈ M, R y fun i => J.ap (a i)) : ∃ y ∈ X, R y a := by
  obtain ⟨ψ, hψ⟩ := hR.ex_formula
  let b : Fin n → ↥X := fun i => ⟨a i, ha i⟩
  refine J.witness hR ha ((hψ (J.sub.inclusion ∘ b)).1 ((J.map_formula ψ b).1 ((hψ _).2 ?_)))
  have e : (fun i => J.ap (a i)) = fun i => ((J.emb ∘ b) i).1 := funext fun i => J.ap_eq (ha i)
  rwa [e] at h

theorem map_ex (hR : ExpressedIn M R) {a : Fin n → ZFSet.{u}} (ha : ∀ i, a i ∈ X) :
    (∃ y ∈ M, R y fun i => J.ap (a i)) ↔ ∃ y ∈ M, R y a := by
  obtain ⟨ψ, hψ⟩ := hR.ex_formula
  let b : Fin n → ↥X := fun i => ⟨a i, ha i⟩
  have := J.map_formula ψ b
  rw [hψ, hψ] at this
  have e : (fun i => J.ap (a i)) = fun i => ((J.emb ∘ b) i).1 := funext fun i => J.ap_eq (ha i)
  rw [e]; exact this

/-- The same transfer with parameters fixed by the embedding. -/
theorem witness_fixed (hR : ExpressedIn M R) {a : Fin n → ZFSet.{u}} (ha : ∀ i, a i ∈ X)
    (hfix : ∀ i, J.ap (a i) = a i) (h : ∃ y ∈ M, R y a) :
    ∃ y ∈ X, R y a ∧ R (J.ap y) a := by
  obtain ⟨y, hy, h⟩ := J.witness hR ha h
  refine ⟨y, hy, h, ?_⟩
  have := (J.map_rel hR hy ha).2 h
  rwa [show (fun i => J.ap (a i)) = a from funext hfix] at this

/-- A set uniquely defined in `M` from fixed parameters lies in `X` and is fixed. -/
theorem fix_unique (hR : ExpressedIn M R) {a : Fin n → ZFSet.{u}} (ha : ∀ i, a i ∈ X)
    (hfix : ∀ i, J.ap (a i) = a i) {c : ZFSet.{u}} (hc : c ∈ M)
    (hu : ∀ y ∈ M, R y a ↔ y = c) : c ∈ X ∧ J.ap c = c := by
  obtain ⟨y, hy, h1, h2⟩ := J.witness_fixed hR ha hfix ⟨c, hc, (hu c hc).2 rfl⟩
  obtain rfl := (hu y (J.subset hy)).1 h1
  exact ⟨hy, (hu _ (J.ap_mem hy)).1 h2⟩

end SubEmb

theorem ExpressedIn.congr {M : ZFSet.{u}} {n : ℕ} {R S : VRel.{u} n} (h : ExpressedIn M R)
    (e : ∀ y a, R y a ↔ S y a) : ExpressedIn M S :=
  let ⟨φ, hφ⟩ := h; ⟨φ, fun y a => (hφ y a).trans (e _ _)⟩

/-- Being an ordinal, as a relation. -/
def ordRel : VRel.{u} 0 := fun y _ => y.IsOrdinal

theorem ordRel_def : VRel.Definable.{u} ordRel := UniformDef.ordinal none

end ImOdLc
