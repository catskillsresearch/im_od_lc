module

public import ImOdLc.LargeCardinals
public import ImOdLc.Mostowski
public import Mathlib.ModelTheory.Ultraproducts

/-!
# Set-sized ultrapowers

The ultrapower of a set by an ultrafilter, Łoś's theorem, and the transitive collapse of
the ultrapower by a countably complete ultrafilter. A measurable cardinal gives an
elementary embedding of V_θ with critical point κ.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Filter Cardinal

namespace ImOdLc

/-- The ultrapower M^ι / U, as Mathlib's filter product. -/
abbrev Ultrapower (M : ZFSet.{u}) {ι : Type u} (U : Ultrafilter ι) : Type (u + 1) :=
  (U : Filter ι).Product (fun _ => M)

namespace Ultrapower

variable {M : ZFSet.{u}} {ι : Type u} {U : Ultrafilter ι}

instance small_ultrapower : Small.{u} (Ultrapower M U) :=
  inferInstanceAs (Small.{u} (Quotient ((U : Filter ι).productSetoid (fun _ => M))))

/-- The equivalence class of a function ι → M. -/
def mk (f : ι → M) : Ultrapower M U :=
  (f : (U : Filter ι).Product (fun _ => M))

/-- A representative of an ultrapower class. -/
noncomputable def rep (x : Ultrapower M U) : ι → M :=
  Quotient.out (s := (U : Filter ι).productSetoid (fun _ => M)) x

@[simp]
theorem mk_rep (x : Ultrapower M U) : mk (U := U) (rep x) = x :=
  Quotient.out_eq' x

theorem inductionOn {p : Ultrapower M U → Prop} (x : Ultrapower M U)
    (h : ∀ f : ι → M, p (mk f)) : p x := by
  rw [← mk_rep x]
  exact h _

@[simp]
theorem mk_eq_mk {f g : ι → M} :
    mk (U := U) f = mk g ↔ {ξ | f ξ = g ξ} ∈ U :=
  Quotient.eq''

/-- Induced membership on the ultrapower. -/
def Mem (x y : Ultrapower M U) : Prop :=
  Structure.RelMap (L := setLanguage) MemSymbol.mem ![x, y]

@[simp]
theorem mem_mk {f g : ι → M} :
    Mem (mk (U := U) f) (mk g) ↔ {ξ | (f ξ).1 ∈ (g ξ).1} ∈ U := by
  have h := Language.relMap_quotient_mk' (L := setLanguage)
    ((U : Filter ι).productSetoid (fun _ => M)) (n := 2) MemSymbol.mem ![f, g]
  have hv : (fun i => (⟦(![f, g] i)⟧ :
      Quotient ((U : Filter ι).productSetoid (fun _ => M)))) =
      (![mk (U := U) f, mk g] : Fin 2 → Ultrapower M U) := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  rw [hv] at h
  exact h

/-- Łoś's theorem for formulas of set theory. -/
theorem los [Nonempty M] {α : Type v} (φ : SetFormula α) (f : α → ι → M) :
    φ.Realize (fun i => mk (U := U) (f i)) ↔
      {ξ | Satisfies M φ (fun i => f i ξ)} ∈ U :=
  Ultraproduct.realize_formula_cast φ f

/-- The class of the constant function with value x. -/
def const (x : M) : Ultrapower M U :=
  mk (fun _ => x)

@[simp]
theorem const_inj {x y : M} : const (U := U) x = const y ↔ x = y := by
  constructor
  · intro h
    obtain ⟨ξ, hξ⟩ := Ultrafilter.nonempty_of_mem (mk_eq_mk.1 h)
    exact hξ
  · rintro rfl
    rfl

@[simp]
theorem mem_const {x y : M} : Mem (const (U := U) x) (const y) ↔ x.1 ∈ y.1 := by
  rw [const, const, mem_mk]
  constructor
  · intro h
    obtain ⟨ξ, hξ⟩ := Ultrafilter.nonempty_of_mem h
    exact hξ
  · intro h
    exact Filter.univ_mem' (fun _ => h)

theorem realize_const [Nonempty M] {α : Type v} (φ : SetFormula α) (a : α → M) :
    φ.Realize (fun i => const (U := U) (a i)) ↔ Satisfies M φ a := by
  change φ.Realize (fun i => mk (U := U) (fun _ => a i)) ↔ _
  rw [los]
  constructor
  · intro h
    obtain ⟨ξ, hξ⟩ := Ultrafilter.nonempty_of_mem h
    exact hξ
  · intro h
    exact Filter.univ_mem' (fun _ => h)

/-- The constant embedding into the ultrapower. -/
def constEmbedding [Nonempty M] : setLanguage.ElementaryEmbedding M (Ultrapower M U) where
  toFun := const
  map_formula' := fun _ φ a => realize_const φ a

/-- The ultrapower of a transitive set is extensional. -/
theorem extensional (hM : M.IsTransitive) :
    IsExtensional (Mem : Ultrapower M U → Ultrapower M U → Prop) := by
  classical
  intro x y
  induction x using inductionOn with
  | h f =>
    induction y using inductionOn with
    | h g =>
      intro h
      by_contra hne
      -- Choose a distinguishing element wherever f and g differ.
      have hdiff : {ξ | f ξ ≠ g ξ} ∈ U := by
        have : {ξ | f ξ = g ξ} ∉ U := fun he => hne (mk_eq_mk.2 he)
        exact Ultrafilter.compl_mem_iff_notMem.2 this
      have hex : ∀ ξ, f ξ ≠ g ξ → ∃ z : M,
          (z.1 ∈ (f ξ).1 ∧ z.1 ∉ (g ξ).1) ∨ (z.1 ∈ (g ξ).1 ∧ z.1 ∉ (f ξ).1) := by
        intro ξ hξ
        have hne' : (f ξ).1 ≠ (g ξ).1 := fun e => hξ (Subtype.ext e)
        by_contra hall
        push Not at hall
        apply hne'
        ext z
        constructor
        · intro hz
          exact (hall ⟨z, hM _ (f ξ).2 hz⟩).1 hz
        · intro hz
          exact (hall ⟨z, hM _ (g ξ).2 hz⟩).2 hz
      let d : ι → M := fun ξ => if hξ : f ξ ≠ g ξ then Classical.choose (hex ξ hξ) else f ξ
      have hd : ∀ ξ, f ξ ≠ g ξ →
          ((d ξ).1 ∈ (f ξ).1 ∧ (d ξ).1 ∉ (g ξ).1) ∨
          ((d ξ).1 ∈ (g ξ).1 ∧ (d ξ).1 ∉ (f ξ).1) := by
        intro ξ hξ
        simpa [d, hξ] using Classical.choose_spec (hex ξ hξ)
      have hmem := h (mk d)
      rw [mem_mk, mem_mk] at hmem
      by_cases hf : {ξ | (d ξ).1 ∈ (f ξ).1} ∈ U
      · have hg := hmem.1 hf
        obtain ⟨ξ, ⟨h1, h2⟩, h3⟩ :=
          Ultrafilter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem hf hg) hdiff)
        rcases hd ξ h3 with h' | h'
        · exact h'.2 h2
        · exact h'.2 h1
      · have hg : {ξ | (d ξ).1 ∈ (g ξ).1} ∉ U := fun hg => hf (hmem.2 hg)
        have hf' := Ultrafilter.compl_mem_iff_notMem.2 hf
        have hg' := Ultrafilter.compl_mem_iff_notMem.2 hg
        obtain ⟨ξ, ⟨h1, h2⟩, h3⟩ :=
          Ultrafilter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem hf' hg') hdiff)
        rcases hd ξ h3 with h' | h'
        · exact h1 h'.1
        · exact h2 h'.1

/-- The ultrapower by an ω₁-complete ultrafilter is well-founded. -/
theorem wellFounded (hU : IsCompleteFilter ℵ₁ (U : Filter ι)) :
    WellFounded (Mem : Ultrapower M U → Ultrapower M U → Prop) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨s, hs⟩ => ?_⟩
  have hι : #(ULift.{u} ℕ) < ℵ₁ := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact Cardinal.aleph0_lt_aleph_one
  have hi : (⋂ n : ULift.{u} ℕ,
      {ξ | (rep (s (n.down + 1)) ξ).1 ∈ (rep (s n.down) ξ).1}) ∈ U := by
    apply ultrafilter_iInter_mem hU hι
    intro n
    apply mem_mk.1
    simpa using hs n.down
  obtain ⟨ξ, hξ⟩ := Ultrafilter.nonempty_of_mem hi
  have hdesc : ∀ n : ℕ, (rep (s (n + 1)) ξ).1 ∈ (rep (s n) ξ).1 :=
    fun n => Set.mem_iInter.1 hξ ⟨n⟩
  have hwf := (wellFounded_iff_isEmpty_descending_chain
    (r := (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop))).1 ZFSet.mem_wf
  exact hwf.false ⟨fun n => (rep (s n) ξ).1, hdesc⟩


/-! ## Isomorphisms of membership structures -/

/-- A surjective map preserving and reflecting membership preserves every first-order formula. -/
theorem term_realize_comp {A B : Type*} (e : A → B)
    [setLanguage.Structure A] [setLanguage.Structure B] {β : Type*}
    (t : setLanguage.Term β) (w : β → A) :
    t.realize (e ∘ w) = e (t.realize w) := by
  cases t with
  | var k => rfl
  | func f ts => exact Empty.elim f

theorem realize_of_iso {A B : Type*} [setLanguage.Structure A] [setLanguage.Structure B]
    (e : A → B) (hinj : Function.Injective e) (hsurj : Function.Surjective e)
    (hmem : ∀ a b : A,
      Structure.RelMap (L := setLanguage) MemSymbol.mem ![e a, e b] ↔
      Structure.RelMap (L := setLanguage) MemSymbol.mem ![a, b])
    {α : Type*} {n : ℕ} (φ : setLanguage.BoundedFormula α n)
    (v : α → A) (xs : Fin n → A) :
    φ.Realize (e ∘ v) (e ∘ xs) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [BoundedFormula.Realize]
    have hc : Sum.elim (e ∘ v) (e ∘ xs) = e ∘ Sum.elim v xs := by
      funext i; cases i <;> rfl
    rw [hc, term_realize_comp, term_realize_comp]
    exact hinj.eq_iff
  | rel R ts =>
    cases R
    simp only [BoundedFormula.Realize]
    have hc : Sum.elim (e ∘ v) (e ∘ xs) = e ∘ Sum.elim v xs := by
      funext i; cases i <;> rfl
    rw [hc]
    have h1 : (fun i => (ts i).realize (e ∘ Sum.elim v xs)) =
        ![e ((ts 0).realize (Sum.elim v xs)), e ((ts 1).realize (Sum.elim v xs))] := by
      funext i
      rw [term_realize_comp]
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    have h2 : (fun i => (ts i).realize (Sum.elim v xs)) =
        ![(ts 0).realize (Sum.elim v xs), (ts 1).realize (Sum.elim v xs)] := by
      funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    rw [h1, h2]
    exact hmem _ _
  | imp φ ψ ihφ ihψ =>
    exact imp_congr (ihφ xs) (ihψ xs)
  | all φ ih =>
    simp only [BoundedFormula.Realize]
    have hs : ∀ a, (Fin.snoc (e ∘ xs) (e a) : _ → B) = e ∘ Fin.snoc xs a := by
      intro a
      exact (Fin.comp_snoc e xs a).symm
    constructor
    · intro h a
      apply (ih _).1
      rw [← hs]
      exact h _
    · intro h b
      obtain ⟨a, rfl⟩ := hsurj b
      rw [hs]
      exact (ih _).2 (h a)

/-! ## Transitive collapse -/

/-- The Mostowski collapse of the ultrapower. -/
noncomputable def collapse (hU : IsCompleteFilter ℵ₁ (U : Filter ι)) :
    Ultrapower M U → ZFSet.{u} :=
  mostowski (wellFounded (M := M) hU)

/-- The transitive set obtained by collapsing the ultrapower. -/
noncomputable def collapsed (hU : IsCompleteFilter ℵ₁ (U : Filter ι)) : ZFSet.{u} :=
  mostowskiImage (wellFounded (M := M) hU)

variable (hU : IsCompleteFilter ℵ₁ (U : Filter ι))

theorem collapsed_transitive : (collapsed (M := M) hU).IsTransitive :=
  mostowskiImage_transitive _

theorem mem_collapsed {x : Ultrapower M U} {z : ZFSet.{u}} :
    z ∈ collapse hU x ↔ ∃ y, Mem y x ∧ collapse hU y = z :=
  mem_mostowski _

theorem collapse_mem_collapsed (x : Ultrapower M U) : collapse hU x ∈ collapsed (M := M) hU :=
  (mem_mostowskiImage _).2 ⟨x, rfl⟩

theorem collapse_mem_iff (hM : M.IsTransitive) {x y : Ultrapower M U} :
    collapse hU x ∈ collapse hU y ↔ Mem x y :=
  mostowski_mem_iff _ (extensional hM)

theorem collapse_injective (hM : M.IsTransitive) :
    Function.Injective (collapse (M := M) hU) :=
  mostowski_injective _ (extensional hM)

/-- The collapse as a map into its image. -/
noncomputable def collapseTo (x : Ultrapower M U) : collapsed (M := M) hU :=
  ⟨collapse hU x, collapse_mem_collapsed hU x⟩

/-- The elementary embedding of a transitive set into the transitive collapse of its ultrapower. -/
noncomputable def embedding (hM : M.IsTransitive) [Nonempty M] :
    ElemEmbedding M (collapsed (M := M) hU) where
  toFun := fun x => collapseTo hU (const x)
  map_formula' := by
    intro n φ a
    have hsurj : Function.Surjective (collapseTo (M := M) hU) := by
      rintro ⟨z, hz⟩
      obtain ⟨x, rfl⟩ := (mem_mostowskiImage _).1 hz
      exact ⟨x, rfl⟩
    have hinj : Function.Injective (collapseTo (M := M) hU) := by
      intro x y h
      exact collapse_injective hU hM (congrArg Subtype.val h)
    have hiso := realize_of_iso (A := Ultrapower M U) (B := collapsed (M := M) hU)
      (collapseTo hU) hinj hsurj (fun x y => collapse_mem_iff hU hM) φ
      (fun i => const (a i)) default
    have hd : (collapseTo (M := M) hU ∘ (default : Fin 0 → Ultrapower M U)) =
        (default : Fin 0 → collapsed (M := M) hU) := Subsingleton.elim _ _
    rw [hd] at hiso
    exact hiso.trans (realize_const φ a)

@[simp]
theorem embedding_apply (hM : M.IsTransitive) [Nonempty M] (x : M) :
    (embedding hU hM x).1 = collapse hU (const x) :=
  rfl

/-- The collapse of a function whose values are ordinals is an ordinal. -/
theorem collapse_isOrdinal (hM : M.IsTransitive) (f : ι → M)
    (hf : ∀ ξ, (f ξ).1.IsOrdinal) : (collapse hU (mk f)).IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  constructor
  · intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := (mem_collapsed hU).1 ha
    obtain ⟨y, hy, rfl⟩ := (mem_collapsed hU).1 hb
    rw [← mk_rep x] at *
    rw [← mk_rep y] at *
    rw [collapse_mem_iff hU hM, mem_mk]
    rw [mem_mk] at hx hy
    refine Filter.mem_of_superset (Filter.inter_mem hx hy) ?_
    rintro ξ ⟨h1, h2⟩
    exact (hf ξ).isTransitive _ h1 h2
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := (mem_collapsed hU).1 ha
    intro b hb c hc
    obtain ⟨y, hy, rfl⟩ := (mem_collapsed hU).1 hb
    obtain ⟨z, hz, rfl⟩ := (mem_collapsed hU).1 hc
    rw [← mk_rep x] at *
    rw [← mk_rep y] at *
    rw [← mk_rep z] at *
    rw [collapse_mem_iff hU hM, mem_mk]
    rw [mem_mk] at hx hy hz
    refine Filter.mem_of_superset (Filter.inter_mem hx (Filter.inter_mem hy hz)) ?_
    rintro ξ ⟨h1, h2, h3⟩
    exact ((hf ξ).mem h1).isTransitive _ h2 h3


end Ultrapower

/-- A κ-complete filter for uncountable κ is ω₁-complete. -/
theorem complete_aleph_one {ι : Type u} {κ : Cardinal.{u}} {U : Ultrafilter ι}
    (hκ : ℵ₀ < κ) (hU : IsCompleteFilter κ (U : Filter ι)) :
    IsCompleteFilter ℵ₁ (U : Filter ι) :=
  by
  have := hU
  exact CardinalInterFilter.of_cardinalInterFilter_of_le _ (Cardinal.aleph_one_le_iff.2 hκ)

namespace Ultrapower

section CriticalPoint

variable {κ : Cardinal.{u}} {U : Ultrafilter (CardinalType κ)} {M : ZFSet.{u}}

/-- An ordinal of M, viewed as an element of M. -/
noncomputable def ordinalElem (hM : M.IsTransitive) (hκM : κ.ord.toZFSet ∈ M)
    {α : Ordinal.{u}} (hα : α ≤ κ.ord) : M :=
  ⟨α.toZFSet, by
    rcases hα.eq_or_lt with rfl | hlt
    · exact hκM
    · exact hM _ hκM ((toZFSet_mem_iff _ _).2 hlt)⟩

/-- Every predecessor in the ultrapower of a constant ordinal below κ is itself constant. -/
theorem predecessor_constant
    (hU : IsCompleteFilter κ (U : Filter (CardinalType κ)))
    {α : Ordinal.{u}} (hα : α < κ.ord) (a : M) (ha : a.1 = α.toZFSet)
    (f : CardinalType κ → M) (hf : Mem (mk (U := U) f) (const a)) :
    ∃ β < α, ∃ b : M, b.1 = β.toZFSet ∧ mk (U := U) f = const b := by
  classical
  by_contra hnone
  push Not at hnone
  have hsmall : #(α.ToType) < κ := by
    rw [Cardinal.mk_toType]
    exact Cardinal.lt_ord.1 hα
  have hall : ∀ β : α.ToType,
      ({ξ | (f ξ).1 = ((β : Ordinal.{u})).toZFSet} : Set (CardinalType κ))ᶜ ∈ U := by
    intro β
    apply Ultrafilter.compl_mem_iff_notMem.2
    intro hmem
    obtain ⟨ξ, hξ⟩ := Ultrafilter.nonempty_of_mem hmem
    let b : M := f ξ
    have hb : b.1 = ((β : Ordinal.{u})).toZFSet := hξ
    have heq : mk (U := U) f = const b := by
      apply mk_eq_mk.2
      refine Filter.mem_of_superset hmem ?_
      intro η hη
      exact Subtype.ext (hη.trans hb.symm)
    exact hnone (β : Ordinal.{u}) β.toOrd.2 b hb heq
  have hi := ultrafilter_iInter_mem hU hsmall _ hall
  have hf' : {ξ | (f ξ).1 ∈ a.1} ∈ U := mem_mk.1 hf
  obtain ⟨ξ, h1, h2⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hi hf')
  change (f ξ).1 ∈ a.1 at h2
  rw [ha] at h2
  obtain ⟨β, hβ, he⟩ := Ordinal.mem_toZFSet_iff.1 h2
  let t : α.ToType := Ordinal.ToType.mk ⟨β, hβ⟩
  have ht : (t : Ordinal.{u}) = β := by
    change ((Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨β, hβ⟩)) : Set.Iio α).1 = β
    simp
  apply Set.mem_iInter.1 h1 t
  change (f ξ).1 = ((t : Ordinal.{u})).toZFSet
  rw [ht, he]

/-- The ultrapower embedding fixes every ordinal below κ. -/
theorem collapse_fixed (hκ : IsMeasurable κ)
    (hU : IsCompleteFilter κ (U : Filter (CardinalType κ)))
    (hM : M.IsTransitive) :
    ∀ α : Ordinal.{u}, α < κ.ord → ∀ a : M, a.1 = α.toZFSet →
      collapse (complete_aleph_one hκ.aleph0_lt hU) (const (U := U) a) = α.toZFSet := by
  intro α
  induction α using Ordinal.lt_wf.induction with
  | ind α ih =>
    intro hα a ha
    ext z
    rw [mem_collapsed, Ordinal.mem_toZFSet_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← mk_rep x] at hx ⊢
      obtain ⟨β, hβ, b, hb, he⟩ := predecessor_constant hU hα a ha _ hx
      exact ⟨β, hβ, by rw [he, ih β hβ (hβ.trans hα) b hb]⟩
    · rintro ⟨β, hβ, rfl⟩
      have hbM : β.toZFSet ∈ M := hM _ a.2 (by rw [ha]; exact (toZFSet_mem_iff _ _).2 hβ)
      let b : M := ⟨β.toZFSet, hbM⟩
      refine ⟨const b, mem_const.2 ?_, ih β hβ (hβ.trans hα) b rfl⟩
      change β.toZFSet ∈ a.1
      rw [ha]
      exact (toZFSet_mem_iff _ _).2 hβ

/-- The diagonal function ξ ↦ ξ, as a function into M. -/
noncomputable def diagonal (hM : M.IsTransitive) (hκM : κ.ord.toZFSet ∈ M) :
    CardinalType κ → M :=
  fun ξ => ordinalElem hM hκM ξ.toOrd.2.le

theorem diagonal_val (hM : M.IsTransitive) (hκM : κ.ord.toZFSet ∈ M) (ξ : CardinalType κ) :
    (diagonal hM hκM ξ).1 = ((ξ : Ordinal.{u})).toZFSet :=
  rfl

/-- The image of κ under the ultrapower embedding is an ordinal strictly greater than κ. -/
theorem collapse_moves (hκ : IsMeasurable κ) (hn : IsNonprincipal U)
    (hU : IsCompleteFilter κ (U : Filter (CardinalType κ)))
    (hM : M.IsTransitive) (hκM : κ.ord.toZFSet ∈ M) :
    ∃ γ : Ordinal.{u},
      collapse (complete_aleph_one hκ.aleph0_lt hU)
        (const (U := U) ⟨κ.ord.toZFSet, hκM⟩) = γ.toZFSet ∧ κ.ord < γ := by
  let hc := complete_aleph_one hκ.aleph0_lt hU
  let k : M := ⟨κ.ord.toZFSet, hκM⟩
  let d : Ultrapower M U := mk (diagonal hM hκM)
  have hdord : (collapse hc d).IsOrdinal :=
    collapse_isOrdinal hc hM _ (fun ξ => ZFSet.isOrdinal_toZFSet _)
  have hkord : (collapse hc (const (U := U) k)).IsOrdinal :=
    collapse_isOrdinal hc hM _ (fun _ => ZFSet.isOrdinal_toZFSet _)
  have hdk : collapse hc d ∈ collapse hc (const (U := U) k) := by
    rw [collapse_mem_iff hc hM]
    apply mem_mk.2
    exact Filter.univ_mem' (fun ξ => (toZFSet_mem_iff _ _).2 ξ.toOrd.2)
  have hsub : κ.ord.toZFSet ⊆ collapse hc d := by
    intro z hz
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hz
    let a : M := ordinalElem hM hκM hα.le
    have hfix : collapse hc (const (U := U) a) = α.toZFSet :=
      collapse_fixed hκ hU hM α hα a rfl
    rw [← hfix, collapse_mem_iff hc hM]
    apply mem_mk.2
    by_contra hnotmem
    have hcompl := Ultrafilter.compl_mem_iff_notMem.2 hnotmem
    have hsmall : #({ξ : CardinalType κ | (ξ : Ordinal.{u}) ≤ α}) < κ := by
      have hsucc : α + 1 < κ.ord := hκ.isStronglyInaccessible.isLimitOrd.2 _ hα
      let f : {ξ : CardinalType κ | (ξ : Ordinal.{u}) ≤ α} → (α + 1).ToType :=
        fun ξ => Ordinal.ToType.mk ⟨(ξ.1 : Ordinal.{u}),
          lt_of_le_of_lt ξ.2 (lt_add_one α)⟩
      have hf : Function.Injective f := by
        intro x y hxy
        apply Subtype.ext
        apply (Ordinal.ToType.mk (o := κ.ord)).symm.injective
        apply Subtype.ext
        have := congrArg (fun t : (α + 1).ToType => (t : Ordinal.{u})) hxy
        simpa [f, Ordinal.ToType.toOrd] using this
      have hle := Cardinal.mk_le_of_injective hf
      rw [Cardinal.mk_toType] at hle
      exact hle.trans_lt (Cardinal.lt_ord.1 hsucc)
    have hnot := not_mem_of_card_lt hn hU hsmall
    apply hnot
    refine Filter.mem_of_superset hcompl ?_
    intro ξ hξ
    change ¬ (a.1 ∈ (diagonal hM hκM ξ).1) at hξ
    change ¬ (α.toZFSet ∈ ((ξ : Ordinal.{u})).toZFSet) at hξ
    rw [toZFSet_mem_iff] at hξ
    exact le_of_not_gt hξ
  refine ⟨(collapse hc (const (U := U) k)).rank, hkord.toZFSet_rank_eq.symm, ?_⟩
  rw [← toZFSet_mem_iff, hkord.toZFSet_rank_eq]
  rcases (ZFSet.IsOrdinal.subset_iff_eq_or_mem (ZFSet.isOrdinal_toZFSet _) hdord).1 hsub
    with he | hm
  · rw [he]
    exact hdk
  · exact hkord.isTransitive _ hdk hm

/-- A measurable cardinal is the critical point of the ultrapower embedding of V_θ,
for every θ > κ. -/
theorem exists_ultrapower_embedding (hκ : IsMeasurable κ) {θ : Ordinal.{u}} (hθ : κ.ord < θ) :
    ∃ (U : Ultrafilter (CardinalType κ)) (_ : IsNonprincipal U)
      (hU : IsCompleteFilter κ (U : Filter (CardinalType κ))),
      let N := collapsed (M := V θ) (complete_aleph_one hκ.aleph0_lt hU)
      ∃ j : ElemEmbedding (V θ) N,
        N.IsTransitive ∧
        (∀ x : (V θ : ZFSet.{u}),
          (j x).1 = collapse (complete_aleph_one hκ.aleph0_lt hU) (const (U := U) x)) ∧
        HasCriticalPoint j κ ∧
        (∀ α < κ.ord, ∃ hα : α.toZFSet ∈ V θ,
          (j ⟨α.toZFSet, hα⟩).1 = α.toZFSet) ∧
        ∃ (hκθ : κ.ord.toZFSet ∈ V θ) (γ : Ordinal.{u}),
          (j ⟨κ.ord.toZFSet, hκθ⟩).1 = γ.toZFSet ∧ κ.ord < γ := by
  obtain ⟨U, hn, hU⟩ := hκ.exists_ultrafilter
  refine ⟨U, hn, hU, ?_⟩
  have hκθ : κ.ord.toZFSet ∈ V θ := toZFSet_mem_V_iff.2 hθ
  have : Nonempty (V θ : ZFSet.{u}) := ⟨⟨_, hκθ⟩⟩
  let hc := complete_aleph_one hκ.aleph0_lt hU
  have hM : (V θ : ZFSet.{u}).IsTransitive := ZFSet.isTransitive_vonNeumann θ
  let j := embedding hc hM
  have hfix : ∀ α < κ.ord, ∃ hα : α.toZFSet ∈ V θ,
      (j ⟨α.toZFSet, hα⟩).1 = α.toZFSet := by
    intro α hα
    exact ⟨toZFSet_mem_V_iff.2 (hα.trans hθ), collapse_fixed hκ hU hM α hα _ rfl⟩
  obtain ⟨γ, hγ, hlt⟩ := collapse_moves hκ hn hU hM hκθ
  refine ⟨j, collapsed_transitive hc, fun _ => rfl, ⟨⟨hκθ, ?_⟩, hfix⟩, hfix, hκθ, γ, hγ, hlt⟩
  change collapse hc (const (U := U) ⟨κ.ord.toZFSet, hκθ⟩) ≠ κ.ord.toZFSet
  rw [hγ]
  exact fun e => hlt.ne (Ordinal.toZFSet_injective e).symm

end CriticalPoint

section PowerSet

variable {κ : Cardinal.{u}} {U : Ultrafilter (CardinalType κ)}

/-- The transitive collapse preserves pointwise intersections. -/
theorem collapse_inter {M : ZFSet.{u}} {ι : Type u} {U : Ultrafilter ι}
    (hU : IsCompleteFilter ℵ₁ (U : Filter ι)) (hM : M.IsTransitive)
    (f g h : ι → M) (hh : ∀ ξ, (h ξ).1 = (f ξ).1 ∩ (g ξ).1) :
    collapse hU (mk h) = collapse hU (mk f) ∩ collapse hU (mk g) := by
  ext z
  rw [ZFSet.mem_inter]
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := (mem_collapsed hU).1 hz
    rw [← mk_rep x] at hx ⊢
    rw [mem_mk] at hx
    rw [collapse_mem_iff hU hM, collapse_mem_iff hU hM, mem_mk, mem_mk]
    constructor
    · exact Filter.mem_of_superset hx (fun ξ hξ => (ZFSet.mem_inter.1 (show _ ∈ (f ξ).1 ∩ (g ξ).1 from (hh ξ) ▸ (show _ ∈ (h ξ).1 from hξ))).1)
    · exact Filter.mem_of_superset hx (fun ξ hξ => (ZFSet.mem_inter.1 (show _ ∈ (f ξ).1 ∩ (g ξ).1 from (hh ξ) ▸ (show _ ∈ (h ξ).1 from hξ))).2)
  · rintro ⟨hf, hg⟩
    obtain ⟨x, hx, rfl⟩ := (mem_collapsed hU).1 hf
    have hy := (collapse_mem_iff hU hM).1 hg
    rw [← mk_rep x] at hx hy ⊢
    rw [mem_mk] at hx hy
    rw [collapse_mem_iff hU hM, mem_mk]
    exact Filter.mem_of_superset (Filter.inter_mem hx hy)
      (fun ξ hξ => show _ ∈ (h ξ).1 from (hh ξ).symm ▸ ZFSet.mem_inter.2 hξ)

/-- Every subset of an ordinal α belongs to V_(α + 1). -/
theorem subset_ordinal_mem_V {X : ZFSet.{u}} {α : Ordinal.{u}} (hX : X ⊆ α.toZFSet) :
    X ∈ V (α + 1) := by
  rw [V_add_one, ZFSet.mem_powerset]
  intro z hz
  obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 (hX hz)
  exact toZFSet_mem_V_iff.2 hβ

/-- For θ > κ + 1, the collapsed ultrapower contains every subset of κ. -/
theorem powerset_subset_collapsed (hκ : IsMeasurable κ) (hn : IsNonprincipal U)
    (hU : IsCompleteFilter κ (U : Filter (CardinalType κ)))
    {θ : Ordinal.{u}} (hκθ : κ.ord + 1 < θ) :
    ZFSet.powerset κ.ord.toZFSet ⊆
      collapsed (M := V θ) (complete_aleph_one hκ.aleph0_lt hU) := by
  intro X hX
  have hXk : X ⊆ κ.ord.toZFSet := ZFSet.mem_powerset.1 hX
  have hkθ : κ.ord < θ := (lt_add_one _).trans hκθ
  have hk : κ.ord.toZFSet ∈ (V θ : ZFSet.{u}) := toZFSet_mem_V_iff.2 hkθ
  have hXV : X ∈ (V θ : ZFSet.{u}) := V_mono hκθ.le (subset_ordinal_mem_V hXk)
  let hc := complete_aleph_one hκ.aleph0_lt hU
  have hM : (V θ : ZFSet.{u}).IsTransitive := ZFSet.isTransitive_vonNeumann θ
  let x : (V θ : ZFSet.{u}) := ⟨X, hXV⟩
  let k : (V θ : ZFSet.{u}) := ⟨κ.ord.toZFSet, hk⟩
  obtain ⟨γ, hγ, hlt⟩ := collapse_moves hκ hn hU hM hk
  have hkN : κ.ord.toZFSet ∈ collapsed (M := V θ) hc := by
    apply collapsed_transitive hc (γ.toZFSet)
    · rw [← hγ]
      exact collapse_mem_collapsed hc _
    · exact (toZFSet_mem_iff _ _).2 hlt
  have hxN : collapse hc (const (U := U) x) ∈ collapsed (M := V θ) hc :=
    collapse_mem_collapsed hc _
  -- Use the identity function to cut down j(X); first recover κ itself as an intersection.
  have heq : collapse hc (const (U := U) x) ∩ κ.ord.toZFSet = X := by
    ext z
    rw [ZFSet.mem_inter]
    constructor
    · rintro ⟨hzx, hzk⟩
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hzk
      let a : (V θ : ZFSet.{u}) := ordinalElem hM hk hα.le
      have hfix : collapse hc (const (U := U) a) = α.toZFSet :=
        collapse_fixed hκ hU hM α hα a rfl
      rw [← hfix, collapse_mem_iff hc hM, mem_const] at hzx
      exact hzx
    · intro hz
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.1 (hXk hz)
      let a : (V θ : ZFSet.{u}) := ordinalElem hM hk hα.le
      have hfix : collapse hc (const (U := U) a) = α.toZFSet :=
        collapse_fixed hκ hU hM α hα a rfl
      refine ⟨?_, hXk hz⟩
      rw [← hfix, collapse_mem_iff hc hM, mem_const]
      exact hz
  obtain ⟨y, hy⟩ := (mem_mostowskiImage _).1 hkN
  let f : CardinalType κ → (V θ : ZFSet.{u}) := fun _ => x
  let g := rep y
  let h : CardinalType κ → (V θ : ZFSet.{u}) := fun ξ =>
    ⟨(f ξ).1 ∩ (g ξ).1, V_subset_of_mem (fun _ hz => (ZFSet.mem_inter.1 hz).1) (f ξ).2⟩
  have hi := collapse_inter hc hM f g h (fun _ => rfl)
  have hg : mk (U := U) g = y := mk_rep y
  rw [hg] at hi
  change collapse hc (mk h) = collapse hc (const (U := U) x) ∩ collapse hc y at hi
  change collapse hc y = κ.ord.toZFSet at hy
  rw [hy, heq] at hi
  rw [← hi]
  exact collapse_mem_collapsed hc _

end PowerSet
end Ultrapower
end ImOdLc
