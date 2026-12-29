module

public import ImOdLc.ScottTheorem

/-!
# Absoluteness and condensation

Basic set operations and the computation of L are absolute for stages of L. An elementary
substructure of a stage L_λ computing its own initial stages collapses onto some L_β.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order Cardinal

namespace ImOdLc


theorem toZFSet_mem_Lstage {α β : Ordinal.{u}} : β.toZFSet ∈ (Lstage α : ZFSet.{u}) ↔ β < α :=
  ⟨fun h => toZFSet_mem_V_iff.1 (Lstage_subset_V α h),
    fun h => Lstage_mono (Order.add_one_le_of_lt h) (ordinal_mem_Lstage_succ β)⟩

/-- Predicates absolute between every stage of L and the universe. -/
theorem Lstage_absolute {α : Type} {P : (α → ZFSet.{u}) → Prop}
    (h : UniformDef (TransitiveClasses : ZFClass.{u} → Prop) (fun _ a => P a)) :
    ∃ φ : SetFormula α, ∀ β : Ordinal.{u}, ∀ a : α → ZFSet.{u}, (∀ i, a i ∈ Lstage β) →
      (CSat (asClass (Lstage β)) φ a ↔ P a) ∧ (CSat (Set.univ : ZFClass.{u}) φ a ↔ P a) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun β a ha => ⟨hφ _ (classTransitive_of (Lstage_transitive β)) a ha,
    hφ _ (fun _ _ _ _ => trivial) a (fun _ => trivial)⟩⟩

/-- Basic set-theoretic notions are absolute for every L_β. -/
theorem Lstage_absolute_basic :
    (∃ φ : SetFormula (Fin 1), ∀ β : Ordinal.{u}, ∀ a : Fin 1 → ZFSet.{u},
      (∀ i, a i ∈ Lstage β) →
      (CSat (asClass (Lstage β)) φ a ↔ (a 0).IsOrdinal) ∧
      (CSat (Set.univ : ZFClass.{u}) φ a ↔ (a 0).IsOrdinal)) ∧
    (∃ φ : SetFormula (Fin 3), ∀ β : Ordinal.{u}, ∀ a : Fin 3 → ZFSet.{u},
      (∀ i, a i ∈ Lstage β) →
      (CSat (asClass (Lstage β)) φ a ↔ a 0 = ZFSet.pair (a 1) (a 2)) ∧
      (CSat (Set.univ : ZFClass.{u}) φ a ↔ a 0 = ZFSet.pair (a 1) (a 2))) ∧
    (∃ φ : SetFormula (Fin 2), ∀ β : Ordinal.{u}, ∀ a : Fin 2 → ZFSet.{u},
      (∀ i, a i ∈ Lstage β) →
      (CSat (asClass (Lstage β)) φ a ↔ a 0 = ZFSet.sUnion (a 1)) ∧
      (CSat (Set.univ : ZFClass.{u}) φ a ↔ a 0 = ZFSet.sUnion (a 1))) ∧
    (∃ φ : SetFormula (Fin 2), ∀ β : Ordinal.{u}, ∀ a : Fin 2 → ZFSet.{u},
      (∀ i, a i ∈ Lstage β) →
      (CSat (asClass (Lstage β)) φ a ↔ IsFunctionOn (a 0) (a 1)) ∧
      (CSat (Set.univ : ZFClass.{u}) φ a ↔ IsFunctionOn (a 0) (a 1))) :=
  ⟨Lstage_absolute (UniformDef.ordinal 0), Lstage_absolute (UniformDef.orderedPair 0 1 2),
    Lstage_absolute (by definability), Lstage_absolute (by definability)⟩

/-- The theory used for condensation: every ordinal has a stage of L, every set lies in a
stage, and there is no largest ordinal. -/
def CondensationTheory (D : ZFClass.{u}) : Prop :=
  ComputesL D ∧ (∀ x ∈ D, ConstrCert D x) ∧
    ∀ b ∈ D, b.IsOrdinal → ∃ c ∈ D, c.IsOrdinal ∧ b ∈ c

theorem UniformDef.condensationTheory {𝒞 : ZFClass.{u} → Prop} [TransitiveCollection 𝒞]
    {α : Type} : UniformDef 𝒞 (fun D (_ : α → ZFSet.{u}) => CondensationTheory D) := by
  unfold CondensationTheory; definability

theorem condensationTheory_L : CondensationTheory (L : ZFClass.{u}) := by
  refine ⟨fun b _ hb => ?_, ?_, fun b _ hb => ?_⟩
  · obtain ⟨β, rfl⟩ := exists_ord hb
    exact ⟨_, Lstage_mem_L β, (L_modelsZF.stageComputed ordinal_mem_L β).1.cert⟩
  · rintro x ⟨α, hx⟩
    exact ⟨_, ordinal_mem_L α, _, Lstage_mem_L α,
      (L_modelsZF.stageComputed ordinal_mem_L α).1.cert, hx⟩
  · obtain ⟨β, rfl⟩ := exists_ord hb
    exact ⟨_, ordinal_mem_L (β + 1), ZFSet.isOrdinal_toZFSet _, self_mem_succ β⟩

/-- Arbitrarily high limit stages of L compute their initial stages internally. -/
theorem exists_condensationStage (α : Ordinal.{u}) :
    ∃ lam, α < lam ∧ IsLimitOrd lam ∧ CondensationTheory (asClass (Lstage lam)) := by
  obtain ⟨lam, h1, h2, h3⟩ := (UniformDef.condensationTheory
    (𝒞 := (TransitiveClasses : ZFClass.{u} → Prop)) (α := Fin 0)).reflect_stage L_isHierarchy
    L_classTransitive (fun lam _ => classTransitive_of (Lstage_transitive lam)) (α + 1)
    ⟨_, ordinal_mem_Lstage_succ α⟩
  exact ⟨lam, (lt_add_one α).trans h1, h2, (h3 Fin.elim0 (fun i => i.elim0)).1 condensationTheory_L⟩

/-- In a stage computing its initial stages, the formula for "W = L_b" is absolute. -/
theorem Lstage_absolute_stage : ∃ φ : SetFormula (Fin 2), ∀ lam : Ordinal.{u},
    ComputesL (asClass (Lstage lam)) → ∀ β < lam, ∀ W ∈ (Lstage lam : ZFSet.{u}),
      (CSat (asClass (Lstage lam)) φ ![β.toZFSet, W] ↔ W = Lstage β) ∧
      (CSat (Set.univ : ZFClass.{u}) φ ![β.toZFSet, W] ↔ W = Lstage β) := by
  obtain ⟨φ, hφ⟩ := UniformDef.stageCert (𝒞 := (TransitiveClasses : ZFClass.{u} → Prop))
    (0 : Fin 2) 1
  refine ⟨φ, fun lam hc β hβ W hW => ⟨?_, ?_⟩⟩
  · refine (hφ _ (classTransitive_of (Lstage_transitive lam)) _ (par2 (C := asClass (Lstage lam))
      (toZFSet_mem_Lstage.2 hβ) hW)).trans ⟨StageCert.sound_at, ?_⟩
    rintro rfl
    obtain ⟨W', _, h⟩ := hc _ (toZFSet_mem_Lstage.2 hβ) (ZFSet.isOrdinal_toZFSet β)
    rwa [h.sound_at] at h
  · refine (hφ _ (fun _ _ _ _ => trivial) _ (fun _ => trivial)).trans
      ⟨StageCert.sound_at, fun e => ?_⟩
    change StageCert _ β.toZFSet W
    rw [e]; exact (stageComputed_univ β).cert


/-- A nonempty transitive model of the condensation theory is a stage of L. -/
theorem CondensationTheory.eq_Lstage {N : ZFSet.{u}} (hN : N.IsTransitive)
    (h : CondensationTheory (asClass N)) {y0 : ZFSet.{u}} (hy0 : y0 ∈ N) :
    ∃ β, IsLimitOrd β ∧ N = Lstage β := by
  obtain ⟨h1, h2, h3⟩ := h
  let S : Set Ordinal.{u} := {γ | ¬ γ.toZFSet ∈ N}
  have hS : S.Nonempty := ⟨N.rank, fun hm => lt_irrefl _ (toZFSet_mem_V_iff.1
    ((ZFSet.subset_vonNeumann_self N) hm))⟩
  have hmem : ∀ γ, γ.toZFSet ∈ N ↔ γ < sInf S := by
    intro γ
    refine ⟨fun hm => lt_of_not_ge fun hle => ?_, fun hlt => not_not.1 (notMem_of_lt_csInf' hlt)⟩
    have hs : ¬ (sInf S).toZFSet ∈ N := csInf_mem hS
    rcases hle.lt_or_eq with hlt | e
    · exact hs (hN _ hm ((toZFSet_mem_iff _ _).2 hlt))
    · exact hs (e ▸ hm)
  have cov : ∀ x ∈ N, ∃ γ < sInf S, x ∈ Lstage γ := by
    intro x hx
    obtain ⟨b, hb, W, _, hc, hxW⟩ := h2 x hx
    obtain ⟨γ, rfl, rfl⟩ := hc.sound
    exact ⟨γ, (hmem γ).1 hb, hxW⟩
  have hlim : IsLimitOrd (sInf S) := by
    obtain ⟨γ, hγ, _⟩ := cov y0 hy0
    refine ⟨(lt_of_le_of_lt zero_le hγ).ne', fun δ hδ => ?_⟩
    obtain ⟨c, hc, hco, hdc⟩ := h3 _ ((hmem δ).2 hδ) (ZFSet.isOrdinal_toZFSet δ)
    obtain ⟨ε, rfl⟩ := exists_ord hco
    exact (Order.add_one_le_of_lt ((toZFSet_mem_iff _ _).1 hdc)).trans_lt ((hmem ε).1 hc)
  refine ⟨sInf S, hlim, ZFSet.ext fun x => ?_⟩
  rw [mem_Lstage_limit hlim]
  refine ⟨cov x, ?_⟩
  rintro ⟨γ, hγ, hx⟩
  obtain ⟨W, hW, hc⟩ := h1 _ ((hmem γ).2 hγ) (ZFSet.isOrdinal_toZFSet γ)
  exact hN _ (hc.sound_at ▸ hW) hx

/-- Well-foundedness of membership on a set. -/
theorem setMem_wf (X : ZFSet.{u}) : WellFounded (fun a b : ↥X => a.1 ∈ b.1) :=
  InvImage.wf Subtype.val ZFSet.mem_wf

/-- The transitive collapse of a set. -/
noncomputable def collapseOf (X : ZFSet.{u}) : ZFSet.{u} := mostowskiImage (setMem_wf X)

theorem IsElementarySubstructure.extensional {X M : ZFSet.{u}}
    (h : IsElementarySubstructure X M) (hM : M.IsTransitive) :
    IsExtensional (fun a b : ↥X => a.1 ∈ b.1) := by
  intro x y hxy
  have d : UniformDef (fun _ : ZFClass.{u} => True) (α := Fin 2) (fun D a =>
      (∀ z ∈ D, z ∈ a 0 ↔ z ∈ a 1) → a 0 = a 1) := by definability
  obtain ⟨φ, hφ⟩ := d
  let j := h.inclusion
  have hm : CSat (asClass M) φ (fun i => (j (![x, y] i)).1) := by
    refine (hφ _ trivial _ (fun i => (j _).2)).2 fun g => ZFSet.ext fun z => ?_
    exact ⟨fun hz => (g z (hM _ (j x).2 (show z ∈ (j (![x, y] 0)).1 from hz))).1 hz,
      fun hz => (g z (hM _ (j y).2 (show z ∈ (j (![x, y] 1)).1 from hz))).2 hz⟩
  rw [csat_asClass] at hm
  have hx := (hφ _ trivial _ (fun i => ((![x, y] : Fin 2 → ↥X) i).2)).1
    ((csat_asClass φ ![x, y]).2 ((j.map_formula φ _).1 hm))
  exact Subtype.ext (hx fun z hz => hxy ⟨z, hz⟩)

/-- The collapse map of an elementary substructure, inverted, is an elementary embedding. -/
theorem exists_collapse_embedding {X M : ZFSet.{u}} (h : IsElementarySubstructure X M)
    (hM : M.IsTransitive) : Nonempty (ElemEmbedding (collapseOf X) M) := by
  have he := h.extensional hM
  let wf := setMem_wf X
  let e : ↥X → ↥(collapseOf X) := fun x => ⟨mostowski wf x, (mem_mostowskiImage wf).2 ⟨x, rfl⟩⟩
  have hi : Function.Injective e := fun x y e' => mostowski_injective wf he (congrArg Subtype.val e')
  have hs : Function.Surjective e := fun ⟨_, hz⟩ => by
    obtain ⟨x, rfl⟩ := (mem_mostowskiImage wf).1 hz; exact ⟨x, rfl⟩
  let E := Equiv.ofBijective e ⟨hi, hs⟩
  refine ⟨{ toFun := fun z => h.inclusion (E.symm z), map_formula' := ?_ }⟩
  intro n φ a
  obtain ⟨a, rfl⟩ : ∃ b, e ∘ b = a := ⟨E.symm ∘ a, funext fun i => E.apply_symm_apply _⟩
  rw [show (fun z => h.inclusion (E.symm z)) ∘ (e ∘ a) = h.inclusion ∘ a from
    funext fun i => congrArg h.inclusion (E.symm_apply_apply _)]
  have hiso := Ultrapower.realize_of_iso e hi hs (fun _ _ => mostowski_mem_iff wf he) φ a default
  rw [Subsingleton.elim (e ∘ (default : Fin 0 → ↥X)) default] at hiso
  exact (h.inclusion.map_formula φ a).trans hiso.symm

theorem collapseOf_rank_le (X : ZFSet.{u}) (x : ↥X) :
    (mostowski (setMem_wf X) x).rank ≤ x.1.rank := by
  induction x using (setMem_wf X).induction with
  | h x ih =>
    rw [ZFSet.rank_le_iff]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := (mem_mostowski _).1 hz
    exact (ih y hy).trans_lt (ZFSet.rank_lt_of_mem hy)

/-- **Condensation lemma.** The Mostowski collapse of any nonempty elementary substructure of
a stage L_λ satisfying the condensation theory is some L_β with β ≤ λ. -/
theorem condensation {lam : Ordinal.{u}} (hlam : CondensationTheory (asClass (Lstage lam)))
    {X : ZFSet.{u}} (hX : IsElementarySubstructure X (Lstage lam)) (hne : ∃ x, x ∈ X) :
    ∃ β ≤ lam, collapseOf X = Lstage β := by
  have hT := mostowskiImage_transitive (setMem_wf X)
  obtain ⟨j⟩ := exists_collapse_embedding hX (Lstage_transitive lam)
  obtain ⟨x, hx⟩ := hne
  have hth : CondensationTheory (asClass (collapseOf X)) :=
    ((UniformDef.condensationTheory (𝒞 := TransitiveClasses) (α := Fin 0)).transfer
      (classTransitive_of hT) (classTransitive_of (Lstage_transitive lam)) j Fin.elim0).1 hlam
  obtain ⟨β, _, e⟩ := hth.eq_Lstage hT ((mem_mostowskiImage _).2 ⟨⟨x, hx⟩, rfl⟩)
  refine ⟨β, le_of_forall_lt fun γ hγ => ?_, e⟩
  have : γ.toZFSet ∈ mostowskiImage (setMem_wf X) := e ▸ toZFSet_mem_Lstage.2 hγ
  obtain ⟨y, hy⟩ := (mem_mostowskiImage _).1 this
  have r1 := collapseOf_rank_le X y
  rw [hy, Ordinal.rank_toZFSet] at r1
  exact r1.trans_lt (mem_V_iff.1 (Lstage_subset_V lam (hX.1 y.2)))

/-- Arbitrarily high stages admit condensation. -/
theorem exists_condensation (α : Ordinal.{u}) : ∃ lam, α < lam ∧ IsLimitOrd lam ∧
    ∀ X : ZFSet.{u}, IsElementarySubstructure X (Lstage lam) → (∃ x, x ∈ X) →
      ∃ β ≤ lam, collapseOf X = Lstage β := by
  obtain ⟨lam, h1, h2, h3⟩ := exists_condensationStage α
  exact ⟨lam, h1, h2, fun _ => condensation h3⟩

end ImOdLc
