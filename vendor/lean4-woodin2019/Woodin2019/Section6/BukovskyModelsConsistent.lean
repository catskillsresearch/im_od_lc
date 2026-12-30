module

public import SetModel.Reflection.CompareTrees
public import Woodin2019.Section6.BukovskyModelsTree
public import Woodin2019.Section6.CountableClasses

/-!
# Consistent theories

Let `T` be a set of sentences of the infinitary language `L_{γ⁺,ω}`. The theory `T` is consistent if it has a model
after `T × γ` is collapsed to be countable (`bkCon`). This is the definition in the proof of Theorem 6.5. It is stated
with the forcing relation, so it has a meaning over every model `V` of ZFC, and `bkCon_iff` gives the reading with
generic extensions for countable `V`.

* `EndEmb.bkCon_of_bkMod`: if `W` is a transitive model of `U` and a theory `T` of `W` has a model in `U`, then `T` is
  consistent in `W`. The model becomes countable in a further generic extension, and `T` has a model in a generic
  extension of `W` by the absoluteness of `Σ¹₁` statements.
* `bkCon_of_bkMod`: a theory that has a model is consistent.
* `bkJ γ`: the set of the inconsistent theories; `isIncon_bkJ`: its closure properties.
* `bkCon_iff_coe`: the consistency of `T` is absolute between an inner model that contains `T` and `V`.
* `not_bkTr_of_mem_bkJ`: soundness. The sentences of a theory that is inconsistent in an inner model are not all true in
  `(γ, A, <)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section Defs

/-- The formula that says that the theory `T` has a model. -/
noncomputable def bkModF : L.BoundedFormula Empty 2 :=
  (show UP.{u} fun _ (c : Fin 2 → _) => BkMod (c 0) (c 1) by prove_up).choose

theorem bkModF_iff (A : ZModel.{u}) (c : Fin 2 → A) : BkMod (c 0) (c 1) ↔ bkModF.{u}.Realize Empty.elim c :=
  (show UP.{u} fun _ (c : Fin 2 → _) => BkMod (c 0) (c 1) by prove_up).choose_spec A c

variable [IsZF V]

/-- The set `(T × γ) ∪ γ` that is collapsed. For `T ≠ ∅` it has the size of `T × γ`. -/
noncomputable def bkZ (γ T : V) : V := prod T γ ∪ γ

/-- **Consistent theories.** The theory `T` is consistent if it has a model after `T × γ` is collapsed to be countable:
the forcing notion `Col(ω, T × γ)` forces that `T` has a model. This is the definition of the notes, with the set
`(T × γ) ∪ γ` in place of `T × γ`, so that `γ` is collapsed for the empty theory too. -/
def bkCon (γ T : V) : Prop :=
  Forces (FinSeq (bkZ γ T)) (sqR (bkZ γ T)) bkModF.{u} ∅ ![chk γ, chk T]

/-- The set of the inconsistent theories. -/
noncomputable def bkJ (γ : V) : V := sep (power (bkS γ)) fun T => ¬ bkCon γ T

@[defn] protected theorem DT.bkZ {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => bkZ (f c) (g c) := by
  unfold bkZ; prove_def

@[defn] protected theorem DP.bkCon {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => bkCon (f c) (g c) := by
  have h1 : DT fun c => chk (f c) := by prove_def
  have h2 : DT fun c => chk (g c) := by prove_def
  exact (DP.forces bkModF (v := ![fun c => chk (f c), fun c => chk (g c)]) (by prove_def) (by prove_def)
    (.const _) fun i => by fin_cases i <;> assumption).congr fun c =>
      iff_of_eq (congrArg (Forces _ _ bkModF _) (funext fun i => by fin_cases i <;> rfl))

@[defn] protected theorem DT.bkJ {f : (Fin n → V) → V} (hf : DT f) : DT fun c => bkJ (f c) := by
  unfold bkJ; prove_def

theorem mem_bkJ {γ T : V} : T ∈ bkJ γ ↔ T ⊆ bkS γ ∧ ¬ bkCon γ T := by
  rw [bkJ, mem_sep, mem_power]

section Uniform

variable {f g : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.bkSqR (hf : UT f) : UT fun A c => sqR (f A c) := by unfold SetModel.sqR; prove_up

@[defnu] protected theorem UT.bkZ (hf : UT f) (hg : UT g) : UT fun A c => bkZ (f A c) (g A c) := by
  unfold Woodin2019.bkZ; prove_up

@[defnu] protected theorem UP.bkCon (hf : UT f) (hg : UT g) : UP fun A c => bkCon (f A c) (g A c) := by
  have h1 : UT fun A c => chk (f A c) := by prove_up
  have h2 : UT fun A c => chk (g A c) := by prove_up
  exact (UP.forces bkModF (v := ![fun A c => chk (f A c), fun A c => chk (g A c)]) (by prove_up) (by prove_up)
    (by prove_up) fun i => by fin_cases i <;> assumption).congr fun A c =>
      iff_of_eq (congrArg (Forces _ _ bkModF _) (funext fun i => by fin_cases i <;> rfl))

@[defnu] protected theorem UT.bkJ (hf : UT f) : UT fun A c => bkJ (f A c) := by
  unfold Woodin2019.bkJ; prove_up

@[defnu] protected theorem UP.isIncon (hf : UT f) (hg : UT g) : UP fun A c => IsIncon (f A c) (g A c) := by
  simp only [isIncon_iff, ins]; prove_up

end Uniform

end Defs

/-! ### Countable models -/

section Countable

theorem bkModF_realize {A : Type u} [L.Structure A] [IsZF A] {ℙ : ForcingNotion A} (G : Generic ℙ) {γ T : A} :
    (bkModF.{u}.Realize Empty.elim fun i => G.val ((![chk γ, chk T] : Fin 2 → A) i)) ↔
      BkMod (G.chkEmb γ) (G.chkEmb T) :=
  (bkModF_iff ⟨G.Ext⟩ fun i => G.val ((![chk γ, chk T] : Fin 2 → A) i)).symm

/-- The consistency of a theory over a countable model, with generic extensions. -/
theorem bkCon_iff [IsZFC V] [Countable V] {γ T : V} :
    bkCon γ T ↔ ∀ G : Generic (seqCol (bkZ γ T)), BkMod (G.chkEmb γ) (G.chkEmb T) := by
  refine (forces_iff (ℙ := seqCol (bkZ γ T))).trans ⟨fun h G => ?_, fun h => ⟨empty_mem_FinSeq _, fun G _ => ?_⟩⟩
  · obtain ⟨p, hp⟩ := G.exists_mem
    exact (bkModF_realize G).1 (h.2 G (G.up hp (le_sqR.2
      ⟨G.mem_P hp, empty_mem_FinSeq _, fun x hx => (notMem_empty x hx).elim⟩)))
  · exact (bkModF_realize G).2 (h G)

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] [Countable W] [Countable U]
  (e : EndEmb W U) {γ T : W}

/-- **The absoluteness of consistency**, one direction. Let `W` be a transitive model of `U`, for countable models `W`
and `U`. A theory of `W` that has a model in `U` is consistent in `W`. -/
theorem _root_.SetModel.EndEmb.bkCon_of_bkMod (hγ : omega ⊆ γ) (hγo : IsOrd γ) (hT : T ⊆ bkS γ)
    (h : BkMod (e γ) (e T)) : bkCon γ T := by
  by_contra hcon
  -- a condition that forces that `T` has no model
  obtain ⟨q, hq, hq'⟩ : ∃ q, q ∈ (seqCol (bkZ γ T)).P ∧
      Forces (seqCol (bkZ γ T)).P (seqCol (bkZ γ T)).R ∼bkModF.{u} q ![chk γ, chk T] := by
    rw [bkCon_iff] at hcon
    push Not at hcon
    obtain ⟨H, hH⟩ := hcon
    obtain ⟨p, hp, h1⟩ := (H.realize_iff (∼bkModF.{u}) ![chk γ, chk T]).1 fun h => hH ((bkModF_realize H).1 h)
    exact ⟨p, H.mem_P hp, h1⟩
  -- a filter that contains it and is generic over `U`
  obtain ⟨K, hK⟩ := exists_generic (e.mapF (seqCol (bkZ γ T))) (e.mem_iff.2 hq)
  obtain ⟨E, hE⟩ := K.exists_pullEmb e
  let G := K.pull e
  have hno : ¬ BkMod (G.chkEmb γ) (G.chkEmb T) := fun h1 =>
    (G.realize_iff (∼bkModF.{u}) ![chk γ, chk T]).2 ⟨q, hK, hq'⟩ ((bkModF_realize G).2 h1)
  refine hno ?_
  -- the model becomes countable
  obtain ⟨M, c, P, E', hs, hM⟩ := K.chkEmb.bkMod h
  obtain ⟨H, -⟩ := exists_generic (seqCol M) (empty_mem_FinSeq M)
  obtain ⟨k, -, hk, -⟩ := H.exists_onto hs.1
  -- `γ` and `T` are countable in the extension of `W`
  have hZ : ∃ z, z ∈ bkZ γ T := ⟨∅, mem_union.2 (.inr (hγ _ empty_mem_omega))⟩
  obtain ⟨g, -, hg, -⟩ := G.exists_onto hZ
  have hZω : G.chkEmb (bkZ γ T) ≼ᶜ omega := leC_of_surj_ord isOrd_omega (F := app g) hg
  have hγω : G.chkEmb γ ≼ᶜ omega :=
    (leC_of_subset (G.chkEmb.subset_iff.2 fun x hx => mem_union.2 (.inr hx))).trans hZω
  have hTω : G.chkEmb T ≼ᶜ omega := by
    refine LeC.trans ?_ hZω
    refine leC_of_surj (F := pfst) (G.chkEmb.forall_mem.2 fun φ hφ => ⟨G.chkEmb (opair φ ∅), G.chkEmb.mem_iff.2
      (mem_union.2 (.inl (opair_mem_prod.2 ⟨hφ, hγ _ empty_mem_omega⟩))), ?_⟩)
    rw [G.chkEmb.map_opair, pfst_opair]
  have htc : tc (G.chkEmb T) ≼ᶜ omega := by
    have h1 : ∀ φ, φ ∈ G.chkEmb T → tc φ ≼ᶜ omega := G.chkEmb.forall_mem.2 fun φ hφ => by
      obtain ⟨i, hi⟩ := tc_leC_of_mem_bkS hγ (hT φ hφ)
      rw [← G.chkEmb.map_tc]
      exact LeC.trans ⟨_, G.chkEmb.isInj_iff.2 hi⟩ hγω
    have h2 : tc (G.chkEmb T) ⊆ G.chkEmb T ∪ bigU (G.chkEmb T) tc := fun z hz => by
      rcases mem_tc.1 hz with hz | ⟨y, hy, hz⟩
      · exact mem_union.2 (.inl hz)
      · exact mem_union.2 (.inr ((mem_bigU (by prove_def)).2 ⟨y, hy, hz⟩))
    refine (leC_of_subset h2).trans (union_leC_card (.refl _) hTω ?_)
    exact (bigU_leC (by prove_def) h1).trans ((prod_leC hTω (.refl _)).trans omega_prod_leC)
  have h1 : ∀ x : W, (H.chkEmb.comp E) (G.chkEmb x) = H.chkEmb (K.chkEmb (e x)) := fun x => by
    rw [EndEmb.comp_apply, hE]
  refine (H.chkEmb.comp E).bkMod_of_countable (M := H.chkEmb M) (c := H.chkEmb c) (P := H.chkEmb P)
    (E := H.chkEmb E') ⟨_, G.chkEmb.mem_iff.2 (hγ _ empty_mem_omega)⟩ hγω (G.chkEmb.forall_mem.2 fun φ hφ => ?_) htc
    (leC_of_surj_ord isOrd_omega (F := app k) hk) ?_ ?_
  · have := G.chkEmb.bkForm ((mem_bkS hγ hγo).1 (hT φ hφ))
    rwa [G.chkEmb.map_empty] at this
  · rw [h1]; exact H.chkEmb.bkStr_iff.2 hs
  · rw [h1]
    refine H.chkEmb.forall_mem.2 fun φ hφ => ?_
    rw [← H.chkEmb.map_bkSat, ← H.chkEmb.map_empty, H.chkEmb.mem_iff]
    exact hM φ hφ

/-- A theory that is consistent in a transitive model is consistent. -/
theorem _root_.SetModel.EndEmb.bkCon_map (h : bkCon γ T) : bkCon (e γ) (e T) := by
  rw [bkCon_iff] at h ⊢
  have h1 : seqCol (bkZ (e γ) (e T)) = e.mapF (seqCol (bkZ γ T)) := by
    have h2 : bkZ (e γ) (e T) = e (bkZ γ T) := by simp [bkZ]
    have h3 : sqR (bkZ (e γ) (e T)) = e (sqR (bkZ γ T)) := by
      rw [sqR, sqR, e.map_sep (P' := fun z => psnd z ⊆ pfst z) fun z _ => by
        rw [← e.map_psnd, ← e.map_pfst, e.subset_iff], e.map_prod, e.map_FinSeq, h2]
    have h4 : ∀ {X Y : ForcingNotion U}, X.P = Y.P → X.R = Y.R → X = Y := fun {X Y} h h' => by
      cases X; cases Y; cases h; cases h'; rfl
    exact h4 (show FinSeq (bkZ (e γ) (e T)) = e (FinSeq (bkZ γ T)) by rw [h2, e.map_FinSeq]) h3
  rw [h1]
  intro K
  obtain ⟨E, hE⟩ := K.exists_pullEmb e
  rw [← hE, ← hE]
  exact E.bkMod (h (K.pull e))

/-- Consistency is absolute between a transitive model and the universe. -/
theorem _root_.SetModel.EndEmb.bkCon_map_iff (hγ : omega ⊆ γ) (hγo : IsOrd γ) (hT : T ⊆ bkS γ) :
    bkCon (e γ) (e T) ↔ bkCon γ T := by
  refine ⟨fun h => ?_, e.bkCon_map⟩
  obtain ⟨K, -⟩ := exists_generic (seqCol (bkZ (e γ) (e T))) (empty_mem_FinSeq _)
  exact (K.chkEmb.comp e).bkCon_of_bkMod hγ hγo hT (bkCon_iff.1 h K)

/-- A theory is consistent if and only if it has a model in some generic extension. -/
theorem bkCon_iff_exists {γ T : U} (hγ : omega ⊆ γ) (hγo : IsOrd γ) (hT : T ⊆ bkS γ) :
    bkCon γ T ↔ ∃ (Z : U) (K : Generic (seqCol Z)) (M c P E : K.Ext), BkStr (K.chkEmb γ) M c P E ∧
      ∀ φ, φ ∈ T → ∅ ∈ bkSat M c P E (K.chkEmb φ) := by
  constructor
  · intro h
    obtain ⟨K, -⟩ := exists_generic (seqCol (bkZ γ T)) (empty_mem_FinSeq _)
    obtain ⟨M, c, P, E, h1, h2⟩ := bkCon_iff.1 h K
    exact ⟨_, K, M, c, P, E, h1, K.chkEmb.forall_mem.1 h2⟩
  · rintro ⟨Z, K, M, c, P, E, h1, h2⟩
    exact K.chkEmb.bkCon_of_bkMod hγ hγo hT ⟨M, c, P, E, h1, K.chkEmb.forall_mem.2 h2⟩

theorem isIncon_bkJ_of_countable {γ : U} (hγ : omega ⊆ γ) (hγo : IsOrd γ) : IsIncon (bkS γ) (bkJ γ) := by
  -- a theory whose sentences are true in a structure of a generic extension is not in `J`
  have key : ∀ {T : U}, T ⊆ bkS γ → (∀ (Z : U) (K : Generic (seqCol Z)) (M c P E : K.Ext),
      BkStr (K.chkEmb γ) M c P E → ¬ ∀ φ, φ ∈ T → ∅ ∈ bkSat M c P E (K.chkEmb φ)) → T ∈ bkJ γ := fun hT h =>
    mem_bkJ.2 ⟨hT, fun h1 => by
      obtain ⟨Z, K, M, c, P, E, h2, h3⟩ := (bkCon_iff_exists hγ hγo hT).1 h1
      exact h Z K M c P E h2 h3⟩
  have key' : ∀ {T : U}, T ∈ bkJ γ → ∀ {Z : U} {K : Generic (seqCol Z)} {M c P E : K.Ext},
      BkStr (K.chkEmb γ) M c P E → ¬ ∀ φ, φ ∈ T → ∅ ∈ bkSat M c P E (K.chkEmb φ) := fun {_} hT {Z K M c P E} h1 h2 =>
    (mem_bkJ.1 hT).2 ((bkCon_iff_exists hγ hγo (mem_bkJ.1 hT).1).2 ⟨Z, K, M, c, P, E, h1, h2⟩)
  have hneg : ∀ {Z : U} {K : Generic (seqCol Z)} {M c P E : K.Ext} {φ : U},
      ∅ ∈ bkSat M c P E (K.chkEmb (fNeg φ)) ↔ ∅ ∉ bkSat M c P E (K.chkEmb φ) := fun {Z K M c P E φ} => by
    rw [K.chkEmb.map_fNeg, mem_bkSat_neg (empty_mem_FinSeq _)]
  have hconj : ∀ {Z : U} {K : Generic (seqCol Z)} {M c P E : K.Ext} {Φ : U},
      ∅ ∈ bkSat M c P E (K.chkEmb (fConj Φ)) ↔ ∀ φ, φ ∈ Φ → ∅ ∈ bkSat M c P E (K.chkEmb φ) :=
      fun {Z K M c P E Φ} => by
    rw [K.chkEmb.map_fConj, mem_bkSat_conj (empty_mem_FinSeq _), K.chkEmb.forall_mem]
  have hinsT : ∀ {T φ : U} {Z : U} {K : Generic (seqCol Z)} {M c P E : K.Ext},
      (∀ ψ, ψ ∈ T → ∅ ∈ bkSat M c P E (K.chkEmb ψ)) → ∅ ∈ bkSat M c P E (K.chkEmb φ) →
      ∀ ψ, ψ ∈ ins T φ → ∅ ∈ bkSat M c P E (K.chkEmb ψ) := fun h1 h2 ψ hψ => by
    rcases mem_ins.1 hψ with h | rfl
    · exact h1 ψ h
    · exact h2
  have hun : ∀ {T Φ : U} {Z : U} {K : Generic (seqCol Z)} {M c P E : K.Ext},
      (∀ ψ, ψ ∈ T → ∅ ∈ bkSat M c P E (K.chkEmb ψ)) → (∀ ψ, ψ ∈ Φ → ∅ ∈ bkSat M c P E (K.chkEmb ψ)) →
      ∀ ψ, ψ ∈ T ∪ Φ → ∅ ∈ bkSat M c P E (K.chkEmb ψ) := fun h1 h2 ψ hψ =>
    (mem_union.1 hψ).elim (h1 ψ) (h2 ψ)
  refine ⟨fun h => (mem_bkJ.1 h).1, fun h h1 h2 => key h2 fun Z K M c P E h3 h4 => ?_,
    fun h h1 h2 => key h fun Z K M c P E h3 h4 => ?_, fun h h1 h2 => key h fun Z K M c P E h3 h4 => ?_,
    fun h h1 h2 => key h fun Z K M c P E h3 h4 => ?_, fun h h1 h2 => key h fun Z K M c P E h3 h4 => ?_⟩
  · exact key' h h3 fun φ hφ => h4 φ (h1 φ hφ)
  · exact hneg.1 (h4 _ h2) (h4 _ h1)
  · refine key' h2 h3 (hun h4 fun φ hφ => ?_)
    by_contra h5
    exact key' (h1 φ hφ) h3 (hinsT h4 (hneg.2 h5))
  · exact key' h2 h3 (hun h4 (hconj.1 (h4 _ h1)))
  · refine hneg.1 (h4 _ h1) (hconj.2 fun φ hφ => ?_)
    by_contra h5
    exact key' (h2 φ hφ) h3 (hinsT h4 (hneg.2 h5))

end Countable

/-! ### All models -/

section Transfer

variable [IsZFC V] {γ T A : V}

/-- A theory that has a model is consistent. -/
theorem bkCon_of_bkMod (hγ : omega ⊆ γ) (hγo : IsOrd γ) (hT : T ⊆ bkS γ) (h : BkMod γ T) : bkCon γ T :=
  ub_transfer (V := V) (n := 2) (P := fun _ c => omega ⊆ c 0 → IsOrd (c 0) → c 1 ⊆ bkS (c 0) → BkMod (c 0) (c 1) →
    bkCon (c 0) (c 1)) (by prove_up) (fun W _ _ _ c h1 h2 h3 h4 => (EndEmb.id W).bkCon_of_bkMod h1 h2 h3 h4)
    ![γ, T] hγ hγo hT h

/-- The set of the inconsistent theories has the closure properties `IsIncon`. -/
theorem isIncon_bkJ (hγ : omega ⊆ γ) (hγo : IsOrd γ) : IsIncon (bkS γ) (bkJ γ) :=
  ub_transfer (V := V) (n := 1) (P := fun _ c => omega ⊆ c 0 → IsOrd (c 0) → IsIncon (bkS (c 0)) (bkJ (c 0)))
    (by prove_up) (fun _ _ _ _ _ h1 h2 => isIncon_bkJ_of_countable h1 h2) ![γ] hγ hγo

variable {N : V → Prop} (hN : IsInnerModel N) [IsZFC (classSub N)]

include hN

/-- **The absoluteness of consistency.** A theory `T` of an inner model `N` is consistent in `N` if and only if it is
consistent in `V`. -/
theorem bkCon_iff_coe {γ T : classSub N} (hγ : omega ⊆ γ) (hγo : IsOrd γ) (hT : T ⊆ bkS γ) :
    bkCon (γ : V) (T : V) ↔ bkCon γ T := by
  obtain ⟨γ, hγN⟩ := γ
  obtain ⟨T, hTN⟩ := T
  obtain ⟨W, _, _, _, e, d, θ, p, hd, rfl⟩ := exists_countable_inCls hN.definable ![γ, T]
  obtain ⟨rfl, rfl⟩ : e (d 0) = γ ∧ e (d 1) = T := ⟨hd 0, hd 1⟩
  have hN' := isInnerModel_inCls e hN
  have := hN'.zfc
  let γ' : classSub (inCls θ ⟨W⟩ p) := ⟨d 0, (inCls_emb_iff e).1 hγN⟩
  let T' : classSub (inCls θ ⟨W⟩ p) := ⟨d 1, (inCls_emb_iff e).1 hTN⟩
  have h1 : UP.{u} fun _ (c : Fin 2 → _) => bkCon (c 0) (c 1) := by prove_up
  have h2 : UP.{u} fun _ (c : Fin 2 → _) => omega ⊆ c 0 ∧ IsOrd (c 0) ∧ c 1 ⊆ bkS (c 0) := by prove_up
  have h3 : omega ⊆ γ' ∧ IsOrd γ' ∧ T' ⊆ bkS γ' := (h2.map_iff (inClsEmb e θ p) ![γ', T']).1 ⟨hγ, hγo, hT⟩
  have h6 := hN'.emb.bkCon_map_iff h3.1 h3.2.1 h3.2.2
  rw [hN'.emb_apply, hN'.emb_apply] at h6
  have h7 : bkCon (e (d 0)) (e (d 1)) ↔ bkCon (d 0) (d 1) := h1.map_iff e ![d 0, d 1]
  have h8 : bkCon (inClsEmb e θ p γ') (inClsEmb e θ p T') ↔ bkCon γ' T' := h1.map_iff (inClsEmb e θ p) ![γ', T']
  exact h7.trans (h6.trans h8.symm)

/-- **Soundness.** The sentences of a theory that is inconsistent in an inner model `N` are not all true in
`(γ, A, <)`. -/
theorem not_bkTr_of_mem_bkJ {γ T : classSub N} (hγ : omega ⊆ γ) (hγo : IsOrd γ) (hA : A ⊆ (γ : V)) (hT : T ∈ bkJ γ) :
    ¬ ∀ φ : classSub N, φ ∈ T → bkTr (γ : V) A (φ : V) := fun h => by
  obtain ⟨hTS, h1⟩ := mem_bkJ.1 hT
  refine h1 ((bkCon_iff_coe hN hγ hγo hTS).1 ?_)
  have hγ' : omega ⊆ (γ : V) := by
    have := hN.emb.subset_iff.2 hγ
    rwa [hN.emb.map_omega] at this
  refine bkCon_of_bkMod hγ' (hN.emb.isOrd_iff.2 hγo) (hN.emb.map_bkS_subset hγ hγo hTS)
    (.of_bkTr ⟨∅, hγ' _ empty_mem_omega⟩ hA ?_)
  exact hN.emb.forall_mem.2 h

end Transfer

end Woodin2019
