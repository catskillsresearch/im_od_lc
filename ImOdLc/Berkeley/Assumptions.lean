module
public import ImOdLc.Berkeley.Statements

/-!
# Hypotheses and open obligations

`ExternalHypotheses` carries results proved in sources held in `sources/` and standard
facts that the paper uses without citation. `OpenObligations` carries
steps of the Berkeley paper's own argument that are not proved in this development.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Berkeley

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

/-- `λ` is a nonzero limit of ordinals satisfying `P`. -/
def LimOf (P : Ordinal.{u} → Prop) (lam : Ordinal.{u}) : Prop :=
  0 < lam ∧ ∀ α < lam, ∃ δ, α < δ ∧ δ < lam ∧ P δ

/-- The situation used in the proof of Theorem 3.11: `λ` is an infinite limit of ordinals in
`P`, singular in `M`, and `(λ⁺)^M = μ` is measurable in `M`. -/
def MeasSuccAt (M : ZFClass.{u}) (P : Ordinal.{u} → Prop) (lam μ : Ordinal.{u}) : Prop :=
  OIn M lam ∧ Ordinal.omega0 ≤ lam ∧ LimOf P lam ∧ SingIn M lam ∧ SuccIn M lam μ ∧ MeasIn M μ

/-- `W` is an outer model of the ground model `M` of the kind produced by Woodin's class
iteration. -/
structure OuterModel (M W : ZFClass.{u}) : Prop where
  zf : ModelsZFClass M
  zfc : ModelsZFCClass W
  ext : M ⊆ W
  height : ∀ b : Ordinal.{u}, OIn W b → OIn M b
  hod : HODIn W ⊆ M
  extendibles : ClassOfExtIn W
  measSucc : ∀ α, OIn M α → ∃ lam μ, α < lam ∧ MeasSuccAt M (ExtIn W) lam μ

/-- External results and standard background. -/
structure ExternalHypotheses : Prop where
  /-- Theorem 3.6, approximation half (Woodin 2026, Theorem 8.30). -/
  approx_of_weakExt : ∀ (W : ZFClass.{u}) (δ : Cardinal.{u}), ZFInner W → IsSupercompact δ →
    WeakExt W δ → Approx W δ.ord
  /-- Theorem 3.8, in the class form of Woodin 2026, Theorem 8.15 (cf. Usuba, Lemma 8). -/
  uniqueness : ∀ δ : Cardinal.{u}, IsStronglyInaccessible δ → Uniqueness δ
  /-- The HOD Dichotomy Theorem (Woodin 2017, Theorem 3.39) inside a transitive model. -/
  dichotomy : ∀ W : ZFClass.{u}, ModelsZFCClass W → ∀ κ, ExtIn W κ → DichotomyIn W κ
  /-- Standard (Kanamori `23): extendible cardinals are supercompact. -/
  ext_sc : ∀ δ : Cardinal.{u}, IsExtendible δ → IsSupercompact δ
  /-- Standard: extendibility is witnessed by embeddings between inaccessible stages. -/
  ext_inacc : ∀ c : Cardinal.{u}, IsExtendible c → ∀ α, c.ord < α →
    ∃ lam lam' : Cardinal.{u}, IsStronglyInaccessible lam ∧ IsStronglyInaccessible lam' ∧ α < lam.ord ∧
      ∃ i : ElemEmbedding (V lam.ord) (V lam'.ord), HasCriticalPoint i c ∧
        ∃ (h : c.ord.toZFSet ∈ (V lam.ord : ZFSet.{u})) (γ : Ordinal.{u}), (i ⟨_, h⟩).1 = γ.toZFSet ∧ α < γ
  /-- Standard: an embedding witnessing extendibility at a larger stage restricts to smaller
  stages. -/
  ext_restrict : ∀ (W : ZFClass.{u}) (c lam lam' α γ : Ordinal.{u})
    (j : ElemEmbedding (VW W lam) (VW W lam')), ZFInner W → EmbIn W lam lam' c j → c < α → α < lam →
    α < γ → (∃ h : c.toZFSet ∈ VW W lam, (j ⟨_, h⟩).1 = γ.toZFSet) →
    ∃ β, ∃ k : ElemEmbedding (VW W α) (VW W β), EmbIn W α β c k ∧
      ∃ h : c.toZFSet ∈ VW W α, (k ⟨_, h⟩).1 = γ.toZFSet
  /-- Standard ZF: if `λ` is a limit of cardinals extendible in `W` and some `τ ∈ (P_λ)^W` is
  cofinal in `μ ≥ λ`, then `W` has a cofinal map into `μ` from an ordinal below `λ`. -/
  cof_of_small : ∀ (W : ZFClass.{u}) (lam μ : Ordinal.{u}) (τ : ZFSet.{u}), ZFInner W →
    (∀ α < lam, ∃ δ, α < δ ∧ δ < lam ∧ ExtIn W δ) → lam ≤ μ → SmallIn W lam τ →
    (∀ α < μ, ∃ β < μ, α ≤ β ∧ β.toZFSet ∈ τ) → ∃ θ < lam, CofIn W θ μ
  /-- Standard: in `HOD^W`, if `λ` is an infinite ordinal and `(λ⁺) = μ` then `μ` injects into
  `P(λ)`. -/
  hod_inj : ∀ (W : ZFClass.{u}) (lam μ : Ordinal.{u}), ModelsZFCClass W → CardIn W lam →
    SuccIn (HODIn W) lam μ → InjPowIn (HODIn W) μ lam
  /-- Standard: a nonzero limit of extendible cardinals of `W` is a cardinal of `W` with a
  successor. -/
  lim_card : ∀ (W : ZFClass.{u}) (lam : Ordinal.{u}), ModelsZFCClass W → OIn W lam →
    LimOf (ExtIn W) lam → CardIn W lam ∧ ∃ μ, SuccIn W lam μ

/-- Steps of the paper's own argument left open. Each takes as inputs the results on which
its proof in the paper relies. -/
structure OpenObligations : Prop where
  /-- `N` is an inner model of ZF (Definition 2.2, implicit). Directedness of the pieces
  `L(C_η)[F_η]` rests on invariance. -/
  zf : ClassOfSC.{u} → (∀ κ : Cardinal.{u}, IsSupercompact κ → Stmt23_1 κ ∧ Stmt23_2 κ) →
    ZFInner (N : ZFClass.{u})
  /-- Theorem 2.15, via Theorem 2.16 and Lemmas 2.19–2.23. -/
  thm215 : ClassOfSC.{u} → ∀ κ : Cardinal.{u}, IsSupercompact κ → Stmt215 κ
  /-- The Claim and the stationary reflection in the proof of Theorem 2.13. -/
  link : ∀ κ δ : Cardinal.{u}, IsSupercompact κ → IsSupercompact δ → κ ≤ δ → Stmt215 δ → LinkCore κ δ
  /-- Theorem 2.3(1). -/
  thm23_1 : ClassOfSC.{u} → ∀ κ : Cardinal.{u}, IsSupercompact κ → Stmt23_1 κ
  /-- Theorems 2.29 and 2.3(4), via Theorems 2.24, 2.27, 2.31, Proposition 2.28 and
  Lemma 2.30. -/
  sealing : ClassOfSC.{u} → ∀ κ : Cardinal.{u}, IsSupercompact κ → Stmt215 κ → Stmt229 κ ∧ Stmt23_4 κ
  /-- Proposition 2.4. -/
  prop24 : ClassOfSC.{u} → ZFInner (N : ZFClass.{u}) →
    (∀ κ : Cardinal.{u}, IsSupercompact κ → Stmt23_1 κ ∧ Stmt23_2 κ) → Stmt24.{u}
  /-- Lemma 2.6. -/
  lem26 : ClassOfSC.{u} → ZFInner (N : ZFClass.{u}) → ∀ κ : Cardinal.{u}, IsSupercompact κ →
    Stmt23_1 κ → Stmt23_2 κ → Stmt229 κ → Stmt23_4 κ → Stmt26 κ
  /-- Theorem 2.8: the passage from decidedness on each `C_η` to all `X ∈ N`, using
  Proposition 2.4. -/
  thm28 : ClassOfSC.{u} → ZFInner (N : ZFClass.{u}) → Stmt24.{u} →
    (∀ η, ∀ A ∈ (N : ZFClass.{u}), A ⊆ Pw (C η) → Decided (C η) (· ∈ A)) → Stmt28.{u}
  /-- Theorem 3.3. -/
  thm33 : ClassOfSC.{u} → ZFInner (N : ZFClass.{u}) → ∀ κ : Cardinal.{u}, IsSupercompact κ → Stmt27.{u} →
    (∀ (η : Ordinal.{u}) U, NMeasure N η U → U ∈ (N : ZFClass.{u})) → (∀ η : Ordinal.{u}, Stmt32 η) →
    Stmt23_1 κ → Stmt23_2 κ → Stmt229 κ → Stmt23_4 κ → Stmt33 κ
  /-- Theorem 3.7, first sentence. -/
  thm37 : ClassOfSC.{u} → ZFInner (N : ZFClass.{u}) → ∀ δ : Cardinal.{u}, IsExtendible δ →
    IsSupercompact δ → Stmt24.{u} → (∀ κ < δ, IsSupercompact κ → Stmt33 κ) → WeakExt N δ
  /-- The transfer argument in the proof of Theorem 3.9. -/
  restricts : ∀ (W : ZFClass.{u}) (δ : Cardinal.{u}), IsStronglyInaccessible δ → ZFInner W →
    Cover W δ.ord → Approx W δ.ord → Uniqueness δ → Restricts W δ
  /-- Proposition 3.12: pushing forward under the sup function. -/
  prop312 : ClassOfSC.{u} → ZFInner (N : ZFClass.{u}) → Stmt24.{u} → Stmt28.{u} →
    ∀ κ : Cardinal.{u}, ℵ₀ < κ → κ.ord.cof = κ → OmegaClubMeasIn N κ.ord ∧ MeasIn N κ.ord
  /-- The last step of Theorem 3.11: cutting `W` at a large cardinal `θ` above its first
  extendible `κ`. The paper cuts at a supercompact; here `θ` is taken to be a later
  extendible of `W`. -/
  cut : ∀ M W : ZFClass.{u}, OuterModel M W → (∀ κ, ExtIn W κ → DichotomyIn W κ) → ¬ HODHypIn W →
    ∃ κ θ, ExtIn W κ ∧ (∀ ε < κ, ¬ ExtIn W ε) ∧ κ < θ ∧ ExtIn W θ ∧ IsCountermodel (VW W θ)

end

end ImOdLc.Berkeley
