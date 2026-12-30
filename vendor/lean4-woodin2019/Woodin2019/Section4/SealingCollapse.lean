module

public import Woodin2019.Basic.ClassCollapse
public import SetModel.SetTheory.ConstructibleChoice

/-!
# Condensation for elementary submodels of `L(X)` (Section 4)

Let `K` be a definable class that is an elementary submodel of `L(X)`. If `K` contains the elements of the transitive
closure of `{X}` and arbitrarily large ordinals, then the transitive collapse of `K` is `L(X)`
(`Se_Sub.exists_collapse`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {W : Type u} [L.Structure W] [IsZF W] {X : W} {K : W → Prop}

/-- The definable class `K` is an elementary submodel of `L(X)` that contains the elements of the transitive
closure of `{X}` and arbitrarily large ordinals. -/
structure Se_Sub (X : W) (K : W → Prop) : Prop where
  dp : DP fun c : Fin 1 → W => K (c 0)
  inL : ∀ x, K x → InL X x
  elem : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (c : Fin n → W), (∀ i, K (c i)) →
    (RC K φ c ↔ RC (InL X) φ c)
  base : ∀ x, x ∈ tc (upair X X) → K x
  unb : ∀ α, IsOrd α → ∃ θ, K θ ∧ IsOrd θ ∧ α ∈ θ

namespace Se_Sub

variable (h : Se_Sub X K)

/-- The inclusion of `K` in `L(X)`. -/
def emb : classSub K ↪ₑ[L] classSub (InL X) :=
  elemOf (fun x => ⟨x, h.inL x x.property⟩) fun _ φ c =>
    ((rC_iff φ fun i => (⟨c i, h.inL _ (c i).property⟩ : classSub (InL X))).symm.trans
      (h.elem φ (fun i => (c i : W)) fun i => (c i).property).symm).trans (rC_iff φ c)

@[simp] theorem coe_emb (x : classSub K) : (h.emb x : W) = x := rfl

include h

/-- The class `K` is a model of ZF. -/
theorem isZF : IsZF (classSub K) := by
  have : classSub K ⊨ ZF := (h.emb.theory_model_iff ZF).2 models_ZF
  infer_instance

/-- **The transitive collapse of `K` is `L(X)`.** -/
theorem exists_collapse : ∃ cl : W → W, (DT fun c : Fin 1 → W => cl (c 0)) ∧
    (∀ x, K x → InL X (cl x)) ∧ (∀ y, InL X y → ∃ x, K x ∧ cl x = y) ∧
    (∀ x y, K x → K y → (cl x = cl y ↔ x = y)) ∧
    (∀ x, x ∈ tc (upair X X) → cl x = x) ∧
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (c : Fin n → W), (∀ i, K (c i)) →
      (RC (InL X) φ (fun i => cl (c i)) ↔ RC (InL X) φ c) := by
  have := h.isZF
  have hKd : ∀ {m : ℕ} {f : (Fin m → W) → W}, DT f → DP fun c => K (f c) :=
    fun hf => h.dp.subst (t := fun _ => _) fun _ => hf
  have hD : IsRepSys (fun β => sep (Vs β) K) (fun x y => x ∈ y) (fun x y => x = y) := {
    dt := by prove_def
    dpE := by prove_def
    dpQ := by prove_def
    mono := fun α β hα hβ h1 x hx => (mem_sep).2 ⟨Vs_mono hα hβ h1 x ((mem_sep).1 hx).1, ((mem_sep).1 hx).2⟩
    refl := fun _ _ _ _ => rfl
    symm := fun _ _ _ _ _ _ h => h.symm
    trans := fun _ _ _ _ _ _ _ _ h h' => h.trans h'
    congr := fun _ _ _ _ _ _ _ _ _ _ h1 h2 h3 => h1 ▸ h2 ▸ h3
    norm := fun β α f g hβ _ hf hg h1 => ⟨g, (mem_sep).2 ⟨isTrans_Vs hβ f ((mem_sep).1 hf).1 g h1,
      ((mem_sep).1 hg).2⟩, rfl⟩
    minimal := fun β B _ _ ⟨f, hf⟩ => by
      obtain ⟨y, hy, h1⟩ := exists_disjoint (nonempty_iff.2 ⟨f, hf⟩)
      exact ⟨y, hy, fun g hg hgy => h1 g hgy hg⟩
    ext := fun β f g hβ hf hg hne => by
      by_contra hcon
      push Not at hcon
      have hfK := ((mem_sep).1 hf).2
      have hgK := ((mem_sep).1 hg).2
      refine hne (congrArg Subtype.val (a₁ := (⟨f, hfK⟩ : classSub K)) (a₂ := ⟨g, hgK⟩) (SetModel.ext fun k => ?_))
      rw [← SetModel.coe_mem_coe, ← SetModel.coe_mem_coe]
      constructor <;> intro hk
      · exact (hcon k ((mem_sep).2 ⟨isTrans_Vs hβ f ((mem_sep).1 hf).1 k hk, k.property⟩)).1 hk
      · exact (hcon k ((mem_sep).2 ⟨isTrans_Vs hβ g ((mem_sep).1 hg).1 k hk, k.property⟩)).2 hk }
  obtain ⟨cl, hcl, h1, h2, h3⟩ := hD.exists_collapse
  have hcl' : ∀ {m : ℕ} {f : (Fin m → W) → W}, DT f → DT fun c => cl (f c) :=
    fun hf => hcl.subst (t := fun _ => _) fun _ => hf
  have hst : ∀ x y, K x → K y → ∃ β, IsOrd β ∧ x ∈ sep (Vs β) K ∧ y ∈ sep (Vs β) K := fun x y hx hy => by
    obtain ⟨β, hβ, hc⟩ := exists_Vs_bound ![x, y]
    exact ⟨β, hβ, (mem_sep).2 ⟨hc 0, hx⟩, (mem_sep).2 ⟨hc 1, hy⟩⟩
  have hm : ∀ x, K x → ∀ z, z ∈ cl x ↔ ∃ g, K g ∧ g ∈ x ∧ z = cl g := fun x hx z => by
    obtain ⟨β, hβ, hx', -⟩ := hst x x hx hx
    rw [h1 β x hβ hx']
    exact ⟨fun ⟨g, hg, h4⟩ => ⟨g, ((mem_sep).1 hg).2, h4⟩, fun ⟨g, hg, h4, h5⟩ =>
      ⟨g, (mem_sep).2 ⟨isTrans_Vs hβ x ((mem_sep).1 hx').1 g h4, hg⟩, h4, h5⟩⟩
  have hinj : ∀ x y, K x → K y → (cl x = cl y ↔ x = y) := fun x y hx hy =>
    let ⟨β, hβ, hx', hy'⟩ := hst x y hx hy; h2 β x y hβ hx' hy'
  have hmem : ∀ x y, K x → K y → (cl x ∈ cl y ↔ x ∈ y) := fun x y hx hy =>
    let ⟨β, hβ, hx', hy'⟩ := hst x y hx hy; h3 β x y hβ hx' hy'
  -- the collapse as an isomorphism
  let T : W → Prop := fun z => ∃ x, K x ∧ cl x = z
  have htr : ∀ x y, T x → y ∈ x → T y := by
    rintro _ y ⟨x, hx, rfl⟩ hy
    obtain ⟨g, hg, -, rfl⟩ := (hm x hx y).1 hy
    exact ⟨g, hg, rfl⟩
  let f : classSub K ≃[L] classSub T := equivOfMem (Equiv.ofBijective
    (fun x => ⟨cl x, x, x.property, rfl⟩) ⟨fun x y h4 => Subtype.ext ((hinj x y x.property y.property).1
      (congrArg Subtype.val h4)), fun ⟨y, x, hx, h4⟩ => ⟨⟨x, hx⟩, Subtype.ext h4⟩⟩) fun x y => by
    rw [← SetModel.coe_mem_coe, ← SetModel.coe_mem_coe]; exact hmem x y x.property y.property
  have hf : ∀ x : classSub K, (f x : W) = cl x := fun _ => rfl
  have hT : IsZF (classSub T) := .of_equiv f
  let e : EndEmb (classSub T) W := classEmb htr
  have he : ∀ x : classSub T, e x = (x : W) := fun _ => rfl
  -- the sets below `X` do not move
  have hfix : ∀ x, x ∈ tc (upair X X) → cl x = x := by
    refine mem_induction (P := fun x => x ∈ tc (upair X X) → cl x = x) (by prove_def) fun x ih hx => ?_
    refine SetModel.ext fun z => ?_
    rw [hm x (h.base x hx)]
    constructor
    · rintro ⟨g, -, hg, rfl⟩
      rwa [ih g hg (isTrans_tc _ x hx g hg)]
    · intro hz
      have h4 := isTrans_tc _ x hx z hz
      exact ⟨z, h.base z h4, hz, (ih z hz h4).symm⟩
  have hXt : X ∈ tc (upair X X) := subset_tc _ _ (by simp)
  let X' : classSub K := ⟨X, h.base X hXt⟩
  have hX' : e (f X') = X := hfix X hXt
  -- all ordinals are in the collapse
  have hclo : ∀ θ, K θ → IsOrd θ → IsOrd (cl θ) := fun θ hθ hθo => by
    have h4 : IsOrd (h.emb ⟨θ, hθ⟩) := (InL.emb X).isOrd_iff.1 hθo
    have h5 : IsOrd (⟨θ, hθ⟩ : classSub K) :=
      (UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) h.emb ![⟨θ, hθ⟩]).1 h4
    have h6 : IsOrd (f ⟨θ, hθ⟩) :=
      (UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) f.toElementaryEmbedding ![⟨θ, hθ⟩]).2 h5
    exact e.isOrd_iff.2 h6
  have hord : ∀ α : W, IsOrd α → ∃ β, e β = α := fun α hα => by
    by_contra hcon
    have hαT : ¬ T α := fun h4 => hcon ⟨⟨α, h4⟩, rfl⟩
    obtain ⟨b, hb⟩ := exists_collection (F := fun ξ y => (∃ θ, K θ ∧ IsOrd θ ∧ cl θ = ξ) →
      K y ∧ cl y = ξ) α (fun ξ _ => by
        by_cases h4 : ∃ θ, K θ ∧ IsOrd θ ∧ cl θ = ξ
        · obtain ⟨θ, h5, -, h6⟩ := h4; exact ⟨θ, fun _ => ⟨h5, h6⟩⟩
        · exact ⟨∅, fun h5 => absurd h5 h4⟩)
    obtain ⟨θ, hθ, hθo, h4⟩ := h.unb (rk b) (isOrd_rk b)
    have h5 : cl θ ∈ α := by
      rcases (hclo θ hθ hθo).trichotomy hα with h5 | h5 | h5
      · exact h5
      · exact absurd ⟨θ, hθ, h5⟩ hαT
      · exact absurd (htr _ α ⟨θ, hθ, rfl⟩ h5) hαT
    obtain ⟨y, hy, h6⟩ := hb _ h5
    obtain ⟨h7, h8⟩ := h6 ⟨θ, hθ, hθo, rfl⟩
    rw [(hinj y θ h7 hθ).1 h8] at hy
    have h9 := rk_mem hy
    rw [rk_ord hθo] at h9
    exact mem_irrefl θ (hθo.trans h9 h4)
  have hin : ∀ x, K x → InL X (cl x) := fun x hx => by
    have h4 : InL (h.emb X') (h.emb ⟨x, hx⟩) := InL.forall_base X _
    have hP : UP.{u} fun _ (c : Fin 2 → _) => InL (c 0) (c 1) := by unfold InL; prove_up
    have h5 : InL X' (⟨x, hx⟩ : classSub K) := (hP.map_iff h.emb ![X', ⟨x, hx⟩]).1 h4
    have h6 : InL (f X') (f ⟨x, hx⟩) := (hP.map_iff f.toElementaryEmbedding ![X', ⟨x, hx⟩]).2 h5
    have h7 := (e.inL_iff hord).2 h6
    rwa [hX'] at h7
  have hon : ∀ y, InL X y → T y := fun y hy => by
    obtain ⟨t, rfl⟩ := InL.exists_of_emb e hord ⟨f X', hX'⟩ hy
    exact t.property
  have hTX : T = InL X := funext fun y => propext ⟨by rintro ⟨x, hx, rfl⟩; exact hin x hx, hon y⟩
  refine ⟨cl, hcl, hin, hon, hinj, hfix, fun φ c hc => ?_⟩
  have h4 := rC_iff φ (fun i => (⟨c i, hc i⟩ : classSub K))
  have h5 := rC_iff φ (fun i => f ⟨c i, hc i⟩)
  have h6 := f.toElementaryEmbedding.map_boundedFormula φ Empty.elim (fun i => (⟨c i, hc i⟩ : classSub K))
  rw [show f.toElementaryEmbedding ∘ Empty.elim = Empty.elim from funext fun x => x.elim] at h6
  rw [← h.elem φ c hc, ← hTX]
  exact h5.trans (h6.trans h4.symm)

end Se_Sub

end Woodin2019
