module

public import Woodin2019.Section4.SealingCollapse
public import Woodin2019.Section4.SealingHull
public import Woodin2019.Section4.SealingTheorem
public import Woodin2019.Section4.SealingTruth
public import Woodin2019.Section4.InterpretationEmbedding

/-!
# The embedding of `L(Γ^∞, ℝ)` (Section 4)

Let `V[G] ⊆ V[H]` be generic extensions of `V`. By `se_exists_truth` the models `L(Γ^∞, ℝ)` of `V[G]` and `V[H]`
satisfy the same formulas, with the universally Baire sets of `V[G]`, their interpretations in `V[H]`, and the
ordinals `θ` with `Se_Cl μ θ` as parameters.

Let `K` be the class of the elements of `L(Γ^∞_G, ℝ_G)` that are definable from a universally Baire set and finitely
many ordinals with the property `Se_Cl μ`. In `L(Γ^∞_G, ℝ_G)` every set is definable from a set of reals and an
ordinal, since all its sets of reals are in `Γ^∞_G`. So `K` is an elementary submodel, and its transitive collapse is
`L(Γ^∞_G, ℝ_G)` (`Se_Sub.exists_collapse`). The embedding is the inverse of the collapse followed by the map that
takes the set with a definition from `A` and `s` to the set with the same definition from `A_H` and `s` in
`L(Γ^∞_H, ℝ_H)`.

* `Se_Data`: the properties of the two models that the construction uses.
* `Se_Data.exists_emb`: the elementary embedding.
* `se_exists_sealEmb`: the elementary embedding of `L(Γ^∞_G, ℝ_G)` in `L(Γ^∞_H, ℝ_H)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Values

variable {W : Type u} [L.Structure W] {m : ℕ}

/-- One formula defines the graph of `se_dv` in all models. -/
theorem se_exists_dvF : ∃ ψ : L.BoundedFormula Empty 5, ∀ (A : ZModel.{u}) (c : Fin 5 → A),
    ψ.Realize Empty.elim c ↔ c 4 = se_dv (c 0) (c 1) (c 2) (c 3) := by
  obtain ⟨ψ, h⟩ : UP fun A (c : Fin 5 → A) => c 4 = se_dv (c 0) (c 1) (c 2) (c 3) := by prove_up
  exact ⟨ψ, fun A c => (h A c).symm⟩

/-- The formula that defines the graph of `se_dv`. -/
noncomputable def se_dvF : L.BoundedFormula Empty 5 := se_exists_dvF.{u}.choose

variable [IsZF W]

/-- The value of `se_dv` in `L(Z)` with the arguments `a`, `n`, `θ`, `s` is `x`. -/
def Se_Val (Z a n θ s x : W) : Prop := InL Z x ∧ RC (InL Z) se_dvF.{u} ![a, n, θ, s, x]

@[defn] protected theorem DP.se_Val (Z : W) {f₁ f₂ f₃ f₄ f₅ : (Fin m → W) → W} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => Se_Val Z (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  have h1 := DP.rC (N := InL Z) (by prove_def) se_dvF.{u} (v := ![f₁, f₂, f₃, f₄, f₅]) fun i => by
    fin_cases i <;> [exact h₁; exact h₂; exact h₃; exact h₄; exact h₅]
  refine DP.and (by prove_def) (h1.congr fun c => iff_of_eq (congrArg _ (funext fun i => ?_)))
  fin_cases i <;> rfl

/-- The relation `Se_Val Z` is the graph of `se_dv` in `L(Z)`. -/
theorem se_val_iff {Z : W} (a n θ s : classSub (InL Z)) {x : W} :
    Se_Val Z a n θ s x ↔ x = (se_dv a n θ s : classSub (InL Z)) := by
  have key : ∀ x : classSub (InL Z), RC (InL Z) se_dvF.{u} ![(a : W), n, θ, s, x] ↔ x = se_dv a n θ s := fun x => by
    have h1 := (rC_iff se_dvF.{u} ![a, n, θ, s, x]).trans
      (se_exists_dvF.{u}.choose_spec ⟨classSub (InL Z)⟩ ![a, n, θ, s, x])
    rw [show (fun i => ((![a, n, θ, s, x] : Fin 5 → classSub (InL Z)) i : W)) = ![(a : W), n, θ, s, x] from
      funext fun i => by fin_cases i <;> rfl] at h1
    exact h1
  constructor
  · rintro ⟨hx, h1⟩
    exact congrArg Subtype.val ((key ⟨x, hx⟩).1 h1)
  · rintro rfl
    exact ⟨Subtype.property _, (key _).2 rfl⟩

/-- A formula of values of `se_dv` is a formula of the arguments. -/
theorem se_exists_subst {k : ℕ} (φ : L.BoundedFormula Empty k) :
    ∃ χ : L.BoundedFormula Empty (k * 4), ∀ (Z : W) (p : Fin k → Fin 4 → classSub (InL Z)) (x : Fin k → W),
      (∀ i, Se_Val Z (p i 0) (p i 1) (p i 2) (p i 3) (x i)) →
        (RC (InL Z) φ x ↔ RC (InL Z) χ fun t => (p (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 : W)) := by
  obtain ⟨χ, hχ⟩ : UP fun A (d : Fin (k * 4) → A) => φ.Realize Empty.elim fun i =>
      se_dv (d (finProdFinEquiv (i, 0))) (d (finProdFinEquiv (i, 1))) (d (finProdFinEquiv (i, 2)))
        (d (finProdFinEquiv (i, 3))) :=
    UP.subst (P := fun A c => φ.Realize Empty.elim c) ⟨φ, fun A c => Iff.rfl⟩ fun i =>
      se_ut_dv (.var _) (.var _) (.var _) (.var _)
  refine ⟨χ, fun Z p x hx => ?_⟩
  obtain rfl : x = fun i => ((se_dv (p i 0) (p i 1) (p i 2) (p i 3) : classSub (InL Z)) : W) :=
    funext fun i => (se_val_iff _ _ _ _).1 (hx i)
  have h1 := hχ ⟨classSub (InL Z)⟩ fun t => p (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  simp only [Equiv.symm_apply_apply] at h1
  exact (rC_iff φ _).trans (h1.trans (rC_iff χ _).symm)

omit [IsZF W] in
/-- Truth in a class of a submodel and in the corresponding class. -/
theorem se_rc_coe {M : W → Prop} {N : classSub M → Prop} {K : W → Prop}
    (hK : ∀ x, K x ↔ ∃ hx : M x, N ⟨x, hx⟩) {n : ℕ} (φ : L.BoundedFormula Empty n) : ∀ c : Fin n → classSub M,
      RC K φ (fun i => (c i : W)) ↔ RC N φ c := by
  have ht : ∀ {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) (c : Fin n → classSub M),
      tv t (fun i => (c i : W)) = ((tv t c : classSub M) : W) := fun t c => by
    cases t with
    | var x =>
      cases x with
      | inl e => exact e.elim
      | inr i => rfl
    | func f _ => exact f.elim
  induction φ with
  | falsum => exact fun _ => Iff.rfl
  | equal s t =>
    intro c
    change tv s _ = tv t _ ↔ tv s c = tv t c
    rw [ht, ht]
    exact Subtype.val_injective.eq_iff
  | rel r ts =>
    cases r
    intro c
    change tv (ts 0) _ ∈ tv (ts 1) _ ↔ tv (ts 0) _ ∈ tv (ts 1) _
    rw [ht, ht, SetModel.coe_mem_coe]
  | imp φ ψ ih₁ ih₂ => exact fun c => imp_congr (ih₁ c) (ih₂ c)
  | @all n φ ih =>
    intro c
    have hs : ∀ x : classSub M, (Fin.snoc (fun i => (c i : W)) (x : W) : Fin (n + 1) → W) =
        fun i => ((Fin.snoc c x : Fin (n + 1) → classSub M) i : W) := fun x => by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    exact ⟨fun h x hx => (ih _).1 (hs x ▸ h x ((hK x).2 ⟨x.property, hx⟩)), fun h x hx => by
      obtain ⟨h1, h2⟩ := (hK x).1 hx
      have := (ih _).2 (h ⟨x, h1⟩ h2)
      rwa [← hs] at this⟩

end Values

section Club

variable {W : Type u} [L.Structure W] [IsZFC W] {μ : W}

/-- The ordinals with the property `Se_Cl μ` are cofinal, in the sense of `Se_Club`, for each model `L(X)`. -/
theorem se_club_inL (hμ : IsOrd μ) (X : W) : Se_Club fun θ : classSub (InL X) => Se_Cl μ (θ : W) := by
  refine ⟨fun θ hθ => (InL.emb X).isLim_iff.1 hθ.1, fun G hG hGo α hα => ?_⟩
  obtain ⟨P, hP, h1⟩ := DP.exists_lift (N := InL X) (by prove_def)
    (P := fun c : Fin 2 → classSub (InL X) => c 1 = G (c 0))
    (.eq (.var 1) (hG.subst (t := fun _ => _) fun _ => .var 0))
  have hP' : ∀ {m : ℕ} {f g : (Fin m → W) → W}, DT f → DT g → DP fun c => P ![f c, g c] := fun {m f g} hf hg =>
    (hP.subst (t := ![f, g]) fun i => by fin_cases i <;> [exact hf; exact hg]).congr fun c =>
      iff_of_eq (congrArg P (funext fun i => by fin_cases i <;> rfl))
  have h2 : ∀ β γ : classSub (InL X), P ![(β : W), γ] ↔ γ = G β := fun β γ => by
    refine Iff.trans ?_ (h1 ![β, γ])
    exact iff_of_eq (congrArg P (funext fun i => by fin_cases i <;> rfl))
  have hO : ∀ {β : classSub (InL X)}, IsOrd (β : W) ↔ IsOrd β := (InL.emb X).isOrd_iff
  have h3 : ∀ β : classSub (InL X), IsOrd β → lst (fun γ => P ![(β : W), γ]) = (G β : classSub (InL X)) :=
    fun β hβ => by
      obtain ⟨h4, h5, -⟩ := lst_spec (P := fun γ => P ![(β : W), γ]) (hO.2 (hGo β hβ)) ((h2 β _).2 rfl)
        (hP' (.const _) (.var 0))
      exact congrArg Subtype.val ((h2 β ⟨_, InL.ord X h4⟩).1 h5)
  obtain ⟨θ, hθ, h4, h5⟩ := se_exists_cl hμ (hO.2 hα) (G := fun β => lst fun γ => P ![β, γ])
    (DT.lst (P := fun (c : Fin 1 → W) γ => P ![c 0, γ]) (hP' (.init_var _) (.var _))) fun β _ => isOrd_lst _
  refine ⟨⟨θ, InL.ord X hθ.1.1⟩, hθ, SetModel.coe_mem_coe.1 h4, fun β hβ => SetModel.coe_mem_coe.1 ?_⟩
  have h6 := h5 β (SetModel.coe_mem_coe.2 hβ)
  rwa [h3 β (hO.1 (hθ.1.1.mem (SetModel.coe_mem_coe.2 hβ)))] at h6

/-- The hereditarily finite sets, the ordinals with the property `Se_Cl μ` and the functions from hereditarily finite
sets to such ordinals belong to `L(Z)`. -/
theorem se_std_inL (Z : W) {s : W} (hs : Se_Std μ s) : InL Z s := by
  obtain ⟨t, rfl⟩ := se_exists_std (InL.emb Z) (fun α hα => InL.exists_ord Z hα) hs
  exact t.property

/-- `Se_Sq` for a set of `L(Z)`, in `L(Z)` and in the universe. -/
theorem se_sq_coe {Z : W} (s : classSub (InL Z)) :
    Se_Sq (fun θ : classSub (InL Z) => Se_Cl μ (θ : W)) s ↔ Se_Sq (Se_Cl μ) (s : W) := by
  let e := InL.emb Z
  constructor
  · rintro ⟨k, hk, h1, h2⟩
    refine ⟨e k, by rw [← e.map_Vs_omega]; exact e.mem_iff.2 hk, e.isFn_iff.2 h1, fun i hi => ?_⟩
    obtain ⟨i, hi', rfl⟩ := e.mem_map.1 hi
    have h3 : Se_Cl μ (e (app s i)) := h2 i hi'
    rwa [e.map_app] at h3
  · rintro ⟨k, hk, h1, h2⟩
    rw [← e.map_Vs_omega] at hk
    obtain ⟨k, hk', rfl⟩ := e.mem_map.1 hk
    refine ⟨k, hk', e.isFn_iff.1 h1, fun i hi => ?_⟩
    change Se_Cl μ (e (app s i))
    rw [e.map_app]
    exact h2 _ (e.mem_iff.2 hi)

end Club

/-! ### The embedding -/

section Embedding

variable {W : Type u} [L.Structure W] {m : ℕ}

/-- The parameters of the definitions: a set in `U`, a natural number, an ordinal with the property `Se_Cl μ`, and a
function from a hereditarily finite set to such ordinals. -/
def Se_Arg [IsZF W] (μ U a n θ s : W) : Prop :=
  a ∈ U ∧ n ∈ (omega : W) ∧ Se_Cl μ θ ∧ Se_Sq (Se_Cl μ) s

@[defn] protected theorem DP.se_Arg [IsZF W] (μ U : W) {f₁ f₂ f₃ f₄ : (Fin m → W) → W} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) : DP fun c => Se_Arg μ U (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold Woodin2019.Se_Arg Woodin2019.Se_Sq; prove_def

variable [IsZFC W]

/-- The properties of the models `L(R, U)` and `L(Y)` and of the operation `I` from which the embedding is
constructed: `R` is the set of the reals of `L(R, U)`, and `U` is the set of its sets of reals, the operation `I` is
defined on `U`, and `L(R, U)` and `L(Y)` satisfy the same formulas with the parameters `A ∈ U` and `I(A)`, and with
the common parameters that satisfy `Se_Std μ`. -/
structure Se_Data (μ R U Y : W) (I : W → W) : Prop where
  ord : IsOrd μ
  real : R ⊆ Rl W
  sub : ∀ A, A ∈ U → A ⊆ R
  all_real : ∀ x, x ∈ Rl W → InL (opair R U) x → x ∈ R
  all_sub : ∀ A, InL (opair R U) A → A ⊆ R → A ∈ U
  dt : DT fun c : Fin 1 → W => I (c 0)
  mem : ∀ A, A ∈ U → InL Y (I A)
  truth : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) {c c' : Fin n → W},
    (∀ k, (c k ∈ U ∧ c' k = I (c k)) ∨ (c' k = c k ∧ Se_Std μ (c k))) →
      (RC (InL (opair R U)) φ c ↔ RC (InL Y) φ c')

namespace Se_Data

variable {μ R U Y : W} {I : W → W} (h : Se_Data μ R U Y I)

include h

/-- The set `R` is the set of the reals of `L(R, U)`. -/
theorem coe_Rl : ((Rl (classSub (InL (opair R U))) : classSub (InL (opair R U))) : W) = R := by
  let e := InL.emb (opair R U)
  refine e.eq_of fun x => ⟨fun hx => ?_, ?_⟩
  · have h1 : InL (opair R U) x := (inL_left R U).mem hx
    exact ⟨⟨x, h1⟩, mem_Rl.2 (e.isReal_iff.1 (mem_Rl.1 (h.real x hx))), rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact h.all_real _ (mem_Rl.2 (e.isReal_iff.2 (mem_Rl.1 hw))) w.property

/-- The elements of `U` are the sets of reals of `L(R, U)`. -/
theorem subset_iff (a : classSub (InL (opair R U))) : a ⊆ Rl (classSub (InL (opair R U))) ↔ (a : W) ∈ U := by
  let e := InL.emb (opair R U)
  constructor
  · refine fun ha => h.all_sub a a.property fun z hz => ?_
    obtain ⟨z, hz', rfl⟩ := e.mem_map.1 hz
    exact h.coe_Rl.subst (motive := fun r => e z ∈ r) (e.mem_iff.2 (ha z hz'))
  · intro ha z hz
    rw [← SetModel.coe_mem_coe, h.coe_Rl]
    exact h.sub _ ha _ (SetModel.coe_mem_coe.2 hz)

/-- The set `U` is the power set of the set of the reals in `L(R, U)`. -/
theorem coe_power : ((power (Rl (classSub (InL (opair R U)))) : classSub (InL (opair R U))) : W) = U :=
  (InL.emb (opair R U)).eq_of fun x => ⟨fun hx => ⟨⟨x, (inL_right R U).mem hx⟩,
    mem_power.2 ((h.subset_iff _).2 hx), rfl⟩, by rintro ⟨w, hw, rfl⟩; exact (h.subset_iff w).1 (mem_power.1 hw)⟩

/-- The pair `(R, U)` is `(ℝ, P(ℝ))` in `L(R, U)`. -/
theorem base_eq : InL.base (opair R U) = opair (Rl _) (power (Rl _)) := by
  refine Subtype.ext ?_
  change _ = InL.emb (opair R U) (opair _ _)
  rw [(InL.emb (opair R U)).map_opair]
  exact congrArg₂ opair h.coe_Rl.symm h.coe_power.symm

/-- In `L(R, U)` every set is definable from a set of reals and an ordinal. -/
theorem ods (z : classSub (InL (opair R U))) : Se_ODS z :=
  se_ods_of_inL (h.base_eq ▸ InL.forall_base (opair R U) z)

/-- The hull of the sets of reals and the ordinals with the property `Se_Cl μ`, in terms of the universe. -/
theorem hull_iff (z : classSub (InL (opair R U))) :
    Se_Hull (fun θ : classSub (InL (opair R U)) => Se_Cl μ (θ : W)) z ↔
      ∃ a n θ s, Se_Arg μ U a n θ s ∧ Se_Val (opair R U) a n θ s z := by
  constructor
  · rintro ⟨a, n, θ, s, ha, hn, hθ, hs, rfl⟩
    exact ⟨a, n, θ, s, ⟨(h.subset_iff a).1 ha, (InL.emb _).mem_omega_iff.2 hn, hθ, (se_sq_coe s).1 hs⟩,
      (se_val_iff a n θ s).2 rfl⟩
  · rintro ⟨a, n, θ, s, ⟨ha, hn, hθ, hs⟩, h1⟩
    let a' : classSub (InL (opair R U)) := ⟨a, (inL_right R U).mem ha⟩
    let n' : classSub (InL (opair R U)) := ⟨n, InL.ord _ (isOrd_omega.mem hn)⟩
    let θ' : classSub (InL (opair R U)) := ⟨θ, InL.ord _ hθ.1.1⟩
    let s' : classSub (InL (opair R U)) := ⟨s, se_std_inL _ (.inr (.inr hs))⟩
    exact ⟨a', n', θ', s', (h.subset_iff a').2 ha, (InL.emb _).mem_omega_iff.1 hn, hθ, (se_sq_coe s').2 hs,
      Subtype.ext ((se_val_iff a' n' θ' s').1 h1)⟩

/-- The class of the elements of `L(R, U)` with a definition from parameters in `Se_Arg` is an elementary submodel. -/
theorem isSub : Se_Sub (opair R U) fun x => ∃ a n θ s, Se_Arg μ U a n θ s ∧ Se_Val (opair R U) a n θ s x := by
  have hC := se_club_inL h.ord (opair R U)
  have hK : ∀ x, (∃ a n θ s, Se_Arg μ U a n θ s ∧ Se_Val (opair R U) a n θ s x) ↔ ∃ hx : InL (opair R U) x,
      Se_Hull (fun θ : classSub (InL (opair R U)) => Se_Cl μ (θ : W)) ⟨x, hx⟩ := fun x =>
    ⟨fun ⟨a, n, θ, s, h1, h2⟩ => ⟨h2.1, (h.hull_iff ⟨x, h2.1⟩).2 ⟨a, n, θ, s, h1, h2⟩⟩, fun ⟨hx, h1⟩ =>
      (h.hull_iff ⟨x, hx⟩).1 h1⟩
  have hcoe : ∀ {x : W} (z : classSub (InL (opair R U))), (z : W) = x →
      Se_Hull (fun θ : classSub (InL (opair R U)) => Se_Cl μ (θ : W)) z →
      ∃ a n θ s, Se_Arg μ U a n θ s ∧ Se_Val (opair R U) a n θ s x := by
    rintro _ z rfl hz
    exact (h.hull_iff z).1 hz
  refine ⟨by prove_def, fun x ⟨_, _, _, _, _, hx⟩ => hx.1, fun {n} φ c hc => ?_, fun x hx => ?_, fun α hα => ?_⟩
  · choose hc' hc'' using fun i => (hK (c i)).1 (hc i)
    exact ((se_rc_coe hK φ fun i => ⟨c i, hc' i⟩).trans (Se_Hull.rc_iff hC h.ods φ _ hc'')).trans
      (rC_iff φ fun i => (⟨c i, hc' i⟩ : classSub (InL (opair R U)))).symm
  · have h0 : ∀ {f : ∀ A : ZModel.{u}, (Fin 0 → A) → A}, UT f →
        Se_Hull (fun θ : classSub (InL (opair R U)) => Se_Cl μ (θ : W)) (f ⟨classSub (InL (opair R U))⟩ ![]) :=
      fun hf => .of_ut hC hf fun i => i.elim0
    let e := InL.emb (opair R U)
    have hu : ∀ x y, e (upair x y) = upair (e x) (e y) := e.map_upair
    rcases se_tc_cases h.real h.sub hx with rfl | (rfl | rfl) | (rfl | rfl) | hx | hx | hx
    · exact hcoe _ (congrArg Subtype.val h.base_eq).symm (h0 (f := fun A _ => opair (Rl A) (power (Rl A)))
        (by prove_up))
    · exact hcoe _ ((hu _ _).trans (congrArg₂ upair h.coe_Rl h.coe_Rl))
        (h0 (f := fun A _ => upair (Rl A) (Rl A)) (by prove_up))
    · exact hcoe _ ((hu _ _).trans (congrArg₂ upair h.coe_Rl h.coe_power))
        (h0 (f := fun A _ => upair (Rl A) (power (Rl A))) (by prove_up))
    · exact hcoe _ h.coe_Rl (h0 (f := fun A _ => Rl A) (by prove_up))
    · exact hcoe _ h.coe_power (h0 (f := fun A _ => power (Rl A)) (by prove_up))
    · exact hcoe ⟨x, (inL_right R U).mem hx⟩ rfl (.of_real hC ((h.subset_iff _).2 hx))
    · let r : classSub (InL (opair R U)) := ⟨x, (inL_left R U).mem hx⟩
      have h1 : upair r r ⊆ Rl (classSub (InL (opair R U))) := fun y hy => by
        obtain rfl : y = r := by simpa using hy
        exact mem_Rl.2 (e.isReal_iff.1 (mem_Rl.1 (h.real x hx)))
      have h2 := Se_Hull.of_ut hC (f := fun _ (c : Fin 1 → _) => sUnion (c 0)) (by prove_up)
        (c := ![upair r r]) fun i => by fin_cases i; exact .of_real hC h1
      exact hcoe r rfl (by simpa only [Matrix.cons_val_zero, se_sUnion_single] using h2)
    · rw [← e.map_Vs_omega] at hx
      obtain ⟨z, hz, rfl⟩ := e.mem_map.1 hx
      exact hcoe z rfl (.of_fin hC hz)
  · obtain ⟨θ, hθ, h1⟩ := hC.exists_mem (α := ⟨α, InL.ord _ hα⟩) ((InL.emb _).isOrd_iff.1 hα)
    exact ⟨θ, hcoe θ rfl (.of_C hC hθ), hθ.1.1, SetModel.coe_mem_coe.2 h1⟩

/-- The sets with the same definitions from corresponding parameters satisfy the same formulas. -/
theorem rc_iff {k : ℕ} (φ : L.BoundedFormula Empty k) {a n θ s x w : Fin k → W}
    (hp : ∀ i, Se_Arg μ U (a i) (n i) (θ i) (s i))
    (hx : ∀ i, Se_Val (opair R U) (a i) (n i) (θ i) (s i) (x i))
    (hw : ∀ i, Se_Val Y (I (a i)) (n i) (θ i) (s i) (w i)) :
    RC (InL (opair R U)) φ x ↔ RC (InL Y) φ w := by
  obtain ⟨χ, hχ⟩ := se_exists_subst (W := W) φ
  have hn : ∀ i, Se_Std μ (n i) := fun i => .inl (ord_mem_Vs isLim_omega (hp i).2.1)
  have hθ : ∀ i, Se_Std μ (θ i) := fun i => .inr (.inl (hp i).2.2.1)
  have hs : ∀ i, Se_Std μ (s i) := fun i => .inr (.inr (hp i).2.2.2)
  have hvec : ∀ (Z : W) {a n θ s : Fin k → W}, (∀ i, InL Z (a i)) → (∀ i, InL Z (n i)) → (∀ i, InL Z (θ i)) →
      (∀ i, InL Z (s i)) → ∃ p : Fin k → Fin 4 → classSub (InL Z), ∀ i, (p i 0 : W) = a i ∧ (p i 1 : W) = n i ∧
        (p i 2 : W) = θ i ∧ (p i 3 : W) = s i := fun Z {a n θ s} h1 h2 h3 h4 =>
    ⟨fun i => ![⟨a i, h1 i⟩, ⟨n i, h2 i⟩, ⟨θ i, h3 i⟩, ⟨s i, h4 i⟩], fun i => ⟨rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨p, h1⟩ := hvec (opair R U) (a := a) (fun i => (inL_right R U).mem (hp i).1)
    (fun i => se_std_inL _ (hn i)) (fun i => se_std_inL _ (hθ i)) fun i => se_std_inL _ (hs i)
  obtain ⟨q, h2⟩ := hvec Y (a := fun i => I (a i)) (fun i => h.mem _ (hp i).1)
    (fun i => se_std_inL _ (hn i)) (fun i => se_std_inL _ (hθ i)) fun i => se_std_inL _ (hs i)
  have hkey : ∀ i j, ((p i j : W) ∈ U ∧ (q i j : W) = I (p i j)) ∨ ((q i j : W) = p i j ∧ Se_Std μ (p i j : W)) := by
    intro i j
    obtain ⟨h3, h4, h5, h6⟩ := h1 i
    obtain ⟨h7, h8, h9, h10⟩ := h2 i
    match j with
    | 0 => rw [h3, h7]; exact .inl ⟨(hp i).1, rfl⟩
    | 1 => rw [h4, h8]; exact .inr ⟨rfl, hn i⟩
    | 2 => rw [h5, h9]; exact .inr ⟨rfl, hθ i⟩
    | 3 => rw [h6, h10]; exact .inr ⟨rfl, hs i⟩
  refine (hχ _ p x fun i => ?_).trans ((h.truth χ fun t => hkey _ _).trans (hχ _ q w fun i => ?_).symm)
  · obtain ⟨h3, h4, h5, h6⟩ := h1 i
    rw [h3, h4, h5, h6]; exact hx i
  · obtain ⟨h3, h4, h5, h6⟩ := h2 i
    rw [h3, h4, h5, h6]; exact hw i

/-- **The elementary embedding.** The operation `I` on `U` extends to an elementary embedding of `L(R, U)` in `L(Y)`:
the collapse of the set with a definition from `A ∈ U` and ordinals goes to the set with the same definition from
`I(A)` and these ordinals. -/
theorem exists_emb : ∃ j, IsClassEmb j (InL (opair R U)) (InL Y) ∧ ∀ A, A ∈ U → j A = I A := by
  obtain ⟨cl, hcl, -, h2, h3, h4, h5⟩ := h.isSub.exists_collapse
  let P : W → W → Prop := fun y w => ∃ a n θ s x, Se_Arg μ U a n θ s ∧ Se_Val (opair R U) a n θ s x ∧ cl x = y ∧
    Se_Val Y (I a) n θ s w
  have hPd : ∀ {m : ℕ} {f g : (Fin m → W) → W}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => by
    have hI : ∀ {m : ℕ} {f : (Fin m → W) → W}, DT f → DT fun c => I (f c) :=
      fun hf => h.dt.subst (t := fun _ => _) fun _ => hf
    have hcl' : ∀ {m : ℕ} {f : (Fin m → W) → W}, DT f → DT fun c => cl (f c) :=
      fun hf => hcl.subst (t := fun _ => _) fun _ => hf
    simp only [P]
    prove_def
  have hex : ∀ y, InL (opair R U) y → ∃ w, P y w := fun y hy => by
    obtain ⟨x, ⟨a, n, θ, s, h6, h7⟩, rfl⟩ := h2 y hy
    let a' : classSub (InL Y) := ⟨I a, h.mem a h6.1⟩
    let n' : classSub (InL Y) := ⟨n, se_std_inL Y (μ := μ) (.inl (ord_mem_Vs isLim_omega h6.2.1))⟩
    let θ' : classSub (InL Y) := ⟨θ, se_std_inL Y (.inr (.inl h6.2.2.1))⟩
    let s' : classSub (InL Y) := ⟨s, se_std_inL Y (.inr (.inr h6.2.2.2))⟩
    exact ⟨_, a, n, θ, s, x, h6, h7, rfl, (se_val_iff a' n' θ' s').2 rfl⟩
  have hkey : ∀ {k : ℕ} (φ : L.BoundedFormula Empty k) (y w : Fin k → W), (∀ i, P (y i) (w i)) →
      (RC (InL (opair R U)) φ y ↔ RC (InL Y) φ w) := fun {k} φ y w hP => by
    choose a n θ s x h6 h7 h8 h9 using hP
    obtain rfl : (fun i => cl (x i)) = y := funext h8
    exact (h5 φ x fun i => ⟨_, _, _, _, h6 i, h7 i⟩).trans (h.rc_iff φ h6 h7 h9)
  have huniq : ∀ {y w w' : W}, P y w → P y w' → w = w' := fun {y w w'} h6 h7 => by
    have h8 := hkey (.equal (.var (.inr 0)) (.var (.inr 1))) ![y, y] ![w, w'] fun i => by
      fin_cases i <;> [exact h6; exact h7]
    exact h8.1 rfl
  classical
  let j : W → W := fun y => if h : ∃ w, P y w then h.choose else ∅
  have hj : ∀ {y w}, P y w → j y = w := fun {y w} h6 => by
    have h7 : ∃ w, P y w := ⟨w, h6⟩
    simp only [j, dite_eq_left h7]
    exact huniq h7.choose_spec h6
  have hjP : ∀ y, InL (opair R U) y → P y (j y) := fun y hy => by
    obtain ⟨w, hw⟩ := hex y hy
    rwa [hj hw]
  refine ⟨j, ⟨?_, fun x hx => ?_, fun φ c hc => ?_⟩, fun A hA => hj ?_⟩
  · have h6 : DP fun c : Fin 2 → W => P (c 0) (c 1) ∨ (¬ ∃ w, P (c 0) w) ∧ c 1 = ∅ :=
      .or (hPd (.var 0) (.var 1)) (.and (DP.ex (P := fun (c : Fin 2 → W) w => P (c 0) w)
        (hPd (.init_var _) (.var _))).not (by prove_def))
    refine DT.of_graph (h6.congr fun c => Iff.symm ?_)
    change _ ↔ c 1 = j (c 0)
    constructor
    · rintro (h6 | ⟨h6, h7⟩)
      · exact (hj h6).symm
      · rw [h7]; simp only [j, dite_eq_right h6]
    · intro h6
      by_cases h7 : ∃ w, P (c 0) w
      · obtain ⟨w, hw⟩ := h7
        exact .inl (by rwa [h6, hj hw])
      · exact .inr ⟨h7, by rw [h6]; simp only [j, dite_eq_right h7]⟩
  · obtain ⟨a, n, θ, s, y, -, -, -, h6⟩ := hjP x hx
    exact h6.1
  · exact (hkey φ c _ fun i => hjP _ (hc i)).symm
  · have h6 : A ∈ tc (upair (opair R U) (opair R U)) := by
      refine isTrans_tc _ U (isTrans_tc _ (upair R U) (isTrans_tc _ (opair R U)
        (subset_tc _ _ (by simp)) _ ?_) _ (by simp)) _ hA
      unfold opair; simp
    obtain ⟨a, n, θ, s, h7, h8⟩ := h.isSub.base A h6
    refine ⟨a, n, θ, s, A, h7, h8, h4 A h6, h.mem A hA, ?_⟩
    refine (h.truth se_dvF.{u} (c := ![a, n, θ, s, A]) fun k => ?_).1 h8.2
    fin_cases k
    · exact .inl ⟨h7.1, rfl⟩
    · exact .inr ⟨rfl, .inl (ord_mem_Vs isLim_omega h7.2.1)⟩
    · exact .inr ⟨rfl, .inr (.inl h7.2.2.1)⟩
    · exact .inr ⟨rfl, .inr (.inr h7.2.2.2)⟩
    · exact .inl ⟨hA, rfl⟩

end Se_Data

end Embedding

/-! ### Generic extensions -/

section Generic

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ : V} {ℙ 𝕊 : ForcingNotion V} {G : Generic ℙ}
  {H : Generic 𝕊} {E : EndEmb G.Ext H.Ext}

/-- **The embedding of `L(Γ^∞, ℝ)`.** Let `δ` be supercompact, let there be a proper class of Woodin cardinals, and
let `V[G] ⊆ V[H]` be generic extensions of `V`. In `V[H]` there is a definable elementary embedding of `L(Γ^∞_G, ℝ_G)`
in `L(Γ^∞_H, ℝ_H)` that takes every `A ∈ Γ^∞_G` to its interpretation. The hypothesis `hTS` is Tower Sealing at
supercompact cardinals (`TowerSealingAtSupercompacts`). -/
theorem se_exists_sealEmb (hTS : TowerSealingAtSupercompacts.{u}) (hE : ∀ x, E (G.chkEmb x) = H.chkEmb x)
    (hδ : IsSupercompact δ) (hW : ManyWoodin V) :
    ∃ j : H.Ext → H.Ext, IsClassEmb j (fun y => ∃ x, LGam G.Ext x ∧ y = E x) (LGam H.Ext) ∧
      ∀ A, IsUB A → j (E A) = interp E A := by
  have hS : Sealed G.Ext := se_sealed hTS G hδ hW
  have hor : ∀ α : H.Ext, IsOrd α → ∃ β, E β = α := fun α hα => by
    obtain ⟨α, rfl⟩ := H.exists_eq_chk_of_isOrd hα
    exact ⟨G.chkEmb α, hE α⟩
  obtain ⟨μ, hμ, hT⟩ := se_exists_truth hE hTS hδ hW
  obtain ⟨J₀, hJ₀⟩ := ld_exists_interp_graph G H E hE
  let J : H.Ext := sep J₀ fun p => ∃ a B, p = opair a B
  have hJ : ∀ a B, opair a B ∈ J ↔ ∃ A, IsUB A ∧ a = E A ∧ B = interp E A := fun a B =>
    ((mem_sep).trans (and_iff_left ⟨a, B, rfl⟩)).trans (hJ₀ a B)
  have hJf : IsFn J (E (uBs G.Ext)) := by
    refine isFn_of (fun p hp => ?_) fun a ha => ?_
    · obtain ⟨a, B, rfl⟩ := ((mem_sep).1 hp).2
      obtain ⟨A, hA, rfl, -⟩ := (hJ _ _).1 hp
      exact ⟨_, B, E.mem_iff.2 (mem_uBs.2 hA), rfl⟩
    · obtain ⟨A, hA, rfl⟩ := E.mem_map.1 ha
      exact ⟨interp E A, (hJ _ _).2 ⟨A, mem_uBs.1 hA, rfl, rfl⟩, fun b hb => by
        obtain ⟨A', -, h1, rfl⟩ := (hJ _ _).1 hb
        rw [E.inj h1]⟩
  have hJa : ∀ A, IsUB A → app J (E A) = interp E A := fun A hA =>
    ((hJf.opair_mem_iff (E.mem_iff.2 (mem_uBs.2 hA))).1 ((hJ _ _).2 ⟨A, hA, rfl, rfl⟩)).symm
  have hX : opair (E (Rl G.Ext)) (E (uBs G.Ext)) = E (opair (Rl G.Ext) (uBs G.Ext)) := (E.map_opair _ _).symm
  have hN : (fun y => ∃ x, LGam G.Ext x ∧ y = E x) = InL (opair (E (Rl G.Ext)) (E (uBs G.Ext))) := funext fun y =>
    propext (by
      rw [hX]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (E.inL_iff hor).2 hx
      · intro hy
        obtain ⟨x, rfl⟩ := E.exists_of_inL hor hy
        exact ⟨x, (E.inL_iff hor).1 hy, rfl⟩)
  have h : Se_Data μ (E (Rl G.Ext)) (E (uBs G.Ext)) (opair (Rl H.Ext) (uBs H.Ext)) (app J) := {
    ord := hμ
    real := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := E.mem_map.1 hx
      exact mem_Rl.2 (E.isReal_iff.2 (mem_Rl.1 hy))
    sub := fun A hA => by
      obtain ⟨A, hA', rfl⟩ := E.mem_map.1 hA
      exact E.subset_iff.2 (mem_uBs.1 hA').1
    all_real := fun x hx h1 => by
      rw [hX] at h1
      obtain ⟨x, rfl⟩ := E.exists_of_inL hor h1
      exact E.mem_iff.2 (mem_Rl.2 (E.isReal_iff.1 (mem_Rl.1 hx)))
    all_sub := fun A h1 h2 => by
      rw [hX] at h1
      obtain ⟨A, rfl⟩ := E.exists_of_inL hor h1
      exact E.mem_iff.2 (mem_uBs.2 ((hS A).2 ⟨(E.inL_iff hor).1 h1, E.subset_iff.1 h2⟩))
    dt := .app (.const J) (.var 0)
    mem := fun A hA => by
      obtain ⟨A, hA', rfl⟩ := E.mem_map.1 hA
      rw [hJa A (mem_uBs.1 hA')]
      exact (inL_right _ _).mem (mem_uBs.2 (ld_exists_interp_ext G H E hE (mem_uBs.1 hA')).2)
    truth := fun {n} φ {c c'} hc => by
      have h1 : ∀ k, ∃ a : G.Ext, E a = c k := fun k => by
        rcases hc k with ⟨h1, -⟩ | ⟨-, h1⟩
        · obtain ⟨A, -, h2⟩ := E.mem_map.1 h1
          exact ⟨A, h2.symm⟩
        · exact se_exists_std E hor h1
      choose a ha using h1
      obtain rfl : (fun k => E (a k)) = c := funext ha
      rw [hX]
      refine (se_rc_emb E hor _ φ a).trans (hT φ fun k => ?_)
      rcases hc k with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h3 := mem_uBs.1 (E.mem_iff.1 h1)
        exact .inl ⟨h3, h2.trans (hJa _ h3)⟩
      · exact .inr ⟨h1, h1 ▸ h2⟩ }
  obtain ⟨j, hj, h1⟩ := h.exists_emb
  exact ⟨j, hN ▸ hj, fun A hA => (h1 _ (E.mem_iff.2 (mem_uBs.2 hA))).trans (hJa A hA)⟩

end Generic

end Woodin2019
