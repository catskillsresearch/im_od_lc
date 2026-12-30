module

public import Woodin2019.Section6.HODReflectionFormulas

/-!
# HOD and an extendible cardinal: the embeddings `π : V_{λ+1} → V_{π(λ)+1}` with `V_λ ≺_{Σ₃} V`

This file has the arguments of the notes for Theorem 6.33 and for the implication from (1.2) to (1.1) in the
proof of Theorem 6.34. Let `δ` be an extendible cardinal, and let `λ > δ` be such that `V_λ ≺_{Σ₃} V`.

* `hodIn M`: the class HOD in the sense of the set `M`, by the `Σ₂` formula that defines HOD.
* `IsSigma3Elem.mem_hodIn`: `HOD^{V_λ} = HOD ∩ V_λ`.
* `IsSigma3Elem.exists_partition`: under the HOD Hypothesis there are regular cardinals `κ < λ` and
  partitions of `{α < κ | cof(α) = ω}` into `ρ` many stationary sets in `HOD^{V_λ}`, for every `ρ < λ`.
* `IsSigmaEmb π δ lam`: an elementary embedding `π : V_{λ+1} → V_{π(λ)+1}` with critical point `δ` and
  `λ < π(δ)`.
* `IsSigmaEmb.isCard_map`, `IsSigmaEmb.hD_of_mem`, `IsSigmaEmb.map_s2`: `V_{π(λ)} = H(π(λ))`, and so
  `HOD^{V_{π(λ)}} ⊆ HOD`, and `π` preserves the true `Σ₂` statements about elements of `V_λ`.
* `IsSigmaEmb.image_mem`: the set `π[l]` belongs to `HOD^{V_{π(λ)}}`.
* `IsSigmaEmb.exists_measure`: under the HOD Hypothesis there are normal fine ultrafilters `U` on `P_δ(l)` with
  `P_δ(l) ∩ HOD ∈ U` and `U ∩ HOD ∈ HOD`, for `δ < l < λ`.
* `IsSigmaEmb.not_isOmegaStronglyMeasurable_map`: if `κ` is not `ω`-strongly measurable in HOD, then `π(κ)`
  is not.
* `lc_exists_measure_of_isSigma3Elem`, `lc_hodHypothesis_of_isSigma3Elem`: the conclusions.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V]

/-! ### `V_λ` and the sets of hereditary size less than `λ` -/

/-- An injection that belongs to a set, with bounded quantifiers. -/
def InjIn {V : Type u} [L.Structure V] [IsZF V] (v x β : V) : Prop := ∃ f, f ∈ v ∧ IsFunc f x β ∧
  ∀ a, a ∈ x → ∀ b, b ∈ x → ∀ z, z ∈ β → z = app f a → z = app f b → a = b

theorem D0.injIn {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : Vr f) (hg : Vr g) (hh : Vr h) :
    D0 fun A c => InjIn (f A c) (g A c) (h A c) := by
  have h1 := hg.init
  have h2 := hh.init
  refine .bex hf (.and (.isFunc ⟨_, fun _ _ => rfl⟩ h1 h2) (.ball h1 (.ball h1.init (.ball h2.init.init ?_))))
  prove_d0

theorem injIn_iff [IsZF V] {v x β : V} : InjIn v x β ↔ ∃ f, f ∈ v ∧ IsInj f x β := by
  refine exists_congr fun f => and_congr_right fun _ => and_congr_right fun hf => ?_
  constructor
  · exact fun h a b ha hb e => h a ha b hb _ (hf.app_mem ha) rfl e
  · rintro h a ha b hb z - rfl e
    exact h a b ha hb e

variable [IsZFC V] {δ : V}

/-- Every element of `V_Θ` has size less than `Θ`. -/
theorem injIn_Vs_iff {Θ : V} (hΘ : IsLim Θ) :
    (∀ x, x ∈ Vs Θ → ∃ β, β ∈ Θ ∧ InjIn (Vs Θ) x β) ↔ ∀ x, x ∈ Vs Θ → SizeLt x Θ := by
  refine forall₂_congr fun x hx => exists_congr fun β => and_congr_right fun hβ => ?_
  rw [injIn_iff]
  exact ⟨fun ⟨f, _, hf⟩ => ⟨f, hf⟩, fun ⟨f, hf⟩ => ⟨f, mem_Vs_of_subset hf.1.1 (prod_mem_Vs hΘ hx
    (ord_mem_Vs hΘ hβ)), hf⟩⟩

/-- If every element of `V_Θ` has size less than the limit ordinal `Θ`, then `Θ` is a cardinal and
`V_Θ = H(Θ)`. -/
theorem lc_Hc_eq_Vs {Θ : V} (hΘ : IsLim Θ) (h : ∀ x, x ∈ Vs Θ → SizeLt x Θ) : IsCard Θ ∧ Hc Θ = Vs Θ := by
  have hc : IsCard Θ := ⟨hΘ.1, fun α hα h1 => by
    obtain ⟨β, hβ, h2⟩ := h _ (power_mem_Vs hΘ (ord_mem_Vs hΘ hα))
    exact not_power_leC α (h2.trans ((leC_of_subset (hΘ.1.1 β hβ)).trans h1))⟩
  refine ⟨hc, SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨M, h1, h2, h3⟩ := (mem_Hc hc).1 hx
    exact (mem_Vs hΘ.1).2 (hΘ.1.trans (rk_mem h3) (rk_mem_of_sizeLt hc h1 h2))
  · obtain ⟨β, hβ, h1⟩ := mem_Vs'.1 hx
    exact (mem_Hc hc).2 ⟨_, isTrans_Vs (hΘ.1.mem (hΘ.2.2 β hβ)), h _ (Vs_mem_Vs hΘ (hΘ.2.2 β hβ)),
      mem_Vs'.2 ⟨β, mem_succ.2 (.inr rfl), h1⟩⟩

/-- If `V_λ ≺_{Σ₃} V`, then every element of `V_λ` has size less than `λ`. -/
theorem IsSigma3Elem.sizeLt {lam : V} (h : IsSigma3Elem lam) {x : V} (hx : x ∈ Vs lam) : SizeLt x lam := by
  obtain ⟨β, hβ, h1, h2⟩ := h.exists_mem (n := 1) (P := fun _ c => IsOrd (c 1) ∧ ∃ f, IsInj f (c 0) (c 1))
    (S1.s2 (.and (D1.pos (by prove_s1)) (.ex (D1.pos (by prove_s1))))).s3 (c := ![x])
    (fun i => by fin_cases i; exact hx) (by
      obtain ⟨κ, h1, h2, -⟩ := SetModel.exists_card x
      exact ⟨κ, h1.1, h2⟩)
  exact ⟨β, (ord_mem_Vs_iff h.1 h1).1 hβ, h2⟩

/-! ### HOD in the sense of a level of the cumulative hierarchy -/

/-- The class HOD in the sense of a set `M`: the set of all `x ∈ M` such that `M` satisfies `φ[x]`, where `φ` is
the `Σ₂` formula that defines HOD in all models of ZF (`S2.hD`). -/
noncomputable def hodIn (M : V) : V := sep M fun x => RIn M S2.hD.{u}.choose fun _ => x

theorem mem_hodIn {M x : V} : x ∈ hodIn M ↔ x ∈ M ∧ RIn M S2.hD.{u}.choose fun _ => x :=
  mem_sep (DP.rIn _ (.const M) fun _ => .var 0)

/-- **`HOD^{V_λ} = HOD ∩ V_λ`** if `V_λ ≺_{Σ₃} V` (equation (1.1) in the proof of Theorem 6.33). -/
theorem IsSigma3Elem.mem_hodIn {lam x : V} (h : IsSigma3Elem lam) :
    x ∈ hodIn (Vs lam) ↔ x ∈ Vs lam ∧ HD ∅ x := by
  rw [Woodin2019.mem_hodIn]
  refine and_congr_right fun hx => ?_
  have h1 := S2.hD.{u}.choose_spec
  exact (h.2 _ h1.1.isSigma3 _ fun _ => hx).trans (h1.2 ⟨V⟩ fun _ => x).symm

/-- `HOD^{V_Θ} ⊆ HOD` if `V_Θ = H(Θ)` for an uncountable cardinal `Θ`: `Σ₂` formulas that are true in `H(Θ)` are
true in the universe. -/
theorem hD_of_mem_hodIn {Θ x : V} (hΘ : IsCard Θ) (hω : omega ∈ Θ) (h : Hc Θ = Vs Θ) (hx : x ∈ hodIn (Vs Θ)) :
    HD ∅ x := by
  obtain ⟨hx, h1⟩ := Woodin2019.mem_hodIn.1 hx
  have h2 := S2.hD.{u}.choose_spec
  rw [← h] at hx h1
  exact (h2.2 ⟨V⟩ fun _ => x).2 (realize_of_rIn_Hc h2.1 hΘ hω (fun _ => hx) h1)

theorem lc_Vs_mem_succ (Θ : V) : Vs Θ ∈ Vs (succ Θ) := Vs_mem_Vs_of_mem (mem_succ.2 (.inr rfl))

theorem hodIn_mem_succ (Θ : V) : hodIn (Vs Θ) ∈ Vs (succ Θ) :=
  mem_Vs_of_subset (fun _ hx => (mem_hodIn.1 hx).1) (lc_Vs_mem_succ Θ)

/-- Assume the HOD Hypothesis, and let `V_λ ≺_{Σ₃} V`. For every nonzero ordinal `ρ < λ` there are a regular
cardinal `κ < λ` with `κ > ρ` and a partition `⟨T_α | α < ρ⟩ ∈ HOD^{V_λ}` of `{α < κ | cof(α) = ω}` into
stationary sets (equation (1.2) in the proof of Theorem 6.33). -/
theorem IsSigma3Elem.exists_partition {lam ρ : V} (h : IsSigma3Elem lam) (hH : HODHypothesis V) (hρ : ρ ∈ lam)
    (h0 : ∅ ∈ ρ) : ∃ κ T, κ ∈ lam ∧ IsReg κ ∧ omega ∈ κ ∧ ρ ∈ κ ∧ T ∈ hodIn (Vs lam) ∧
      IsStatPart T ρ κ (cofOmega κ) := by
  have hS : S2 fun (A : ZModel.{u}) (c : Fin 3 → A) => (IsReg (c 1) ∧ HD ∅ (c 2)) ∧
      (omega ∈ c 1 ∧ c 0 ∈ c 1) ∧ IsStatPart (c 2) (c 0) (c 1) (cofOmega (c 1)) :=
    .and (.and (P1.isReg.rename ![1]).s2 (S2.hD.rename ![2])) (.and (D1.s2 (by prove_s1))
      (S2.isStatPart.rename ![2, 0, 1]))
  have hρV := ord_mem_Vs h.isLim hρ
  obtain ⟨κ, T, h1, h2, h3, h4, h5⟩ := lc_exists_partition_hD hH (h.1.mem hρ) h0
  obtain ⟨κ, hκ, T, hT⟩ := h.exists_mem (n := 1) (P := fun A c => ∃ T, (IsReg (c 1) ∧ HD ∅ T) ∧
      (omega ∈ c 1 ∧ c 0 ∈ c 1) ∧ IsStatPart T (c 0) (c 1) (cofOmega (c 1))) (S2.ex hS).s3 (c := ![ρ])
    (fun i => by fin_cases i; exact hρV) ⟨κ, T, ⟨h1, h4⟩, ⟨h2, h3⟩, h5⟩
  obtain ⟨T, hTV, ⟨h1, h4⟩, ⟨h2, h3⟩, h5⟩ := h.exists_mem (n := 2) hS.s3 (c := ![ρ, κ])
    (fun i => by fin_cases i <;> [exact hρV; exact hκ]) ⟨T, hT⟩
  exact ⟨κ, T, (ord_mem_Vs_iff h.1 h1.1.1).1 hκ, h1, h2, h3, h.mem_hodIn.2 ⟨hTV, h4⟩, h5⟩

/-- Let `Θ` be an uncountable cardinal with `V_Θ = H(Θ)`. A `Π₁` relation between elements of `V_Θ` holds if and
only if `V_Θ` satisfies the formula that defines it. -/
theorem rIn_Vs_iff_of_p1 {Θ : V} (hΘ : IsCard Θ) (hω : omega ∈ Θ) (h : Hc Θ = Vs Θ) {n : ℕ}
    {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : P1 P) {c : Fin n → V} (hc : ∀ i, c i ∈ Vs Θ) :
    RIn (Vs Θ) hP.choose c ↔ P ⟨V⟩ c := by
  have h1 := hP.choose_spec
  rw [← h] at hc ⊢
  exact (rIn_Hc_iff_of_isPi1 h1.1 hΘ hω hc).trans (h1.2 ⟨V⟩ c).symm

theorem P1.isStationary_app :
    P1 fun (A : ZModel.{u}) (c : Fin 3 → A) => IsStationary (app (c 0) (c 1)) (c 2) :=
  P1.congr (P := fun A c => ∀ C, IsClubIn C (c 2) → ∃ α, α ∈ app (c 0) (c 1) ∧ α ∈ C)
    (.all (D1.p1 (by prove_s1))) fun _ _ => Iff.rfl

/-! ### The embeddings -/

/-- `V_λ ≺_{Σ₃} V`, and `π : V_{λ+1} → V_{π(λ)+1}` is an elementary embedding with critical point `δ` and
`ω < δ < λ < π(δ)`. -/
structure IsSigmaEmb (π δ lam : V) : Prop extends IsLimEmb π δ lam where
  sig : IsSigma3Elem lam

/-- Let `δ` be an extendible cardinal and let `λ > δ` be such that `V_λ ≺_{Σ₃} V`. Then there is an embedding
`π : V_{λ+1} → V_{π(λ)+1}` as in the proof of Theorem 6.33. -/
theorem lc_exists_isSigmaEmb (hδ : IsExtendible δ) {lam : V} (h : IsSigma3Elem lam) (hδl : δ ∈ lam) :
    ∃ π : V, IsSigmaEmb π δ lam := by
  obtain ⟨π, hπ, h1, h2⟩ := hδ.2.2 lam h.1 hδl
  exact ⟨π, ⟨hδ.2.1, h.isLim, hδl, hπ.setEmb, h1, h2⟩, h⟩

namespace IsSigmaEmb

variable {π lam : V} (h : IsSigmaEmb π δ lam)

include h

theorem isTrans_dom : IsTrans (Vs (succ lam)) := isTrans_Vs h.lim.1.succ

theorem isTrans_cod : IsTrans (Vs (succ (app π lam))) := isTrans_Vs h.isLim_map.1.succ

theorem self_mem : lam ∈ Vs (succ lam) := (ord_mem_Vs_iff h.lim.1.succ h.lim.1).2 (mem_succ.2 (.inr rfl))

theorem omega_mem_lam : omega ∈ lam := h.lim.1.trans h.omega_mem h.mem

theorem omega_mem_map : omega ∈ app π lam := by
  have h1 := (h.mem_iff (lc_mem_Vs_succ (ord_mem_Vs h.lim h.omega_mem_lam)) h.self_mem).2 h.omega_mem_lam
  rwa [h.map_eq h.omega_mem] at h1

/-- `λ` is a cardinal and `V_λ = H(λ)`. -/
theorem isCard : IsCard lam ∧ Hc lam = Vs lam := lc_Hc_eq_Vs h.lim fun _ hx => h.sig.sizeLt hx

/-- `π(λ)` is a cardinal and `V_{π(λ)} = H(π(λ))`. -/
theorem isCard_map : IsCard (app π lam) ∧ Hc (app π lam) = Vs (app π lam) := by
  refine lc_Hc_eq_Vs h.isLim_map ((injIn_Vs_iff h.isLim_map).1 ?_)
  have h1 := (h.emb.d0_iff h.isTrans_dom h.isTrans_cod
    (P := fun _ c => ∀ x, x ∈ c 0 → ∃ β, β ∈ c 1 ∧ InjIn (c 0) x β)
    (.ball ⟨_, fun _ _ => rfl⟩ (.bex ⟨_, fun _ _ => rfl⟩ (Woodin2019.D0.injIn ⟨_, fun _ _ => rfl⟩
      ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))) ![Vs lam, lam] fun i => by
        fin_cases i <;> [exact lc_Vs_mem_succ lam; exact h.self_mem]).2
    ((injIn_Vs_iff h.lim).2 fun _ hx => h.sig.sizeLt hx)
  change ∀ x, x ∈ app π (Vs lam) → ∃ β, β ∈ app π lam ∧ InjIn (app π (Vs lam)) x β at h1
  rwa [lc_map_Vs h.lim h.emb] at h1

theorem hD_of_mem {x : V} (hx : x ∈ hodIn (Vs (app π lam))) : HD ∅ x :=
  hD_of_mem_hodIn h.isCard_map.1 h.omega_mem_map h.isCard_map.2 hx

/-- `π(HOD^{V_λ}) = HOD^{V_{π(λ)}}`. -/
theorem map_hodIn : app π (hodIn (Vs lam)) = hodIn (Vs (app π lam)) := by
  have h1 := (h.emb.d0_iff h.isTrans_dom h.isTrans_cod
    (P := fun _ c => (∀ x, x ∈ c 0 → x ∈ c 1 ∧ RIn (c 1) S2.hD.{u}.choose fun _ => x) ∧
      ∀ x, x ∈ c 1 → (RIn (c 1) S2.hD.{u}.choose fun _ => x) → x ∈ c 0)
    (.and (.ball ⟨_, fun _ _ => rfl⟩ (.and (by prove_d0)
      (.rIn _ ⟨_, fun _ _ => rfl⟩ fun _ => ⟨_, fun _ _ => rfl⟩))) (.ball ⟨_, fun _ _ => rfl⟩
        (.imp (.rIn _ ⟨_, fun _ _ => rfl⟩ fun _ => ⟨_, fun _ _ => rfl⟩) (by prove_d0))))
    ![hodIn (Vs lam), Vs lam] fun i => by
      fin_cases i <;> [exact hodIn_mem_succ lam; exact lc_Vs_mem_succ lam]).2
    ⟨fun x hx => mem_hodIn.1 hx, fun x h1 h2 => mem_hodIn.2 ⟨h1, h2⟩⟩
  change (∀ x, x ∈ app π (hodIn (Vs lam)) → x ∈ app π (Vs lam) ∧ RIn (app π (Vs lam)) _ _) ∧
    ∀ x, x ∈ app π (Vs lam) → RIn (app π (Vs lam)) _ _ → x ∈ app π (hodIn (Vs lam)) at h1
  rw [lc_map_Vs h.lim h.emb] at h1
  exact SetModel.ext fun x => ⟨fun hx => mem_hodIn.2 (h1.1 x hx), fun hx =>
    h1.2 x (mem_hodIn.1 hx).1 (mem_hodIn.1 hx).2⟩

/-- `π` preserves the true `Σ₂` statements about elements of `V_λ`: they hold in `V_λ`, so their images hold in
`V_{π(λ)} = H(π(λ))`, and `Σ₂` formulas that are true in `H(π(λ))` are true in the universe. -/
theorem map_s2 {n : ℕ} {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : S2 P) {c : Fin n → V}
    (hc : ∀ i, c i ∈ Vs lam) (h1 : P ⟨V⟩ c) : P ⟨V⟩ fun i => app π (c i) := by
  obtain ⟨φ, hφ, h2⟩ := hP
  have h3 := (h.sig.2 φ hφ.isSigma3 c hc).2 ((h2 ⟨V⟩ c).1 h1)
  have h4 := h.emb.restrict h.isTrans_dom h.isTrans_cod (lc_Vs_mem_succ lam)
  have h5 := (h4.rIn φ c hc).2 h3
  rw [lc_map_Vs h.lim h.emb, show (fun i => app (SetModel.lam (Vs lam) (app π)) (c i)) =
    fun i => app π (c i) from funext fun i => app_lam (hc i)] at h5
  obtain ⟨h6, h7⟩ := h.isCard_map
  rw [← h7] at h5
  exact (h2 ⟨V⟩ _).2 (realize_of_rIn_Hc hφ h6 h.omega_mem_map (fun i => by rw [h7]; exact h.map_mem (hc i)) h5)

/-- For `T ∈ HOD^{V_{π(λ)}}` and ordinals `θ, σ < π(λ)` the set of all `α < σ` such that `T_α` is stationary
in `θ` belongs to `HOD^{V_{π(λ)}}`. This holds for `V_λ` in place of `V_{π(λ)}` since
`HOD^{V_λ} = HOD ∩ V_λ`, and `π` preserves the statement. -/
theorem exists_stationary {T θ σ : V} (hT : T ∈ hodIn (Vs (app π lam))) (hθ : θ ∈ app π lam)
    (hσ : σ ∈ app π lam) : ∃ x, x ∈ hodIn (Vs (app π lam)) ∧
      ∀ α, α ∈ x ↔ α ∈ σ ∧ IsStationary (app T α) θ := by
  have hD : D0 fun (A : ZModel.{u}) (c : Fin 3 → A) => ∀ T, T ∈ c 0 → ∀ θ, θ ∈ c 2 → ∀ σ, σ ∈ c 2 →
      ∃ x, x ∈ c 0 ∧ (∀ α, α ∈ x → α ∈ σ) ∧
        ∀ α, α ∈ σ → (α ∈ x ↔ RIn (c 1) P1.isStationary_app.{u}.choose ![T, α, θ]) := by
    refine .ball ⟨_, fun _ _ => rfl⟩ (.ball ⟨_, fun _ _ => rfl⟩ (.ball ⟨_, fun _ _ => rfl⟩
      (.bex ⟨_, fun _ _ => rfl⟩ (.and (by prove_d0) (.ball ⟨_, fun _ _ => rfl⟩ (.iff (by prove_d0) ?_))))))
    refine (D0.rIn _ (t := ![fun _ c => c 3, fun _ c => c 7, fun _ c => c 4]) ⟨1, fun _ _ => rfl⟩ fun i => by
      fin_cases i <;> exact ⟨_, fun _ _ => rfl⟩).congr fun A c => iff_of_eq (congrArg _ (funext fun i => ?_))
    fin_cases i <;> rfl
  have h1 : ∀ T, T ∈ hodIn (Vs lam) → ∀ θ, θ ∈ lam → ∀ σ, σ ∈ lam → ∃ x, x ∈ hodIn (Vs lam) ∧
      (∀ α, α ∈ x → α ∈ σ) ∧ ∀ α, α ∈ σ → (α ∈ x ↔ RIn (Vs lam) P1.isStationary_app.{u}.choose ![T, α, θ]) := by
    intro T hT θ hθ σ hσ
    obtain ⟨hTV, hTH⟩ := h.sig.mem_hodIn.1 hT
    have hO := h.lim.1
    have hm : ∀ α, α ∈ sep σ (fun α => IsStationary (app T α) θ) ↔ α ∈ σ ∧ IsStationary (app T α) θ :=
      fun α => mem_sep (by prove_def)
    refine ⟨_, h.sig.mem_hodIn.2 ⟨mem_Vs_of_subset (fun α hα => ((hm α).1 hα).1) (ord_mem_Vs h.lim hσ),
      HD.lc_of_ord (hO.mem hσ) (fun α hα => ((hm α).1 hα).1) (IsOD.op₃ (F := fun _ x y z => sep x fun α =>
        IsStationary (app y α) z) (by prove_up) (.ord (hO.mem hσ)) hTH.isOD (.ord (hO.mem hθ)))⟩,
      fun α hα => ((hm α).1 hα).1, fun α hα => ?_⟩
    rw [hm, and_iff_right hα, rIn_Vs_iff_of_p1 h.isCard.1 h.omega_mem_lam h.isCard.2
      P1.isStationary_app fun i => by
        fin_cases i <;> [exact hTV; exact ord_mem_Vs h.lim (hO.trans hα hσ); exact ord_mem_Vs h.lim hθ] ]
    rfl
  have h2 := (h.emb.d0_iff h.isTrans_dom h.isTrans_cod hD ![hodIn (Vs lam), Vs lam, lam] fun i => by
    fin_cases i <;> [exact hodIn_mem_succ lam; exact lc_Vs_mem_succ lam; exact h.self_mem]).2 h1
  obtain ⟨x, hx, h3, h4⟩ := h2 T (by change T ∈ app π (hodIn (Vs lam)); rwa [h.map_hodIn]) θ hθ σ hσ
  change x ∈ app π (hodIn (Vs lam)) at hx
  change ∀ α, α ∈ σ → (α ∈ x ↔ RIn (app π (Vs lam)) _ _) at h4
  rw [h.map_hodIn] at hx
  rw [lc_map_Vs h.lim h.emb] at h4
  have hO := h.isLim_map.1
  have h5 : ∀ α, α ∈ σ → (α ∈ x ↔ IsStationary (app T α) θ) := fun α hα => by
    rw [h4 α hα, rIn_Vs_iff_of_p1 h.isCard_map.1 h.omega_mem_map h.isCard_map.2 P1.isStationary_app fun i => by
      fin_cases i <;> [exact (mem_hodIn.1 hT).1; exact ord_mem_Vs h.isLim_map (hO.trans hα hσ);
        exact ord_mem_Vs h.isLim_map hθ] ]
    rfl
  exact ⟨x, hx, fun α => ⟨fun hα => ⟨h3 α hα, (h5 α (h3 α hα)).1 hα⟩, fun hα => (h5 α hα.1).2 hα.2⟩⟩

/-- **The image of an ordinal** (the key point of the proof of Theorem 6.33). Let `κ < λ` be an uncountable
regular cardinal, and let `⟨T_α | α < ρ⟩ ∈ HOD^{V_λ}` be a partition of `{α < κ | cof(α) = ω}` into
stationary sets. Let `θ = sup π[κ]`. For `l ≤ ρ` the set `π[l]` is the set of all `α < π(l)` such that
`π(T)_α` is stationary in `θ`, and so it belongs to `HOD^{V_{π(λ)}}`. -/
theorem image_mem {κ ρ T l : V} (hκ : IsReg κ) (hω : omega ∈ κ) (hκl : κ ∈ lam) (hρ : ρ ∈ lam)
    (hT : T ∈ hodIn (Vs lam)) (hTP : IsStatPart T ρ κ (cofOmega κ)) (hl : l ∈ lam) (hlρ : l ⊆ ρ) :
    repl l (app π) ∈ hodIn (Vs (app π lam)) := by
  have hO := h.lim.1
  have hL := h.isLim_map
  have hTV := (mem_hodIn.1 hT).1
  have hκV := ord_mem_Vs h.lim hκl
  have hj := h.isCofCont hκl
  have hordV : ∀ {α : V}, α ∈ lam → α ∈ Vs (succ lam) := fun hα => lc_mem_Vs_succ (ord_mem_Vs h.lim hα)
  have hlt : ∀ {α β : V}, α ∈ lam → β ∈ lam → (app π α ∈ app π β ↔ α ∈ β) := fun hα hβ =>
    h.mem_iff (hordV hα) (hordV hβ)
  -- the partition `π(T)`
  have h1 : IsStatPart (app π T) (app π ρ) (app π κ) (cofOmega (app π κ)) :=
    h.map_s2 S2.isStatPart (c := ![T, ρ, κ]) (fun i => by
      fin_cases i <;> [exact hTV; exact ord_mem_Vs h.lim hρ; exact hκV]) hTP
  have hS : app π (cofOmega κ) = cofOmega (app π κ) :=
    h.map_s2 S2.eq_cofOmega (c := ![cofOmega κ, κ]) (fun i => by
      fin_cases i <;> [exact mem_Vs_of_subset (fun x hx => (mem_cofOmega.1 hx).1) hκV; exact hκV]) rfl
  -- the supremum of `π[κ]`
  have hκπ : app π κ ∈ app π lam := (h.mem_iff (hordV hκl) h.self_mem).2 hκl
  have hκO : IsOrd (app π κ) := hL.1.mem hκπ
  have hθ : sUnion (repl κ (app π)) ∈ app π lam := by
    refine hj.isOrd_sup.mem_of_subset_of_mem hL.1 (fun z hz => ?_) hκπ
    obtain ⟨ξ, hξ, h2⟩ := hj.mem_sup.1 hz
    exact hκO.trans h2 ((hlt (hO.trans hξ hκl) hκl).2 hξ)
  have hlπ : app π l ∈ app π lam := (h.mem_iff (hordV hl) h.self_mem).2 hl
  have hlρ' : app π l ⊆ app π ρ := h.emb.subset h.isTrans_dom h.isTrans_cod (hordV hl) (hordV hρ) hlρ
  obtain ⟨x, hx, hxm⟩ := h.exists_stationary (T := app π T) (by
    rw [← h.map_hodIn]; exact (h.mem_iff (lc_mem_Vs_succ hTV) (hodIn_mem_succ lam)).2 hT) hθ hlπ
  convert hx using 1
  refine SetModel.ext fun α => ?_
  rw [hxm, mem_repl]
  have hTκV : ∀ {α}, α ∈ ρ → app T α ∈ Vs (succ lam) := fun hα => lc_mem_Vs_succ (mem_Vs_of_subset (fun x hx =>
    (mem_cofOmega.1 (hTP.subset _ hα x hx)).1) hκV)
  have hTκ : ∀ α, α ∈ ρ → ∀ ξ, ξ ∈ κ → (app π ξ ∈ app (app π T) (app π α) ↔ ξ ∈ app T α) :=
    fun α hα ξ hξ => by
      rw [← h.emb.app h.isTrans_dom h.isTrans_cod (lc_mem_Vs_succ hTV) (hordV (hO.trans hα hρ)) (hTκV hα)]
      exact h.mem_iff (hordV (hO.trans hξ hκl)) (hTκV hα)
  constructor
  · rintro ⟨α, hα, rfl⟩
    refine ⟨(hlt (hO.trans hα hl) hl).2 hα, fun C hC => ?_⟩
    have hαρ := hlρ α hα
    obtain ⟨ξ, hξ, h5⟩ := hj.exists_map_mem_club (hκ.smallCard hω) (hTP.stationary α hαρ) (hTP.subset α hαρ) hC
    exact ⟨_, (hTκ α hαρ ξ (mem_cofOmega.1 (hTP.subset α hαρ ξ hξ)).1).2 hξ, h5⟩
  · rintro ⟨hα, h5⟩
    have hαρ := hlρ' α hα
    obtain ⟨C, hC, h6⟩ := hj.lc_exists_club hκ.1
    obtain ⟨x, hx, hxC⟩ := h5 C hC
    obtain ⟨ξ, hξ, rfl⟩ := h6 x _ hxC (h1.subset _ hαρ x hx)
    have h7 : ξ ∈ cofOmega κ := by
      have h7 := h1.subset _ hαρ _ hx
      rwa [← hS, h.mem_iff (hordV (hO.trans hξ hκl)) (lc_mem_Vs_succ
        (mem_Vs_of_subset (fun x hx => (mem_cofOmega.1 hx).1) hκV))] at h7
    obtain ⟨β, hβ, h8⟩ := hTP.cover ξ h7
    obtain rfl : α = app π β := by
      by_contra hne
      exact eq_empty_iff.1 (h1.disjoint _ _ hαρ ((hlt (hO.trans hβ hρ) hρ).2 hβ) hne) (app π ξ)
        (mem_inter.2 ⟨hx, (hTκ β hβ ξ hξ).2 h8⟩)
    exact ⟨β, (hlt (hO.trans hβ hρ) hl).1 hα, rfl⟩

/-- Assume the HOD Hypothesis. For every ordinal `l` with `δ < l < λ` there is a `δ`-complete normal fine
ultrafilter `U` on `P_δ(l)` with `P_δ(l) ∩ HOD ∈ U` and `U ∩ HOD ∈ HOD`. It is the set of all `A ⊆ P_δ(l)` with
`π[l] ∈ π(A)`. -/
theorem exists_measure (hH : HODHypothesis V) {l : V} (hl : l ∈ lam) (hδl : δ ∈ l) :
    ∃ U, IsNormalMeasure U δ l ∧ sep (Pk δ l) (HD ∅) ∈ U ∧ HD ∅ (sep U (HD ∅)) := by
  have hO := h.lim.1
  have hL := h.isLim_map
  have hlO := hO.mem hl
  have hδO := hO.mem h.mem
  have hlV := ord_mem_Vs h.lim hl
  have hPV : Pk δ l ∈ Vs lam :=
    mem_Vs_of_subset (fun x hx => mem_power.2 (mem_Pk.1 hx).1) (power_mem_Vs h.lim hlV)
  have hordV : ∀ {α : V}, α ∈ lam → α ∈ Vs (succ lam) := fun hα => lc_mem_Vs_succ (ord_mem_Vs h.lim hα)
  have hlt : ∀ {α β : V}, α ∈ lam → β ∈ lam → (app π α ∈ app π β ↔ α ∈ β) := fun hα hβ =>
    h.mem_iff (hordV hα) (hordV hβ)
  -- an enumeration `F ∈ HOD` of `P(P_δ(l)) ∩ HOD` of length `γ < λ`
  have hQm : ∀ x, x ∈ sep (power (Pk δ l)) (HD ∅) ↔ x ⊆ Pk δ l ∧ HD ∅ x := fun x => by
    rw [mem_sep (by prove_def), mem_power]
  have hQ : HD ∅ (sep (power (Pk δ l)) (HD ∅)) := .of_subset (IsOD.op₂ (F := fun _ x y =>
    sep (power (Pk x y)) (HD ∅)) (by unfold SetModel.Pk; prove_up) (.ord hδO) (.ord hlO))
      fun x hx => ((hQm x).1 hx).2
  generalize sep (power (Pk δ l)) (HD ∅) = Q at hQm hQ
  have hQV : Q ∈ Vs lam :=
    mem_Vs_of_subset (fun x hx => mem_power.2 ((hQm x).1 hx).1) (power_mem_Vs h.lim hPV)
  obtain ⟨γ, F, hγ, hF, ⟨⟨hF1, -⟩, hF2⟩, hγl⟩ := (isInnerModel_HD (∅ : V)).exists_enum hQ
  replace hγl : γ ∈ lam := hγl _ h.isCard.1 (h.sig.sizeLt hQV)
  have hFV : F ∈ Vs lam := mem_Vs_of_subset hF1.1 (prod_mem_Vs h.lim (ord_mem_Vs h.lim hγl) hQV)
  obtain ⟨ρ, hρ, hγρ, hlρ⟩ : ∃ ρ, ρ ∈ lam ∧ γ ⊆ ρ ∧ l ⊆ ρ := by
    rcases hγ.mem_or_subset hlO with h1 | h1
    · exact ⟨l, hl, hlO.1 γ h1, Subset.refl l⟩
    · exact ⟨γ, hγl, Subset.refl γ, h1⟩
  obtain ⟨κ, T, hκl, hκ, hω, hρκ, hT, hTP⟩ := h.sig.exists_partition hH hρ
    ((hO.mem hρ).lc_empty_mem (hlρ δ hδl))
  -- the sets `π[ρ]` and `π[l]` belong to `HOD^{V_{π(λ)}}`
  have hP := h.hD_of_mem (h.image_mem hκ hω hκl hρ hT hTP hρ (Subset.refl ρ))
  have hs := h.image_mem hκ hω hκl hρ hT hTP hl hlρ
  have hs' : repl l (app π) = repl ρ (app π) ∩ app π l := SetModel.ext fun z => by
    rw [mem_inter, mem_repl, mem_repl]
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      exact ⟨⟨ξ, hlρ ξ hξ, rfl⟩, (hlt (hO.trans hξ hl) hl).2 hξ⟩
    · rintro ⟨⟨ξ, hξ, rfl⟩, h1⟩
      exact ⟨ξ, (hlt (hO.trans hξ hρ) hl).1 h1, rfl⟩
  have hπ : ∀ ξ η, ξ ∈ ρ → η ∈ ρ → (app π ξ ∈ app π η ↔ ξ ∈ η) := fun ξ η hξ hη =>
    hlt (hO.trans hξ hρ) (hO.trans hη hρ)
  have hU := lc_isNormalMeasure_der h.lim h.emb hδO h.mem hl (fun α hα => h.map_eq hα)
    ((h.isOrd_map (ord_mem_Vs h.lim h.mem) hδO).trans hl h.lt)
  have hsK : repl l (app π) ∈ app π (Pk δ l) := (mem_der.1 (hU.mono _ _ (hU.fine δ hδl)
    (hU.subset _ (hU.fine δ hδl)) (Subset.refl _))).2
  refine ⟨_, hU, mem_der.2 ⟨fun x hx => ((mem_sep (by prove_def)).1 hx).1, ?_⟩, ?_⟩
  · -- `π(P_δ(l) ∩ HOD) = π(P_δ(l)) ∩ HOD^{V_{π(λ)}}`
    have h1 := (h.emb.d0_iff h.isTrans_dom h.isTrans_cod
      (P := fun _ c => ∀ x, x ∈ c 0 → x ∈ c 1 → x ∈ c 2) (by prove_d0)
      ![Pk δ l, hodIn (Vs lam), sep (Pk δ l) (HD ∅)] fun i => by
        fin_cases i <;> [exact lc_mem_Vs_succ hPV; exact hodIn_mem_succ lam; exact lc_mem_Vs_succ
          (mem_Vs_of_subset (fun x hx => ((mem_sep (by prove_def)).1 hx).1) hPV)]).2
      fun x h1 h2 => (mem_sep (by prove_def)).2 ⟨h1, (h.sig.mem_hodIn.1 h2).2⟩
    refine h1 _ hsK ?_
    change _ ∈ app π (hodIn (Vs lam))
    rwa [h.map_hodIn]
  · -- the function `π(F)` belongs to HOD
    have hF' : HD (∅ : V) (app π F) := h.map_s2 S2.hD (c := ![F]) (fun i => by fin_cases i; exact hFV) hF
    have hπγ : IsOrd (app π γ) := h.isOrd_map (ord_mem_Vs h.lim hγl) hγ
    have hπl : IsOrd (app π l) := h.isOrd_map hlV hlO
    have happ : ∀ i, i ∈ γ → app π (app F i) = app (app π F) (app π i) := fun i hi =>
      h.emb.app h.isTrans_dom h.isTrans_cod (lc_mem_Vs_succ hFV) (hordV (hO.trans hi hγl))
        (lc_mem_Vs_succ (mem_Vs_of_subset ((hQm _).1 (hF1.app_mem hi)).1 hPV))
    have hcol : ∀ {i}, i ∈ ρ → col (repl ρ (app π)) (app π i) = i := fun hi => lc_col_repl (hO.mem hρ) hπ hi
    have hrep : ∀ {y}, y ∈ repl ρ (app π) ↔ ∃ i, i ∈ ρ ∧ y = app π i := mem_repl
    generalize repl ρ (app π) = P at hP hs' hcol hrep
    have hD : HD ∅ (sep Q fun x => ∃ y, y ∈ P ∧ y ∈ app π γ ∧ x = app F (col P y) ∧
        P ∩ app π l ∈ app (app π F) y) := by
      refine .of_subset (IsOD.of_UT (f := fun _ c => sep (c 0) fun x => ∃ y, y ∈ c 1 ∧ y ∈ c 2 ∧
        x = app (c 3) (col (c 1) y) ∧ c 1 ∩ c 4 ∈ app (c 5) y) (by prove_up)
        (c := ![Q, P, app π γ, F, app π l, app π F]) fun i => ?_) fun x hx =>
          hQ.mem ((mem_sep (by prove_def)).1 hx).1
      fin_cases i
      exacts [hQ.isOD, hP.isOD, .ord hπγ, hF.isOD, .ord hπl, hF'.isOD]
    convert hD using 1
    refine SetModel.ext fun x => ?_
    rw [mem_sep (by prove_def), mem_sep (by prove_def), hQm, mem_der, ← hs']
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, h3⟩, ?_⟩
      obtain ⟨i, hi, rfl⟩ := hF2 x ((hQm x).2 ⟨h1, h3⟩)
      have hiρ := hγρ i hi
      exact ⟨app π i, hrep.2 ⟨i, hiρ, rfl⟩, (hlt (hO.trans hi hγl) hγl).2 hi, by rw [hcol hiρ], happ i hi ▸ h2⟩
    · rintro ⟨⟨h1, h3⟩, y, hy, hyγ, rfl, h2⟩
      obtain ⟨i, hiρ, rfl⟩ := hrep.1 hy
      have hi := (hlt (hO.trans hiρ hρ) hγl).1 hyγ
      rw [hcol hiρ] at h1 h3 ⊢
      exact ⟨⟨h1, happ i hi ▸ h2⟩, h3⟩

/-- If a regular cardinal `κ` with `ω < κ < λ` is not `ω`-strongly measurable in HOD, then the regular
cardinal `π(κ)` is not `ω`-strongly measurable in HOD. In `V_λ` every ordinal `μ < κ`, `μ ≠ 0`, such that
`P(μ) ∩ HOD^{V_λ}` has size less than `κ` has a partition of `{α < κ | cof(α) = ω}` into `μ` stationary sets
in `HOD^{V_λ}`. So this holds for `π(κ)` in `V_{π(λ)}`. Since `HOD^{V_{π(λ)}} ⊆ HOD`, it follows for `π(κ)`
and HOD. -/
theorem not_isOmegaStronglyMeasurable_map {κ : V} (hκl : κ ∈ lam) (hκ : IsReg κ) (hω : omega ∈ κ)
    (hn : ¬ IsOmegaStronglyMeasurable κ) : IsReg (app π κ) ∧ ¬ IsOmegaStronglyMeasurable (app π κ) := by
  have hO := h.lim.1
  have hκV := ord_mem_Vs h.lim hκl
  have hSV : cofOmega κ ∈ Vs lam := mem_Vs_of_subset (fun x hx => (mem_cofOmega.1 hx).1) hκV
  have hκ' : IsReg (app π κ) := h.map_s2 P1.isReg.s2 (c := ![κ]) (fun i => by fin_cases i; exact hκV) hκ
  have hS : app π (cofOmega κ) = cofOmega (app π κ) :=
    h.map_s2 S2.eq_cofOmega (c := ![cofOmega κ, κ]) (fun i => by fin_cases i <;> [exact hSV; exact hκV]) rfl
  have hκπ : app π κ ∈ app π lam := (h.mem_iff (lc_mem_Vs_succ hκV) h.self_mem).2 hκl
  refine ⟨hκ', fun ⟨_, _, μ, hμ, h0, ⟨β, hβ, g, _, hg⟩, h4⟩ => h4 ?_⟩
  have hD : D0 fun (A : ZModel.{u}) (c : Fin 4 → A) => ∀ μ, μ ∈ c 2 → (∃ z, z ∈ μ ∧ z = z) →
      (∃ Q, Q ∈ c 0 ∧ (∀ s, s ∈ c 1 → (∀ z, z ∈ s → z ∈ μ) → s ∈ Q) ∧ ∃ β, β ∈ c 2 ∧ InjIn (c 0) Q β) →
        ∃ T, T ∈ c 1 ∧ RIn (c 0) P1.isStatPart.{u}.choose ![T, μ, c 2, c 3] := by
    refine .ball ⟨_, fun _ _ => rfl⟩ (.imp (by prove_d0) (.imp (.bex ⟨_, fun _ _ => rfl⟩ (.and (by prove_d0)
      (.bex ⟨_, fun _ _ => rfl⟩ (Woodin2019.D0.injIn ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩
        ⟨_, fun _ _ => rfl⟩)))) (.bex ⟨_, fun _ _ => rfl⟩ ?_)))
    refine (D0.rIn _ (t := ![fun _ c => c 5, fun _ c => c 4, fun _ c => c 2, fun _ c => c 3])
      ⟨0, fun _ _ => rfl⟩ fun i => by fin_cases i <;> exact ⟨_, fun _ _ => rfl⟩).congr fun A c =>
        iff_of_eq (congrArg _ (funext fun i => ?_))
    fin_cases i <;> rfl
  have h5 := (h.emb.d0_iff h.isTrans_dom h.isTrans_cod hD ![Vs lam, hodIn (Vs lam), κ, cofOmega κ] fun i => by
    fin_cases i <;> [exact lc_Vs_mem_succ lam; exact hodIn_mem_succ lam; exact lc_mem_Vs_succ hκV;
      exact lc_mem_Vs_succ hSV]).2 (by
    rintro μ hμ ⟨z, hz, -⟩ ⟨Q, hQ, hQμ, β, hβ, hi⟩
    change μ ∈ κ at hμ
    change β ∈ κ at hβ
    change ∀ s, s ∈ hodIn (Vs lam) → (∀ z, z ∈ s → z ∈ μ) → s ∈ Q at hQμ
    obtain ⟨g, -, hg⟩ := injIn_iff.1 hi
    have hμl := hO.trans hμ hκl
    have hm : ∀ x, x ∈ sep (power μ) (HD ∅) ↔ x ⊆ μ ∧ HD ∅ x := fun x => by
      rw [mem_sep (by prove_def), mem_power]
    have hR : HD ∅ (sep (power μ) (HD ∅)) := .of_subset (IsOD.op₁ (F := fun _ x =>
      sep (power x) (HD ∅)) (by prove_up) (.ord (hO.mem hμl))) fun x hx => ((hm x).1 hx).2
    have h6 : SizeLtIn (HD ∅) (sep (power μ) (HD ∅)) κ :=
      ((isInnerModel_HD ∅).sizeLtIn_iff_sizeLt hR hκ.isCard).2 ⟨β, hβ, LeC.trans (leC_of_subset fun x hx =>
        hQμ x (h.sig.mem_hodIn.2 ⟨mem_Vs_of_subset ((hm x).1 hx).1 (ord_mem_Vs h.lim hμl),
          ((hm x).1 hx).2⟩) ((hm x).1 hx).1) ⟨g, hg⟩⟩
    by_contra h7
    refine hn ⟨hκ, hω, μ, hμ, (hO.mem hμl).lc_empty_mem hz, h6, fun ⟨T, hT, hT'⟩ => h7 ?_⟩
    have hTV : T ∈ Vs lam := mem_Vs_of_subset (hT'.isFn.isFunc fun α hα => mem_power.2 (Subset.trans
      (hT'.subset α hα) fun x hx => (mem_cofOmega.1 hx).1)).1 (prod_mem_Vs h.lim
        (ord_mem_Vs h.lim hμl) (power_mem_Vs h.lim hκV))
    exact ⟨T, h.sig.mem_hodIn.2 ⟨hTV, hT⟩, (rIn_Vs_iff_of_p1 h.isCard.1 h.omega_mem_lam h.isCard.2 P1.isStatPart
      fun i => by fin_cases i <;> [exact hTV; exact ord_mem_Vs h.lim hμl; exact hκV; exact hSV]).2 hT'⟩)
  have hL := h.isLim_map
  have hμl := hL.1.trans hμ hκπ
  have hμV := ord_mem_Vs hL hμl
  have hm : ∀ x, x ∈ sep (power μ) (HD ∅) ↔ x ⊆ μ ∧ HD ∅ x := fun x => by
    rw [mem_sep (by prove_def), mem_power]
  have hQ : sep (power μ) (HD ∅) ∈ Vs (app π lam) :=
    mem_Vs_of_subset (fun x hx => mem_power.2 ((hm x).1 hx).1) (power_mem_Vs hL hμV)
  obtain ⟨T, hT, hT'⟩ := h5 μ hμ ⟨∅, h0, rfl⟩ ⟨sep (power μ) (HD ∅), by
      change _ ∈ app π (Vs lam); rwa [lc_map_Vs h.lim h.emb], fun s hs hsμ => (hm s).2 ⟨hsμ, h.hD_of_mem (by
        rw [← h.map_hodIn]; exact hs)⟩, β, hβ, by
      change InjIn (app π (Vs lam)) _ _
      rw [lc_map_Vs h.lim h.emb]
      exact injIn_iff.2 ⟨g, mem_Vs_of_subset hg.1.1
        (prod_mem_Vs hL hQ (ord_mem_Vs hL (hL.1.trans hβ hκπ))), hg⟩⟩
  change T ∈ app π (hodIn (Vs lam)) at hT
  change RIn (app π (Vs lam)) _ ![T, μ, app π κ, app π (cofOmega κ)] at hT'
  rw [h.map_hodIn] at hT
  rw [lc_map_Vs h.lim h.emb, hS, rIn_Vs_iff_of_p1 h.isCard_map.1 h.omega_mem_map h.isCard_map.2 P1.isStatPart
    fun i => by
      fin_cases i <;> [exact (mem_hodIn.1 hT).1; exact hμV; exact ord_mem_Vs hL hκπ;
        exact mem_Vs_of_subset (fun x hx => (mem_cofOmega.1 hx).1) (ord_mem_Vs hL hκπ)] ] at hT'
  exact ⟨T, h.hD_of_mem hT, hT'⟩

end IsSigmaEmb

/-! ### The conclusions -/

/-- Let `δ` be an extendible cardinal and assume the HOD Hypothesis. For every ordinal `l > δ` there is a
`δ`-complete normal fine ultrafilter `U` on `P_δ(l)` with `P_δ(l) ∩ HOD ∈ U` and `U ∩ HOD ∈ HOD`.

Let `λ > δ` be such that `V_λ ≺_{Σ₃} V`. For `l < λ` this is `IsSigmaEmb.exists_measure`. The failure of the
conclusion at `l` is a `Σ₃` relation between `δ` and `l`. If it holds for some `l`, then it holds for some
`l < λ`, a contradiction. -/
theorem lc_exists_measure_of_isSigma3Elem (hδ : IsExtendible δ) (hH : HODHypothesis V) {l : V} (hl : IsOrd l)
    (hδl : δ ∈ l) : ∃ U, IsNormalMeasure U δ l ∧ sep (Pk δ l) (HD ∅) ∈ U ∧ HD ∅ (sep U (HD ∅)) := by
  obtain ⟨lam, hs, hδlam⟩ := exists_isSigma3Elem hδ.1.1.1
  obtain ⟨π, h⟩ := lc_exists_isSigmaEmb hδ hs hδlam
  by_contra hne
  obtain ⟨l, hlV, ⟨hl, hδl⟩, h1⟩ := hs.exists_mem (n := 1) S3.no_measure (c := ![δ])
    (fun i => by fin_cases i; exact ord_mem_Vs h.lim hδlam) ⟨l, ⟨hl, hδl⟩, hne⟩
  exact h1 (h.exists_measure hH ((ord_mem_Vs_iff hs.1 hl).1 hlV) hδl)

/-- Let `δ` be an extendible cardinal. If some regular cardinal `κ ≥ δ` is not `ω`-strongly measurable in
HOD, then the HOD Hypothesis holds. For an ordinal `η` let `λ > κ, η` be such that `V_λ ≺_{Σ₃} V`, and let
`π : V_{λ+1} → V_{π(λ)+1}` have critical point `δ` and `π(δ) > λ`. Then `π(κ) > η` is not `ω`-strongly
measurable in HOD. -/
theorem lc_hodHypothesis_of_isSigma3Elem (hδ : IsExtendible δ) {κ : V} (hκ : IsReg κ) (hδκ : δ ⊆ κ)
    (hn : ¬ IsOmegaStronglyMeasurable κ) : HODHypothesis V := by
  intro η hη
  obtain ⟨a, ha, h1, h2⟩ := lc_exists_ord₂ hη hκ.1.1
  obtain ⟨lam, hs, hal⟩ := exists_isSigma3Elem ha
  have hκl := hκ.1.1.mem_of_subset_of_mem hs.1 h2 hal
  have hδO := hδ.1.1.1
  obtain ⟨π, h⟩ := lc_exists_isSigmaEmb hδ hs (hδO.mem_of_subset_of_mem hs.1 hδκ hκl)
  obtain ⟨h3, h4⟩ := h.not_isOmegaStronglyMeasurable_map hκl hκ (hδκ _ hδ.2.1) hn
  refine ⟨app π κ, h3.1.1.trans (hη.mem_of_subset_of_mem hs.1 h1 hal) ?_, h3, h4⟩
  -- `λ < π(δ) ≤ π(κ)`
  exact h.emb.subset h.isTrans_dom h.isTrans_cod (lc_mem_Vs_succ (ord_mem_Vs h.lim h.mem))
    (lc_mem_Vs_succ (ord_mem_Vs h.lim hκl)) hδκ _ h.lt

end Woodin2019
