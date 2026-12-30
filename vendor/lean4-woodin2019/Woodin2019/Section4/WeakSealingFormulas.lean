module

public import Woodin2019.Section4.InterpretationEmbedding
public import Woodin2019.Section4.UncodedReal

/-!
# The embedding `π_GH` and all formulas (Section 4)

Let `W` be an extension of `V` in which every universally Baire set of `V` has an interpretation. Suppose that
`Γ^∞ = P(ℝ) ∩ L(Γ^∞, ℝ)` in both models, and that the function `A ↦ A_W` preserves the truth in `L(Γ^∞, ℝ)`.
Then the embedding `π_GH` of `L_Θ(Γ^∞, ℝ)` preserves all formulas (`cs_isFmlEmb_of_truth`).

* `cs_mem_lTh_iff_code`: the elements of `L_Θ(Γ^∞, ℝ)` are the elements of the transitive sets that are coded by
  universally Baire sets.
* `cs_cLTh_iff`: if `Γ^∞ = P(ℝ) ∩ L(Γ^∞, ℝ)`, then `L_Θ(Γ^∞, ℝ)` is defined in the model `L(Γ^∞, ℝ)`, by a formula
  without parameters: its elements are the elements of the transitive sets that are coded by sets of reals.
* `cs_exists_lTh_formula`: so the truth of a formula in `L_Θ(Γ^∞, ℝ)`, at the sets with the codes `r(i)` for the
  universally Baire set `E₀`, is given by a formula in `L(Γ^∞, ℝ)` with the parameters `E₀` and `{r(i)}`.

The embedding `π_GH` carries the set with the code `r` for `E₀` to the set with the code `r` for the
interpretation of `E₀` (`IsPiGH.app_eq`), and the interpretation of `{r}` is `{r}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u v

/-! ### Relativized formulas and end embeddings -/

/-- The truth of a formula in a class is preserved by an end embedding onto a class that contains it. -/
theorem cs_rC_emb {A : Type u} {B : Type v} [L.Structure A] [L.Structure B] (e : EndEmb A B) {N : A → Prop}
    {M : B → Prop} (h1 : ∀ x, M (e x) ↔ N x) (h2 : ∀ y, M y → ∃ x, e x = y) {n : ℕ}
    (φ : L.BoundedFormula Empty n) : ∀ c : Fin n → A, RC M φ (fun i => e (c i)) ↔ RC N φ c := by
  have ht : ∀ {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) (c : Fin n → A), tv t (fun i => e (c i)) = e (tv t c) :=
    fun t c => by
      cases t with
      | var x => cases x with
        | inl x => exact x.elim
        | inr i => rfl
      | func f _ => cases f
  induction φ with
  | falsum => exact fun _ => Iff.rfl
  | equal s t => exact fun c => by unfold RC; rw [ht, ht, e.eq_iff]
  | rel r ts =>
    cases r
    exact fun c => by
      change tv (ts 0) _ ∈ tv (ts 1) _ ↔ tv (ts 0) _ ∈ tv (ts 1) _
      rw [ht, ht, e.mem_iff]
  | imp _ _ h3 h4 => exact fun c => imp_congr (h3 c) (h4 c)
  | @all n φ h =>
    intro c
    have h3 : ∀ x, (Fin.snoc (fun i => e (c i)) (e x) : Fin (n + 1) → B) =
        fun i => e ((Fin.snoc c x : Fin (n + 1) → A) i) := fun x => by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    constructor
    · intro h4 x hx
      have h5 := h4 (e x) ((h1 x).2 hx)
      rw [h3] at h5
      exact (h _).1 h5
    · intro h4 y hy
      obtain ⟨x, rfl⟩ := h2 y hy
      rw [h3]
      exact (h _).2 (h4 x ((h1 x).1 hy))

/-- The truth of a formula in a set is absolute. -/
theorem cs_rC_mem_emb {A : Type u} {B : Type v} [L.Structure A] [L.Structure B] (e : EndEmb A B) (N : A) {n : ℕ}
    (φ : L.BoundedFormula Empty n) (c : Fin n → A) :
    RC (· ∈ e N) φ (fun i => e (c i)) ↔ RC (· ∈ N) φ c :=
  cs_rC_emb e (fun _ => e.mem_iff) (fun _ hy => let ⟨x, _, hx⟩ := e.mem_map.1 hy; ⟨x, hx.symm⟩) φ c

/-! ### The definition of `L_Θ(Γ^∞, ℝ)` -/

section Class

variable {V : Type u} [L.Structure V]

/-- The element `y` belongs to a transitive set that is coded by a set of reals. -/
def CsLTh [IsZF V] (y : V) : Prop := ∃ E N f, E ⊆ Rl V ∧ IsTCode E N f ∧ y ∈ N

theorem cs_up_cLTh : UP.{u} fun (A : ZModel.{u}) (c : Fin 1 → A) => CsLTh (c 0) := by
  unfold CsLTh; simp only [isTCode_iff]; prove_up

variable [IsZFC V]

/-- Finitely many elements of `L_Θ(Γ^∞, ℝ)` are elements of one transitive set that is coded by a universally
Baire set. -/
theorem cs_exists_ub_tcode (hW : ManyWoodin V) {n : ℕ} {c : Fin n → V} (hc : ∀ i, c i ∈ LTh V) :
    ∃ E N f : V, IsUB E ∧ IsTCode E N f ∧ ∀ i, c i ∈ N := by
  obtain ⟨C, T, hC, hT, h1⟩ := ld_exists_small_tuple hW hc
  obtain ⟨φ, -, h2⟩ := ld_exists_ub_code hW (n := 0) (P := fun _ c => c 0 = c 0)
    (.of_d0 (.eq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))
  obtain ⟨E, N, f, hE, h3, h4, -⟩ := h2 hC hT Fin.elim0 ∅ (fun i => i.elim0) (InL.ord _ isOrd_empty) rfl
  exact ⟨E, N, f, hE, h3, fun i => h4 _ (h1 i)⟩

/-- The elements of a transitive set that is coded by a universally Baire set are in `L_Θ(Γ^∞, ℝ)`. -/
theorem IsTCode.cs_mem_lTh {E N f x : V} (hE : IsUB E) (h : IsTCode E N f) (hx : x ∈ N) : x ∈ LTh V :=
  let ⟨_, hT, hNT, _⟩ := h.exists_small hE.1
  hT.mem_lTh hE (hNT _ hx)

/-- The elements of `L_Θ(Γ^∞, ℝ)` are the elements of the transitive sets that are coded by universally Baire
sets. -/
theorem cs_mem_lTh_iff_code (hW : ManyWoodin V) {x : V} :
    x ∈ LTh V ↔ ∃ E N f : V, IsUB E ∧ IsTCode E N f ∧ x ∈ N := by
  refine ⟨fun h => ?_, fun ⟨E, N, f, hE, h, hx⟩ => h.cs_mem_lTh hE hx⟩
  obtain ⟨E, N, f, hE, h1, h2⟩ := cs_exists_ub_tcode hW (c := ![x]) (by simpa using h)
  exact ⟨E, N, f, hE, h1, h2 0⟩

/-- A universally Baire set that codes a transitive set, this set and its function are in `L(Γ^∞, ℝ)`. -/
theorem IsTCode.cs_lGam {E N f : V} (hE : IsUB E) (h : IsTCode E N f) : LGam V E ∧ LGam V N ∧ LGam V f := by
  obtain ⟨T, hT, -, hN, hf, -⟩ := h.exists_small hE.1
  have h1 : LGam V E := (inL_right _ _).mem (mem_uBs.2 hE)
  have h2 : ∀ z, z ∈ T → LGam V z := fun z hz =>
    InL.trans (InL.opair_mem h1 (inL_left _ _)) (hT.mem hz)
  exact ⟨h1, h2 _ hN, h2 _ hf⟩

/-- **The set `L_Θ(Γ^∞, ℝ)` in the model `L(Γ^∞, ℝ)`.** If `Γ^∞ = P(ℝ) ∩ L(Γ^∞, ℝ)`, then the elements of
`L_Θ(Γ^∞, ℝ)` are the elements of the transitive sets that are coded by sets of reals in `L(Γ^∞, ℝ)`. -/
theorem cs_cLTh_iff (hW : ManyWoodin V) (hS : Sealed V) {y : classSub (LGam V)} :
    CsLTh y ↔ (y : V) ∈ LTh V := by
  obtain ⟨e, hev⟩ : ∃ e : EndEmb (classSub (LGam V)) V, ∀ z, e z = z := ⟨InL.emb _, fun _ => rfl⟩
  have hR : e (Rl _) = Rl V := (hev _).trans Seal.coe_Rl_uBs
  rw [cs_mem_lTh_iff_code hW]
  constructor
  · rintro ⟨E, N, f, hE, h, hy⟩
    refine ⟨e E, e N, e f, (hS _).2 ⟨by rw [hev]; exact E.2, hR ▸ e.subset_iff.2 hE⟩,
      (ld_isTCode_emb e hR).2 h, ?_⟩
    rw [← hev]; exact e.mem_iff.2 hy
  · rintro ⟨E, N, f, hE, h, hy⟩
    obtain ⟨h1, h2, h3⟩ := h.cs_lGam hE
    refine ⟨⟨E, h1⟩, ⟨N, h2⟩, ⟨f, h3⟩, ?_, (ld_isTCode_emb e hR).1 ?_, ?_⟩
    · rw [← e.subset_iff, hR, hev]; exact hE.1
    · rw [hev, hev, hev]; exact h
    · rw [← e.mem_iff, hev, hev]; exact hy

end Class

/-- **Formulas in `L_Θ(Γ^∞, ℝ)`.** For every formula `φ` there is a formula `ψ` such that, for all models with
`Γ^∞ = P(ℝ) ∩ L(Γ^∞, ℝ)` and a proper class of Woodin cardinals, `φ` is true in `L_Θ(Γ^∞, ℝ)` at the sets with the
codes `r(i)` for the universally Baire set `E₀` exactly if `ψ` is true in `L(Γ^∞, ℝ)` at the sets `{r(i)}` and
`E₀`. -/
theorem cs_exists_lTh_formula {n : ℕ} (φ : L.BoundedFormula Empty n) :
    ∃ ψ : L.BoundedFormula Empty (n + 1), ∀ (V : Type u) [L.Structure V] [IsZFC V], ManyWoodin V → Sealed V →
      ∀ {E N f : V}, IsUB E → IsTCode E N f → ∀ r : Fin n → V, (∀ i, r i ∈ Rl V) →
        (RC (LGam V) ψ (Fin.snoc (fun i => upair (r i) (r i)) E) ↔ RC (· ∈ LTh V) φ fun i => app f (r i)) := by
  have hP : UP.{u} fun (A : ZModel.{u}) (c : Fin (n + 1) → A) => ∃ N f, IsTCode (c (Fin.last n)) N f ∧
      RC (fun y => CsLTh y) φ fun i => app f (sUnion (c i.castSucc)) := by
    have h1 : UP.{u} fun (A : ZModel.{u}) (c : Fin (n + 1 + 1 + 1) → A) =>
        RC (fun y => CsLTh y) φ fun i => app (c (Fin.last _)) (sUnion (c i.castSucc.castSucc.castSucc)) :=
      UP.rC (N := fun _ _ y => CsLTh y) (cs_up_cLTh.rename fun _ => (1 : Fin 2)) φ (p := fun _ c => c 0) (.var _)
        fun i => by prove_up
    refine .ex (.ex (.and ?_ (h1.congr fun A c => ?_)))
    · simp only [isTCode_iff]; prove_up
    · rfl
  obtain ⟨ψ, hψ⟩ := hP
  refine ⟨ψ, fun V _ _ hW hS E N f hE h r hr => ?_⟩
  obtain ⟨e, hev⟩ : ∃ e : EndEmb (classSub (LGam V)) V, ∀ z, e z = z := ⟨InL.emb _, fun _ => rfl⟩
  have hR : e (Rl _) = Rl V := (hev _).trans Seal.coe_Rl_uBs
  obtain ⟨h1, h2, h3⟩ := h.cs_lGam hE
  obtain ⟨r, rfl⟩ : ∃ r' : Fin n → classSub (LGam V), (fun i => (r' i : V)) = r :=
    ⟨fun i => ⟨r i, (inL_left _ _).mem (hr i)⟩, rfl⟩
  obtain ⟨E, rfl⟩ : ∃ E' : classSub (LGam V), (E' : V) = E := ⟨⟨E, h1⟩, rfl⟩
  obtain ⟨N, rfl⟩ : ∃ N' : classSub (LGam V), (N' : V) = N := ⟨⟨N, h2⟩, rfl⟩
  obtain ⟨f, rfl⟩ : ∃ f' : classSub (LGam V), (f' : V) = f := ⟨⟨f, h3⟩, rfl⟩
  simp only [← hev] at hE h hr ⊢
  rw [ld_isTCode_emb e hR] at h
  have h4 : (Fin.snoc (fun i => upair (e (r i)) (e (r i))) (e E) : Fin (n + 1) → V) =
      fun i => (((Fin.snoc (fun i => upair (r i) (r i)) E : Fin (n + 1) → classSub (LGam V)) i :
        classSub (LGam V)) : V) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [← hev]
  have h5 := cs_rC_emb e (N := fun y => CsLTh y) (M := (· ∈ LTh V)) (fun x => by rw [hev, cs_cLTh_iff hW hS])
    (fun y hy => ⟨⟨y, by
      obtain ⟨E, N, f, hE, h, hy⟩ := (cs_mem_lTh_iff_code hW).1 hy
      exact (h.cs_lGam hE).2.1.mem hy⟩, hev _⟩) φ fun i => app f (r i)
  simp only [e.map_app] at h5
  rw [h4, rC_iff, ← hψ ⟨classSub (LGam V)⟩, h5]
  have h6 : ∀ x : classSub (LGam V), sUnion (upair x x) = x := fun x => SetModel.ext fun z => by simp [mem_sUnion]
  simp only [Fin.snoc_last, Fin.snoc_castSucc, h6]
  constructor
  · rintro ⟨N', f', h7, h8⟩
    obtain ⟨rfl, rfl⟩ := h.unique h7
    exact h8
  · exact fun h7 => ⟨N, f, h, h7⟩

/-! ### The embedding `π_GH` -/

section Map

variable {V W : Type u} [L.Structure V] [L.Structure W] [IsZFC V] [IsZFC W] {E : EndEmb V W}

/-- The set `{r}` is universally Baire for every real `r`. -/
theorem cs_isUB_singleton (hW : ManyWoodin V) {r : V} (hr : r ∈ Rl V) : IsUB (upair r r) := by
  obtain ⟨T, hT, h⟩ := ub_exists_UR (n := 1) (c := ![r]) hW (P := fun _ _ c => c 1 = c 0) (by prove_ur)
    isUB_empty fun i => by simpa using hr
  have h1 : T = upair r r := SetModel.ext fun w => by
    rw [mem_upair, or_self]
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · exact (h w (hT.1 w hw)).1 hw
    · subst hw; exact (h _ hr).2 rfl
  exact h1 ▸ hT

/-- The interpretation of `{r}` is `{r}`. -/
theorem cs_interp_singleton (hW : ManyWoodin V)
    (hI : ∀ A, IsUB A → IsInterp E A (interp E A) ∧ IsUB (interp E A)) {r : V} (hr : r ∈ Rl V) :
    interp E (upair r r) = upair (E r) (E r) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : RF 1, ∀ (A : ZModel.{u}) (T : A) (c : Fin 1 → A), (∀ i, c i ∈ Rl A) →
      ((∀ d, d ∈ Rl A → (d ∈ T ↔ d = c 0)) ↔ φ.Real T c) :=
    (by prove_ur : UR fun (A : ZModel.{u}) T (c : Fin 1 → A) => ∀ d, d ∈ Rl A → (d ∈ T ↔ d = c 0))
  have h0 := cs_isUB_singleton hW hr
  have h1 := (hφ ⟨W⟩ _ (fun _ => E r) fun _ => E.mem_Rl_iff.2 hr).2
    ((ld_interp_real_iff hW hI h0 φ (c := fun _ => r) fun _ => hr).2
      ((hφ ⟨V⟩ _ (fun _ => r) fun _ => hr).1 fun d _ => by simp))
  refine SetModel.ext fun w => ?_
  rw [mem_upair, or_self]
  refine ⟨fun hw => (h1 w ((hI _ h0).2.1 w hw)).1 hw, fun hw => ?_⟩
  subst hw; exact (h1 _ (E.mem_Rl_iff.2 hr)).2 rfl

/-- **The embedding `π_GH` preserves all formulas if the interpretation preserves the truth in `L(Γ^∞, ℝ)`.**
Suppose that `Γ^∞ = P(ℝ) ∩ L(Γ^∞, ℝ)` in `V` and in its extension `W`, and that
`(L(Γ^∞, ℝ), A : A ∈ Γ^∞) ≡ (L(Γ^∞_W, ℝ_W), A_W : A ∈ Γ^∞)`. Then `π_GH` is an elementary embedding of
`L_Θ(Γ^∞, ℝ)`. -/
theorem cs_isFmlEmb_of_truth (hW : ManyWoodin V) (hW' : ManyWoodin W)
    (hI : ∀ A, IsUB A → IsInterp E A (interp E A) ∧ IsUB (interp E A)) (hS : Sealed V) (hS' : Sealed W)
    (hT : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (A : Fin n → V), (∀ i, IsUB (A i)) →
      (RC (LGam V) φ A ↔ RC (LGam W) φ fun i => interp E (A i))) {π : W} (hπ : IsPiGH E π) :
    IsFmlEmb (fun _ => True) π (E (LTh V)) (LTh W) := by
  refine ⟨hπ.1.1, fun {n} φ _ c hc => ?_⟩
  choose d hd hdc using fun i => E.mem_map.1 (hc i)
  obtain rfl : c = fun i => E (d i) := funext hdc
  obtain ⟨E₀, N, f, hE₀, h₀, hN⟩ := cs_exists_ub_tcode hW hd
  choose r hr hrd using fun i => h₀.surj (d i) (hN i)
  obtain rfl : (fun i => app f (r i)) = d := funext hrd
  obtain ⟨N', f', h₀'⟩ := h₀.exists_interp hW hI hE₀
  obtain ⟨ψ, hψ⟩ := cs_exists_lTh_formula.{u} φ
  have h1 : ∀ i, app π (E (app f (r i))) = app f' (E (r i)) := fun i =>
    hπ.app_eq hW hI ⟨E₀, N, f, N', f', r i, hE₀, h₀, h₀', hr i, rfl, rfl⟩
  have h2 : (fun i => interp E ((Fin.snoc (fun i => upair (r i) (r i)) E₀ : Fin (n + 1) → V) i)) =
      Fin.snoc (fun i => upair (E (r i)) (E (r i))) (interp E E₀) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · simp only [Fin.snoc_castSucc]; exact cs_interp_singleton hW hI (hr i)
  rw [cs_rC_mem_emb E, ← hψ V hW hS hE₀ h₀ r hr, hT ψ _ (Fin.lastCases (by simpa using hE₀) fun i => by
    simpa using cs_isUB_singleton hW (hr i)), h2, hψ W hW' hS' (hI _ hE₀).2 h₀' _ fun i =>
      E.mem_Rl_iff.2 (hr i)]
  simp only [h1]

end Map

end Woodin2019
