module

public import Woodin2019.Section1.InftyBorelExtensions
public import Woodin2019.Section1.InftyBorelSymmetricNames
public import SetModel.SetTheory.ClassReflection

/-!
# Truth and reflection in the structures `(M, N, ∈)` (Section 1.6)

* `PForm n`, `PForm.Truth N M φ c`: the formulas of the language of set theory with a predicate for
  `N`, and their truth in the structure `(M, N, ∈)`.
* `DP.truth`, `UP.truth`, `UP.truthIn`: truth is definable.
* `truth_emb`: truth in structures that are sets is absolute for end embeddings.
* `exists_truth_reflecting`: for definable classes `M` and `N` there are arbitrarily large `Θ` such
  that the structure `(M ∩ V_Θ, N ∩ V_Θ, ∈)` reflects a given formula.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

/-- The formulas with the free variables `0, …, n - 1` of the language of set theory with a further
unary predicate. -/
inductive PForm : ℕ → Type
  /-- The formula `x_i ∈ x_j`. -/
  | mem {n : ℕ} (i j : Fin n) : PForm n
  /-- The formula `x_i = x_j`. -/
  | eq {n : ℕ} (i j : Fin n) : PForm n
  /-- The formula "the predicate holds of `x_i`". -/
  | pred {n : ℕ} (i : Fin n) : PForm n
  /-- The false formula. -/
  | fls {n : ℕ} : PForm n
  /-- Implication. -/
  | imp {n : ℕ} (φ ψ : PForm n) : PForm n
  /-- Universal quantification over the last variable. -/
  | all {n : ℕ} (φ : PForm (n + 1)) : PForm n

/-- The truth of a formula in the structure `(M, N, ∈)`. -/
def PForm.Truth {V : Type u} [L.Structure V] (N M : V → Prop) :
    ∀ {n : ℕ}, PForm n → (Fin n → V) → Prop
  | _, .mem i j, c => c i ∈ c j
  | _, .eq i j, c => c i = c j
  | _, .pred i, c => N (c i)
  | _, .fls, _ => False
  | _, .imp φ ψ, c => φ.Truth N M c → ψ.Truth N M c
  | _, .all φ, c => ∀ y, M y → φ.Truth N M (Fin.snoc c y)

section Def

variable {V : Type u} [L.Structure V] [IsZF V]

omit [IsZF V] in
/-- Truth in a structure given by definable classes is definable. -/
theorem DP.truth {N M : V → Prop} (hN : DP fun c : Fin 1 → V => N (c 0))
    (hM : DP fun c : Fin 1 → V => M (c 0)) {n : ℕ} (φ : PForm n) :
    ∀ {m : ℕ} {v : Fin n → (Fin m → V) → V},
    (∀ i, DT (v i)) → DP fun c => φ.Truth N M fun i => v i c := by
  induction φ with
  | mem i j => exact fun hv => DP.mem (hv i) (hv j)
  | eq i j => exact fun hv => DP.eq (hv i) (hv j)
  | pred i => exact fun hv => DP.comp₁ hN (hv i)
  | fls => exact fun _ => DP.const False
  | imp φ ψ ih₁ ih₂ => exact fun hv => (ih₁ hv).imp (ih₂ hv)
  | @all n φ ih =>
    intro m v hv
    refine DP.all (P := fun c x => M x → φ.Truth N M (Fin.snoc (fun i => v i c) x))
      (DP.imp (DP.comp₁ hM (.var _)) ?_)
    have := ih (v := Fin.snoc (fun i c => v i (Fin.init c)) fun c => c (Fin.last m)) fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using DT.var _
      · simpa using (hv i).comp_init
    refine this.congr fun c => iff_of_eq (congrArg _ (funext fun i => ?_))
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

end Def

/-- Truth in a structure given by uniformly definable classes is uniformly definable. -/
theorem UP.truth {N M : ∀ A : ZModel.{u}, A → A → Prop}
    (hN : UP fun A (c : Fin 2 → A) => N A (c 0) (c 1))
    (hM : UP fun A (c : Fin 2 → A) => M A (c 0) (c 1)) {n : ℕ} (φ : PForm n) :
    ∀ {m : ℕ} {p q : ∀ A : ZModel.{u}, (Fin m → A) → A}
    {w : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A},
    UT p → UT q → (∀ i, UT (w i)) →
      UP fun A c => φ.Truth (N A (p A c)) (M A (q A c)) fun i => w i A c := by
  have h2 : ∀ {R : ∀ A : ZModel.{u}, A → A → Prop},
      (UP fun A (c : Fin 2 → A) => R A (c 0) (c 1)) → ∀ {m : ℕ}
        {f g : ∀ A : ZModel.{u}, (Fin m → A) → A}, UT f → UT g →
          UP fun A c => R A (f A c) (g A c) := fun {R} hR {m f g} hf hg =>
    hR.subst (t := ![f, g]) fun i => by fin_cases i <;> [exact hf; exact hg]
  induction φ with
  | mem i j => exact fun _ _ hw => UP.mem (hw i) (hw j)
  | eq i j => exact fun _ _ hw => UP.eq (hw i) (hw j)
  | pred i => exact fun hp _ hw => h2 hN hp (hw i)
  | fls => exact fun _ _ _ => UP.false
  | imp φ ψ ih₁ ih₂ => exact fun hp hq hw => (ih₁ hp hq hw).imp (ih₂ hp hq hw)
  | @all n φ ih =>
    intro m p q w hp hq hw
    refine UP.all (P := fun A c x => M A (q A c) x →
      φ.Truth (N A (p A c)) (M A (q A c)) (Fin.snoc (fun i => w i A c) x))
        (UP.imp (h2 hM hq.comp_init (.var _)) ?_)
    have := ih (w := Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin (m + 1) → A) → A)
      (fun i A c => w i A (Fin.init c)) fun A c => c (Fin.last m)) hp.comp_init hq.comp_init
        fun i => by
          refine Fin.lastCases ?_ (fun i => ?_) i
          · simpa using UT.var _
          · simpa using (hw i).comp_init
    refine this.congr fun A c => iff_of_eq (congrArg _ (funext fun i => ?_))
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-- Truth in the structure `(q, p, ∈)` for sets `p` and `q` is uniformly definable. -/
theorem UP.truthIn {n m : ℕ} (φ : PForm n) {p q : ∀ A : ZModel.{u}, (Fin m → A) → A}
    {w : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A} (hp : UT p) (hq : UT q)
    (hw : ∀ i, UT (w i)) :
    UP fun A c => φ.Truth (· ∈ p A c) (· ∈ q A c) fun i => w i A c :=
  UP.truth (N := fun _ p x => x ∈ p) (M := fun _ q x => x ∈ q) (by prove_up) (by prove_up)
    φ hp hq hw

/-- Truth in a structure that is a set is absolute for end embeddings. -/
theorem truth_emb {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (b m : W) {n : ℕ} (φ : PForm n) : ∀ c : Fin n → W,
    φ.Truth (· ∈ e b) (· ∈ e m) (fun i => e (c i)) ↔ φ.Truth (· ∈ b) (· ∈ m) c := by
  induction φ with
  | mem i j => exact fun c => e.mem_iff
  | eq i j => exact fun c => e.eq_iff
  | pred i => exact fun c => e.mem_iff
  | fls => exact fun _ => Iff.rfl
  | imp φ ψ ih₁ ih₂ => exact fun c => imp_congr (ih₁ c) (ih₂ c)
  | @all n φ ih =>
    intro c
    have hs : ∀ x : W, (Fin.snoc (fun i => e (c i)) (e x) : Fin (n + 1) → U) =
        fun i => e ((Fin.snoc c x : Fin (n + 1) → W) i) := fun x => by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    refine Iff.trans (e.forall_mem (P := fun y =>
      φ.Truth (· ∈ e b) (· ∈ e m) (Fin.snoc (fun i => e (c i)) y))) ?_
    exact forall_congr' fun x => imp_congr Iff.rfl (by rw [hs]; exact ih _)

section Reflection

variable {V : Type u} [L.Structure V] [IsZF V]

/-- For every formula there is a definable operation on ordinals such that, for the limit ordinals
`Θ` closed under it, the structure `(M ∩ V_Θ, N ∩ V_Θ, ∈)` reflects the formula. -/
theorem exists_truth_reflecting_op {N M : V → Prop} (hNd : DP fun c : Fin 1 → V => N (c 0))
    (hMd : DP fun c : Fin 1 → V => M (c 0)) {n : ℕ} (φ : PForm n) :
    ∃ G : V → V, (DT fun c : Fin 1 → V => G (c 0)) ∧ (∀ α : V, IsOrd α → IsOrd (G α)) ∧
    ∀ Θ : V, IsLim Θ → (∀ α, α ∈ Θ → G α ∈ Θ) →
    ∀ c : Fin n → V, (∀ i, c i ∈ sep (Vs Θ) M) →
      (φ.Truth (· ∈ sep (Vs Θ) N) (· ∈ sep (Vs Θ) M) c ↔ φ.Truth N M c) := by
  have hM' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => M (f c) := DP.comp₁ hMd
  have hsplit : ∀ {G H : V → V}, (∀ α, IsOrd α → IsOrd (G α)) → (∀ α, IsOrd α → IsOrd (H α)) →
      ∀ Θ, IsLim Θ → (∀ α, α ∈ Θ → G α ∪ H α ∈ Θ) → ∀ α, α ∈ Θ → G α ∈ Θ ∧ H α ∈ Θ :=
    fun hG hH Θ hΘ hcl α hα =>
      ⟨(hG α (hΘ.1.mem hα)).mem_of_subset_of_mem hΘ.1 (fun z hz => mem_union.2 (.inl hz))
        (hcl α hα), (hH α (hΘ.1.mem hα)).mem_of_subset_of_mem hΘ.1
          (fun z hz => mem_union.2 (.inr hz)) (hcl α hα)⟩
  have hm : ∀ {Θ x : V}, x ∈ sep (Vs Θ) M ↔ x ∈ Vs Θ ∧ M x := fun {Θ x} => mem_sep hMd
  induction φ with
  | mem i j => exact ⟨fun α => α, .var 0, fun _ h => h, fun Θ _ _ c _ => Iff.rfl⟩
  | eq i j => exact ⟨fun α => α, .var 0, fun _ h => h, fun Θ _ _ c _ => Iff.rfl⟩
  | pred i => exact ⟨fun α => α, .var 0, fun _ h => h, fun Θ _ _ c hc =>
      (mem_sep hNd).trans (and_iff_right (hm.1 (hc i)).1)⟩
  | fls => exact ⟨fun α => α, .var 0, fun _ h => h, fun Θ _ _ c _ => Iff.rfl⟩
  | imp φ ψ ih₁ ih₂ =>
    obtain ⟨G, hG, hGo, h1⟩ := ih₁
    obtain ⟨H, hH, hHo, h2⟩ := ih₂
    have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) :=
      fun hf => hG.subst (t := fun _ => _) fun _ => hf
    have hH' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => H (f c) :=
      fun hf => hH.subst (t := fun _ => _) fun _ => hf
    refine ⟨fun α => G α ∪ H α, by prove_def, fun α hα => (hGo α hα).union (hHo α hα),
      fun Θ hΘ hcl c hc => ?_⟩
    have key := hsplit hGo hHo Θ hΘ hcl
    exact imp_congr (h1 Θ hΘ (fun α hα => (key α hα).1) c hc)
      (h2 Θ hΘ (fun α hα => (key α hα).2) c hc)
  | @all n φ ih =>
    obtain ⟨G, hG, hGo, h1⟩ := ih
    have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) :=
      fun hf => hG.subst (t := fun _ => _) fun _ => hf
    -- a bound for the witnesses with parameters in `V_α`
    have hR : ∀ {m : ℕ} {v : Fin (n + 1) → (Fin m → V) → V},
        (∀ i, DT (v i)) → DP fun c => M (v (Fin.last n) c) ∧ ¬ φ.Truth N M fun i => v i c :=
      fun hv => (hM' (hv _)).and (DP.truth hNd hMd φ hv).not
    let Q : V → V → Prop :=
      fun α β => ∀ c : Fin n → V, (∀ i, c i ∈ Vs α) →
        (∃ y, M y ∧ ¬ φ.Truth N M (Fin.snoc c y)) →
          ∃ y, y ∈ Vs β ∧ M y ∧ ¬ φ.Truth N M (Fin.snoc c y)
    have hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1) := by
      have hall : DP fun c : Fin (2 + n) → V =>
          ∀ i : Fin n, c (Fin.natAdd 2 i) ∈ Vs (c (Fin.castAdd n 0)) :=
        DP.ib_forall_fin fun i => by prove_def
      have hP : DP fun c : Fin (2 + n + 1) → V =>
          M (c (Fin.last _)) ∧
            ¬ φ.Truth N M (Fin.snoc (fun i => Fin.init c (Fin.natAdd 2 i)) (c (Fin.last _)) :
              Fin (n + 1) → V) := by
        refine (hR (v := Fin.snoc (fun i c => c (Fin.natAdd 2 i).castSucc) fun c => c (Fin.last _))
          fun i => ?_).congr fun c => ?_
        · refine Fin.lastCases ?_ (fun i => ?_) i
          · simpa using DT.var _
          · simpa using DT.var _
        · rw [Fin.snoc_last]
          refine and_congr Iff.rfl (not_congr (iff_of_eq (congrArg _ (funext fun i => ?_))))
          refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.init_def]
      have := DP.all_tuple (m := 2) (k := n) (hall.imp ((DP.ex (P := fun (c : Fin (2 + n) → V) y =>
        M y ∧ ¬ φ.Truth N M (Fin.snoc (fun i => c (Fin.natAdd 2 i)) y : Fin (n + 1) → V)) hP).imp
          (DP.ex (P := fun (c : Fin (2 + n) → V) y => y ∈ Vs (c (Fin.castAdd n 1)) ∧
            M y ∧ ¬ φ.Truth N M (Fin.snoc (fun i => c (Fin.natAdd 2 i)) y : Fin (n + 1) → V))
            (DP.and (by prove_def) hP))))
      exact this.congr fun c => by simp [Q]
    have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
      fun hf hg => DP.comp₂ hQ hf hg
    have hex : ∀ α, IsOrd (lst (Q α)) ∧ Q α (lst (Q α)) := fun α => by
      obtain ⟨β, h2, h3⟩ :=
        exists_witness_bound (Vs α) (k := n) (P := fun d => M (d (Fin.last n)) ∧ ¬ φ.Truth N M d)
          (hR (v := fun i c => c i) fun i => .var i)
      have := lst_spec (P := Q α) h2 fun c hc hy => by simpa using h3 c hc (by simpa using hy)
      exact ⟨this.1, this.2.1⟩
    refine ⟨fun α => G α ∪ lst (Q α), by prove_def, fun α hα => (hGo α hα).union (hex α).1,
      fun Θ hΘ hcl c hc => ?_⟩
    have key := hsplit hGo (fun α _ => (hex α).1) Θ hΘ hcl
    have hφ := h1 Θ hΘ fun α hα => (key α hα).1
    have hs : ∀ x, x ∈ sep (Vs Θ) M → ∀ i, (Fin.snoc c x : Fin (n + 1) → V) i ∈ sep (Vs Θ) M :=
        fun x hx =>
      Fin.lastCases (by simpa using hx) fun i => by simpa using hc i
    constructor
    · intro h x hxM
      by_contra hx
      obtain ⟨α, hα, h2⟩ := exists_common_stage hΘ c fun i => (hm.1 (hc i)).1
      obtain ⟨y, hy, hyM, h3⟩ := (hex α).2 c h2 ⟨x, hxM, hx⟩
      have hy' : y ∈ sep (Vs Θ) M :=
        hm.2 ⟨Vs_mono (hex α).1 hΘ.1 ((((hex α).1).subset_iff hΘ.1).2 (.inl (key α hα).2)) y hy,
          hyM⟩
      exact h3 ((hφ _ (hs y hy')).1 (h y hy'))
    · intro h x hx
      exact (hφ _ (hs x hx)).2 (h x (hm.1 hx).2)

/-- **Reflection for the structures `(M, N, ∈)`.** Let `M` and `N` be definable classes. For every
formula and every ordinal `α` there is a limit ordinal `Θ > α` such that the structure
`(M ∩ V_Θ, N ∩ V_Θ, ∈)` reflects the formula. -/
theorem exists_truth_reflecting {N M : V → Prop} (hNd : DP fun c : Fin 1 → V => N (c 0))
    (hMd : DP fun c : Fin 1 → V => M (c 0)) {n : ℕ} (φ : PForm n) {α : V}
    (hα : IsOrd α) : ∃ Θ : V, IsLim Θ ∧ α ∈ Θ ∧ ∀ c : Fin n → V, (∀ i, c i ∈ sep (Vs Θ) M) →
      (φ.Truth (· ∈ sep (Vs Θ) N) (· ∈ sep (Vs Θ) M) c ↔ φ.Truth N M c) := by
  obtain ⟨G, hG, hGo, h1⟩ := exists_truth_reflecting_op hNd hMd φ
  obtain ⟨Θ, hΘ, h3, h4, -⟩ := exists_closed_stage isReg_omega hα hG hGo
  exact ⟨Θ, hΘ, h3, h1 Θ hΘ h4⟩

end Reflection

end Woodin2019
