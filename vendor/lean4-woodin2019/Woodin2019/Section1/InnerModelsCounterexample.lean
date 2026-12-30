module

public import Woodin2019.Defs
public import Woodin2019.Section1.InnerModelsIsomorphism
public import Woodin2019.Section1.InnerModelsHereditary
public import SetModel.StationaryTower.HullPair
public import SetModel.SetTheory.Hessenberg

/-!
# A function whose restrictions to sets are elementary

There is a class function `j : V → V` such that `j ↾ X : (X, ∈) → (j(X), ∈)` is an elementary embedding
for every set `X`, and such that `j` is not an elementary embedding of `(V, ∈)` in `(V, ∈)`.

* `ldA`, `ldB`: the sets `a = {{n, ω} : n < ω}` and `b = a ∪ {{a}}`.
* `ldJ`: the function `j` with `j(a) = b` and `j(x) = {j(y) : y ∈ x}` for `x ≠ a`.
* `ldJ_inj`, `ldJ_mem`: the function `j` is injective, and it preserves membership in both directions.
* `ld_isElemEmb_ldJ`: the restrictions of `j` to sets are elementary embeddings.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

variable (V) in
/-- The set `a = {{n, ω} : n < ω}`. -/
noncomputable def ldA : V := repl omega fun n => upair n omega

@[defn] theorem DT.ldA : DT fun _ : Fin n → V => ldA V := by unfold Woodin2019.ldA; prove_def

variable (V) in
/-- The set `b = a ∪ {{a}}`. -/
noncomputable def ldB : V := ldA V ∪ upair (upair (ldA V) (ldA V)) (upair (ldA V) (ldA V))

@[defn] theorem DT.ldB : DT fun _ : Fin n → V => ldB V := by unfold Woodin2019.ldB; prove_def

open Classical in
/-- The function `j` with `j(a) = b` and `j(x) = {j(y) : y ∈ x}` for `x ≠ a`. -/
noncomputable def ldJ (x : V) : V := recV (fun x g => if x = ldA V then ldB V else repl x (app g)) x

@[defn] theorem DT.ldJ {f : (Fin n → V) → V} (hf : DT f) : DT fun c => ldJ (f c) := by
  classical
  exact DT.recV (H := fun _ x g => if x = Woodin2019.ldA V then Woodin2019.ldB V else repl x (app g))
    (by prove_def) hf

theorem ldJ_eq (x : V) : (x = ldA V ∧ ldJ x = ldB V) ∨ (x ≠ ldA V ∧ ldJ x = repl x ldJ) := by
  classical
  have h := recV_eq (H := fun x g : V => if x = ldA V then ldB V else repl x (app g)) x
  by_cases hx : x = ldA V
  · exact .inl ⟨hx, h.trans (ite_eq_left hx)⟩
  · refine .inr ⟨hx, h.trans ((ite_eq_right hx).trans (ext fun z => ?_))⟩
    rw [mem_repl, mem_repl]
    exact exists_congr fun y => and_congr_right fun hy => by rw [app_lam hy]; rfl

theorem ldJ_A : ldJ (ldA V) = ldB V := (ldJ_eq _).elim (fun h => h.2) fun h => (h.1 rfl).elim

theorem mem_ldJ {x z : V} (hx : x ≠ ldA V) : z ∈ ldJ x ↔ ∃ y, y ∈ x ∧ z = ldJ y := by
  rw [((ldJ_eq x).resolve_left fun h => hx h.1).2, mem_repl]

theorem mem_ldA {x : V} : x ∈ ldA V ↔ ∃ n, n ∈ (omega : V) ∧ x = upair n omega := mem_repl

theorem mem_ldB {x : V} : x ∈ ldB V ↔ x ∈ ldA V ∨ x = upair (ldA V) (ldA V) := by
  rw [ldB, mem_union, mem_upair, or_self]

/-- The function `j` is the identity on the sets of rank less than the rank of `a`. -/
theorem ldJ_eq_self {x : V} (hx : rk x ∈ rk (ldA V)) : ldJ x = x := by
  refine mem_induction (P := fun x => rk x ∈ rk (ldA V) → ldJ x = x) (by prove_def)
    (fun x ih hx => ext fun z => ?_) x hx
  rw [mem_ldJ fun h => mem_irrefl _ (h ▸ hx)]
  have h1 : ∀ y, y ∈ x → ldJ y = y := fun y hy => ih y hy ((isOrd_rk _).trans (rk_mem hy) hx)
  exact ⟨fun ⟨y, hy, h⟩ => h.trans (h1 y hy) ▸ hy, fun hz => ⟨z, hz, (h1 z hz).symm⟩⟩

theorem rk_ldA_mem_ldB : rk (ldA V) ∈ rk (ldB V) :=
  (isOrd_rk _).trans (rk_mem (mem_upair.2 (.inl rfl))) (rk_mem (mem_ldB.2 (.inr rfl)))

/-- A value of `j` of rank less than the rank of `a` is its own preimage. -/
theorem eq_of_ldJ_mem {y : V} (h : rk (ldJ y) ∈ rk (ldA V)) : ldJ y = y := by
  refine mem_induction (P := fun y => rk (ldJ y) ∈ rk (ldA V) → ldJ y = y) (by prove_def)
    (fun y ih h => ?_) y h
  have hy : y ≠ ldA V := fun h1 => by
    rw [h1, ldJ_A] at h
    exact mem_irrefl _ ((isOrd_rk _).trans h rk_ldA_mem_ldB)
  have h1 : ∀ w, w ∈ y → ldJ w = w := fun w hw =>
    ih w hw ((isOrd_rk _).trans (rk_mem ((mem_ldJ hy).2 ⟨w, hw, rfl⟩)) h)
  refine ext fun z => ?_
  rw [mem_ldJ hy]
  exact ⟨fun ⟨w, hw, h2⟩ => h2.trans (h1 w hw) ▸ hw, fun hz => ⟨z, hz, (h1 z hz).symm⟩⟩

/-- The set `a` is not a value of `j`. -/
theorem ldJ_ne_A (x : V) : ldJ x ≠ ldA V := fun h => by
  have hx : x ≠ ldA V := fun h1 => by
    rw [h1, ldJ_A] at h
    exact mem_irrefl _ (h ▸ rk_ldA_mem_ldB)
  have h1 : ∀ w, w ∈ x → ldJ w = w := fun w hw =>
    eq_of_ldJ_mem (rk_mem (h ▸ (mem_ldJ hx).2 ⟨w, hw, rfl⟩))
  refine hx (ext fun z => ?_)
  rw [← h, mem_ldJ hx]
  exact ⟨fun hz => ⟨z, hz, (h1 z hz).symm⟩, fun ⟨w, hw, h2⟩ => h2.trans (h1 w hw) ▸ hw⟩

/-- The set `{a}` is not a value of `j`. -/
theorem ldJ_ne_singleton (x : V) : ldJ x ≠ upair (ldA V) (ldA V) := fun h => by
  have hx : x ≠ ldA V := fun h1 => by
    rw [h1, ldJ_A] at h
    have h2 : upair (ldA V) (ldA V) ∈ upair (ldA V) (ldA V) :=
      (congrArg (upair (ldA V) (ldA V) ∈ ·) h).mp (mem_ldB.2 (.inr rfl))
    exact mem_irrefl _ h2
  obtain ⟨y, -, h1⟩ := (mem_ldJ hx).1 (h ▸ mem_upair.2 (.inl rfl) : ldA V ∈ ldJ x)
  exact ldJ_ne_A y h1.symm

theorem ldJ_inj {x y : V} (h : ldJ x = ldJ y) : x = y := by
  have key : ∀ x : V, ldJ x = ldB V → x = ldA V := fun x h => by
    by_contra hx
    obtain ⟨y, -, h1⟩ := (mem_ldJ hx).1 (h ▸ mem_ldB.2 (.inr rfl))
    exact ldJ_ne_singleton y h1.symm
  refine mem_induction (P := fun x => ∀ y, ldJ x = ldJ y → x = y) (by prove_def)
    (fun x ih y h => ?_) x y h
  by_cases hx : x = ldA V
  · subst hx
    rw [ldJ_A] at h
    exact (key y h.symm).symm
  by_cases hy : y = ldA V
  · subst hy
    rw [ldJ_A] at h
    exact key x h
  refine ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨w, hw, h1⟩ := (mem_ldJ hy).1 (h ▸ (mem_ldJ hx).2 ⟨z, hz, rfl⟩)
    exact ih z hz w h1 ▸ hw
  · obtain ⟨w, hw, h1⟩ := (mem_ldJ hx).1 (h ▸ (mem_ldJ hy).2 ⟨z, hz, rfl⟩)
    exact ih w hw z h1.symm ▸ hw

theorem ldJ_mem {x y : V} : ldJ x ∈ ldJ y ↔ x ∈ y := by
  by_cases hy : y = ldA V
  · subst hy
    rw [ldJ_A, mem_ldB]
    constructor
    · rintro (h | h)
      · exact eq_of_ldJ_mem (rk_mem h) ▸ h
      · exact (ldJ_ne_singleton x h).elim
    · exact fun h => .inl ((ldJ_eq_self (rk_mem h)).symm ▸ h)
  · rw [mem_ldJ hy]
    exact ⟨fun ⟨z, hz, h⟩ => ldJ_inj h ▸ hz, fun h => ⟨x, h, rfl⟩⟩

theorem ldJ_empty : ldJ (∅ : V) = ∅ := by
  refine ldJ_eq_self ?_
  have h := rk_mem (mem_ldA.2 ⟨∅, empty_mem_omega, rfl⟩ : upair (∅ : V) omega ∈ ldA V)
  exact (isOrd_rk _).trans (rk_mem (mem_upair.2 (.inl rfl))) h

/-! ### The set `b` -/

theorem omega_notMem_ldA_aux {x : V} (hx : x ∈ ldB V) : x ∉ (omega : V) ∧ x ≠ omega ∧ x ≠ ldA V := by
  have h1 : ldA V ∉ (omega : V) := fun h => mem_irrefl (omega : V) <|
    isOrd_omega.trans (mem_upair.2 (.inr rfl)) (isOrd_omega.trans
      (mem_ldA.2 ⟨∅, empty_mem_omega, rfl⟩) h)
  rcases mem_ldB.1 hx with h | rfl
  · obtain ⟨n, hn, rfl⟩ := mem_ldA.1 h
    have h2 : (omega : V) ∈ upair n omega := mem_upair.2 (.inr rfl)
    refine ⟨fun h => mem_irrefl _ (isOrd_omega.trans h2 h), fun h3 => ?_, fun h3 => ?_⟩
    · exact mem_irrefl (omega : V) ((congrArg ((omega : V) ∈ ·) h3).mp h2)
    · exact mem_irrefl _ (h3 ▸ h)
  · have h2 : ldA V ∈ upair (ldA V) (ldA V) := mem_upair.2 (.inl rfl)
    refine ⟨fun h => h1 (isOrd_omega.trans h2 h), fun h3 => ?_, fun h3 => ?_⟩
    · exact h1 ((congrArg (ldA V ∈ ·) h3).mp h2)
    · exact mem_irrefl (ldA V) ((congrArg (ldA V ∈ ·) h3).mp h2)

/-- The only instance of membership between two elements of `b ∪ {∅}` is `∅ ∈ {0, ω}`. -/
theorem ldB_mem {x y : V} (hx : x ∈ ldB V ∨ x = ∅) (hy : y ∈ ldB V ∨ y = ∅) :
    x ∈ y ↔ x = ∅ ∧ y = upair ∅ omega := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ mem_upair.2 (.inl rfl)⟩
  rcases hy with hy | rfl
  swap
  · exact (notMem_empty _ h).elim
  have hx0 : x = ∅ := by
    refine hx.resolve_left fun hx => ?_
    obtain ⟨h1, h2, h3⟩ := omega_notMem_ldA_aux hx
    rcases mem_ldB.1 hy with hy | rfl
    · obtain ⟨n, hn, rfl⟩ := mem_ldA.1 hy
      rcases mem_upair.1 h with rfl | rfl
      · exact h1 hn
      · exact h2 rfl
    · exact h3 (by simpa using h)
  subst hx0
  refine ⟨rfl, ?_⟩
  rcases mem_ldB.1 hy with hy | rfl
  · obtain ⟨n, hn, rfl⟩ := mem_ldA.1 hy
    rcases mem_upair.1 h with h | h
    · rw [← h]
    · exact (notMem_empty (∅ : V) ((congrArg ((∅ : V) ∈ ·) h).mpr empty_mem_omega)).elim
  · have h1 : ∅ = ldA V := by simpa using h
    exact (notMem_empty _ (h1.symm ▸ mem_ldA.2 ⟨∅, empty_mem_omega, rfl⟩)).elim

/-- The set `a` is infinite: for a finite sequence `s` of elements of `a`, some element of `a` other
than `{0, ω}` is not a value of `s`. -/
theorem exists_mem_ldA {s : V} (hs : s ∈ FinSeq (ldA V)) :
    ∃ e, e ∈ ldA V ∧ e ≠ upair ∅ omega ∧ ∀ i, i ∈ dom s → app s i ≠ e := by
  obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
  by_contra hcon
  push Not at hcon
  have h0 : upair (∅ : V) omega ∈ ldA V := mem_ldA.2 ⟨∅, empty_mem_omega, rfl⟩
  have h1 : ldA V ∈ fins (ldA V) := by
    refine fins_of_subset (insert_mem_fins (ran_mem_fins hk hs) h0) fun e he => ?_
    by_cases h2 : e = upair ∅ omega
    · exact mem_union.2 (.inr (mem_upair.2 (.inl h2)))
    · obtain ⟨i, hi, h3⟩ := hcon e he h2
      rw [hs.dom_eq] at hi
      exact mem_union.2 (.inl (mem_ran.2 ⟨i, h3 ▸ hs.opair_app_mem hi⟩))
  refine not_omega_leC_of_mem_fins h1 (leC_of (F := fun n => upair n omega)
    (fun n hn => mem_ldA.2 ⟨n, hn, rfl⟩) fun n m hn _ h => ?_)
  rcases mem_upair.1 ((congrArg (n ∈ ·) h).mp (mem_upair.2 (.inl rfl))) with h2 | h2
  · exact h2
  · exact (mem_irrefl _ ((congrArg (· ∈ (omega : V)) h2).mp hn)).elim

open Classical in
/-- The transposition of `e` and `{a}`. -/
noncomputable def ldSwap (e x : V) : V :=
  if x = e then upair (ldA V) (ldA V) else if x = upair (ldA V) (ldA V) then e else x

theorem dt_ldSwap (e : V) : DT fun c : Fin 1 → V => ldSwap e (c 0) := by
  classical
  unfold ldSwap; prove_def

/-- The identity is an elementary embedding of `(a, ∈)` in `(b, ∈)`. -/
theorem mem_Sat_ldA {c s : V} (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq (ldA V)) :
    s ∈ Sat (ldA V) c ↔ s ∈ Sat (ldB V) c := by
  refine mem_Sat_iff_of_witness (fun z hz => mem_ldB.2 (.inl hz)) (fun c hc s hs ⟨y, hy, h⟩ => ?_)
    c hc s hs
  rcases mem_ldB.1 hy with hy | rfl
  · exact ⟨y, hy, h⟩
  obtain ⟨e, he, he0, hes⟩ := exists_mem_ldA hs
  refine ⟨e, he, fun h1 => h ?_⟩
  have hF := dt_ldSwap (V := V) e
  have ha : upair (ldA V) (ldA V) ∉ ldA V := fun h2 =>
    mem_irrefl _ ((isOrd_rk _).trans (rk_mem (mem_upair.2 (.inl rfl))) (rk_mem h2))
  have hne : upair (ldA V) (ldA V) ≠ e := fun h2 => ha (h2.symm ▸ he)
  have hea : ldSwap e e = upair (ldA V) (ldA V) := ite_eq_left rfl
  have hae : ldSwap e (upair (ldA V) (ldA V)) = e := (ite_eq_right hne).trans (ite_eq_left rfl)
  have hid : ∀ x, x ≠ e → x ≠ upair (ldA V) (ldA V) → ldSwap e x = x := fun x h1 h2 =>
    (ite_eq_right h1).trans (ite_eq_right h2)
  have he' : e ∈ ldB V := mem_ldB.2 (.inl he)
  have hine : ∀ x, x ∈ ldB V → x ≠ ∅ := fun x hx h2 => by
    rcases mem_ldB.1 hx with hx | rfl
    · obtain ⟨n, -, rfl⟩ := mem_ldA.1 hx
      exact notMem_empty n ((congrArg (n ∈ ·) h2).mp (mem_upair.2 (.inl rfl)))
    · exact notMem_empty (ldA V) ((congrArg (ldA V ∈ ·) h2).mp (mem_upair.2 (.inl rfl)))
  have h0 : ldSwap e ∅ = ∅ := hid _ (hine e he').symm (hine _ hy).symm
  have hB : ∀ x, x ∈ ldB V → ldSwap e x ∈ ldB V := fun x hx => by
    by_cases h2 : x = e
    · rw [h2, hea]; exact hy
    by_cases h3 : x = upair (ldA V) (ldA V)
    · exact h3 ▸ hae.symm ▸ he'
    exact (hid x h2 h3).symm ▸ hx
  have hinv : ∀ x, ldSwap e (ldSwap e x) = x := fun x => by
    by_cases h2 : x = e
    · rw [h2, hea, hae]
    by_cases h3 : x = upair (ldA V) (ldA V)
    · rw [h3, hae, hea]
    rw [hid x h2 h3, hid x h2 h3]
  have hF0 : ∀ x, ldSwap e x = ∅ ↔ x = ∅ := fun x =>
    ⟨fun h2 => by rw [← hinv x, h2, h0], fun h2 => h2 ▸ h0⟩
  have hF1 : ∀ x, ldSwap e x = upair ∅ omega ↔ x = upair ∅ omega := fun x => by
    have h2 : ldSwap e (upair ∅ omega) = upair ∅ omega := hid _ he0.symm fun h2 =>
      ha (h2 ▸ mem_ldA.2 ⟨∅, empty_mem_omega, rfl⟩)
    exact ⟨fun h3 => by rw [← hinv x, h3, h2], fun h3 => h3 ▸ h2⟩
  have hB' : ∀ x, x ∈ ldB V ∨ x = ∅ → ldSwap e x ∈ ldB V ∨ ldSwap e x = ∅ := fun x =>
    Or.imp (hB x) (hF0 x).2
  refine (ld_mem_Sat_iso (X := ldB V) (Y := ldB V) hF h0
    (fun x y _ _ h2 => by rw [← hinv x, h2, hinv]) (fun x y hx hy => ?_)
    (fun y => ⟨fun hy => ⟨_, hB y hy, (hinv y).symm⟩, fun ⟨x, hx, h2⟩ => h2 ▸ hB x hx⟩) c _
    (snoc_mem_FinSeq (FinSeq_mono (fun z hz => mem_ldB.2 (.inl hz)) _ hs) hy)).2 ?_
  · rw [ldB_mem hx hy, ldB_mem (hB' x hx) (hB' y hy), hF0, hF1]
  · rw [ld_map_snoc hF h0 hB (FinSeq_mono (fun z hz => mem_ldB.2 (.inl hz)) _ hs) hy, hae]
    have h2 : ldMap (ldSwap e) s = s := by
      obtain ⟨k, hk, hs1⟩ := mem_FinSeq.1 hs
      refine (ld_isFunc_map hF (Y := ldB V) (fun x hx => hB x (mem_ldB.2 (.inl hx))) hs1).isFn.ext
        hs1.isFn fun i hi => ?_
      rw [ld_app_map hF h0]
      exact hid _ (hes i (hs1.dom_eq.symm ▸ hi)) fun h2 => ha (h2 ▸ hs1.app_mem hi)
    rwa [h2]

/-- The restrictions of `j` to sets are elementary embeddings. -/
theorem ld_isElemEmb_ldJ (X : V) : IsElemEmb (lam X ldJ) X (ldJ X) := by
  have hF : DT fun c : Fin 1 → V => ldJ (c 0) := by prove_def
  refine ⟨(isFn_lam X).isFunc fun x hx => by rw [app_lam hx]; exact ldJ_mem.2 hx,
    fun c hc s hs => ?_⟩
  obtain ⟨k, hk, hs1⟩ := mem_FinSeq.1 hs
  have h1 : SetModel.cmp (lam X ldJ) s = ldMap ldJ s := by
    unfold SetModel.cmp ldMap
    refine lam_congr (fun i hi => ?_) (by prove_def) (by prove_def)
    rw [app_lam (hs1.app_mem (hs1.dom_eq ▸ hi))]
  rw [h1]
  by_cases hX : X = ldA V
  · subst hX
    have h2 : ldMap ldJ s = s := by
      refine (ld_isFunc_map hF (Y := ldB V) (fun x hx => ldJ_A (V := V) ▸ ldJ_mem.2 hx) hs1).isFn.ext
        hs1.isFn fun i hi => ?_
      rw [ld_app_map hF ldJ_empty]
      exact ldJ_eq_self (rk_mem (hs1.app_mem hi))
    rw [h2, ldJ_A]
    exact mem_Sat_ldA hc hs
  · exact ld_mem_Sat_iso hF ldJ_empty (fun _ _ _ _ => ldJ_inj) (fun _ _ _ _ => ldJ_mem)
      (fun y => mem_ldJ hX) c s hs

@[defnu] theorem UT.ldA : UT.{u} fun A (_ : Fin n → A) => ldA A := by
  unfold Woodin2019.ldA; prove_up

omit [IsZF V] in
/-- Truth in the class of all sets is truth in the universe. -/
theorem ld_rC_true (φ : L.BoundedFormula Empty n) : ∀ c : Fin n → V,
    RC (fun _ => True) φ c ↔ φ.Realize Empty.elim c := by
  induction φ with
  | falsum => exact fun _ => Iff.rfl
  | equal s t => exact fun c => (realize_equal' s t c).symm
  | rel r ts => exact fun c => (realize_rel' r ts c).symm
  | imp φ ψ h1 h2 => exact fun c => imp_congr (h1 c) (h2 c)
  | all φ ih => exact fun c => forall_congr' fun x => (forall_const _).trans (ih _)

/-- The function `j` is not an elementary embedding of the universe in the universe: the set `a` is
definable without parameters, and `j(a) ≠ a`. -/
theorem ld_not_isClassEmb_ldJ : ¬ IsClassEmb (V := V) ldJ (fun _ => True) fun _ => True := fun h => by
  obtain ⟨φ, hφ⟩ := UT.ldA.{u} (n := 0)
  have h1 := h.elem φ ![ldA V] fun _ => trivial
  rw [ld_rC_true, ld_rC_true] at h1
  exact ldJ_ne_A _ ((hφ ⟨V⟩ _).2 (h1.2 ((hφ ⟨V⟩ _).1 rfl)))

end Woodin2019
