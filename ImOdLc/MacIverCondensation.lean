module

public import ImOdLc.Condensation
public import ImOdLc.OmegaCondensation
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.OfFn
public import TopologyByExample.Forcing.Constructible.Condensation

/-!
# Bridge to MacIver's condensation lemma

The vendored hierarchy `lStage` is identified with `Lstage`. The Mostowski collapse of a nonempty
elementary substructure of a limit stage `L_λ` with `ω < λ` is then some `L_β` with `β ≤ λ`.
The case `λ = ω` is proved separately in `ImOdLc.OmegaCondensation`, and the two cases together
give condensation at every limit ordinal.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Order
open TopologyByExample.Forcing hiding Satisfies finSeqs mem_finSeqs mem_omega_iff
open ZFFormula

/-- Vendored finite sequences, named to avoid clashing with `ImOdLc.finSeqs`. -/
abbrev forcingFinSeqs := TopologyByExample.Forcing.finSeqs

theorem mem_forcingFinSeqs {A s : ZFSet.{u}} :
    s ∈ forcingFinSeqs A ↔ ∃ n ∈ ZFSet.omega.{u}, ZFSet.IsFunc n A s :=
  TopologyByExample.Forcing.mem_finSeqs

namespace ImOdLc

/-! ## Translation of de Bruijn formulas into Mathlib formulas -/

/-- Convert a de Bruijn index into a Mathlib term, using the same indexing as the vendored
`varTerm`. -/
def zfVarTerm (m n i : ℕ) : setLanguage.Term (Fin (m + 1) ⊕ Fin n) :=
  if h : i < n then
    Term.var (Sum.inr ⟨n - 1 - i, by omega⟩)
  else if h' : i - n < m + 1 then
    Term.var (Sum.inl ⟨i - n, h'⟩)
  else
    Term.var (Sum.inl ⟨0, Nat.zero_lt_succ m⟩)

/-- Translate a `ZFFormula` into a Mathlib bounded formula of this repository's language. -/
def zfToBounded (m : ℕ) : ∀ n, ZFFormula → setLanguage.BoundedFormula (Fin (m + 1)) n
  | n, .mem i j => Relations.boundedFormula₂ MemSymbol.mem (zfVarTerm m n i) (zfVarTerm m n j)
  | n, .eq i j => (zfVarTerm m n i).bdEqual (zfVarTerm m n j)
  | n, .not φ => (zfToBounded m n φ).not
  | n, .and φ ψ => zfToBounded m n φ ⊓ zfToBounded m n ψ
  | n, .ex φ => (zfToBounded m (n + 1) φ).ex

private theorem realize_zfVarTerm {A : ZFSet.{u}} {m n i : ℕ} (hi : i < m + 1 + n)
    {v : Fin (m + 1) → A} {xs : Fin n → A} {ρ : ℕ → ZFSet.{u}}
    (hxs : ∀ j (hj : j < n), ρ j = (xs ⟨n - 1 - j, by omega⟩).1)
    (hv : ∀ j (hj₁ : n ≤ j) (hj₂ : j < m + 1 + n), ρ j = (v ⟨j - n, by omega⟩).1) :
    ((zfVarTerm m n i).realize (Sum.elim v xs)).1 = ρ i := by
  unfold zfVarTerm
  split_ifs with h₁ h₂
  · simp only [Term.realize_var, Sum.elim_inr]
    exact (hxs i h₁).symm
  · simp only [Term.realize_var, Sum.elim_inl]
    exact (hv i (by omega) hi).symm
  · omega

/-- Realization of a translated formula agrees with `Realize` on the underlying set. -/
theorem realize_zfToBounded {A : ZFSet.{u}} {m : ℕ} :
    ∀ {n : ℕ} (φ : ZFFormula), φ.freeBound ≤ m + 1 + n →
      ∀ {v : Fin (m + 1) → A} {xs : Fin n → A} {ρ : ℕ → ZFSet.{u}},
      (∀ j (hj : j < n), ρ j = (xs ⟨n - 1 - j, by omega⟩).1) →
      (∀ j (hj₁ : n ≤ j) (hj₂ : j < m + 1 + n), ρ j = (v ⟨j - n, by omega⟩).1) →
      ((zfToBounded m n φ).Realize v xs ↔ Realize { z : ZFSet.{u} | z ∈ A } φ ρ)
  | n, .mem i j, hbd, v, xs, ρ, hxs, hv => by
    have hi : i < m + 1 + n := lt_of_lt_of_le (Nat.lt_succ_self i) ((le_max_left _ _).trans hbd)
    have hj : j < m + 1 + n := lt_of_lt_of_le (Nat.lt_succ_self j) ((le_max_right _ _).trans hbd)
    simp only [zfToBounded, realize_mem]
    exact Iff.of_eq (congrArg₂ (· ∈ ·) (realize_zfVarTerm hi hxs hv) (realize_zfVarTerm hj hxs hv))
  | n, .eq i j, hbd, v, xs, ρ, hxs, hv => by
    have hi : i < m + 1 + n := lt_of_lt_of_le (Nat.lt_succ_self i) ((le_max_left _ _).trans hbd)
    have hj : j < m + 1 + n := lt_of_lt_of_le (Nat.lt_succ_self j) ((le_max_right _ _).trans hbd)
    simp only [zfToBounded, BoundedFormula.realize_bdEqual, realize_eq]
    constructor
    · intro h
      exact (realize_zfVarTerm hi hxs hv).symm.trans
        ((congrArg Subtype.val h).trans (realize_zfVarTerm hj hxs hv))
    · intro h
      exact Subtype.ext ((realize_zfVarTerm hi hxs hv).trans
        (h.trans (realize_zfVarTerm hj hxs hv).symm))
  | n, .not φ, hbd, _, _, _, hxs, hv => by
    simp only [zfToBounded, BoundedFormula.realize_not, realize_not]
    exact not_congr (realize_zfToBounded φ hbd hxs hv)
  | n, .and φ ψ, hbd, _, _, _, hxs, hv => by
    simp only [zfToBounded, BoundedFormula.realize_inf, realize_and]
    exact and_congr (realize_zfToBounded φ ((le_max_left _ _).trans hbd) hxs hv)
      (realize_zfToBounded ψ ((le_max_right _ _).trans hbd) hxs hv)
  | n, .ex φ, hbd, v, xs, ρ, hxs, hv => by
    have hbd' : φ.freeBound ≤ m + 1 + (n + 1) := by
      simp only [freeBound] at hbd
      omega
    have key (a : A) : (zfToBounded m (n + 1) φ).Realize v (Fin.snoc xs a) ↔
        Realize { z : ZFSet.{u} | z ∈ A } φ (envCons a.1 ρ) := by
      refine realize_zfToBounded φ hbd' ?_ ?_
      · intro j hj
        cases j with
        | zero =>
          have hidx : (⟨n + 1 - 1 - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := by
            ext; simp
          rw [hidx, Fin.snoc_last]; rfl
        | succ j =>
          have hidx : (⟨n + 1 - 1 - (j + 1), by omega⟩ : Fin (n + 1)) =
              Fin.castSucc ⟨n - 1 - j, by omega⟩ := by
            ext; simp; omega
          rw [hidx, Fin.snoc_castSucc, envCons_succ]
          exact hxs j (by omega)
      · intro j hj₁ hj₂
        cases j with
        | zero => omega
        | succ j =>
          have hidx : (⟨j + 1 - (n + 1), by omega⟩ : Fin (m + 1)) = ⟨j - n, by omega⟩ := by
            ext; simp
          rw [hidx, envCons_succ]
          exact hv j (by omega) (by omega)
    simp only [zfToBounded, BoundedFormula.realize_ex, realize_ex, key]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a.1, a.2, ha⟩
    · rintro ⟨x, hx, hr⟩
      exact ⟨⟨x, hx⟩, hr⟩

/-! ## Translation of Mathlib formulas into de Bruijn formulas -/

/-- De Bruijn index of a Mathlib term with free variables `Fin m` and `k` bound variables. -/
def zfIndex {m k : ℕ} : setLanguage.Term (Fin m ⊕ Fin k) → ℕ
  | .var (Sum.inl i) => k + i.1
  | .var (Sum.inr j) => k - 1 - j.1
  | .func f _ => Empty.elim f

/-- Translate a Mathlib bounded formula into a `ZFFormula`. -/
def boundedToZf {m : ℕ} : ∀ k, setLanguage.BoundedFormula (Fin m) k → ZFFormula
  | _, .falsum => ZFFormula.bot
  | _, .equal t₁ t₂ => .eq (zfIndex t₁) (zfIndex t₂)
  | _, .rel (l := l) R ts =>
      match l, R, ts with
      | _, .mem, ts => .mem (zfIndex (ts 0)) (zfIndex (ts 1))
  | k, .imp φ ψ => (boundedToZf k φ).imp (boundedToZf k ψ)
  | k, .all φ => (boundedToZf (k + 1) φ).all

private theorem realize_zfIndex {A : ZFSet.{u}} {m k : ℕ}
    {v : Fin m → A} {xs : Fin k → A} {ρ : ℕ → ZFSet.{u}}
    (hxs : ∀ j : Fin k, ρ (k - 1 - j.1) = (xs j).1)
    (hv : ∀ i : Fin m, ρ (k + i.1) = (v i).1)
    (t : setLanguage.Term (Fin m ⊕ Fin k)) :
    (t.realize (Sum.elim v xs)).1 = ρ (zfIndex t) := by
  cases t with
  | var s =>
    cases s with
    | inl i =>
      simp only [Term.realize_var, Sum.elim_inl, zfIndex]
      exact (hv i).symm
    | inr j =>
      simp only [Term.realize_var, Sum.elim_inr, zfIndex]
      exact (hxs j).symm
  | func f _ => exact Empty.elim f

/-- Realization of a reverse-translated formula agrees with Mathlib realization. -/
theorem realize_boundedToZf {A : ZFSet.{u}} {m : ℕ} :
    ∀ {k : ℕ} (φ : setLanguage.BoundedFormula (Fin m) k)
      {v : Fin m → A} {xs : Fin k → A} {ρ : ℕ → ZFSet.{u}},
      (∀ j : Fin k, ρ (k - 1 - j.1) = (xs j).1) →
      (∀ i : Fin m, ρ (k + i.1) = (v i).1) →
      (φ.Realize v xs ↔ Realize { z : ZFSet.{u} | z ∈ A } (boundedToZf k φ) ρ)
  | _, .falsum, _, _, _, _, _ => by
    simp [boundedToZf, BoundedFormula.Realize, realize_bot]
  | _, .equal t₁ t₂, v, xs, ρ, hxs, hv => by
    simp only [boundedToZf, realize_eq]
    constructor
    · intro h
      exact (realize_zfIndex hxs hv t₁).symm.trans
        ((congrArg Subtype.val h).trans (realize_zfIndex hxs hv t₂))
    · intro h
      exact Subtype.ext ((realize_zfIndex hxs hv t₁).trans
        (h.trans (realize_zfIndex hxs hv t₂).symm))
  | _, .rel (l := l) R ts, v, xs, ρ, hxs, hv => by
    cases R
    simp only [boundedToZf, realize_mem]
    exact Iff.of_eq (congrArg₂ (· ∈ ·) (realize_zfIndex hxs hv (ts 0))
      (realize_zfIndex hxs hv (ts 1)))
  | k, .imp φ ψ, _, _, _, hxs, hv => by
    simp only [boundedToZf, BoundedFormula.Realize, realize_imp]
    exact imp_congr (realize_boundedToZf φ hxs hv) (realize_boundedToZf ψ hxs hv)
  | k, .all φ, v, xs, ρ, hxs, hv => by
    simp only [boundedToZf, BoundedFormula.realize_all, realize_all]
    have hstep (a : A) :
        φ.Realize v (Fin.snoc xs a) ↔
          Realize { z : ZFSet.{u} | z ∈ A } (boundedToZf (k + 1) φ) (envCons a.1 ρ) := by
      refine realize_boundedToZf φ ?_ ?_
      · intro j
        cases j using Fin.lastCases with
        | last => simp [Fin.snoc_last, envCons_zero]
        | cast j =>
          have hidx : (k + 1) - 1 - j.castSucc.1 = k - 1 - j.1 + 1 := by
            simp [Fin.val_castSucc]; omega
          rw [hidx, envCons_succ, Fin.snoc_castSucc]
          exact hxs j
      · intro i
        have hidx : k + 1 + i.1 = k + i.1 + 1 := by omega
        rw [hidx, envCons_succ]
        exact hv i
    constructor
    · intro h x hx
      exact (hstep ⟨x, hx⟩).1 (h ⟨x, hx⟩)
    · intro h a
      exact (hstep a).2 (h a.1 a.2)

/-! ## Finite sequences of parameters -/

theorem envOfFinSeq_mem {A s : ZFSet.{u}} {n i : ℕ} (hF : ZFSet.IsFunc (zfNat n) A s)
    (hi : i < n) : envOfFinSeq s i ∈ A := by
  have hdom : zfNat.{u} i ∈ dom s := by
    rw [dom_eq_of_isFunc hF]
    exact zfNat_mem_iff.mpr hi
  unfold envOfFinSeq
  simp only [hdom, ↓reduceIte]
  exact apply_mem_codomain hF (zfNat_mem_iff.mpr hi)

theorem envOfFinSeq_eq_empty {A s : ZFSet.{u}} {n i : ℕ} (hF : ZFSet.IsFunc (zfNat n) A s)
    (hi : n ≤ i) : envOfFinSeq s i = ∅ := by
  have hdom : zfNat.{u} i ∉ dom s := by
    rw [dom_eq_of_isFunc hF]
    exact fun h => Nat.not_lt.2 hi (zfNat_mem_iff.mp h)
  unfold envOfFinSeq
  simp [hdom]

/-- A finite sequence of elements of `A` belongs to `finSeqs A`. -/
theorem finSeq_of_fn {A : ZFSet.{u}} {n : ℕ} (a : Fin n → ↥A) :
    ∃ s ∈ forcingFinSeqs A, ∀ i : ℕ, envOfFinSeq s i = if h : i < n then (a ⟨i, h⟩).1 else ∅ := by
  obtain ⟨s, hs, hspec⟩ := exists_finSeq_of_list (List.ofFn fun i => (a i).1)
    (fun x hx => by
      obtain ⟨i, hi⟩ := List.mem_ofFn.1 hx
      exact hi ▸ (a i).2)
  refine ⟨s, hs, fun i => ?_⟩
  rw [hspec, List.getD_eq_getElem?_getD]
  by_cases hi : i < n
  · have hlen : i < (List.ofFn fun j => (a j).1).length := by simpa using hi
    simp [hi, List.getElem_ofFn]
  · have hlen : (List.ofFn fun j => (a j).1).length ≤ i := by simpa using Nat.not_lt.1 hi
    simp [hi]

/-! ## Agreement of the two definable power sets -/

/-- Relabel `Option (Fin n)` so that `none` is index `0` and `some i` is index `i+1`. -/
def optionFinToFin (n : ℕ) : Option (Fin n) → Fin (n + 1)
  | none => 0
  | some i => i.succ

/-- Relabel `Fin (n+1)` so that `0` is `none` and `i+1` is `some i`. -/
def finToOptionFin (n : ℕ) : Fin (n + 1) → Option (Fin n) :=
  Fin.cases none fun i => some i

theorem Def_subset_defPowerset (A : ZFSet.{u}) : Def A ⊆ defPowerset A := by
  intro y hy
  obtain ⟨n, φ, a, rfl⟩ := mem_Def.1 hy
  let ψ : setLanguage.Formula (Fin (n + 1)) := φ.relabel (optionFinToFin n)
  let ρfun : ZFFormula := boundedToZf (m := n + 1) 0 ψ
  obtain ⟨s, hs, hsenv⟩ := finSeq_of_fn a
  refine mem_defPowerset.2 ⟨subset_of_mem_Def hy, ρfun, s, ?_, ?_⟩
  · exact mem_forcingFinSeqs.2 (mem_forcingFinSeqs.1 hs)
  intro x hx
  have hsat : x ∈ definableSubset A φ a ↔ Satisfies A φ (assign ⟨x, hx⟩ a) := by
    refine (mem_definableSubset A φ a ⟨x, hx⟩).trans ?_
    apply iff_of_eq
    congr 1
    funext i
    cases i <;> rfl
  let xA : ↥A := ⟨x, hx⟩
  let v : Fin (n + 1) → ↥A := fun i => if h : i.1 = 0 then xA else a ⟨i.1 - 1, by omega⟩
  have hrel : Satisfies A φ (assign xA a) ↔ ψ.Realize v := by
    simp only [Satisfies, ψ, Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext i
    cases i with
    | none => simp [optionFinToFin, assign, v]
    | some k => simp [optionFinToFin, assign, v]
  let ρ : ℕ → ZFSet.{u} := envCons x (envOfFinSeq s)
  have hρv : ∀ i : Fin (n + 1), ρ (0 + i.1) = (v i).1 := by
    intro i
    cases i using Fin.cases with
    | zero => simp [ρ, v, xA]
    | succ i =>
      simp [ρ, v, envCons_succ, hsenv, i.2]
  have hreal := realize_boundedToZf (A := A) (k := 0) ψ
    (v := v) (xs := Fin.elim0) (ρ := ρ)
    (fun j => j.elim0) (fun i => hρv i)
  rw [definableSubset_eq, ZFSet.mem_sep]
  constructor
  · intro h
    obtain ⟨_, hsat'⟩ := h.2
    exact hreal.1 (hrel.1 hsat')
  · intro h
    exact ⟨hx, hx, hrel.2 (hreal.2 h)⟩

theorem defPowerset_subset_Def_of_empty_mem {A : ZFSet.{u}} (h0 : (∅ : ZFSet.{u}) ∈ A) :
    defPowerset A ⊆ Def A := by
  intro y hy
  obtain ⟨hyA, φ, s, hs, hspec⟩ := mem_defPowerset.1 hy
  obtain ⟨nset, hnω, hF⟩ := mem_forcingFinSeqs.1 hs
  obtain ⟨n, hn⟩ := (ImOdLc.mem_omega_iff (x := nset)).1 hnω
  subst hn
  have hFz : ZFSet.IsFunc (zfNat n) A s := by
    simpa [zfNat_eq_toZFSet, natSet] using hF
  let N := max n φ.freeBound
  let a : Fin N → ↥A := fun i =>
    if h : i.1 < n then ⟨envOfFinSeq s i.1, envOfFinSeq_mem hFz h⟩ else ⟨∅, h0⟩
  have hbd : φ.freeBound ≤ N + 1 + 0 := by
    have : φ.freeBound ≤ N := le_max_right _ _
    omega
  let ψb : setLanguage.Formula (Fin (N + 1)) := zfToBounded N 0 φ
  let ψ : SetFormula (Option (Fin N)) := Formula.relabel (finToOptionFin N) ψb
  refine mem_Def.2 ⟨N, ψ, a, ?_⟩
  rw [definableSubset_eq]
  ext x
  rw [ZFSet.mem_sep]
  constructor
  · intro hx
    have hxA : x ∈ A := hyA hx
    refine ⟨hxA, hxA, ?_⟩
    have hxφ : Realize { z : ZFSet.{u} | z ∈ A } φ (envCons x (envOfFinSeq s)) :=
      (hspec x hxA).1 hx
    let v : Fin (N + 1) → ↥A := fun i =>
      if h : i.1 = 0 then ⟨x, hxA⟩ else a ⟨i.1 - 1, by omega⟩
    have hv : ∀ j (_hj₁ : (0 : ℕ) ≤ j) (hj₂ : j < N + 1 + 0),
        envCons x (envOfFinSeq s) j = (v ⟨j, by omega⟩).1 := by
      intro j _ hj
      cases j with
      | zero => simp [v]
      | succ j =>
        have hjN : j < N := by omega
        simp [v, envCons_succ, a]
        by_cases hjn : j < n
        · simp [hjn]
        · simp [hjn]
          exact envOfFinSeq_eq_empty hFz (Nat.not_lt.1 hjn)
    have hto := realize_zfToBounded (A := A) (m := N) (n := 0) φ hbd
      (v := v) (xs := Fin.elim0) (ρ := envCons x (envOfFinSeq s))
      (fun _ h => (Nat.not_lt_zero _ h).elim) hv
    have hψb : Formula.Realize ψb v := hto.2 hxφ
    simp only [Satisfies, ψ, Formula.realize_relabel]
    refine Iff.mp ?_ hψb
    apply iff_of_eq
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => simp [finToOptionFin, assign, v]
    | succ i => simp [finToOptionFin, assign, v]
  · rintro ⟨hxA, _, hsat⟩
    let v : Fin (N + 1) → ↥A := fun i =>
      if h : i.1 = 0 then ⟨x, hxA⟩ else a ⟨i.1 - 1, by omega⟩
    have hψb : Formula.Realize ψb v := by
      simp only [Satisfies, ψ, Formula.realize_relabel] at hsat
      refine Iff.mp ?_ hsat
      apply iff_of_eq
      congr 1
      funext i
      cases i using Fin.cases with
      | zero => simp [finToOptionFin, assign, v]
      | succ i => simp [finToOptionFin, assign, v]
    have hv : ∀ j (_hj₁ : (0 : ℕ) ≤ j) (hj₂ : j < N + 1 + 0),
        envCons x (envOfFinSeq s) j = (v ⟨j, by omega⟩).1 := by
      intro j _ hj
      cases j with
      | zero => simp [v]
      | succ j =>
        simp [v, envCons_succ, a]
        by_cases hjn : j < n
        · simp [hjn]
        · simp [hjn]
          exact envOfFinSeq_eq_empty hFz (Nat.not_lt.1 hjn)
    have hto := realize_zfToBounded (A := A) (m := N) (n := 0) φ hbd
      (v := v) (xs := Fin.elim0) (ρ := envCons x (envOfFinSeq s))
      (fun _ h => (Nat.not_lt_zero _ h).elim) hv
    exact (hspec x hxA).2 (hto.1 hψb)

theorem eq_empty_of_subset_empty {y : ZFSet.{u}} (h : y ⊆ ∅) : y = ∅ :=
  ZFSet.ext fun z => ⟨fun hz => (ZFSet.notMem_empty z (h hz)).elim,
    fun hz => (ZFSet.notMem_empty z hz).elim⟩

theorem Def_eq_defPowerset_empty : Def (∅ : ZFSet.{u}) = defPowerset ∅ := by
  apply ZFSet.ext
  intro y
  constructor
  · intro hy
    have hy0 : y = ∅ := eq_empty_of_subset_empty (subset_of_mem_Def hy)
    subst hy0
    refine mem_defPowerset.2 ⟨fun z hz => (ZFSet.notMem_empty z hz).elim, ZFFormula.bot, ∅, ?_,
      fun x hx => (ZFSet.notMem_empty x hx).elim⟩
    refine mem_forcingFinSeqs.2 ⟨zfNat 0, zfNat_mem_omega 0,
      ⟨fun p hp => (ZFSet.notMem_empty p hp).elim, ?_⟩⟩
    intro a ha
    simp [zfNat_eq_toZFSet] at ha
  · intro hy
    have : y = ∅ := eq_empty_of_subset_empty (mem_defPowerset.1 hy).1
    subst this
    exact empty_mem_Def _

theorem Def_eq_defPowerset_of_empty_mem {A : ZFSet.{u}} (h0 : (∅ : ZFSet.{u}) ∈ A) :
    Def A = defPowerset A :=
  ZFSet.ext fun _ => ⟨fun h => Def_subset_defPowerset A h, fun h => defPowerset_subset_Def_of_empty_mem h0 h⟩

/-! ## Agreement of the two hierarchies -/

theorem empty_mem_Lstage_of_ne_zero {α : Ordinal.{u}} (hα : α ≠ 0) :
    (∅ : ZFSet.{u}) ∈ Lstage α := by
  have h0 : (0 : Ordinal.{u}) < α := lt_of_le_of_ne bot_le hα.symm
  refine Lstage_mono (Order.add_one_le_of_lt h0) ?_
  rw [Lstage_add_one, Lstage_zero]
  exact empty_mem_Def _

/-- The two constructible hierarchies agree at every ordinal. -/
theorem Lstage_eq_lStage (α : Ordinal.{u}) : Lstage α = lStage α := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [Lstage_zero, lStage_zero]
  | add_one α ih =>
    rw [Lstage_add_one, ← Order.succ_eq_add_one, lStage_succ, ih]
    by_cases hα : α = 0
    · subst hα
      rw [lStage_zero]
      exact Def_eq_defPowerset_empty
    · exact Def_eq_defPowerset_of_empty_mem (by
        rw [← ih]
        exact empty_mem_Lstage_of_ne_zero hα)
  | limit α hα ih =>
    have hl : IsLimitOrd α := (isLimitOrd_iff_isSuccLimit α).2 hα
    have h0 : α ≠ 0 := hl.1
    have hns : ∀ β, α ≠ Order.succ β := by
      intro β h
      have hβ : β < α := h ▸ (Order.succ_eq_add_one β ▸ lt_add_one β)
      have : Order.succ β < α := by
        simpa [Order.succ_eq_add_one] using hl.2 β hβ
      exact (lt_irrefl α (h ▸ this)).elim
    apply ZFSet.ext
    intro x
    rw [mem_Lstage_limit hl, mem_lStage_limit h0 hns]
    constructor
    · rintro ⟨β, hβ, hx⟩
      exact ⟨β, hβ, (ih β hβ) ▸ hx⟩
    · rintro ⟨β, hβ, hx⟩
      exact ⟨β, hβ, (ih β hβ).symm ▸ hx⟩

theorem rank_Lstage (α : Ordinal.{u}) : (Lstage α).rank = α := by
  rw [Lstage_eq_lStage, rank_lStage]

/-! ## Collapse and elementarity -/

theorem mostowski_eq_mostowskiCollapse {X : ZFSet.{u}} (x : ↥X) :
    mostowski (setMem_wf X) x =
      mostowskiCollapse { z : ZFSet.{u} | z ∈ X } x.1 := by
  induction x using (setMem_wf X).induction with
  | h x ih =>
    ext z
    rw [mem_mostowski, mem_mostowskiCollapse]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.1, y.2, hy, (ih y hy).symm⟩
    · rintro ⟨y, hyX, hyx, rfl⟩
      exact ⟨⟨y, hyX⟩, hyx, ih ⟨y, hyX⟩ hyx⟩

theorem mem_collapseOf_iff {X z : ZFSet.{u}} :
    z ∈ collapseOf X ↔
      ∃ x ∈ X, mostowskiCollapse { w : ZFSet.{u} | w ∈ X } x = z := by
  rw [collapseOf, mem_mostowskiImage]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, x.2, (mostowski_eq_mostowskiCollapse x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, mostowski_eq_mostowskiCollapse ⟨x, hx⟩⟩

theorem IsElementarySubstructure.isExtensionalIn {X M : ZFSet.{u}}
    (h : IsElementarySubstructure X M) (hM : M.IsTransitive) :
    IsExtensionalIn { z : ZFSet.{u} | z ∈ X } := by
  intro x hx y hy hxy
  exact congrArg Subtype.val (h.extensional hM ⟨x, hx⟩ ⟨y, hy⟩ fun z => hxy z.1 z.2)

/-- Elementarity for this repository's language implies preservation of `ZFFormula` truth. -/
theorem IsElementarySubstructure.realize_iff {X M : ZFSet.{u}}
    (h : IsElementarySubstructure X M) (hne : ∃ x, x ∈ X) (φ : ZFFormula)
    (ρ : ℕ → ZFSet.{u}) (hρ : ∀ i < φ.freeBound, ρ i ∈ X) :
    Realize { z : ZFSet.{u} | z ∈ X } φ ρ ↔ Realize { z : ZFSet.{u} | z ∈ M } φ ρ := by
  obtain ⟨x0, hx0⟩ := hne
  let m := φ.freeBound
  let ρ' : ℕ → ZFSet.{u} := fun i => if i < m then ρ i else x0
  have hcongX : Realize { z : ZFSet.{u} | z ∈ X } φ ρ ↔
      Realize { z : ZFSet.{u} | z ∈ X } φ ρ' :=
    realize_congr fun i hi => by simp [ρ', m, hi]
  have hρM : ∀ i < φ.freeBound, ρ i ∈ M := fun i hi => h.1 (hρ i hi)
  have hcongM : Realize { z : ZFSet.{u} | z ∈ M } φ ρ ↔
      Realize { z : ZFSet.{u} | z ∈ M } φ ρ' :=
    realize_congr fun i hi => by simp [ρ', m, hi]
  have hbd : φ.freeBound ≤ m + 1 + 0 := by omega
  let vX : Fin (m + 1) → ↥X := fun i =>
    if hi : i.1 < m then ⟨ρ i.1, hρ i.1 hi⟩ else ⟨x0, hx0⟩
  let vM : Fin (m + 1) → ↥M := fun i => ⟨(vX i).1, h.1 (vX i).2⟩
  have hvX : ∀ j (_ : (0 : ℕ) ≤ j) (hj : j < m + 1 + 0), ρ' j = (vX ⟨j, by omega⟩).1 := by
    intro j _ hj
    by_cases hjm : j < m
    · simp [ρ', vX, hjm]
    · have : j = m := by omega
      subst this
      simp [ρ', vX]
  have hvM : ∀ j (_ : (0 : ℕ) ≤ j) (hj : j < m + 1 + 0), ρ' j = (vM ⟨j, by omega⟩).1 := by
    intro j hj1 hj2
    simpa [vM] using hvX j hj1 hj2
  have hX := realize_zfToBounded (A := X) (m := m) (n := 0) φ hbd
    (v := vX) (xs := Fin.elim0) (ρ := ρ') (fun _ h => (Nat.not_lt_zero _ h).elim) hvX
  have hM := realize_zfToBounded (A := M) (m := m) (n := 0) φ hbd
    (v := vM) (xs := Fin.elim0) (ρ := ρ') (fun _ h => (Nat.not_lt_zero _ h).elim) hvM
  have helem := h.2 (m + 1) (zfToBounded m 0 φ) vX
  exact hcongX.trans (hX.symm.trans (helem.symm.trans (hM.trans hcongM.symm)))

theorem satisfies_iff_of_elementary {X M : ZFSet.{u}}
    (h : IsElementarySubstructure X M) (hne : ∃ x, x ∈ X) {φ : ZFFormula}
    (hφ : φ.IsSentence) :
    TopologyByExample.Forcing.Satisfies { z : ZFSet.{u} | z ∈ X } φ ↔
      TopologyByExample.Forcing.Satisfies { z : ZFSet.{u} | z ∈ M } φ := by
  obtain ⟨x0, hx0⟩ := hne
  have hX : Realize { z : ZFSet.{u} | z ∈ X } φ (fun _ => x0) ↔
      TopologyByExample.Forcing.Satisfies { z : ZFSet.{u} | z ∈ X } φ :=
    realize_of_isSentence hφ _
  have hM : Realize { z : ZFSet.{u} | z ∈ M } φ (fun _ => x0) ↔
      TopologyByExample.Forcing.Satisfies { z : ZFSet.{u} | z ∈ M } φ :=
    realize_of_isSentence hφ _
  have hρ : ∀ i < φ.freeBound, (fun _ : ℕ => x0) i ∈ X := by
    intro i hi
    exact (Nat.not_lt_zero i (hφ ▸ hi)).elim
  exact hX.symm.trans ((h.realize_iff ⟨x0, hx0⟩ φ (fun _ => x0) hρ).trans hM)

/-! ## General condensation -/

/-- **General condensation.** For every limit ordinal `λ > ω` and every nonempty elementary
substructure `X` of `L_λ`, the Mostowski collapse of `X` is `L_β` for some `β ≤ λ`.

The hypothesis `ω < λ` is the one used by the vendored argument: it puts `ω` into `L_λ`, and
with it the finite codes of formulas that first appear at stages `ω + 2` and `ω + 3`. Those
sets make it possible to describe the construction of `L` from inside the stage. The case
`λ = ω` does not need that description; see `condensation_of_limit`. -/
theorem condensation_limit {lam : Ordinal.{u}} (hlim : IsLimitOrd lam)
    (hω : Ordinal.omega0.{u} < lam) {X : ZFSet.{u}}
    (hX : IsElementarySubstructure X (Lstage lam)) (hne : ∃ x, x ∈ X) :
    ∃ β ≤ lam, collapseOf X = Lstage β := by
  have hEq : Lstage lam = lStage lam := Lstage_eq_lStage lam
  have hns : ∀ β, lam ≠ Order.succ β := by
    intro β h
    have hβ : β < lam := h ▸ (Order.succ_eq_add_one β ▸ lt_add_one β)
    have : Order.succ β < lam := by
      simpa [Order.succ_eq_add_one] using hlim.2 β hβ
    exact (lt_irrefl lam (h ▸ this)).elim
  have hSatL : TopologyByExample.Forcing.Satisfies { z : ZFSet.{u} | z ∈ Lstage lam } axL.{u} := by
    rw [hEq]
    exact satisfies_axL_lStage_limit hω hns
  have hSatX : TopologyByExample.Forcing.Satisfies { z : ZFSet.{u} | z ∈ X } axL.{u} :=
    (satisfies_iff_of_elementary hX hne isSentence_axL).2 hSatL
  have hExt : IsExtensionalIn { z : ZFSet.{u} | z ∈ X } :=
    hX.isExtensionalIn (Lstage_transitive lam)
  have hSB : ∀ x ∈ ({ z : ZFSet.{u} | z ∈ X } : Set _), x ∈ Lstage lam := fun x hx => hX.1 hx
  obtain ⟨β, _, _, himg⟩ := condensation_mostowski (S := { z : ZFSet.{u} | z ∈ X })
    (B := Lstage lam) hSB hExt ⟨hne.choose, hne.choose_spec⟩ hSatX
  have hcol : collapseOf X = lStage β := by
    apply ZFSet.ext
    intro z
    rw [mem_collapseOf_iff]
    have := Set.ext_iff.1 himg z
    simpa [Set.mem_image, Set.mem_ofPred_eq] using this
  refine ⟨β, ?_, hcol.trans (Lstage_eq_lStage β).symm⟩
  have hrank : (collapseOf X).rank = β := by
    rw [hcol, rank_lStage]
  rw [← hrank, ZFSet.rank_le_iff]
  intro z hz
  obtain ⟨y, hy⟩ := (mem_collapseOf_iff).1 hz
  have r1 := collapseOf_rank_le X ⟨y, hy.1⟩
  have hyz : mostowski (setMem_wf X) ⟨y, hy.1⟩ = z := by
    rw [mostowski_eq_mostowskiCollapse, hy.2]
  rw [hyz] at r1
  exact r1.trans_lt (mem_V_iff.1 (Lstage_subset_V lam (hX.1 hy.1)))

/--
**Condensation at every limit ordinal.** For every limit ordinal `λ` and every nonempty
elementary substructure `X` of `L_λ`, the Mostowski collapse of `X` is `L_β` for some `β ≤ λ`.

The only limit ordinal at or below `ω` is `ω` itself, and condensation holds there
trivially. `L_ω` is the set of hereditarily finite sets. Each of them can be pinned down
by its own formula, so the only elementary substructure of `L_ω` is all of `L_ω`, and
collapsing it just gives `L_ω` back. The restriction `λ > ω` in the general argument is a
convenience: above `ω` the stage contains `ω` as an element, and with it the finite codes
of formulas that first appear a few stages later, which makes it easier to describe the
construction of `L` from inside the stage.
-/
theorem condensation_of_limit {lam : Ordinal.{u}} (hlim : IsLimitOrd lam)
    {X : ZFSet.{u}} (hX : IsElementarySubstructure X (Lstage lam)) (hne : ∃ x, x ∈ X) :
    ∃ β ≤ lam, collapseOf X = Lstage β := by
  have hωle : Ordinal.omega0.{u} ≤ lam :=
    Ordinal.omega0_le_of_isSuccLimit ((isLimitOrd_iff_isSuccLimit lam).1 hlim)
  rcases hωle.eq_or_lt with hω | hω
  · subst hω
    exact ⟨Ordinal.omega0, le_rfl, collapseOf_elementary_Lstage_omega hX hne⟩
  · exact condensation_limit hlim hω hX hne

end ImOdLc
