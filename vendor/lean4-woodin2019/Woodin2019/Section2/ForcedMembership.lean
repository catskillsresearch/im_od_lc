module

public import Woodin2019.Section2.ConstructibleHull
public import Woodin2019.Section2.HullGeneric
public import SetModel.Forcing.UniformRelation
public import SetModel.Reflection.HullLevel

/-!
# Membership in a set of `L(A, ℝ)` and the symmetric collapse of a hull

Let `B` be the set of reals that a code gives from a finite sequence `E` of sets of reals, with
`E(0) = A`, and a finite sequence `ζ` of ordinals, in the constructible hierarchy over `A` and `ℝ`
(`ubVal`). Let `Tr` be a sequence of trees for the sets `E(i)`. In an extension by `Col(ω, <l)` the
sets `p[Tr(i)] ∩ ℝ*` replace `E(i)`, and the symmetric reals `ℝ*` replace `ℝ`. The statement `UbPhi`
says, for a name `τ` for a real in an extension by `Col(ω, <κ)`, that the real of `τ` belongs to the
set that the code gives from these sets.

* `ubO`, `ubO'`: the conditions of `Col(ω, <κ)` that force a statement in the extensions by
  `Col(ω, <l)`, and the restrictions of the conditions that force its negation. The union of the two
  sets is dense (`ubO_dense`), and no element of the first is compatible with an element of the second
  (`ubO_incompatible`).
* `ub_exists_phi`: for a hull pair `X ⊆ Y` that does not move the ordinals of `ζ`, and a filter
  `g ∈ Y` that is generic over `X`, there is a generic filter `H` over `X` that extends `g ∩ X` such
  that `UbPhi` is true for `H` if and only if the real of `τ` and `g` belongs to `B`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace Woodin2019

universe u

/-! ### Conditions that decide a statement -/

section Decide

variable {V : Type u} [L.Structure V] {n : ℕ}

section Defs

variable [IsZF V]

/-- The conditions of `Col(ω, <κ)` that force the formula `χ` of the names `v` for `Col(ω, <l)`. -/
noncomputable def ubO (χ : L.BoundedFormula Empty n) (v : Fin n → V) (l κ : V) : V :=
  sep (colP κ) fun s => Forces (colP l) (colR l) χ s v

/-- The restrictions to `κ` of the conditions of `Col(ω, <l)` that force the negation of `χ`. -/
noncomputable def ubO' (χ : L.BoundedFormula Empty n) (v : Fin n → V) (l κ : V) : V :=
  sep (colP κ) fun s => ∃ q, q ∈ colP l ∧ q ∩ colS κ = s ∧ Forces (colP l) (colR l) (∼χ) q v

theorem mem_ubO {χ : L.BoundedFormula Empty n} {v : Fin n → V} {l κ s : V} :
    s ∈ ubO χ v l κ ↔ s ∈ colP κ ∧ Forces (colP l) (colR l) χ s v :=
  mem_sep (DP.forces χ (v := fun i _ => v i) (.const _) (.const _) (.var 0) fun _ => .const _)

theorem ubO'_def (χ : L.BoundedFormula Empty n) (v : Fin n → V) (l κ : V) :
    DP fun c : Fin 1 → V => ∃ q, q ∈ colP l ∧ q ∩ colS κ = c 0 ∧
      Forces (colP l) (colR l) (∼χ) q v := by
  have h : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => Forces (colP l) (colR l) (∼χ) (f c) v :=
    fun hf => DP.forces (∼χ) (v := fun i _ => v i) (.const _) (.const _) hf fun _ => .const _
  prove_def

theorem mem_ubO' {χ : L.BoundedFormula Empty n} {v : Fin n → V} {l κ s : V} :
    s ∈ ubO' χ v l κ ↔ s ∈ colP κ ∧ ∃ q, q ∈ colP l ∧ q ∩ colS κ = s ∧
      Forces (colP l) (colR l) (∼χ) q v := mem_sep (ubO'_def χ v l κ)

end Defs

variable [IsZFC V] [Countable V] {χ : L.BoundedFormula Empty n} {v : Fin n → V} {l κ : V}

/-- The union of `ubO` and `ubO'` is dense in `Col(ω, <κ)`. -/
theorem ubO_dense (hκl : κ ⊆ l) {p : V} (hp : p ∈ colP κ) :
    ∃ s, (s ∈ ubO χ v l κ ∨ s ∈ ubO' χ v l κ) ∧ Le (colP κ) (colR κ) s p := by
  by_cases h1 : p ∈ ubO χ v l κ
  · exact ⟨p, .inl h1, (levyCol κ).isPoset.refl hp⟩
  have hpl := colP_mono hκl p hp
  have h2 : ∃ H : Generic (levyCol l), p ∈ H ∧ ¬ χ.Realize Empty.elim fun i => H.val (v i) := by
    by_contra h3
    push Not at h3
    exact h1 (mem_ubO.2 ⟨hp, (forces_iff (ℙ := levyCol l)).2 ⟨hpl, h3⟩⟩)
  obtain ⟨H, hpH, hH⟩ := h2
  obtain ⟨q, hq, h3⟩ := (H.realize_iff (∼χ) v).1 (BoundedFormula.realize_not.2 hH)
  obtain ⟨r, hr, hrp, hrq⟩ := H.dir hpH hq
  have hrl : r ∈ colP l := H.mem_P hr
  refine ⟨r ∩ colS κ, .inr (mem_ubO'.2 ⟨inter_colS_mem hrl κ, r, hrl, rfl,
    h3.mono (levyCol l).isPoset hrq⟩), le_colR.2 ⟨inter_colS_mem hrl κ, hp, fun z hz => ?_⟩⟩
  exact mem_inter.2 ⟨(le_colR.1 hrp).2.2 z hz, colP_subset hp hz⟩

/-- An element of `ubO` is not compatible with an element of `ubO'`. -/
theorem ubO_incompatible (hκ : IsOrd κ) (hκl : κ ⊆ l) {s s' : V} (hs : s ∈ ubO χ v l κ)
    (hs' : s' ∈ ubO' χ v l κ) :
    ¬ ∃ r, Le (colP κ) (colR κ) r s ∧ Le (colP κ) (colR κ) r s' := fun ⟨r, h1, h2⟩ => by
  obtain ⟨-, hsF⟩ := mem_ubO.1 hs
  obtain ⟨-, q, hq, h3, h4⟩ := mem_ubO'.1 hs'
  obtain ⟨hr, -, hsr⟩ := le_colR.1 h1
  have h5 := union_mem_colP hκ hκl hr (Subset.refl _) hq (h3 ▸ (le_colR.1 h2).2.2)
  obtain ⟨H, hH⟩ := exists_generic (levyCol l) h5
  have h6 := ((forces_iff (ℙ := levyCol l)).1 h4).2 H
    (H.up hH (le_colR.2 ⟨h5, hq, fun z hz => mem_union.2 (.inr hz)⟩))
  have h7 := ((forces_iff (ℙ := levyCol l)).1 hsF).2 H
    (H.up hH (le_colR.2 ⟨h5, hsF.mem, fun z hz => mem_union.2 (.inl (hsr z hz))⟩))
  exact BoundedFormula.realize_not.1 h6 h7

end Decide

/-! ### The statement about the extensions -/

section Phi

variable {V : Type u} [L.Structure V] [IsZF V] {m : ℕ}

/-- The value of the code `c` at the sequences `E` and `ζ` in the constructible hierarchy over the sets
`E(0)` and `R`. -/
noncomputable def ubVal (R E ζ c : V) : V := cval R (ubGam R (app E ∅)) E ζ c

@[defnu] theorem UT.ubGam {f g : ∀ A : ZModel.{u}, (Fin m → A) → A} (hf : UT f) (hg : UT g) :
    UT fun A c => ubGam (f A c) (g A c) := by unfold Woodin2019.ubGam; prove_up

@[defnu] theorem UT.ubVal {f g h k : ∀ A : ZModel.{u}, (Fin m → A) → A} (hf : UT f) (hg : UT g)
    (hh : UT h) (hk : UT k) : UT fun A c => ubVal (f A c) (g A c) (h A c) (k A c) := by
  unfold Woodin2019.ubVal; prove_up

theorem map_ubVal {W U : Type*} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)
    (R E ζ c : W) : e (ubVal R E ζ c) = ubVal (e R) (e E) (e ζ) (e c) := by
  rw [ubVal, ubVal, e.map_cval, map_ubGam, e.map_app, e.map_empty]

/-- The projections, restricted to `R`, of the trees of `Tr(i) = ⟨⟨T₀, α⟩, T₁⟩`, for `i ∈ N`. -/
noncomputable def ubExt (Tr N R : V) : V :=
  lam N fun i => proj (pfst (pfst (app Tr i))) (psnd (pfst (app Tr i))) ∩ R

/-- The real of the name `τ` and the filter `g ∩ P` belongs to the value of the code `c` over the
symmetric reals. -/
def UbPhi (Tr N ζ c τ P l D g : V) : Prop :=
  rdn τ (g ∩ P) ∈ ubVal (symR l D g) (ubExt Tr N (symR l D g)) ζ c

theorem UP.ubPhi : UP.{u} fun _ (c : Fin 9 → _) =>
    UbPhi (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) := by
  unfold UbPhi ubExt; prove_up

/-- A formula that expresses `UbPhi`. -/
noncomputable def ubPhF : L.BoundedFormula Empty 9 := UP.ubPhi.{u}.choose

/-- The names of the parameters of `UbPhi`. -/
noncomputable def ubNm (Tr N ζ c τ κ l : V) : Fin 9 → V :=
  ![chk Tr, chk N, chk ζ, chk c, chk τ, chk (colP κ), chk l, chk (symD l), genN (colP l)]

theorem realize_ubPhF {Tr N ζ c τ κ l : V} (H : Generic (levyCol l)) :
    ubPhF.{u}.Realize Empty.elim (fun i => H.val (ubNm Tr N ζ c τ κ l i)) ↔
      UbPhi (H.chkEmb Tr) (H.chkEmb N) (H.chkEmb ζ) (H.chkEmb c) (H.chkEmb τ) (H.chkEmb (colP κ))
        (H.chkEmb l) (H.chkEmb (symD l)) H.gen :=
  (UP.ubPhi.{u}.choose_spec ⟨H.Ext⟩ _).symm

/-- The condition `s` of `Col(ω, <l)` forces `UbPhi`, or its negation if `χ` is the negation of
`ubPhF`. -/
def UbFo (χ : L.BoundedFormula Empty 9) (s Tr N ζ c τ κ l : V) : Prop :=
  Forces (colP l) (colR l) χ s (ubNm Tr N ζ c τ κ l)

@[defnu] theorem UP.ubFo (χ : L.BoundedFormula Empty 9)
    {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ : ∀ A : ZModel.{u}, (Fin m → A) → A} (h₀ : UT f₀) (h₁ : UT f₁)
    (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) (h₇ : UT f₇) :
    UP fun A c => UbFo χ (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c)
      (f₇ A c) := by
  refine (UP.forces χ (f := fun A c => colP (f₇ A c)) (g := fun A c => colR (f₇ A c)) (h := f₀)
    (v := ![fun A c => chk (f₁ A c), fun A c => chk (f₂ A c), fun A c => chk (f₃ A c),
      fun A c => chk (f₄ A c), fun A c => chk (f₅ A c), fun A c => chk (colP (f₆ A c)),
      fun A c => chk (f₇ A c), fun A c => chk (symD (f₇ A c)), fun A c => genN (colP (f₇ A c))])
      (by prove_up) (by prove_up) h₀ fun i => ?_).congr fun A c =>
        iff_of_eq (congrArg (Forces (colP (f₇ A c)) (colR (f₇ A c)) χ (f₀ A c)) ?_)
  · fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]; prove_up)
  · ext i; fin_cases i <;> rfl

theorem UP.mem_ubO : UP.{u} fun _ (c : Fin 8 → _) =>
    c 0 ∈ ubO ubPhF.{u} (ubNm (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)) (c 7) (c 6) :=
  UP.congr (P := fun _ c => c 0 ∈ colP (c 6) ∧
    UbFo ubPhF.{u} (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)) (by prove_up)
    fun _ _ => Woodin2019.mem_ubO

theorem UP.mem_ubO' : UP.{u} fun _ (c : Fin 8 → _) =>
    c 0 ∈ ubO' ubPhF.{u} (ubNm (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)) (c 7) (c 6) :=
  UP.congr (P := fun _ c => c 0 ∈ colP (c 6) ∧ ∃ q, q ∈ colP (c 7) ∧ q ∩ colS (c 6) = c 0 ∧
    UbFo (∼ubPhF.{u}) q (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)) (by prove_up)
    fun _ _ => Woodin2019.mem_ubO'

end Phi

/-! ### The symmetric collapse over the first submodel -/

section Hull

@[simp] theorem map_rdn {W U : Type*} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
    (e : EndEmb W U) (τ g : W) : e (rdn τ g) = rdn (e τ) (e g) := by
  rw [rdn, rdn, e.map_sep (P' := fun z => ∃ q, q ∈ e g ∧ opair q z ∈ e τ) fun z _ => by
    rw [e.exists_mem]; simp only [← e.map_opair, e.mem_iff], e.map_prod, e.map_omega]

variable {A N : Type u} [L.Structure A] [L.Structure N] [IsZFC A] [IsZFC N] {i : EndEmb A N}
  {δ l : A} (P : HullPair i δ l)

/-- Elements of `V_ω` have the same image in the two collapses. -/
theorem ub_cY_j_of_mem {c : P.X} (hc : c ∈ Vs (omega : P.X)) : P.cY (P.j c) = P.cX c := by
  have hω : IsOrd (omega : A) := isOrd_omega
  have hT : Vs (omega : A) ∈ P.X :=
    UT.mem_sub (f := fun _ _ => Vs omega) (by prove_up) P.X ![] fun j => j.elim0
  have hcT : (c : A) ∈ Vs (omega : A) :=
    (UP.map_iff (P := fun _ c => c 0 ∈ Vs omega) (by prove_up) (Sub.inc P.X) ![c]).2 hc
  have hs := isTrans_Vs hω _ hcT
  rw [P.cX_eq_self hT (isTrans_Vs hω) Vs_omega_leC hs,
    P.cY_eq_self (P.le hT) (isTrans_Vs hω) Vs_omega_leC (z := P.j c) hs, P.coe_j]

variable [Countable A]

/-- **The comparison of a set of `L(A, ℝ)` with its reinterpretation.** Let `X ⊆ Y` be a hull pair, and
let `B ∈ X` be the value of the code `c` at the sequences `E` and `ζ`. Let the trees of `Tr(k)`
complement each other for the posets below `l`, with the projection `E(k)`, and let the hull pair not
move the ordinals `ζ(k)`. Let `g ∈ Y` be a filter on `Col(ω, <κ)` for which `H₀ = g ∩ X` is generic over
`X`. For every condition `q` of `Col(ω, <l)` with `q ↾ κ ∈ H₀` there is a generic filter `H ∋ q` for
which `UbPhi` is true if and only if the real of `τ` and `g` belongs to `B`. -/
theorem ub_exists_phi (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n))
    (hs : ∀ α, α ∈ l → SizeLt (Vs α) l) {κ Tr M E ζ c τ B m : P.X} (hκl : κ ∈ P.lX)
    (hM : M ∈ (omega : P.X)) (hE : IsFn E M)
    (hTr : ∀ k, k ∈ M → ∀ (n : P.X) (hn : n ∈ (omega : P.X)),
      IsCompl (towerQ (app P.δX n) (P.limX hn)) (app E k) (pfst (pfst (app Tr k)))
        (psnd (app Tr k)) (psnd (pfst (app Tr k))))
    (hB : B = ubVal (Rl P.X) E ζ c) (hc : c ∈ Vs (omega : P.X)) (hm : m ∈ (omega : P.X))
    (hζ : IsFn ζ m) (hfix : ∀ k, k ∈ m → P.cY (P.j (app ζ k)) = P.cX (app ζ k)) {g : A}
    (hgY : g ∈ P.Y) (hg : g ∈ spc (colP (κ : A)) (colR (κ : A)) τ) {H₀ : Generic (levyCol κ)}
    (hH₀ : ∀ s : P.X, s ∈ H₀ ↔ (s : A) ∈ g) {q : P.X} (hq : q ∈ colP P.lX)
    (hqH : q ∩ colS κ ∈ H₀) : ∃ H : Generic (levyCol P.lX), q ∈ H ∧
      (UbPhi (H.chkEmb Tr) (H.chkEmb M) (H.chkEmb ζ) (H.chkEmb c) (H.chkEmb τ) (H.chkEmb (colP κ))
        (H.chkEmb P.lX) (H.chkEmb (symD P.lX)) H.gen ↔ rdn (τ : A) g ∈ (B : A)) := by
  have hω : omega ∈ P.lX := by
    have h1 := P.omega_mem_l
    exact (UP.map_iff (P := fun _ c => omega ∈ c 0) (by prove_up) (Sub.inc P.X) ![P.lX]).1 h1
  obtain ⟨n₀, s₀, hn₀, hk₀, hs₀⟩ := ub_exists_img P hκl hω hgY hH₀
  obtain ⟨H, E', hqH', hE', hEg, hER⟩ := ub_exists_filter_ext P hinc hs hq hn₀ hκl hk₀ hs₀ hqH
  refine ⟨H, hqH', ?_⟩
  -- the reals of the symmetric extension
  let Rs := symR (H.chkEmb P.lX) (H.chkEmb (symD P.lX)) H.gen
  have hRs : ∀ y, y ∈ E' Rs → y ∈ Rl N := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := E'.mem_map.1 hz
    simp only [Rs, symR] at hy
    rw [mem_sep] at hy
    exact E'.mem_Rl_iff.2 hy.1
  have hR : E' Rs = P.cY (Rl P.Y) := SetModel.ext fun y => by
    constructor
    · intro hy
      obtain ⟨r, rfl⟩ := (hER y (hRs y hy)).1 hy
      exact P.cY.mem_iff.2 (P.cY_mem_Rl.1 (hRs _ hy))
    · intro hy
      obtain ⟨r, hr, rfl⟩ := P.cY.mem_map.1 hy
      exact (hER _ (P.cY_mem_Rl.2 hr)).2 ⟨r, rfl⟩
  -- the real of `τ`
  have hr₀ : rdn (τ : A) g ∈ P.Y := UT.mem_sub (f := fun _ c => rdn (c 0) (c 1)) (by prove_up) P.Y
    ![(τ : A), g] fun j => by fin_cases j; exacts [P.le τ.property, hgY]
  have h1 : E' (rdn (H.chkEmb τ) (H.gen ∩ H.chkEmb (colP κ))) = P.cY ⟨_, hr₀⟩ := by
    rw [map_rdn, hE', hEg]
    exact ub_rdn_eq P hg hH₀ hk₀ rfl
  have hjB : P.j B = ubVal (Rl P.Y) (P.j E) (P.j ζ) (P.j c) := by
    rw [hB]
    exact UT.map_eq (f := fun A c => ubVal (Rl A) (c 0) (c 1) (c 2)) (by prove_up) P.j ![E, ζ, c]
  have hjapp : ∀ f k : P.X, P.j (app f k) = app (P.j f) (P.j k) := fun f k =>
    UT.map_eq (f := fun _ c => app (c 0) (c 1)) (by prove_up) P.j ![f, k]
  have hjfn : ∀ {f M : P.X}, IsFn f M → IsFn (P.j f) (P.j M) := fun {f M} h =>
    (UP.map_iff (P := fun _ c => IsFn (c 0) (c 1)) (by prove_up) P.j ![f, M]).2 h
  have hωV : ∀ {k : P.X}, k ∈ (omega : P.X) → k ∈ Vs (omega : P.X) := fun hk =>
    ord_mem_Vs isLim_omega hk
  have hnat : ∀ {k : P.X}, k ∈ (omega : P.X) → P.cY (P.j k) = P.cX k := fun hk =>
    P.cY_j_nat hk
  -- the ordinals
  have h2 : P.cY (P.j ζ) = P.cX ζ := by
    have h3 := P.cY.isFn_iff.2 (hjfn hζ)
    rw [hnat hm] at h3
    refine h3.ext (P.cX.isFn_iff.2 hζ) fun u hu => ?_
    obtain ⟨k, hk, rfl⟩ := P.cX.mem_map.1 hu
    rw [← P.cX.map_app, ← hfix k hk, hjapp, P.cY.map_app, hnat (isOrd_omega.trans hk hm)]
  -- the sets of reals
  have h3 : E' (ubExt (H.chkEmb Tr) (H.chkEmb M) Rs) = P.cY (P.j E) := by
    have h4 := P.cY.isFn_iff.2 (hjfn hE)
    rw [hnat hM] at h4
    have h5 := E'.isFn_iff.2 (isFn_lam (F := fun i => proj (pfst (pfst (app (H.chkEmb Tr) i)))
      (psnd (pfst (app (H.chkEmb Tr) i))) ∩ Rs) (H.chkEmb M))
    rw [hE'] at h5
    refine h5.ext h4 fun u hu => ?_
    obtain ⟨k, hk, rfl⟩ := P.cX.mem_map.1 hu
    have hkω := isOrd_omega.trans hk hM
    have hEk : app E k ⊆ Rl P.X := fun z hz => by
      have h6 := (hTr k hk ∅ empty_mem_omega).proj₀
      rw [← h6] at hz
      exact mem_Rl.2 (mem_proj.1 hz).1
    have h6 : app (ubExt (H.chkEmb Tr) (H.chkEmb M) Rs) (H.chkEmb k) =
        proj (H.chkEmb (pfst (pfst (app Tr k)))) (H.chkEmb (psnd (pfst (app Tr k)))) ∩ Rs := by
      rw [ubExt, app_lam (H.chkEmb.mem_iff.2 hk)]
      simp only [H.chkEmb.map_app, H.chkEmb.map_pfst, H.chkEmb.map_psnd]
    have hcm := hTr k hk ∅ empty_mem_omega
    have hα := WellOrderable.of_ord (H.chkEmb.isOrd_iff.2 hcm.isOrd)
    rw [← hE', ← E'.map_app]
    change E' (app (ubExt (H.chkEmb Tr) (H.chkEmb M) Rs) (H.chkEmb k)) = _
    rw [h6, hE', ← hnat hkω, ← P.cY.map_app, ← hjapp, E'.map_inter, hR]
    refine SetModel.ext fun z => ?_
    rw [mem_inter]
    constructor
    · rintro ⟨h7, h8⟩
      obtain ⟨r, hr, rfl⟩ := P.cY.mem_map.1 h8
      obtain ⟨y, hy, h9⟩ := E'.mem_map.1 h7
      rw [P.cY.mem_iff, P.mem_j_iff (hTr k hk) hr, ← hE', ← hE', h9,
        E'.mem_proj_iff_of_ord (H.chkEmb.isTreeOn hcm.tree₀) hα]
      exact hy
    · intro h7
      obtain ⟨r, hr, rfl⟩ := P.cY.mem_map.1 h7
      have hrR : r ∈ Rl P.Y := by
        have h8 := (UP.map_iff (P := fun A c => c 0 ⊆ Rl A) (by prove_up) P.j ![app E k]).2 hEk
        exact h8 r hr
      have h8 : P.cY r ∈ E' Rs := by rw [hR]; exact P.cY.mem_iff.2 hrR
      refine ⟨?_, P.cY.mem_iff.2 hrR⟩
      obtain ⟨y, hy, h9⟩ := E'.mem_map.1 h8
      rw [P.mem_j_iff (hTr k hk) hrR, ← hE', ← hE', h9,
        E'.mem_proj_iff_of_ord (H.chkEmb.isTreeOn hcm.tree₀) hα] at hr
      rw [h9]; exact E'.mem_iff.2 hr
  unfold UbPhi
  rw [← E'.mem_iff, h1, map_ubVal, h3, hE', hE', hR, ← h2, ← ub_cY_j_of_mem P hc, ← map_ubVal,
    ← hjB, P.cY.mem_iff, ← Sub.coe_mem]
  rfl

end Hull

end Woodin2019
