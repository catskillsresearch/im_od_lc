module

public import Woodin2019.Section4.Interpretation
public import SetModel.StationaryTower.SymmetricExtension
public import SetModel.StationaryTower.ImageOfTrees
public import SetModel.UniversallyBaire.Agreement
public import Woodin2019.Section4.TowerSealing

/-!
# The truth in `L(Γ^∞, ℝ)` in two extensions (Section 4)

* `se_rc_emb`: for transitive models with the same ordinals the truth in `L(X)` is absolute.
* `se_rc_lGam_congr`: so the truth in `L(Γ^∞, ℝ)` is the same in two models with the same ordinals, reals and
  universally Baire sets.
* `se_rc_tower`: the generic embedding by the countable tower at a supercompact cardinal is an elementary
  embedding of `L(Γ^∞, ℝ)` in the class `L(Γ^∞, ℝ)` of the extension. This is Tower Sealing.
* `Se_Par V`: the parameters of the statements on the extensions of `V`. A parameter is a set of `V`, or the
  projection of a tree of `V`, which is computed in the extension.
* `se_exists_levyCol`: let `V[L]` be a generic extension in which `δ` is `ω₁`, and in which every
  `ω`-sequence of elements of `V` belongs to an extension of `V` by a forcing notion in `V_δ`. Then the truth in
  `L(Γ^∞, ℝ)`, with such parameters, is the same for `V[L]` and an extension of `V` by `Col(ω, <δ)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u v

/-! ### Transitive models with the same ordinals -/

section Emb

/-- For transitive models with the same ordinals the truth in `L(X)` is absolute. -/
theorem se_rc_emb {A : Type u} {B : Type v} [L.Structure A] [L.Structure B] [IsZF A] [IsZF B]
    (e : EndEmb A B) (he : ∀ α : B, IsOrd α → ∃ β, e β = α) (X : A) {n : ℕ}
    (φ : L.BoundedFormula Empty n) : ∀ c : Fin n → A,
      RC (InL (e X)) φ (fun i => e (c i)) ↔ RC (InL X) φ c := by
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
  | imp _ _ h1 h2 => exact fun c => imp_congr (h1 c) (h2 c)
  | @all n φ h =>
    intro c
    have h1 : ∀ x, (Fin.snoc (fun i => e (c i)) (e x) : Fin (n + 1) → B) =
        fun i => e ((Fin.snoc c x : Fin (n + 1) → A) i) := fun x => by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    constructor
    · intro h2 x hx
      have h3 := h2 (e x) ((e.inL_iff he).2 hx)
      rw [h1] at h3
      exact (h _).1 h3
    · intro h2 y hy
      obtain ⟨x, rfl⟩ := e.exists_of_inL he hy
      rw [h1]
      exact (h _).2 (h2 x ((e.inL_iff he).1 hy))

variable {A B U : Type u} [L.Structure A] [L.Structure B] [L.Structure U] [IsZF A] [IsZF B] [IsZF U]

/-- The truth in `L(Γ^∞, ℝ)` is the same in two models with the same ordinals, reals and universally Baire
sets. -/
theorem se_rc_lGam_congr (e : EndEmb A U) (e' : EndEmb B U) (he : ∀ α : U, IsOrd α → ∃ β, e β = α)
    (he' : ∀ α : U, IsOrd α → ∃ β, e' β = α) (hR : e (Rl A) = e' (Rl B)) (hU : e (uBs A) = e' (uBs B))
    {n : ℕ} (φ : L.BoundedFormula Empty n) {c : Fin n → A} {c' : Fin n → B} (hc : ∀ i, e (c i) = e' (c' i)) :
    RC (LGam A) φ c ↔ RC (LGam B) φ c' := by
  unfold LGam
  rw [← se_rc_emb e he, ← se_rc_emb e' he', e.map_opair, e'.map_opair, hR, hU, funext hc]

theorem se_up_rc_lGam {n : ℕ} (φ : L.BoundedFormula Empty n) {m : ℕ}
    {w : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A} (hw : ∀ i, UT (w i)) :
    UP fun A c => RC (LGam A) φ fun i => w i A c :=
  UP.rC (N := fun _ x y => InL x y) (by unfold InL; prove_up) φ
    (p := fun A _ => opair (Rl A) (uBs A)) (by prove_up) hw

/-- An elementary embedding preserves the truth in `L(Γ^∞, ℝ)`. -/
theorem se_rc_lGam_elem (e : A ↪ₑ[L] B) {n : ℕ} (φ : L.BoundedFormula Empty n) (c : Fin n → A) :
    RC (LGam B) φ (fun i => e (c i)) ↔ RC (LGam A) φ c :=
  (se_up_rc_lGam φ (w := fun i _ c => c i) fun i => .var i).map_iff e c

end Emb

/-! ### The generic embedding by the tower -/

section Tower

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {δ : V}

/-- **Tower Sealing for the class `L(Γ^∞, ℝ)`.** Let `δ` be supercompact, let there be a proper class of Woodin
cardinals, and let `J` be generic for the countable stationary tower at `δ`. Then the generic embedding is an
elementary embedding of `L(Γ^∞, ℝ)` in the class `L(Γ^∞, ℝ)` of `V[J]`. The hypothesis `hTS` is Tower Sealing at
supercompact cardinals (`TowerSealingAtSupercompacts`). -/
theorem se_rc_tower (hTS : TowerSealingAtSupercompacts.{u}) (hδ : IsSupercompact δ) (hW : ManyWoodin V)
    (hl : IsLim δ) (J : Generic (towerQ δ hl)) {π : (J.uf (.countable hl)).Ult → J.Ext}
    (hπ : J.IsCollapse (.countable hl) π) {n : ℕ}
    (φ : L.BoundedFormula Empty n) (c : Fin n → V) :
    RC (LGam J.Ext) φ (fun i => π ((J.uf (.countable hl)).j (c i))) ↔ RC (LGam V) φ c := by
  have h2 : (J.uf (.countable hl)).j (uBs V) = uBs _ :=
    (up_j_iff (P := fun _ c => c 0 = uBs _) (by prove_up) (J.uf (.countable hl)) ![uBs V]).2 rfl
  have h3 : (J.uf (.countable hl)).j (Rl V) = Rl _ :=
    (up_j_iff (P := fun _ c => c 0 = Rl _) (by prove_up) (J.uf (.countable hl)) ![Rl V]).2 rfl
  have h4 : RC (LGam (J.uf (.countable hl)).Ult) φ (fun i => (J.uf (.countable hl)).j (c i)) ↔ RC (LGam V) φ c :=
    up_j_iff (se_up_rc_lGam φ (w := fun i _ c => c i) fun i => .var i) (J.uf (.countable hl)) c
  rw [← h4]
  unfold LGam
  rw [← se_rc_emb hπ.emb hπ.exists_eq_of_isOrd, hπ.emb.map_opair, ← h2, ← h3, hπ.emb_apply, hπ.emb_apply,
    hTS V δ hδ hW _ (.countable hl) J π hπ, hπ.j_Rl hδ.isWoodin.hasStrongEmb]
  rfl

end Tower

/-! ### Parameters -/

/-- A parameter for the statements on the extensions of `V`: the projection of a tree `T` of `V` on `ω × l`,
computed in the extension, or a set of `V`. -/
abbrev Se_Par (V : Type u) : Type u := (V × V) ⊕ V

section Par

variable {V : Type u} [L.Structure V]

/-- The value of the parameter in the extension `W`. -/
noncomputable def Se_Par.val {W : Type v} [L.Structure W] [IsZF W] [IsZF V] (i : EndEmb V W) : Se_Par V → W
  | .inl a => proj (i a.1) (i a.2)
  | .inr s => i s

/-- The trees of the parameters are trees on `ω × l` for ordinals `l`. -/
def Se_Par.IsPar [IsZF V] : Se_Par V → Prop
  | .inl a => IsOrd a.2 ∧ IsTreeOn a.1 a.2
  | .inr _ => True

/-- The value of a parameter as a function of its components, which are numbered by `i` and `n + i`. -/
noncomputable def Se_Par.form {n : ℕ} (i : Fin n) : Se_Par V → ∀ A : ZModel.{u}, (Fin (n + n) → A) → A
  | .inl _ => fun _ c => proj (c (Fin.castAdd n i)) (c (Fin.natAdd n i))
  | .inr _ => fun _ c => c (Fin.castAdd n i)

omit [L.Structure V] in
theorem Se_Par.ut_form {n : ℕ} (i : Fin n) (p : Se_Par V) : UT (p.form i) := by
  cases p with
  | inl a => exact (by prove_up : UT fun _ c => proj (c (Fin.castAdd n i)) (c (Fin.natAdd n i)))
  | inr s => exact .var _

/-- The components of the parameters. -/
def Se_Par.comps {n : ℕ} (p : Fin n → Se_Par V) : Fin (n + n) → V :=
  Fin.append (fun i => (p i).elim Prod.fst id) fun i => (p i).elim Prod.snd id

theorem Se_Par.form_comps [IsZF V] {W : Type u} [L.Structure W] [IsZF W] (e : EndEmb V W) {n : ℕ}
    (p : Fin n → Se_Par V) (i : Fin n) :
    (p i).form i ⟨W⟩ (fun k => e (Se_Par.comps p k)) = (p i).val e := by
  have h1 : Se_Par.comps p (Fin.castAdd n i) = (p i).elim Prod.fst id := Fin.append_left _ _ i
  have h2 : Se_Par.comps p (Fin.natAdd n i) = (p i).elim Prod.snd id := Fin.append_right _ _ i
  cases h : p i with
  | inl a =>
    rw [h] at h1 h2
    change proj (e (Se_Par.comps p _)) (e (Se_Par.comps p _)) = _
    rw [h1, h2]; rfl
  | inr s =>
    rw [h] at h1
    change e (Se_Par.comps p _) = _
    rw [h1]; rfl

/-- **The truth in `L(Γ^∞, ℝ)` is decided by a condition.** -/
theorem se_exists_decided [IsZFC V] [Countable V] {ℙ : ForcingNotion V} (G : Generic ℙ) {n : ℕ}
    (φ : L.BoundedFormula Empty n) (p : Fin n → Se_Par V) : ∃ q, q ∈ G ∧ ∀ H : Generic ℙ, q ∈ H →
      (RC (LGam H.Ext) φ (fun i => (p i).val H.chkEmb) ↔ RC (LGam G.Ext) φ fun i => (p i).val G.chkEmb) := by
  have h1 : UP fun A (c : Fin (n + n) → A) => RC (LGam A) φ fun i => (p i).form i A c :=
    se_up_rc_lGam φ fun i => (p i).ut_form i
  have h2 : ∀ H : Generic ℙ, (fun i => (p i).form i ⟨H.Ext⟩ fun k => H.chkEmb (Se_Par.comps p k)) =
      fun i => (p i).val H.chkEmb := fun H => funext fun i => Se_Par.form_comps H.chkEmb p i
  by_cases h : RC (LGam G.Ext) φ fun i => (p i).val G.chkEmb
  · obtain ⟨q, hq, h3⟩ := h1.exists_forced G (fun k => chk (Se_Par.comps p k)) (by
      change RC _ φ (fun i => (p i).form i ⟨G.Ext⟩ fun k => G.chkEmb (Se_Par.comps p k)); rw [h2]; exact h)
    refine ⟨q, hq, fun H hH => iff_of_true ?_ h⟩
    have h4 := h3 H hH
    change RC _ φ (fun i => (p i).form i ⟨H.Ext⟩ fun k => H.chkEmb (Se_Par.comps p k)) at h4
    rwa [h2] at h4
  · obtain ⟨q, hq, h3⟩ := h1.not.exists_forced G (fun k => chk (Se_Par.comps p k)) (by
      change ¬ RC _ φ (fun i => (p i).form i ⟨G.Ext⟩ fun k => G.chkEmb (Se_Par.comps p k)); rw [h2]; exact h)
    refine ⟨q, hq, fun H hH => iff_of_false ?_ h⟩
    have h4 := h3 H hH
    change ¬ RC _ φ (fun i => (p i).form i ⟨H.Ext⟩ fun k => H.chkEmb (Se_Par.comps p k)) at h4
    rwa [h2] at h4

/-- The value of a parameter is the same in two models with the same reals. -/
theorem Se_Par.map_val [IsZFC V] {X Y U : Type u} [L.Structure X] [L.Structure Y] [L.Structure U] [IsZFC X]
    [IsZFC Y] [IsZFC U] {i : EndEmb V X} {j : EndEmb V Y} {a : EndEmb X U} {b : EndEmb Y U}
    (hab : ∀ v, a (i v) = b (j v)) (hR : a (Rl X) = b (Rl Y)) {p : Se_Par V} (hp : p.IsPar) :
    a (p.val i) = b (p.val j) := by
  cases p with
  | inr s => exact hab s
  | inl c =>
    have key : ∀ {X : Type u} [L.Structure X] [IsZFC X] {i : EndEmb V X} {a : EndEmb X U} (u : U),
        u ∈ a (proj (i c.1) (i c.2)) ↔ u ∈ a (Rl X) ∧ u ∈ proj (a (i c.1)) (a (i c.2)) := fun {X _ _ i a} u => by
      rw [a.mem_map, a.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, mem_Rl.2 (mem_proj.1 hx).1, rfl⟩, (a.mem_proj_iff (i.isTreeOn hp.2)).2 hx⟩
      · rintro ⟨⟨x, -, rfl⟩, h⟩
        exact ⟨x, (a.mem_proj_iff (i.isTreeOn hp.2)).1 h, rfl⟩
    refine SetModel.ext fun u => (key u).trans (Iff.trans ?_ (key u).symm)
    rw [hR, hab, hab]

end Par

/-! ### Comparison with an extension by the Levy collapse -/

section Col

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {δ : V}

/-- **Comparison with an extension by `Col(ω, <δ)`.** Let `δ` be inaccessible, let there be a proper class of
Woodin cardinals, and let `V[L]` be a generic extension in which `δ` is `ω₁` and every `ω`-sequence of elements
of `V` belongs to an extension of `V` by a forcing notion in `V_δ`. For every condition `q` there is a generic
filter `H ∋ q` on `Col(ω, <δ)` such that `L(Γ^∞, ℝ)` satisfies the same formulas in `V[H]` and `V[L]`, with
parameters given by trees of `V` and sets of `V`. -/
theorem se_exists_levyCol {ℙ : ForcingNotion V} (L : Generic ℙ) (hc : L.chkEmb.Caught δ) (hδ : IsInacc δ)
    (hω₁ : IsOmega1 (L.chkEmb δ)) (hW : ManyWoodin V) {q : V} (hq : q ∈ colP δ) :
    ∃ H : Generic (levyCol δ), q ∈ H ∧
      (∀ {A T₀ T₁ α}, SetModel.IsCompl (levyCol δ) A T₀ T₁ α →
        proj (L.chkEmb T₀) (L.chkEmb α) = Rl L.Ext \ proj (L.chkEmb T₁) (L.chkEmb α)) ∧
      ∀ {n : ℕ} (φ : FirstOrder.Language.BoundedFormula SetModel.L Empty n) (p : Fin n → Se_Par V),
        (∀ i, (p i).IsPar) → (RC (LGam H.Ext) φ (fun i => (p i).val H.chkEmb) ↔
          RC (LGam L.Ext) φ fun i => (p i).val L.chkEmb) := by
  obtain ⟨ℍ, K, H, E, hqH, hE, h1, h2⟩ := hc.exists_symmetric hδ hω₁
    (fun a ha => let ⟨b, hb⟩ := L.exists_eq_chk_of_isOrd ha; ⟨b, hb.symm⟩) hq
  have hL : EndEmb.Carries L.chkEmb K.chkEmb E := h1
  have hH : EndEmb.Carries H.chkEmb E K.chkEmb := fun y hy hv => let ⟨y', h⟩ := h2 y hy hv; ⟨y', h.symm⟩
  have hKO : ∀ α : K.Ext, IsOrd α → ∃ β, K.chkEmb β = α := fun α hα => K.exists_eq_chk_of_isOrd hα
  have hEO : ∀ α : K.Ext, IsOrd α → ∃ β, E β = α := fun α hα => by
    obtain ⟨β, rfl⟩ := hKO α hα
    obtain ⟨γ, rfl⟩ := L.exists_eq_chk_of_isOrd (K.chkEmb.isOrd_iff.1 hα)
    exact ⟨_, hE γ⟩
  have hR : E (Rl H.Ext) = K.chkEmb (Rl L.Ext) :=
    SetModel.ext fun z => ⟨EndEmb.map_Rl_subset hH z, EndEmb.map_Rl_subset hL z⟩
  refine ⟨H, hqH, fun {A T₀ T₁ α} hT => ?_, fun φ p hp => ?_⟩
  · have h3 : ∀ {T}, IsTreeOn T α → E (proj (H.chkEmb T) (H.chkEmb α)) =
        K.chkEmb (proj (L.chkEmb T) (L.chkEmb α)) := fun {T} h =>
      Se_Par.map_val hE hR (p := .inl (T, α)) ⟨hT.isOrd, h⟩
    refine K.chkEmb.inj ?_
    rw [← h3 hT.tree₀, hT.generic H, E.map_sdiff, K.chkEmb.map_sdiff, h3 hT.tree₁, hR]
  · exact se_rc_lGam_congr E K.chkEmb hEO hKO hR (H.map_uBs_eq L hW hE hH hL) φ fun i =>
      Se_Par.map_val hE hR (hp i)

end Col

end Woodin2019
