module

public import Woodin2019.Section6.CorrectnessInner

/-!
# The ground model as an inner model of a generic extension

The ground model `V` is an inner model of `V[G]`, for every forcing notion of `V` and every generic filter
`G`, with no assumption on the size of `V`. The proof is that of `crGround_chk`. The forcing relation
replaces the quantification over the generic filters that contain a condition.

* `tw_hasApprox_chk`: the ground model has the `δ`-approximation property in an extension by a forcing
  notion of size less than `δ`.
* `tw_crGround_chk`, `tw_isInnerModel_grd`: the ground model is an inner model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {ℙ : ForcingNotion V}

/-- The ground model has the `δ`-approximation property in an extension by a forcing notion of size less
than `δ`. For a set `X` in the extension and a condition `p` that does not decide the elements of `X`, let
`F(p)` be an element for which the statement `F(p) ∈ X` is not decided, and let `s` be the set of the
elements `F(p)`. If `X ∩ s = a` for a set `a` of the ground model, then some condition of the filter forces
`x ∈ X` for all `x ∈ a` and `x ∉ X` for all `x ∈ s \ a`, and such a condition decides all statements. -/
theorem tw_hasApprox_chk (G : Generic ℙ) {δ : V} (hP : SizeLt ℙ.P δ) :
    HasApprox (crRange G.chkEmb) (G.chkEmb δ) := fun X hX h => by
  have hℙ := ℙ.isPoset
  obtain ⟨B, hB⟩ := cr_exists_superset
    (fun a ha => let ⟨b, hb⟩ := G.exists_eq_chk_of_isOrd ha; ⟨b, hb.symm⟩) hX
  obtain ⟨τ, rfl⟩ := G.val_surjective X
  obtain ⟨φ, hφ⟩ : UP.{u} fun _ (c : Fin 2 → _) => c 0 ∈ c 1 := by prove_up
  let Q : V → V → Prop := fun p x => Forces ℙ.P ℙ.R φ p ![chk x, τ]
  let Q' : V → V → Prop := fun p x => Forces ℙ.P ℙ.R ∼φ p ![chk x, τ]
  have hv : ∀ {n : ℕ} {g : (Fin n → V) → V}, DT g →
      ∀ i, DT ((![fun c => chk (g c), fun _ => τ] : Fin 2 → (Fin n → V) → V) i) := fun hg i => by
    fin_cases i
    · exact DT.chk hg
    · exact DT.const _
  have he : ∀ {n : ℕ} (g : (Fin n → V) → V) (c : Fin n → V),
      (fun i => (![fun c => chk (g c), fun _ => τ] : Fin 2 → (Fin n → V) → V) i c) = ![chk (g c), τ] :=
    fun g c => by ext i; fin_cases i <;> rfl
  have hQ : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
    fun {n f g} hf hg => (DP.forces φ (.const _) (.const _) hf (hv hg)).congr fun c => by rw [he]
  have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q' (f c) (g c) :=
    fun {n f g} hf hg => (DP.forces ∼φ (.const _) (.const _) hf (hv hg)).congr fun c => by rw [he]
  have hv' : ∀ x, (fun i => G.val ((![chk x, τ] : Fin 2 → V) i)) = ![G.chkEmb x, G.val τ] := fun x => by
    ext i; fin_cases i <;> rfl
  have ht : ∀ x, G.chkEmb x ∈ G.val τ ↔ ∃ p, p ∈ G ∧ Q p x := fun x => by
    refine Iff.trans ?_ (G.realize_iff φ ![chk x, τ])
    rw [hv']; exact hφ ⟨G.Ext⟩ ![G.chkEmb x, G.val τ]
  have ht' : ∀ x, ¬ G.chkEmb x ∈ G.val τ ↔ ∃ p, p ∈ G ∧ Q' p x := fun x => by
    refine Iff.trans ?_ (G.realize_iff ∼φ ![chk x, τ])
    rw [hv']; exact not_congr (hφ ⟨G.Ext⟩ ![G.chkEmb x, G.val τ])
  -- the elements that are not decided
  obtain ⟨F, -, hF⟩ := exists_fn (R := fun p x => (∃ y, y ∈ B ∧ ¬ (Q p y ∨ Q' p y)) →
      x ∈ B ∧ ¬ (Q p x ∨ Q' p x)) ℙ.P fun p _ => by
    by_cases h1 : ∃ y, y ∈ B ∧ ¬ (Q p y ∨ Q' p y)
    · obtain ⟨y, hy⟩ := h1; exact ⟨y, fun _ => hy⟩
    · exact ⟨∅, fun h2 => (h1 h2).elim⟩
  let s : V := repl ℙ.P (app F)
  have hs : SizeLt s δ := SmallCard.repl (by prove_def) hP
  obtain ⟨a, ha⟩ := h (G.chkEmb s) ⟨s, rfl⟩
    (let ⟨α, hα, h3⟩ := hs; ⟨_, G.chkEmb.mem_iff.2 hα, G.chkEmb.leC h3⟩)
  -- a condition of the filter that decides the elements of `s`
  obtain ⟨q, hq, h1⟩ := G.meets' (D := fun q => (∀ x, x ∈ s → (x ∈ a → Q q x) ∧ (¬ x ∈ a → Q' q x)) ∨
      ∃ x, x ∈ s ∧ ((x ∈ a ∧ Q' q x) ∨ (¬ x ∈ a ∧ Q q x)))
    (((DP.mem (.var 1) (.const s)).imp (((DP.mem (.var 1) (.const a)).imp (hQ (.var 0) (.var 1))).and
      ((DP.mem (.var 1) (.const a)).not.imp (hQ' (.var 0) (.var 1))))).all.or
      ((DP.mem (.var 1) (.const s)).and (((DP.mem (.var 1) (.const a)).and (hQ' (.var 0) (.var 1))).or
      ((DP.mem (.var 1) (.const a)).not.and (hQ (.var 0) (.var 1))))).ex) fun p hp => by
    by_cases h1 : ∀ x, x ∈ s → (x ∈ a → Q p x) ∧ (¬ x ∈ a → Q' p x)
    · exact ⟨p, hℙ.refl hp, .inl h1⟩
    push Not at h1
    obtain ⟨x, hx, h1⟩ := h1
    by_cases hxa : x ∈ a
    · by_contra h2
      push Not at h2
      refine h1 (fun _ => Forces.of_dense hℙ hp fun r hr => ?_) |>.1 hxa
      obtain ⟨r', hr', h3⟩ := exists_decides hℙ φ ![chk x, τ] hr.1
      exact ⟨r', hr', h3.resolve_right fun h4 => (h2 r' (hℙ.trans hr' hr)).2 x hx |>.1 hxa h4⟩
    · by_contra h2
      push Not at h2
      refine (h1 fun h => absurd h hxa).2 ⟨hp, fun r hr h3 => (h2 r hr).2 x hx |>.2 hxa h3⟩
  replace h1 := h1.resolve_right fun ⟨x, hx, h2⟩ => by
    have h3 : G.chkEmb x ∈ G.val τ ↔ x ∈ a := by
      rw [← G.chkEmb.mem_iff, ← ha, mem_inter, G.chkEmb.mem_iff, and_iff_left hx]
    rcases h2 with ⟨h2, h4⟩ | ⟨h2, h4⟩
    · exact (ht' x).2 ⟨q, hq, h4⟩ (h3.2 h2)
    · exact h2 (h3.1 ((ht x).2 ⟨q, hq, h4⟩))
  -- it decides every statement `x ∈ X`
  have h2 : ∀ y, y ∈ B → Q q y ∨ Q' q y := by
    by_contra h2
    push Not at h2
    obtain ⟨y, hy, h2⟩ := h2
    obtain ⟨-, h3⟩ := hF q (G.mem_P hq) ⟨y, hy, fun h => h.elim h2.1 h2.2⟩
    have h4 := h1 (app F q) ((mem_repl (by prove_def)).2 ⟨q, G.mem_P hq, rfl⟩)
    exact h3 ((em (app F q ∈ a)).imp h4.1 h4.2)
  refine ⟨sep B (Q q), (G.chkEmb.eq_of fun u => ⟨fun hu => ?_, ?_⟩).symm⟩
  · obtain ⟨y, hy, rfl⟩ := G.chkEmb.mem_map.1 (hB u hu)
    exact ⟨y, (mem_sep (hQ (.const _) (.var 0))).2 ⟨hy, (h2 y hy).resolve_right fun h3 =>
      (ht' y).2 ⟨q, hq, h3⟩ hu⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact (ht y).2 ⟨q, hq, ((mem_sep (hQ (.const _) (.var 0))).1 hy).2⟩

/-- The ground model has the cover and the approximation property for all large regular cardinals of a
generic extension. -/
theorem tw_crGround_chk (G : Generic ℙ) : CrGround G.chkEmb := by
  refine ⟨fun a ha => let ⟨b, hb⟩ := G.exists_eq_chk_of_isOrd ha; ⟨b, hb.symm⟩, ?_⟩
  obtain ⟨χ, hχ, h1, -⟩ := exists_smallCard_above ℙ.P ∅
  refine ⟨G.chkEmb χ, G.chkEmb.isOrd_iff.2 hχ.isOrd, fun κ hκ hr => ?_⟩
  have hκ' := cr_isReg_of_map (f := G.chkEmb) hr
  have h2 : χ ∈ κ := G.chkEmb.mem_iff.1 hκ
  have h3 : SizeLt ℙ.P κ := by
    obtain ⟨α, hα, h4⟩ := h1; exact ⟨α, hκ'.1.1.trans hα h2, h4⟩
  have h4 := hκ'.smallCard (hκ'.1.1.trans hχ.2.1 h2)
  exact ⟨hasCover_chk G h4 h3, tw_hasApprox_chk G h3⟩

/-- The ground model is an inner model of a generic extension. -/
theorem tw_isInnerModel_grd (G : Generic ℙ) : IsInnerModel (crRange G.chkEmb) := (tw_crGround_chk G).isInnerModel

end Woodin2019
