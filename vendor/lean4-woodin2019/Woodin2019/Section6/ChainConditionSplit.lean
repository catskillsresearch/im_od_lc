module

public import Woodin2019.Section6.ChainConditionCover

/-!
# New sets and antichains in the extension

* `Fout P R p x a`: the condition `p` forces that `x̌` does not belong to the name `a`.
* `Fval P R p τ Y a`: the condition `p` forces that the intersection of the name `a` with `τ` is `Y`.
* `exists_fval`: a condition of `G` forces the value of `X ∩ τ` if this set is in the ground model.
* `not_isCC_of_new`: let `X ⊆ B` be a set of the extension that is not in the ground model, and let
  every subset of `B` of size less than `δ` be covered by a set `τ` of the ground model such that
  `X ∩ τ` is in the ground model. Then the forcing notion is not `δ`-cc in the extension.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section Defs

variable [IsZF V]

/-- The condition `p` forces that `x̌` does not belong to the name `a`. -/
def Fout (P R p x a : V) : Prop := p ∈ P ∧ ∀ q, Le P R q p → ¬ FMem P R q (chk x) a

@[defn] protected theorem DP.fout {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => Fout (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold Fout; prove_def

/-- The condition `p` forces that the intersection of the name `a` with `τ` is `Y`. -/
def Fval (P R p τ Y a : V) : Prop :=
  p ∈ P ∧ Y ⊆ τ ∧ ∀ x, x ∈ τ → (x ∈ Y → FMem P R p (chk x) a) ∧ (x ∉ Y → Fout P R p x a)

@[defn] protected theorem DP.fval {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂)
    (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => Fval (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold Fval; prove_def

variable {P R p q x a τ τ' Y Y' : V}

theorem Fout.mono (hP : IsPoset P R) (h : Fout P R p x a) (hq : Le P R q p) : Fout P R q x a :=
  ⟨hq.1, fun r hr => h.2 r (hP.trans hr hq)⟩

/-- A condition that does not force `x̌ ∈ a` has an extension that forces `x̌ ∉ a`. -/
theorem exists_fout (hP : IsPoset P R) (hp : p ∈ P) (h : ¬ FMem P R p (chk x) a) :
    ∃ q, Le P R q p ∧ Fout P R q x a := by
  by_contra hc
  push Not at hc
  refine h (.of_dense hP hp fun q hq => ?_)
  by_contra h'
  push Not at h'
  exact hc q hq ⟨hq.1, h'⟩

theorem exists_of_not_fout (hp : p ∈ P) (h : ¬ Fout P R p x a) :
    ∃ q, Le P R q p ∧ FMem P R q (chk x) a := by
  by_contra hc
  push Not at hc
  exact h ⟨hp, hc⟩

theorem Fval.mono (hP : IsPoset P R) (h : Fval P R p τ Y a) (hq : Le P R q p) :
    Fval P R q τ Y a :=
  ⟨hq.1, h.2.1, fun x hx => ⟨fun h1 => ((h.2.2 x hx).1 h1).mono hP hq,
    fun h1 => ((h.2.2 x hx).2 h1).mono hP hq⟩⟩

theorem Fval.unique (hP : IsPoset P R) (h : Fval P R p τ Y a) (h' : Fval P R p τ Y' a) : Y = Y' := by
  have key : ∀ {Y Y'}, Fval P R p τ Y a → Fval P R p τ Y' a → Y ⊆ Y' := fun h h' x hx => by
    by_contra hn
    exact ((h'.2.2 x (h.2.1 x hx)).2 hn).2 p (hP.refl h.1) ((h.2.2 x (h.2.1 x hx)).1 hx)
  exact Subset.antisymm (key h h') (key h' h)

/-- The value of the intersection with `τ` determines the value of the intersection with a subset. -/
theorem Fval.inter (h : Fval P R p τ Y a) (hτ : τ' ⊆ τ) : Fval P R p τ' (Y ∩ τ') a :=
  ⟨h.1, fun _ hx => (mem_inter.1 hx).2, fun x hx => ⟨fun h1 => (h.2.2 x (hτ x hx)).1 (mem_inter.1 h1).1,
    fun h1 => (h.2.2 x (hτ x hx)).2 fun h2 => h1 (mem_inter.2 ⟨h2, hx⟩)⟩⟩

variable {ℙ : ForcingNotion V} {G : Generic ℙ}

theorem Fout.not_mem (h : Fout ℙ.P ℙ.R p x a) (hp : p ∈ G) : G.chkEmb x ∉ G.val a := by
  rintro ⟨q, hq, h1⟩
  obtain ⟨r, hr, h2, h3⟩ := G.dir hp hq
  exact h.2 r h2 (h1.mono ℙ.isPoset h3)

/-- A set that does not belong to the value of `a` is forced out by a condition of `G`. -/
theorem exists_fout_mem (h : G.chkEmb x ∉ G.val a) : ∃ p, p ∈ G ∧ Fout ℙ.P ℙ.R p x a := by
  obtain ⟨p, hp, h1 | h1⟩ := G.meets' (D := fun p => FMem ℙ.P ℙ.R p (chk x) a ∨ Fout ℙ.P ℙ.R p x a)
    (by prove_def) fun q hq => by
      by_cases h1 : FMem ℙ.P ℙ.R q (chk x) a
      · exact ⟨q, ℙ.isPoset.refl hq, .inl h1⟩
      · obtain ⟨r, hr, h2⟩ := exists_fout ℙ.isPoset hq h1; exact ⟨r, hr, .inr h2⟩
  · exact (h ⟨p, hp, h1⟩).elim
  · exact ⟨p, hp, h1⟩

/-- If a condition of `G` forces the value `Y` of the intersection with `τ`, then this is the
intersection in the extension. -/
theorem Fval.inter_eq (h : Fval ℙ.P ℙ.R p τ Y a) (hp : p ∈ G) :
    G.val a ∩ G.chkEmb τ = G.chkEmb Y := by
  refine (G.chkEmb.eq_of fun u => ?_).symm
  rw [mem_inter]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨x, hx, rfl⟩ := G.chkEmb.mem_map.1 h2
    refine ⟨x, ?_, rfl⟩
    by_contra h3
    exact ((h.2.2 x hx).2 h3).not_mem hp h1
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨p, hp, (h.2.2 x (h.2.1 x hx)).1 hx⟩, G.chkEmb.mem_iff.2 (h.2.1 x hx)⟩

/-- If the intersection of a set of the extension with `τ` is a set `Y` of the ground model, then a
condition of `G` forces this value. -/
theorem exists_fval (h : G.val a ∩ G.chkEmb τ = G.chkEmb Y) :
    ∃ p, p ∈ G ∧ Fval ℙ.P ℙ.R p τ Y a := by
  have hY : Y ⊆ τ := by
    rw [← G.chkEmb.subset_iff, ← h]; exact fun z hz => (mem_inter.1 hz).2
  have hmem : ∀ x, x ∈ τ → (G.chkEmb x ∈ G.val a ↔ x ∈ Y) := fun x hx => by
    rw [← G.chkEmb.mem_iff (x := x) (y := Y), ← h, mem_inter]
    exact ⟨fun h1 => ⟨h1, G.chkEmb.mem_iff.2 hx⟩, fun h1 => h1.1⟩
  obtain ⟨p, hp, h1 | ⟨x, hx, h1 | h1⟩⟩ := G.meets' (D := fun p => Fval ℙ.P ℙ.R p τ Y a ∨
      ∃ x, x ∈ τ ∧ (x ∈ Y ∧ Fout ℙ.P ℙ.R p x a ∨ x ∉ Y ∧ FMem ℙ.P ℙ.R p (chk x) a))
    (by prove_def) fun q hq => by
      by_cases h1 : Fval ℙ.P ℙ.R q τ Y a
      · exact ⟨q, ℙ.isPoset.refl hq, .inl h1⟩
      · have h2 : ∃ x, x ∈ τ ∧ (x ∈ Y ∧ ¬ FMem ℙ.P ℙ.R q (chk x) a ∨
            x ∉ Y ∧ ¬ Fout ℙ.P ℙ.R q x a) := by
          by_contra hc
          push Not at hc
          exact h1 ⟨hq, hY, fun x hx => hc x hx⟩
        obtain ⟨x, hx, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := h2
        · obtain ⟨r, hr, h4⟩ := exists_fout ℙ.isPoset hq h3
          exact ⟨r, hr, .inr ⟨x, hx, .inl ⟨h2, h4⟩⟩⟩
        · obtain ⟨r, hr, h4⟩ := exists_of_not_fout hq h3
          exact ⟨r, hr, .inr ⟨x, hx, .inr ⟨h2, h4⟩⟩⟩
  · exact ⟨p, hp, h1⟩
  · exact (h1.2.not_mem hp ((hmem x hx).2 h1.1)).elim
  · exact (h1.1 ((hmem x hx).1 ⟨p, hp, h1.2⟩)).elim

end Defs

variable [IsZFC V] {ℙ : ForcingNotion V} {G : Generic ℙ} {δ : G.Ext} {B : V} {X : G.Ext}

/-- **New sets give antichains.** Let `X ⊆ B` be a set of the extension that is not in the ground
model, and let every subset of `B` of size less than `δ` in the extension be covered by a set `τ` of
the ground model such that `X ∩ τ` is in the ground model. Then the forcing notion is not `δ`-cc in
the extension: a maximal antichain in the set of the conditions that force a wrong statement on `X`
has size at least `δ`. -/
theorem not_isCC_of_new (hX : X ⊆ G.chkEmb B) (hnew : ∀ Y, X ≠ G.chkEmb Y)
    (hτ : ∀ Y : G.Ext, Y ⊆ G.chkEmb B → SizeLt Y δ →
      ∃ τ t, Y ⊆ G.chkEmb τ ∧ X ∩ G.chkEmb τ = G.chkEmb t) :
    ¬ IsCC (G.chkEmb ℙ.P) (G.chkEmb ℙ.R) δ := by
  intro hcc
  obtain ⟨a, rfl⟩ := G.val_surjective X
  have hP' : IsPoset (G.chkEmb ℙ.P) (G.chkEmb ℙ.R) := G.chkEmb.isPoset_iff.2 ℙ.isPoset
  let S₁ := sep (prod ℙ.P B) fun z => FMem ℙ.P ℙ.R (pfst z) (chk (psnd z)) a
  let S₀ := sep (prod ℙ.P B) fun z => Fout ℙ.P ℙ.R (pfst z) (psnd z) a
  have hS₁ : ∀ p x, opair p x ∈ S₁ ↔ (p ∈ ℙ.P ∧ x ∈ B) ∧ FMem ℙ.P ℙ.R p (chk x) a := fun p x => by
    simp only [S₁]; rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  have hS₀ : ∀ p x, opair p x ∈ S₀ ↔ (p ∈ ℙ.P ∧ x ∈ B) ∧ Fout ℙ.P ℙ.R p x a := fun p x => by
    simp only [S₀]; rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  -- the conditions that force a wrong statement on `x`
  let Q : G.Ext → G.Ext → Prop := fun p x => x ∈ G.val a ∧ opair p x ∈ G.chkEmb S₀ ∨
    x ∉ G.val a ∧ opair p x ∈ G.chkEmb S₁
  have hQd : DP fun c : Fin 2 → G.Ext => Q (c 0) (c 1) := by prove_def
  have hQ : ∀ p x, Q (G.chkEmb p) (G.chkEmb x) ↔ (p ∈ ℙ.P ∧ x ∈ B) ∧
      (G.chkEmb x ∈ G.val a ∧ Fout ℙ.P ℙ.R p x a ∨
        G.chkEmb x ∉ G.val a ∧ FMem ℙ.P ℙ.R p (chk x) a) := fun p x => by
    simp only [Q, ← G.chkEmb.map_opair, G.chkEmb.mem_iff, hS₁, hS₀]; tauto
  have hD : ∀ p, p ∈ sep (G.chkEmb ℙ.P) (fun p => ∃ x, x ∈ G.chkEmb B ∧ Q p x) ↔
      p ∈ G.chkEmb ℙ.P ∧ ∃ x, x ∈ G.chkEmb B ∧ Q p x := fun p => mem_sep
  obtain ⟨A, hA, hAC, hmax⟩ := exists_maximal_ac hP' fun p hp => ((hD p).1 hp).1
  obtain ⟨f, hf, hf'⟩ := exists_fn A (fun p hp => ((hD p).1 (hA p hp)).2) (by prove_def)
  have hfd : DT fun c : Fin 1 → G.Ext => app f (c 0) := by prove_def
  obtain ⟨τ, t, h1, h2⟩ := hτ (repl A (app f)) (fun y hy => by
    obtain ⟨p, hp, rfl⟩ := (mem_repl hfd).1 hy; exact (hf' p hp).1) (SmallCard.repl hfd (hcc A hAC))
  obtain ⟨q, hq, h3⟩ := exists_fval h2
  -- below `q` there is a condition that forces a wrong statement on some `x ∈ B`
  have h4 : ∃ r x, Le ℙ.P ℙ.R r q ∧ Q (G.chkEmb r) (G.chkEmb x) := by
    by_contra hc
    push Not at hc
    have hYd : ∀ x, x ∈ sep B (fun x => FMem ℙ.P ℙ.R q (chk x) a) ↔
      x ∈ B ∧ FMem ℙ.P ℙ.R q (chk x) a := fun x => mem_sep
    refine hnew (sep B fun x => FMem ℙ.P ℙ.R q (chk x) a) (G.chkEmb.eq_of fun u => ?_).symm
    constructor
    · intro hu
      obtain ⟨x, hx, rfl⟩ := G.chkEmb.mem_map.1 (hX u hu)
      refine ⟨x, (hYd x).2 ⟨hx, ?_⟩, rfl⟩
      by_contra h
      obtain ⟨r, hr, h5⟩ := exists_fout ℙ.isPoset (G.mem_P hq) h
      exact hc r x hr ((hQ r x).2 ⟨⟨hr.1, hx⟩, .inl ⟨hu, h5⟩⟩)
    · rintro ⟨x, hx, rfl⟩
      exact ⟨q, hq, ((hYd x).1 hx).2⟩
  obtain ⟨r, x, hr, h5⟩ := h4
  have h6 := (hQ r x).1 h5
  obtain ⟨s, hs, w, hw, hw'⟩ := hmax (G.chkEmb r) ((hD _).2 ⟨G.chkEmb.mem_iff.2 h6.1.1, _,
    G.chkEmb.mem_iff.2 h6.1.2, h5⟩)
  obtain ⟨s, hsP, rfl⟩ := G.chkEmb.mem_map.1 ((hD s).1 (hA s hs)).1
  obtain ⟨w, -, rfl⟩ := G.chkEmb.mem_map.1 hw.1
  have hw := G.chkEmb.le_iff.1 hw
  have hw' := ℙ.isPoset.trans (G.chkEmb.le_iff.1 hw') hr
  obtain ⟨h7, h8⟩ := hf' _ hs
  obtain ⟨y, hy, hy'⟩ := G.chkEmb.mem_map.1 h7
  have h9 : y ∈ τ := G.chkEmb.mem_iff.1 (hy' ▸ h1 _ (mem_repl_of_mem hs hfd))
  rw [hy', hQ] at h8
  have h10 : G.chkEmb y ∈ G.val a ↔ y ∈ t := by
    rw [← G.chkEmb.mem_iff (x := y) (y := t), ← h2, mem_inter, G.chkEmb.mem_iff]
    exact ⟨fun h => ⟨h, h9⟩, fun h => h.1⟩
  rcases h8.2 with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact h'.2 w hw (((h3.2.2 y h9).1 (h10.1 h)).mono ℙ.isPoset hw')
  · exact ((h3.2.2 y h9).2 fun k => h (h10.2 k)).2 w hw' (h'.mono ℙ.isPoset hw)

end Woodin2019
