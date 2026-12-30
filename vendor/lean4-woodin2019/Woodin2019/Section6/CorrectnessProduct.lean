module

public import SetModel.Forcing.SymmetricChain
public import Woodin2019.Defs

/-!
# Generic filters for products over an inner model

Let `i : W → V` and `j : V → U` be embeddings of models as transitive classes of larger models. Let `g ∈ V` be
a `W`-generic filter for `ℙ`, and let `h ∈ U` be a `V`-generic filter for a forcing notion `ℂ` of `W`. Then
`g × h` is a `W`-generic filter for `ℙ × ℂ` (`cr_exists_prod`).

* `crProd ℙ ℂ`: the product of two forcing notions.
* `crCopy ℙ`: the forcing notion that a bijection `b : ζ → ℙ` carries to the set `ζ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Prod

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The relation of the product of the partial orders `(P, R)` and `(C, S)`. -/
noncomputable def crProdR (P R C S : V) : V :=
  sep (prod (prod P C) (prod P C)) fun w =>
    Le P R (pfst (pfst w)) (pfst (psnd w)) ∧ Le C S (psnd (pfst w)) (psnd (psnd w))

theorem le_crProdR {P R C S p c p' c' : V} : Le (prod P C) (crProdR P R C S) (opair p c) (opair p' c') ↔
    Le P R p p' ∧ Le C S c c' := by
  have h : opair (opair p c) (opair p' c') ∈ crProdR P R C S ↔ _ := mem_sep
  simp only [opair_mem_prod, pfst_opair, psnd_opair] at h
  refine ⟨fun h1 => (h.1 h1.2.2).2, fun h1 => ?_⟩
  have h2 : opair p c ∈ prod P C := opair_mem_prod.2 ⟨h1.1.1, h1.2.1⟩
  have h3 : opair p' c' ∈ prod P C := opair_mem_prod.2 ⟨h1.1.2.1, h1.2.2.1⟩
  exact ⟨h2, h3, h.2 ⟨⟨opair_mem_prod.1 h2, opair_mem_prod.1 h3⟩, h1⟩⟩

/-- The product of two forcing notions. -/
noncomputable def crProd (ℙ ℂ : ForcingNotion V) : ForcingNotion V where
  P := prod ℙ.P ℂ.P
  R := crProdR ℙ.P ℙ.R ℂ.P ℂ.R
  isPoset := by
    refine ⟨?_, fun z hz => ?_, fun p q r h h' => ?_⟩
    · obtain ⟨p, hp⟩ := ℙ.isPoset.1
      obtain ⟨c, hc⟩ := ℂ.isPoset.1
      exact ⟨_, opair_mem_prod.2 ⟨hp, hc⟩⟩
    · obtain ⟨p, c, hp, hc, rfl⟩ := mem_prod.1 hz
      exact le_crProdR.2 ⟨ℙ.isPoset.refl hp, ℂ.isPoset.refl hc⟩
    · obtain ⟨p, c, -, -, rfl⟩ := mem_prod.1 h.1
      obtain ⟨q, d, -, -, rfl⟩ := mem_prod.1 h.2.1
      obtain ⟨r, e, -, -, rfl⟩ := mem_prod.1 h'.2.1
      obtain ⟨h1, h2⟩ := le_crProdR.1 h
      obtain ⟨h3, h4⟩ := le_crProdR.1 h'
      exact le_crProdR.2 ⟨ℙ.isPoset.trans h1 h3, ℂ.isPoset.trans h2 h4⟩

/-- The relation on `ζ` that the function `b` carries to the relation of the partial order `(P, R)`. -/
noncomputable def crCopyR (P R ζ b : V) : V :=
  sep (prod ζ ζ) fun w => Le P R (app b (pfst w)) (app b (psnd w))

theorem le_crCopyR {P R ζ b x y : V} : Le ζ (crCopyR P R ζ b) x y ↔
    (x ∈ ζ ∧ y ∈ ζ) ∧ Le P R (app b x) (app b y) := by
  have h : opair x y ∈ crCopyR P R ζ b ↔ _ := mem_sep
  simp only [opair_mem_prod, pfst_opair, psnd_opair] at h
  exact ⟨fun h1 => h.1 h1.2.2, fun h1 => ⟨h1.1.1, h1.1.2, h.2 h1⟩⟩

/-- The forcing notion on the set `ζ` that a function `b` from `ζ` onto `ℙ` carries to `ℙ`. -/
noncomputable def crCopy (ℙ : ForcingNotion V) (ζ b : V) (hb : IsFunc b ζ ℙ.P)
    (hs : ∀ p, p ∈ ℙ.P → ∃ x, x ∈ ζ ∧ app b x = p) : ForcingNotion V where
  P := ζ
  R := crCopyR ℙ.P ℙ.R ζ b
  isPoset := by
    refine ⟨?_, fun x hx => le_crCopyR.2 ⟨⟨hx, hx⟩, ℙ.isPoset.refl (hb.app_mem hx)⟩, fun x y z h h' =>
      le_crCopyR.2 ⟨⟨h.1, h'.2.1⟩, ℙ.isPoset.trans (le_crCopyR.1 h).2 (le_crCopyR.1 h').2⟩⟩
    obtain ⟨p, hp⟩ := ℙ.isPoset.1
    obtain ⟨x, hx, -⟩ := hs p hp
    exact ⟨x, hx⟩

/-- A generic filter for `ℙ` gives a generic filter for the copy of `ℙ` on `ζ`. -/
theorem exists_crCopy {ℙ : ForcingNotion V} {ζ b : V} {hb : IsFunc b ζ ℙ.P}
    {hs : ∀ p, p ∈ ℙ.P → ∃ x, x ∈ ζ ∧ app b x = p} (g : Generic ℙ) :
    ∃ k : Generic (crCopy ℙ ζ b hb hs), ∀ x, x ∈ k ↔ x ∈ ζ ∧ app b x ∈ g := by
  refine ⟨⟨{x | x ∈ ζ ∧ app b x ∈ g}, fun h => h.1, fun {x y} hx h => ?_, fun {x y} hx hy => ?_,
    fun D hD => ?_⟩, fun x => Iff.rfl⟩
  · obtain ⟨h1, h2⟩ := le_crCopyR.1 h
    exact ⟨h1.2, g.up hx.2 h2⟩
  · obtain ⟨r, hr, h1, h2⟩ := g.dir hx.2 hy.2
    obtain ⟨z, hz, rfl⟩ := hs r (g.mem_P hr)
    exact ⟨z, ⟨hz, hr⟩, le_crCopyR.2 ⟨⟨hz, hx.1⟩, h1⟩, le_crCopyR.2 ⟨⟨hz, hy.1⟩, h2⟩⟩
  · obtain ⟨p, hp, x, hx, hxζ, rfl⟩ := g.meets' (D := fun p => ∃ x, x ∈ D ∧ x ∈ ζ ∧ app b x = p)
      (by prove_def) fun p hp => by
        obtain ⟨y, hy, rfl⟩ := hs p hp
        obtain ⟨d, hd, h⟩ := hD y hy
        obtain ⟨h1, h2⟩ := le_crCopyR.1 h
        exact ⟨_, h2, d, hd, h1.1, rfl⟩
    exact ⟨x, hx, hxζ, hp⟩

end Prod

variable {W V U : Type u} [L.Structure W] [L.Structure V] [L.Structure U] [IsZF W] [IsZF V] [IsZF U]

/-- Let `g ∈ V` be a `W`-generic filter for `ℙ`, and let `h ∈ U` be a `V`-generic filter for a forcing notion
`ℂ` of `W`. Then `g × h` is a `W`-generic filter for `ℙ × ℂ`. -/
theorem cr_exists_prod {i : EndEmb W V} {j : EndEmb V U} {ℙ ℂ : ForcingNotion W} {g : Generic ℙ} {g' : V}
    (hg : IsImg i g g') {ℂ' : ForcingNotion V} (hP : ℂ'.P = i ℂ.P) (hR : ℂ'.R = i ℂ.R)
    {h : Generic ℂ'} {h' : U} (hh : IsImg j h h') :
    ∃ k : Generic (crProd ℙ ℂ), IsImg (j.comp i) k (prod (j g') h') := by
  have hle : ∀ {c d : W}, Le ℂ'.P ℂ'.R (i c) (i d) ↔ Le ℂ.P ℂ.R c d := by
    intro c d; rw [hP, hR]; exact i.le_iff
  refine ⟨⟨{z | ∃ p c, z = opair p c ∧ p ∈ g ∧ i c ∈ h}, ?_, ?_, ?_, fun D hD => ?_⟩, fun u => ?_⟩
  · rintro _ ⟨p, c, rfl, hp, hc⟩
    exact opair_mem_prod.2 ⟨g.mem_P hp, i.mem_iff.1 (hP ▸ h.mem_P hc)⟩
  · rintro _ y ⟨p, c, rfl, hp, hc⟩ h1
    obtain ⟨q, d, -, -, rfl⟩ := mem_prod.1 h1.2.1
    obtain ⟨h2, h3⟩ := le_crProdR.1 h1
    exact ⟨q, d, rfl, g.up hp h2, h.up hc (hle.2 h3)⟩
  · rintro _ _ ⟨p, c, rfl, hp, hc⟩ ⟨q, d, rfl, hq, hd⟩
    obtain ⟨r, hr, h1, h2⟩ := g.dir hp hq
    obtain ⟨s, hs, h3, h4⟩ := h.dir hc hd
    obtain ⟨s, -, rfl⟩ := i.mem_map.1 (hP ▸ h.mem_P hs)
    exact ⟨_, ⟨r, s, rfl, hr, hs⟩, le_crProdR.2 ⟨h1, hle.1 h3⟩, le_crProdR.2 ⟨h2, hle.1 h4⟩⟩
  · obtain ⟨c', hc', p', hp', h1⟩ := h.meets' (D := fun c => ∃ p, p ∈ g' ∧ opair p c ∈ i D)
      (by prove_def) fun c' hc' => by
        obtain ⟨c, hc, rfl⟩ := i.mem_map.1 (hP ▸ hc')
        obtain ⟨p, hp, d, h1, h2⟩ := g.meets' (D := fun p => ∃ d, Le ℂ.P ℂ.R d c ∧ opair p d ∈ D)
          (by prove_def) fun p hp => by
            obtain ⟨z, hz, h1⟩ := hD (opair p c) (opair_mem_prod.2 ⟨hp, hc⟩)
            obtain ⟨q, d, -, -, rfl⟩ := mem_prod.1 h1.1
            obtain ⟨h2, h3⟩ := le_crProdR.1 h1
            exact ⟨q, h2, d, h3, hz⟩
        exact ⟨i d, hle.2 h1, i p, (hg _).2 ⟨p, hp, rfl⟩, by
          rw [← i.map_opair]; exact i.mem_iff.2 h2⟩
    obtain ⟨p, hp, rfl⟩ := (hg _).1 hp'
    obtain ⟨q, c, h2, h3, rfl⟩ := i.opair_mem.1 h1
    obtain rfl := i.inj h3
    exact ⟨_, h2, p, c, rfl, hp, hc'⟩
  · rw [mem_prod]
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      obtain ⟨a, ha', rfl⟩ := j.mem_map.1 ha
      obtain ⟨p, hp, rfl⟩ := (hg _).1 ha'
      obtain ⟨b, hb', rfl⟩ := (hh _).1 hb
      obtain ⟨c, -, rfl⟩ := i.mem_map.1 (hP ▸ h.mem_P hb')
      exact ⟨_, ⟨p, c, rfl, hp, hb'⟩, by simp⟩
    · rintro ⟨_, ⟨p, c, rfl, hp, hc⟩, rfl⟩
      exact ⟨_, _, j.mem_iff.2 ((hg _).2 ⟨p, hp, rfl⟩), (hh _).2 ⟨_, hc, rfl⟩, by simp⟩

end Woodin2019
