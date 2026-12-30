module

public import Woodin2019.Section6.ClassMaps

/-!
# The components of a pair as absolute functions

The functions `pfst` and `psnd` have `Σ₁` graphs in all models of ZF (`S1T.pfst`, `S1T.psnd`), so inner models are
closed under them and embeddings commute with them.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

universe u

namespace Woodin2019

variable {n : ℕ}

/-- The definition of the first component of a pair with bounded quantifiers. -/
theorem pfst_eq_bounded {V : Type u} [L.Structure V] [IsZF V] (x : V) :
    pfst x = sUnion (sep (sUnion x) fun a => ∃ b, b ∈ sUnion x ∧ x = opair a b) :=
  congrArg sUnion (SetModel.ext fun a => by
    rw [mem_sep, mem_sep]
    refine and_congr_right fun _ => exists_congr fun b => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    exact mem_sUnion.2 ⟨upair a b, by rw [h, opair]; simp, by simp⟩)

/-- The definition of the second component of a pair with bounded quantifiers. -/
theorem psnd_eq_bounded {V : Type u} [L.Structure V] [IsZF V] (x : V) :
    psnd x = sUnion (sep (sUnion x) fun b => ∃ a, a ∈ sUnion x ∧ x = opair a b) :=
  congrArg sUnion (SetModel.ext fun b => by
    rw [mem_sep, mem_sep]
    refine and_congr_right fun _ => exists_congr fun a => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    exact mem_sUnion.2 ⟨upair a b, by rw [h, opair]; simp, by simp⟩)

theorem S1T.pfst {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) :
    S1T fun A c => pfst (f A c) := by
  have h1 := hf.comp_init
  have h2 := hf.comp_init.comp_init
  have h : S1T.{u} fun A c => sUnion (sep (sUnion (f A c)) fun a =>
      ∃ b, b ∈ sUnion (f A c) ∧ f A c = opair a b) := by prove_s1
  exact h.congr fun A c => pfst_eq_bounded _

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine Woodin2019.S1T.pfst ?_)

theorem S1T.psnd {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) :
    S1T fun A c => psnd (f A c) := by
  have h1 := hf.comp_init
  have h2 := hf.comp_init.comp_init
  have h : S1T.{u} fun A c => sUnion (sep (sUnion (f A c)) fun b =>
      ∃ a, a ∈ sUnion (f A c) ∧ f A c = opair a b) := by prove_s1
  exact h.congr fun A c => psnd_eq_bounded _

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine Woodin2019.S1T.psnd ?_)

end Woodin2019
