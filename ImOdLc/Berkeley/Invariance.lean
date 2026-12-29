module
public import ImOdLc.Berkeley.Canonical

/-!
# The invariance of canonicity

The combinatorial core of the proof of Theorem 2.13 and the derivation of Corollary 2.14.
The interface `TowerLink` collects the facts connecting `G_<κ` with the tower `Q_<δ`.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Berkeley

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

open GFn

/-- The facts about `Q_<δ`-canonicity used in the proof of Theorem 2.13. -/
structure TowerLink (κ δ : Cardinal.{u}) : Prop where
  /-- `Q_<δ`-canonical functions are prewellordered, by (GH). -/
  tri : ∀ f g, QCanonFn δ f → QCanonFn δ g → GFn.lt f g ∨ GFn.le g f
  /-- `Q_<δ`-canonicity respects agreement on a club. -/
  congr : ∀ {f g : GFn.{u}}, GFn.le f g → GFn.le g f → f.Below κ → QCanonFn δ g → QCanonFn δ f
  /-- The Claim in the proof of Theorem 2.13(1). -/
  claim : ∀ f : GLt κ, ∃ g : GLt κ, QCanonFn δ g.1 ∧ GFn.le g.1 f.1 ∧ ¬ GFn.lt g.1 f.1
  /-- The reduction in the proof of Theorem 2.13(2). -/
  sets : ∀ S, Bdd S → (QCanon δ S ↔ ∀ f : GFn.{u}, f.Below κ → QCanonFn δ f → DecidesUnder S f)

namespace TowerLink
variable {κ δ : Cardinal.{u}} (L : TowerLink κ δ)
include L

/-- The induction on `‖f‖_κ` in the proof of Theorem 2.13(1). -/
theorem rank_eq (f : GLt κ) : ∀ g : GLt κ, QCanonFn δ g.1 → GFn.le g.1 f.1 → ¬ GFn.lt g.1 f.1 →
    rank κ g = rank κ f := by
  induction f using (wf_ltK κ).induction with
  | _ f ih =>
    intro g qg le' nlt
    refine le_antisymm (rank_mono le') (rank_le_iff.2 fun h hh => ?_)
    obtain ⟨h', qh, le2, nlt2⟩ := L.claim h
    rw [← ih h hh h' qh le2 nlt2]
    have k := GFn.lt_of_le_of_lt le2 hh
    rcases L.tri _ _ qh qg with a | a
    · exact rank_lt a
    · exact absurd (GFn.lt_of_le_of_lt a k) nlt

/-- **Theorem 2.13(1)**. -/
theorem fn_iff {f : GFn.{u}} (hf : f.Below κ) : KCanonFn κ f ↔ QCanonFn δ f := by
  constructor
  · rintro ⟨_, least⟩
    obtain ⟨g, qg, le', nlt⟩ := L.claim ⟨f, hf⟩
    exact L.congr (least g (L.rank_eq ⟨f, hf⟩ g qg le' nlt)) le' hf qg
  · intro qf
    refine ⟨hf, fun h e => ?_⟩
    obtain ⟨g, qg, le', nlt⟩ := L.claim h
    rw [← L.rank_eq h g qg le' nlt] at e
    rcases L.tri _ _ qg qf with a | a
    · exact absurd e (rank_lt (f := g) (g := ⟨f, hf⟩) a).ne
    · exact GFn.le.trans a le'

/-- **Theorem 2.13(2)**. -/
theorem set_iff (S : OSet.{u}) : KCanon κ S ↔ QCanon δ S := by
  constructor
  · rintro ⟨b, h⟩
    exact (L.sets S b).2 fun f hf q => h f ((L.fn_iff hf).2 q)
  · intro q
    have b : Bdd S := q.choose_spec.1
    exact ⟨b, fun f hf => (L.sets S b).1 q f hf.1 ((L.fn_iff hf.1).1 hf)⟩

end TowerLink

/-- **Corollary 2.14**, second part. -/
theorem cor_2_14_set (L : ∀ κ δ : Cardinal.{u}, IsSupercompact κ → IsSupercompact δ → κ ≤ δ → TowerLink κ δ)
    {κ μ : Cardinal.{u}} (hκ : IsSupercompact κ) (hμ : IsSupercompact μ) {S : OSet.{u}}
    (h : KCanon κ S) : KCanon μ S := by
  rcases le_total κ μ with l | l
  · exact (L μ μ hμ hμ le_rfl).set_iff S |>.2 (((L κ μ hκ hμ l).set_iff S).1 h)
  · exact ((L μ κ hμ hκ l).set_iff S).2 (((L κ κ hκ hκ le_rfl).set_iff S).1 h)

/-- **Corollary 2.14**, first part. -/
theorem cor_2_14_fn (L : ∀ κ δ : Cardinal.{u}, IsSupercompact κ → IsSupercompact δ → κ ≤ δ → TowerLink κ δ)
    {κ μ : Cardinal.{u}} (hκ : IsSupercompact κ) (hμ : IsSupercompact μ) {f : GFn.{u}}
    (hf : f.Below μ) (h : KCanonFn κ f) : KCanonFn μ f := by
  rcases le_total κ μ with l | l
  · exact ((L μ μ hμ hμ le_rfl).fn_iff hf).2 (((L κ μ hκ hμ l).fn_iff h.1).1 h)
  · exact ((L μ κ hμ hκ l).fn_iff hf).2 (((L κ κ hκ hκ le_rfl).fn_iff h.1).1 h)

end

end ImOdLc.Berkeley
