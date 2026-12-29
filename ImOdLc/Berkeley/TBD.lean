module

public import ImOdLc.Berkeley.Theorem313
public import Woodin2019.Section3.HODDichotomy

/-!
# Hypotheses for Theorem 3.11

`TBD` collects the steps of Sections 3.1 and 3.2, and the two cited theorems of
Woodin, that are not proved in this development. Each field is one result of
the paper or of a cited source. The class `N` is a parameter: constructing
`L(C_η)[F_η]` is outside the present formalization, so `N` is carried as an
abstract class and the first field records that it is an inner model of ZF.

## Audit

* `inner` is the conclusion of Section 2 that `N` models ZF. It does not
  mention extendibles or HOD.
* `thm_3_7` is Theorem 3.7. A choiceless weak extender model is a proper
  strengthening of an inner model, and the field asks for it only at
  extendible cardinals.
* `thm_3_10` is the extendibility case of Theorem 3.10. It concludes
  extendibility in `N`, not the later comparison of successors.
* `prop_3_12` is Proposition 3.12. Measurability in `N` of regular cardinals
  of `V` does not by itself move successors.
* `woodin_227` is Woodin, *Suitable extender models I*, Theorem 227, in the
  form cited in the proof of Proposition 3.13: `(λ⁺)^N` is regular in `N`.
  In ZF a successor cardinal need not be regular, so the field is not a
  theorem of the ambient hypotheses.
* `woodin_226` is Woodin, Theorem 226, together with the comparison data
  that the paper treats as part of forcing over `N`: the extension `W` is a
  countable model of ZFC with a proper class of extendibles, its ordinals
  match those of `V`, `HOD^W` embeds into `N`, and singular limits of
  extendibles of `V` remain singular cardinals of `W` with the same
  successor. None of these clauses is the failure of the HOD hypothesis.

The fields do not contradict one another. Theorem 3.7, Theorem 3.10 and
Proposition 3.12 describe `N`. Theorem 227 is a regularity statement about
successors in `N`. Theorem 226 produces a further model `W` and an embedding
of its HOD into `N`. The proved lemmas use only the cover half of Theorem 3.6
and the order type of sets of ordinals, both of which are compatible with
these hypotheses. The approximation half of Theorem 3.6 is used in the
paper's proof of Theorem 3.10 and is not a separate field.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace ImOdLc.Berkeley

open SetModel Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- An order-isomorphism of the ordinals of `V` with the ordinals of `W`. -/
structure OrdinalIso (W : Type u) [L.Structure W] [IsZF W] where
  toW : V → W
  toV : W → V
  ord_toW : ∀ α, IsOrd α → IsOrd (toW α)
  ord_toV : ∀ α, IsOrd α → IsOrd (toV α)
  left_inv : ∀ α, IsOrd α → toV (toW α) = α
  right_inv : ∀ α, IsOrd α → toW (toV α) = α
  mem_iff : ∀ α β, IsOrd α → IsOrd β → (toW α ∈ toW β ↔ α ∈ β)

/-- An embedding of `HOD^W` into `N` that agrees with the ordinal isomorphism. -/
structure HODInto (W : Type u) [L.Structure W] [IsZF W] (N : V → Prop)
    (ι : OrdinalIso (V := V) W) where
  emb : W → V
  image : W → V
  maps : ∀ x, HD (∅ : W) x → N (emb x)
  image_mem : ∀ x, HD (∅ : W) x → N (image x)
  image_spec : ∀ x, HD (∅ : W) x → ∀ z, z ∈ image x ↔ ∃ y, y ∈ x ∧ z = emb y
  mem_iff : ∀ x y, HD (∅ : W) x → HD (∅ : W) y → (x ∈ y ↔ emb x ∈ emb y)
  emb_image : ∀ u, HD (∅ : W) u → emb u = image u
  ord : ∀ α, IsOrd α → emb α = ι.toV α

/-- The model produced by Woodin's class iteration, as used in Theorem 3.11. -/
structure WoodinExtension (N : V → Prop) where
  W : Type u
  str : L.Structure W
  countable : Countable W
  zf : letI := str; IsZF W
  zfc : letI := str; letI := zf; IsZFC W
  classExt : letI := str; letI := zf; ClassOfExt W
  ι : letI := str; letI := zf; OrdinalIso (V := V) W
  hod : letI := str; letI := zf; HODInto (V := V) W N ι
  sing : letI := str; letI := zf; letI := zfc; ∀ θ, SingLimExt θ → IsSing (ι.toW θ)
  succ : letI := str; letI := zf; letI := zfc;
    ∀ θ, SingLimExt θ → ι.toW (cardSucc θ) = cardSucc (ι.toW θ)

/-- Unproved ingredients of the proof of Theorem 3.11. -/
structure TBD [IsZFC V] (N : V → Prop) : Prop where
  /-- Section 2: `N` is a transitive inner model of ZF containing the ordinals.
  The construction of `N` as `L(C_η)[F_η]` is not formalized, so `N` is a
  parameter. -/
  inner : IsZFInner N
  /-- **Theorem 3.7.** If `δ` is extendible, then `N` is a weak extender model
  for the supercompactness of `δ`, in the choiceless sense of Definition 3.5. -/
  thm_3_7 : ∀ δ, IsExtendible δ → IsChoicelessWeakExtender N δ
  /-- **Theorem 3.10**, for extendibility. Above the first extendible cardinal,
  every extendible cardinal of `V` is extendible in `N`. -/
  thm_3_10 : letI := inner.zf; ∀ δ, IsExtendible δ → (∀ ε, IsExtendible ε → δ ⊆ ε) →
    ∀ κ, IsExtendible κ → δ ∈ κ → IsExtendibleInN N κ
  /-- **Proposition 3.12.** Every regular uncountable cardinal is measurable in `N`. -/
  prop_3_12 : letI := inner.zf; ∀ κ, IsReg κ → omega ∈ κ → IsMeasurableInN N κ
  /-- **Woodin, Suitable extender models I, Theorem 227**, as cited in the proof
  of Proposition 3.13. If `λ` is a singular limit of extendibles, then `(λ⁺)^N`
  is regular in `N`. -/
  woodin_227 : letI := inner.zf; ∀ θ, SingLimExt θ → IsRegInN N (succN N θ)
  /-- **Woodin, Suitable extender models I, Theorem 226**, in the form used by
  the proof of Theorem 3.11. From a proper class of extendibles in `N` one
  obtains a countable model `W` of ZFC with a proper class of extendibles and
  with `HOD^W ⊆ N`. The ordinal comparison is the one implicit in forcing over
  `N`. -/
  woodin_226 :
    letI := inner.zf
    ClassOfExt V →
    (∀ δ, IsExtendible δ → (∀ ε, IsExtendible ε → δ ⊆ ε) →
      ∀ κ, IsExtendible κ → δ ∈ κ → IsExtendibleInN N κ) →
    Nonempty (WoodinExtension N)

end ImOdLc.Berkeley
