module

public import SetModel.Forcing.LevyCollapse
public import Woodin2019.Section4.ReflectedSentence
public import Woodin2019.Section4.NotSealed
public import Woodin2019.Section4.UncodedReal
public import Woodin2019.Section4.TowerSealing
public import Woodin2019.Section2.CountableTransfer
public import Woodin2019.Section4.Interpretation
public import Woodin2019.Section4.OrdinalDefinableReals
public import Woodin2019.Section4.SealingEmbeddingTheorem
public import Woodin2019.Section4.SealingTheorem
public import Woodin2019.Section4.SealingTruthTheorem
public import Woodin2019.Section4.WeakSealing
public import Woodin2019.Section4.WeakSealingCollapse

/-!
# The Sealing Theorem and the Weak Sealing Theorem (Section 4)

* `IsSealEmb E j`: `j` is an elementary embedding of `L(Γ^∞_G, ℝ_G)` in `L(Γ^∞_H, ℝ_H)` with
  `j(A) = A_H` for all `A ∈ Γ^∞_G`.
* `theorem4_3_1` to `theorem4_3_4`: the Sealing Theorem.
* `remark4_4_ac`, `remark4_4_ne`, `remark4_4_scott`: the claims of Remark 4.4 on `V = Ultimate-L`.
  `ub_not_sealed`: the second claim, from a real that no universally Baire set codes.
* `Seals V`: `V` seals `Γ^∞`. `remark4_7_elementary`: then the embeddings `π_GH` are elementary.
* `WeaklySeals V` (Definition 4.8): `V` weakly seals `Γ^∞`.
* `theorem4_9_1`, `theorem4_9_2`, `theorem4_9_3`: the Weak Sealing Theorem.

The theorems 4.3(1), 4.3(3), 4.3(4), 4.9(1) and 4.9(3) have Tower Sealing at supercompact cardinals as a hypothesis
(`TowerSealingAtSupercompacts`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-! ### The Sealing Theorem -/

/-- The class function `j` of `V[H]` is an elementary embedding
`j : L(Γ^∞_G, ℝ_G) → L(Γ^∞_H, ℝ_H)` with `j(A) = A_H` for all `A ∈ Γ^∞_G`. Here `V[G]` is `V`, `V[H]`
is `W`, and `E` is the inclusion. -/
def IsSealEmb {W : Type u} [L.Structure W] [IsZF V] [IsZF W] (E : EndEmb V W) (j : W → W) : Prop :=
  IsClassEmb j (fun y => ∃ x, LGam V x ∧ y = E x) (LGam W) ∧
    ∀ A, IsUB A → j (E A) = interp E A

section Sealing

variable [IsZFC V] [Countable V] {δ : V} {ℙ 𝕎 : ForcingNotion V} {G : Generic ℙ} {H : Generic 𝕎}
  {E : EndEmb G.Ext H.Ext}

/-- **Theorem 4.3(1)** (the Sealing Theorem; `thm:4.3(1)`). Suppose that `δ` is supercompact, that there
is a proper class of Woodin cardinals, that `V[G]` is a generic extension of `V`, and that `V_{δ+1}` is
countable in `V[G]`. Then `Γ^∞_G = P(ℝ_G) ∩ L(Γ^∞_G, ℝ_G)`.

The hypothesis `hTS` is Tower Sealing at supercompact cardinals (`TowerSealingAtSupercompacts`), which the notes do
not state. The notes state the theorem without a proof. -/
theorem theorem4_3_1 (hTS : TowerSealingAtSupercompacts.{u}) (hδ : IsSupercompact δ) (hW : ManyWoodin V)
    (_hG : G.chkEmb (Vs (succ δ)) ≼ᶜ omega) : Sealed G.Ext :=
  se_sealed hTS G hδ hW

/-- **Theorem 4.3(2)** (`thm:4.3(2)`). Suppose that `δ` is supercompact, that there is a proper class of
Woodin cardinals, and that `V_{δ+1}` is countable in `V[G]`. Suppose that `γ` is a limit of Woodin
cardinals in `V` and that `G` is `V`-generic for a partial order `ℙ ∈ V_γ`. Then
`(Γ^∞)^{V_γ[G]} = Γ^∞_G`.

The set `V_γ[G]` is the set `V_γ` of `V[G]`. The sets of reals of `V_γ[G]` that are universally Baire in
`V_γ[G]` are those with the property of Baire through the continuous functions on the spaces of
`V_γ[G]`, which is `UBBelow`. -/
theorem theorem4_3_2 (hδ : IsSupercompact δ) (hW : ManyWoodin V)
    (hG : G.chkEmb (Vs (succ δ)) ≼ᶜ omega) {γ : V} (hγ : IsLim γ)
    (hγW : ∀ α, α ∈ γ → ∃ κ, κ ∈ γ ∧ α ∈ κ ∧ IsWoodin κ) (hℙ : ℙ.P ∈ Vs γ) (A : G.Ext) :
    A ⊆ Rl G.Ext ∧ UBBelow (G.chkEmb γ) A ↔ IsUB A :=
  se_ubBelow_iff G hδ hW hG hγ hγW hℙ A

/-- **Theorem 4.3(3)** (`thm:4.3(3)`). Suppose that `δ` is supercompact, that there is a proper class of
Woodin cardinals, that `V[G] ⊆ V[H]` are generic extensions of `V`, and that `V_{δ+1}` is countable in
`V[G]`. Then `Γ^∞_H = P(ℝ_H) ∩ L(Γ^∞_H, ℝ_H)`.

The hypothesis `hTS` is Tower Sealing at supercompact cardinals (`TowerSealingAtSupercompacts`), which the notes do
not state. -/
theorem theorem4_3_3 (hTS : TowerSealingAtSupercompacts.{u}) (hδ : IsSupercompact δ) (hW : ManyWoodin V)
    (_hE : ∀ x, E (G.chkEmb x) = H.chkEmb x) (_hG : G.chkEmb (Vs (succ δ)) ≼ᶜ omega) :
    Sealed H.Ext :=
  se_sealed hTS H hδ hW

/-- **Theorem 4.3(4)** (`thm:4.3(4)`). Suppose that `δ` is supercompact, that there is a proper class of
Woodin cardinals, that `V[G] ⊆ V[H]` are generic extensions of `V`, and that `V_{δ+1}` is countable in
`V[G]`. Then there is an elementary embedding `j : L(Γ^∞_G, ℝ_G) → L(Γ^∞_H, ℝ_H)` such that `j(A)` is
the interpretation of `A` in `V[H]` for all `A ∈ Γ^∞_G`. The embedding is a class of `V[H]`.

The hypothesis `hTS` is Tower Sealing at supercompact cardinals (`TowerSealingAtSupercompacts`), which the notes do
not state. The conclusion holds for all generic extensions `V[G] ⊆ V[H]` of `V`: it is not needed that `V_{δ+1}` is
countable in `V[G]`. The notes state the theorem without a proof. The two models satisfy the same formulas of the sets
`A ∈ Γ^∞_G`, their interpretations, and the ordinals that are closed under enough operations. The elements of
`L(Γ^∞_G, ℝ_G)` with a definition from such parameters form an elementary submodel, whose transitive collapse is
`L(Γ^∞_G, ℝ_G)`. The embedding takes the collapse of an element of the submodel to the set with the same definition in
`L(Γ^∞_H, ℝ_H)`. -/
theorem theorem4_3_4 (hTS : TowerSealingAtSupercompacts.{u}) (hδ : IsSupercompact δ) (hW : ManyWoodin V)
    (hE : ∀ x, E (G.chkEmb x) = H.chkEmb x) (_hG : G.chkEmb (Vs (succ δ)) ≼ᶜ omega) :
    ∃ j, IsSealEmb E j :=
  se_sealEmb hTS hE hδ hW

end Sealing

/-! ### Remark 4.4: the axiom `V = Ultimate-L` -/

section UltL

variable [IsZFC V]

/-- **Remark 4.4** (`rem:4.4-ac`). If `V = Ultimate-L`, then `L(Γ^∞, ℝ)` satisfies the axiom of
choice.

Departure from the notes: they refer to Theorem 2.7. The wellordering of `ℝ` in Theorem 2.7(2) is
definable over `(H(c⁺), Γ^∞, ∈)`, and this structure is not an element of `L(Γ^∞, ℝ)`. The proof uses
Theorem 2.7(1), which gives a wellordering of `ℝ` in `L(Γ^∞, ℝ)` (`ub_exists_isWellOn_lGam`). The axiom of
choice needs a wellordering of `Γ^∞` too, which the notes do not mention. It exists because every universally
Baire set is ordinal definable from a real in a model `L(B, ℝ)` with `B` universally Baire
(`ub_definableFromReals`). -/
theorem remark4_4_ac (h : IsUltimateL V) : IsZFC (classSub (LGam V)) := ub_isZFC_lGam h

/-- If every set of reals of `L(Γ^∞, ℝ)` is universally Baire, then the axiom of determinacy holds in
`L(Γ^∞, ℝ)`: universally Baire sets are determined, and the strategies are reals. -/
theorem ub_ad_lGam (hW : ManyWoodin V) (h : sep (power (Rl V)) (LGam V) = uBs V) :
    AD (classSub (LGam V)) := fun B hB => by
  let e := InL.emb (opair (Rl V) (uBs V))
  have h1 : (B : V) ⊆ Rl V := fun z hz =>
    (iff_of_eq (congrArg (z ∈ ·) Seal.coe_Rl_uBs)).1 (e.subset_iff.2 hB z hz)
  have h2 : IsUB (B : V) := mem_uBs.1 (h ▸ (mem_sep).2 ⟨mem_power.2 h1, B.2⟩)
  exact (e.isDet_iff fun x hx => ⟨⟨x, (inL_left _ _).mem hx⟩, rfl⟩).1 (hW.isDet h2)

/-- **Remark 4.4** (`rem:4.4-ne`). If `V = Ultimate-L`, then `P(ℝ) ∩ L(Γ^∞, ℝ) ≠ Γ^∞`: otherwise the
axiom of determinacy holds in `L(Γ^∞, ℝ)`, which contradicts the axiom of choice in this model. -/
theorem remark4_4_ne (h : IsUltimateL V) : sep (power (Rl V)) (LGam V) ≠ uBs V := fun h1 =>
  have := remark4_4_ac h
  let ⟨_, hc, h2, _⟩ := exists_card (Rl (classSub (LGam V)))
  not_Rl_leC_omega ((ub_ad_lGam h.manyWoodin h1).countable_of_leC_ord (.refl _) hc.1 h2)

/-- If `V = Ultimate-L`, then `Γ^∞` is not sealed. If `Γ^∞` is sealed, then some real is not
coded by a universally Baire set, and this reflects to a model `HOD^{L(A, ℝ)}`. -/
theorem ub_not_sealed (h : IsUltimateL V) : ¬ Sealed V := fun h1 => by
  obtain ⟨W, _, _, _, e, -, -⟩ := ub_exists_countable (default : Fin 0 → V)
  exact Seal.notSealed W (ub_isUltimateL_of_emb e h)
    ((Seal.UP.sealed.map_iff e (default : Fin 0 → W)).1 h1)

/-- **Remark 4.4** (`rem:4.4-scott`). If the conclusion of the Sealing Theorem holds in `V`, that is
`Γ^∞ = P(ℝ) ∩ L(Γ^∞, ℝ)`, then the axiom `V = Ultimate-L` fails. So a large cardinal hypothesis that
implies the conclusion for `V` gives a generalization of Scott's Theorem for this axiom. -/
theorem remark4_4_scott (h : uBs V = sep (power (Rl V)) (LGam V)) : ¬ IsUltimateL V :=
  fun hU => remark4_4_ne hU h.symm

end UltL

/-! ### Weak sealing -/

section Weak

variable [IsZFC V]

variable (V) in
/-- The model `V`, which has the role of `V[G]`, **seals `Γ^∞`**: the conclusion of the Sealing Theorem
holds for `V` and all its generic extensions `V[H]`. The notes use the phrase in Remark 4.7 without a
definition. -/
def Seals : Prop := Sealed V ∧ ∀ (ℙ : ForcingNotion V) (H : Generic ℙ),
  Sealed H.Ext ∧ ∃ j, IsSealEmb H.chkEmb j

/-- **Remark 4.7** (`rem:4.7`), the second claim. Suppose that there is a proper class of Woodin cardinals
and that `V[G] ⊆ V[H]` are generic extensions of `V`. If `V[G]` seals `Γ^∞`, then `π_GH` is elementary
for all formulas.

The set `L_{Θ_G}(Γ^∞_G, ℝ_G)` is defined in `L(Γ^∞_G, ℝ_G)`, since each of its elements is given by a real and a
universally Baire set that codes a transitive set. The elementary embedding `j` of `L(Γ^∞_G, ℝ_G)` carries the
codes to their interpretations, and `π_GH` carries the sets to the sets with the interpreted codes. -/
theorem remark4_7_elementary [Countable V] (hW : ManyWoodin V) {ℙ 𝕎 : ForcingNotion V}
    {G : Generic ℙ} {H : Generic 𝕎} {E : EndEmb G.Ext H.Ext}
    (hE : ∀ x, E (G.chkEmb x) = H.chkEmb x) (hG : Seals G.Ext) {π : H.Ext} (hπ : IsPiGH E π) :
    IsFmlEmb (fun _ => True) π (E (LTh G.Ext)) (LTh H.Ext) :=
  cs_isFmlEmb_of_seals hW hE hG.1 hG.2 hπ

variable (V) in
/-- **Definition 4.8** (`def:4.8`). The model `V`, which has the role of `V[G]`, **weakly seals `Γ^∞`** if
`π_GH` is a `Σ₂`-embedding for all generic extensions `V[H]` of `V[G]`. -/
def WeaklySeals : Prop := ∀ (ℙ : ForcingNotion V) (H : Generic ℙ) (π : H.Ext),
  IsPiGH H.chkEmb π → IsFmlEmb IsSigma2 π (H.chkEmb (LTh V)) (LTh H.Ext)

variable [Countable V] {δ : V}

/-- **Theorem 4.9(1)** (the Weak Sealing Theorem; `thm:4.9(1)`). Suppose that there is a proper class of
Woodin cardinals, that `δ` is supercompact, and that `G ⊆ Col(ω, <δ)` is `V`-generic. Then `V[G]`
weakly seals `Γ^∞`.

The hypothesis `hTS` is Tower Sealing at supercompact cardinals (`TowerSealingAtSupercompacts`), which the notes do
not state. The notes state the theorem without a proof. The proof here gives that `π_GH` is elementary for all
formulas, for every generic extension `V[H]` of `V[G]`. The set `L_Θ(Γ^∞, ℝ)` is defined in `L(Γ^∞, ℝ)`, and its
elements are given by reals and universally Baire sets that code transitive sets. The map `π_GH` carries the codes to
their interpretations. By the truth lemma `se_truth` the classes `L(Γ^∞, ℝ)` of `V[G]` and `V[H]` satisfy the same
formulas of these codes. The truth lemma compares both classes with those of a supercompact ultrapower, and there it
uses Tower Sealing. -/
theorem theorem4_9_1 (hTS : TowerSealingAtSupercompacts.{u}) (hW : ManyWoodin V) (hδ : IsSupercompact δ)
    (G : Generic (levyCol δ)) : WeaklySeals G.Ext := fun _ K _ hπ =>
  let h := cs_isFmlEmb_chk hW (fun H => se_sealed hTS H hδ hW) G
    (fun _ _ hE _ φ _ hA => se_truth hTS hE hδ hW φ hA) K hπ
  ⟨h.1, fun φ _ => h.2 φ trivial⟩

/-- **Theorem 4.9(2)** (`thm:4.9(2)`). Suppose that there is a proper class of Woodin cardinals, that `δ`
is supercompact, and that `G ⊆ Col(ω, <δ)` is `V`-generic. Then
`Γ^∞_G = P(ℝ_G) ∩ L(Γ^∞_G, ℝ_G)`.

The notes state the theorem without a proof. The proof here identifies `L(Γ^∞_G, ℝ_G)` with the derived model at `δ` and
applies Theorem 9.3 of J. R. Steel, *The derived model theorem* (`ws_sealed`). -/
theorem theorem4_9_2 (hW : ManyWoodin V) (hδ : IsSupercompact δ) (G : Generic (levyCol δ)) :
    Sealed G.Ext :=
  ws_sealed hδ hW G

/-- **Theorem 4.9(3)** (`thm:4.9(3)`). Suppose that there is a proper class of Woodin cardinals, that `δ`
is supercompact, and that `G ⊆ Col(ω, <δ)` is `V`-generic. Suppose that `V[H]` is a generic extension of
`V` with `G ∈ V[H]` in which `V_{δ+1}` is countable. Then
`(L(Γ^∞_G, ℝ_G), A : A ∈ Γ^∞_G) ≡ (L(Γ^∞_H, ℝ_H), A_H : A ∈ Γ^∞_G)`.

The hypothesis `hTS` is Tower Sealing at supercompact cardinals (`TowerSealingAtSupercompacts`), which the notes do
not state. This is a case of the truth lemma `se_truth`, which holds for all generic extensions `V[G] ⊆ V[H]` of `V`.
It is not needed that `V_{δ+1}` is countable in `V[H]`. -/
theorem theorem4_9_3 (hTS : TowerSealingAtSupercompacts.{u}) (hW : ManyWoodin V) (hδ : IsSupercompact δ)
    (G : Generic (levyCol δ)) {𝕎 : ForcingNotion V} (H : Generic 𝕎) (E : EndEmb G.Ext H.Ext)
    (hE : ∀ x, E (G.chkEmb x) = H.chkEmb x) (_hH : H.chkEmb (Vs (succ δ)) ≼ᶜ omega)
    (φ : L.BoundedFormula Empty n) (A : Fin n → G.Ext) (hA : ∀ i, IsUB (A i)) :
    RC (LGam G.Ext) φ A ↔ RC (LGam H.Ext) φ (fun i => interp E (A i)) :=
  se_truth hTS hE hδ hW φ hA

end Weak

end Woodin2019
