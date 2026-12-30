module

public import SetModel.Forcing.SmallForcing
public import Woodin2019.Section4.ProjectiveExtensions
public import Woodin2019.Section4.ProjectiveTower

/-!
# Projective absoluteness from Woodin cardinals (Section 4)

If there is a proper class of Woodin cardinals, then `V_{ω+1}` is an elementary submodel of the set `V_{ω+1}`
of every generic extension, and the same holds between generic extensions `V[G] ⊆ V[H]`.

The proof uses the generic ultrapower by the countable tower at a Woodin cardinal, by induction on the
formula. The number `ω` of a model may be nonstandard, and so the formulas are codes in `V_ω` and the
induction takes place in `V`. Its statement for a code `a` is that `a` is absolute between each generic
extension `W` of `V` and each generic extension of `W`. For the existential quantifier let `W[H]` satisfy
`∃ x φ(x, s)`, with a condition `q ∈ H` that forces it. For a Woodin cardinal `δ` above the forcing notion let
`J` be generic for the countable tower at `δ`. There is a `W`-generic filter `h ∈ W[J]` with `q ∈ h`, so
`φ(x, s)` holds in `W[h]` for some `x`. By the induction hypothesis it holds in `W[J]`, which is a generic
extension of `W[h]`. So `∃ x φ(x, s)` holds in `W[J]`, and it holds in `W` by the elementarity of the generic
ultrapower.

* `PrStrong V`: there are arbitrarily large cardinals with the strong embeddings of a Woodin cardinal.
* `PrAbs a`: the formula `a` is absolute between the model and its generic extensions, for the
  structures `V_{ω+1}`.
* `pr_abs`: this holds in all generic extensions of a model with a proper class of Woodin cardinals.
* `pr_isElemSub_of_strong`: `V[G]_{ω+1}` is an elementary submodel of `V[H]_{ω+1}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Defs

variable {V : Type u} [L.Structure V]

variable (V) in
/-- There are arbitrarily large cardinals `δ` with the strong embeddings of a Woodin cardinal. -/
def PrStrong [IsZF V] : Prop := ∀ α : V, IsOrd α → ∃ δ : V, α ∈ δ ∧ HasStrongEmb δ

/-- The formula with the code `a` is absolute between the structure `V_{ω+1}` and the structure `V_{ω+1}` of
every generic extension. -/
def PrAbs [IsZF V] (a : V) : Prop := ∀ (𝕎 : ForcingNotion V) (H : Generic 𝕎) (s : V),
  s ∈ FinSeq (Vs (succ (omega : V))) → (s ∈ Sat (Vs (succ omega)) a ↔
    H.chkEmb s ∈ Sat (Vs (succ omega)) (H.chkEmb a))

/-- One formula defines `PrAbs` in all countable models. -/
theorem pr_up_abs : ∃ R : ∀ A : ZModel.{u}, (Fin 1 → A) → Prop, UP R ∧
    ∀ (A : ZModel.{u}) [Countable A] (c : Fin 1 → A), R A c ↔ PrAbs (c 0) := by
  have h0 : UP.{u} fun _ (c : Fin 2 → _) => c 0 ∈ Sat (Vs (succ omega)) (c 1) := by prove_up
  obtain ⟨R₁, h₁, h₁'⟩ := UP.pr_box h0
  obtain ⟨R₂, h₂, h₂'⟩ := UP.pr_box h0.not
  have h3 : ∀ {R : ∀ A : ZModel.{u}, (Fin 2 → A) → Prop}, UP R →
      UP.{u} fun A (c : Fin 2 → A) => R A ![c 1, c 0] := fun hR =>
    (hR.subst (t := ![fun _ c => c 1, fun _ c => c 0]) fun i => by
      fin_cases i <;> exact .var _).congr fun A c => iff_of_eq (congrArg _ (by
        funext i; fin_cases i <;> rfl))
  refine ⟨fun A c => ∀ s : A, s ∈ FinSeq (Vs (succ (omega : A))) →
    (s ∈ Sat (Vs (succ omega)) (c 0) → R₁ A ![s, c 0]) ∧ (s ∉ Sat (Vs (succ omega)) (c 0) → R₂ A ![s, c 0]),
    ?_, fun A _ c => ⟨fun h 𝕎 H s hs => ?_, fun h s hs => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩⟩
  · have h4 : UP.{u} fun A (c : Fin 2 → A) => (c 1 ∈ FinSeq (Vs (succ (omega : A))) →
        (c 1 ∈ Sat (Vs (succ omega)) (c 0) → R₁ A ![c 1, c 0]) ∧
          (c 1 ∉ Sat (Vs (succ omega)) (c 0) → R₂ A ![c 1, c 0])) :=
      UP.imp (by prove_up) (UP.and (UP.imp (by prove_up) (h3 h₁)) (UP.imp (by prove_up) (h3 h₂)))
    exact UP.all h4
  · obtain ⟨h1, h2⟩ := h s hs
    exact ⟨fun h3 => (h₁' A _).1 (h1 h3) 𝕎 H, fun h3 => by
      by_contra h4
      exact (h₂' A _).1 (h2 h4) 𝕎 H h3⟩
  · exact (h₁' A _).2 fun 𝕎 H => (h 𝕎 H s hs).1 h1
  · exact (h₂' A _).2 fun 𝕎 H h2 => h1 ((h 𝕎 H s hs).2 h2)

/-- `PrAbs` is invariant under isomorphisms. -/
theorem PrAbs.equiv [IsZF V] {W : Type u} [L.Structure W] [IsZF W] [Countable V] [Countable W]
    (F : W ≃[L] V) {a : W} (h : PrAbs (F a)) : PrAbs a := by
  obtain ⟨R, hR, hR'⟩ := pr_up_abs.{u}
  exact (hR' ⟨W⟩ ![a]).1 ((hR.map_iff F.toElementaryEmbedding ![a]).1 ((hR' ⟨V⟩ _).2 h))

end Defs

variable {V : Type u} [L.Structure V]

section Codes

variable [IsZF V]

/-- No sequence satisfies a set that is not the code of a formula. -/
theorem pr_not_mem_Sat_of_ne {M c s : V} (h1 : ¬ ∃ i j, c = opair ∅ (opair i j))
    (h2 : ¬ ∃ i j, c = opair (succ ∅) (opair i j)) (h3 : ¬ ∃ a b, c = opair (succ (succ ∅)) (opair a b))
    (h4 : ¬ ∃ a, c = opair (succ (succ (succ ∅))) a) : s ∉ Sat M c := fun h => by
  rw [Sat, recT_eq, mem_sep] at h
  rcases h.2 with ⟨i, j, h, -⟩ | ⟨i, j, h, -⟩ | ⟨a, b, h, -⟩ | ⟨a, h, -⟩
  exacts [h1 ⟨i, j, h⟩, h2 ⟨i, j, h⟩, h3 ⟨a, b, h⟩, h4 ⟨a, h⟩]

/-- Absoluteness of a formula that does not begin with a quantifier follows from the absoluteness of its
parts, for an end embedding `e` and structures `M` and `N` such that `e(M) ⊆ N`. -/
theorem pr_sat_step {W : Type u} [L.Structure W] [IsZF W] (e : EndEmb V W) {M a s : V} {N : W}
    (hMN : e M ⊆ N) (hs : s ∈ FinSeq M) (h : ∀ b, b ∈ tc a → (s ∈ Sat M b ↔ e s ∈ Sat N (e b)))
    (ha : ¬ ∃ b, a = opair (succ (succ (succ ∅))) b) : s ∈ Sat M a ↔ e s ∈ Sat N (e a) := by
  have hs' : e s ∈ FinSeq N := FinSeq_mono hMN _ (by rw [← e.map_FinSeq]; exact e.mem_iff.2 hs)
  have n1 : (succ ∅ : W) = e (succ ∅) := by simp
  have n2 : (succ (succ ∅) : W) = e (succ (succ ∅)) := by simp
  have n3 : (succ (succ (succ ∅)) : W) = e (succ (succ (succ ∅))) := by simp
  have h0 : ∀ {t : V}, (∃ i j, e a = opair (e t) (opair i j)) → ∃ i j, a = opair t (opair i j) := by
    rintro t ⟨i, j, h1⟩
    obtain ⟨b, rfl, h2⟩ := e.eq_opair h1
    obtain ⟨i, j, rfl, -, -⟩ := e.opair_eq h2.symm
    exact ⟨i, j, rfl⟩
  by_cases h1 : ∃ i j, a = opair ∅ (opair i j)
  · obtain ⟨i, j, rfl⟩ := h1
    rw [e.map_opair, e.map_opair, e.map_empty, mem_Sat_eq hs, mem_Sat_eq hs', ← e.map_app, ← e.map_app,
      e.eq_iff]
  by_cases h2 : ∃ i j, a = opair (succ ∅) (opair i j)
  · obtain ⟨i, j, rfl⟩ := h2
    rw [e.map_opair, e.map_opair, ← n1, mem_Sat_mem hs, mem_Sat_mem hs', ← e.map_app, ← e.map_app,
      e.mem_iff]
  by_cases h3 : ∃ i j, a = opair (succ (succ ∅)) (opair i j)
  · obtain ⟨b, d, rfl⟩ := h3
    rw [e.map_opair, e.map_opair, ← n2, mem_Sat_imp hs, mem_Sat_imp hs', h b mem_tc_opair_left,
      h d mem_tc_opair_right]
  · refine iff_of_false (pr_not_mem_Sat_of_ne h1 h2 h3 ha) (pr_not_mem_Sat_of_ne (fun h4 => h1 ?_)
      (fun h4 => h2 ?_) (fun h4 => h3 ?_) fun ⟨b, h4⟩ => ha ?_)
    · rw [← e.map_empty] at h4; exact h0 h4
    · rw [n1] at h4; exact h0 h4
    · rw [n2] at h4; exact h0 h4
    · rw [n3] at h4
      obtain ⟨b, h5, -⟩ := e.eq_opair h4
      exact ⟨b, h5⟩

theorem pr_map_subset {W : Type u} [L.Structure W] [IsZF W] (e : EndEmb V W) :
    e (Vs (succ omega)) ⊆ Vs (succ (omega : W)) := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := e.mem_map.1 hx
  rw [← e.map_omega, ← e.map_succ]
  exact (e.mem_Vs_iff isOrd_omega.succ).2 hy

end Codes

variable [IsZFC V]

/-- A generic extension of a model with arbitrarily large cardinals with the strong embeddings of a Woodin
cardinal has arbitrarily large cardinals of this kind. -/
theorem PrStrong.ext (hW : PrStrong V) {ℙ : ForcingNotion V} (G : Generic ℙ) : PrStrong G.Ext := by
  intro α hα
  obtain ⟨α, rfl⟩ := G.exists_eq_chk_of_isOrd hα
  have hα := G.chkEmb.isOrd_iff.1 hα
  have hβ : IsOrd (α ∪ rk (opair ℙ.P ℙ.R)) := hα.union (isOrd_rk _)
  obtain ⟨δ, h1, hδ⟩ := hW _ hβ
  have hδO : IsOrd δ := hδ.1.1.1.1
  have h2 : opair ℙ.P ℙ.R ∈ Vs δ := (mem_Vs hδO).2
    ((isOrd_rk _).mem_of_subset_of_mem hδO (fun z hz => mem_union.2 (.inr hz)) h1)
  obtain ⟨hP, hR⟩ := (isTrans_Vs hδO).of_opair_mem h2
  exact ⟨G.chkEmb δ, G.chkEmb.mem_iff.2 (hα.mem_of_subset_of_mem hδO (fun z hz => mem_union.2 (.inl hz)) h1),
    G.hasStrongEmb_chk hδ hP hR⟩

variable [Countable V]

/-- The induction step: the absoluteness of a formula between the model and its generic extensions follows
from that of its parts, for the model and for its generic extensions. -/
theorem pr_abs_step (hW : PrStrong V) {a : V} (ha : a ∈ Vs (omega : V))
    (h1 : ∀ b, b ∈ tc a → PrAbs b)
    (h2 : ∀ b, b ∈ tc a → ∀ (𝕎 : ForcingNotion V) (H : Generic 𝕎), PrAbs (H.chkEmb b)) : PrAbs a := by
  intro 𝕎 H s hs
  by_cases h3 : ∃ b, a = opair (succ (succ (succ ∅))) b
  swap
  · exact pr_sat_step H.chkEmb (pr_map_subset _) hs (fun b hb => h1 b hb 𝕎 H s hs) h3
  obtain ⟨b, rfl⟩ := h3
  have hb : b ∈ tc (opair (succ (succ (succ ∅))) b) := mem_tc_opair
  have hF : ∀ {W : Type u} [L.Structure W] [IsZF W] (e : EndEmb V W),
      e s ∈ FinSeq (Vs (succ (omega : W))) := fun e =>
    FinSeq_mono (pr_map_subset e) _ (by rw [← e.map_FinSeq]; exact e.mem_iff.2 hs)
  have hn : ∀ {W : Type u} [L.Structure W] [IsZF W] (e : EndEmb V W),
      e (opair (succ (succ (succ ∅))) b) = opair (succ (succ (succ ∅))) (e b) := fun e => by simp
  constructor
  swap
  · intro h
    rw [hn, mem_Sat_all (hF _)] at h
    rw [mem_Sat_all hs]
    intro x hx
    have h3 := h (H.chkEmb x) (pr_map_subset _ _ (H.chkEmb.mem_iff.2 hx))
    rw [← H.chkEmb.map_snoc] at h3
    exact (h1 b hb 𝕎 H _ (snoc_mem_FinSeq hs hx)).2 h3
  · intro h
    rw [hn, mem_Sat_all (hF _)]
    by_contra hcon
    -- a condition that forces the failure
    have hQ : UP.{u} fun A (c : Fin 2 → A) => ∃ x, x ∈ Vs (succ (omega : A)) ∧
        snoc (c 0) x ∉ Sat (Vs (succ omega)) (c 1) := by prove_up
    obtain ⟨q, hq, h3⟩ := hQ.exists_forced H ![chk s, chk b] (by
      push Not at hcon
      exact hcon)
    -- the countable tower
    obtain ⟨δ, h4, hδ⟩ := hW (rk 𝕎.P) (isOrd_rk _)
    have hl : IsLim δ := hδ.1.1.1
    obtain ⟨p, hp⟩ := (towerQ δ hl).isPoset.1
    obtain ⟨J, -⟩ := exists_generic (towerQ δ hl) hp
    obtain ⟨k, E, hqk, hE⟩ := pr_exists_generic_tower hδ J ((mem_Vs hl.1).2 h4) (H.mem_P hq)
    obtain ⟨x, hx, h5⟩ := h3 k hqk
    change x ∈ Vs (succ (omega : k.Ext)) at hx
    change snoc (k.chkEmb s) x ∉ Sat _ (k.chkEmb b) at h5
    obtain ⟨𝕋, K, F, hF'⟩ := pr_exists_quotient E hE
    have h6 : snoc (k.chkEmb s) x ∈ FinSeq (Vs (succ (omega : k.Ext))) := snoc_mem_FinSeq (hF _) hx
    have h7 : K.chkEmb (snoc (k.chkEmb s) x) ∉ Sat (Vs (succ omega)) (K.chkEmb (k.chkEmb b)) := fun h7 =>
      h5 ((h2 b hb 𝕎 k 𝕋 K _ h6).2 h7)
    have h8 : snoc (J.chkEmb s) (E x) ∉ Sat (Vs (succ omega)) (J.chkEmb b) := fun h8 => h7 (by
      have hP : UP.{u} fun A (c : Fin 2 → A) => c 0 ∈ Sat (Vs (succ omega)) (c 1) := by prove_up
      refine (hP.map_iff F.toElementaryEmbedding ![K.chkEmb (snoc (k.chkEmb s) x),
        K.chkEmb (k.chkEmb b)]).1 ?_
      change F (K.chkEmb _) ∈ Sat _ (F (K.chkEmb _))
      rw [hF', hF', E.map_snoc, hE, hE]
      exact h8)
    -- the elementarity of the generic ultrapower
    have h9 : J.chkEmb s ∈ J.chkEmb (FinSeq (Vs (succ omega))) := J.chkEmb.mem_iff.2 hs
    rw [J.chkEmb.map_FinSeq] at h9
    have h10 := (pr_isElemSub_tower hδ J).2 (J.chkEmb (opair (succ (succ (succ ∅))) b))
      (by rw [← J.chkEmb.map_Vs_omega]; exact J.chkEmb.mem_iff.2 ha) _ h9
    rw [← J.chkEmb.map_Sat, J.chkEmb.mem_iff, hn, mem_Sat_all (hF _)] at h10
    exact h8 (h10.1 h _ (pr_map_subset E _ (E.mem_iff.2 hx)))

/-- **Projective absoluteness.** If there are arbitrarily large Woodin cardinals, then every internal formula
is absolute between the structures `V_{ω+1}` of `V[G]` and of the generic extensions of `V[G]`. -/
theorem pr_abs (hW : PrStrong V) (a : V) : a ∈ Vs (omega : V) →
    ∀ (ℙ : ForcingNotion V) (G : Generic ℙ), PrAbs (G.chkEmb a) := by
  have hD : DP fun c : Fin 1 → V => ∀ (ℙ : ForcingNotion V) (G : Generic ℙ), PrAbs (G.chkEmb (c 0)) := by
    obtain ⟨R, hR, hR'⟩ := pr_up_abs.{u}
    obtain ⟨S, hS, hS'⟩ := UP.pr_box hR
    exact (hS.dp ⟨V⟩).congr fun c => ((hS' ⟨V⟩ c).trans
      (forall₂_congr fun ℙ G => hR' ⟨G.Ext⟩ fun i => G.chkEmb (c i))).symm
  refine tc_induction (P := fun a => a ∈ Vs (omega : V) →
    ∀ (ℙ : ForcingNotion V) (G : Generic ℙ), PrAbs (G.chkEmb a)) (fun a ih ha ℙ G => ?_) a
    ((by prove_def : DP fun c : Fin 1 → V => c 0 ∈ Vs (omega : V)).imp hD)
  have ih' : ∀ b, b ∈ tc a → ∀ (ℙ : ForcingNotion V) (G : Generic ℙ), PrAbs (G.chkEmb b) := fun b hb =>
    ih b hb (tc_subset (isTrans_Vs isOrd_omega) (isTrans_Vs isOrd_omega a ha) b hb)
  have h0 : ∀ b, b ∈ tc (G.chkEmb a) → ∃ b', b' ∈ tc a ∧ b = G.chkEmb b' := fun b hb => by
    rw [← G.chkEmb.map_tc] at hb
    exact G.chkEmb.mem_map.1 hb
  refine pr_abs_step (hW.ext G) (by rw [← G.chkEmb.map_Vs_omega]; exact G.chkEmb.mem_iff.2 ha)
    (fun b hb => ?_) fun b hb 𝕎 H => ?_
  · obtain ⟨b, h1, rfl⟩ := h0 b hb
    exact ih' b h1 ℙ G
  · obtain ⟨b, h1, rfl⟩ := h0 b hb
    obtain ⟨ℙ', K, F, hF⟩ := pr_exists_iteration H
    refine PrAbs.equiv F ?_
    rw [hF]
    exact ih' b h1 ℙ' K

/-- **Projective absoluteness.** If there are arbitrarily large Woodin cardinals and `V[G] ⊆ V[H]` are generic
extensions of `V`, then the set `V_{ω+1}` of `V[G]` is an elementary submodel of that of `V[H]`. -/
theorem pr_isElemSub_of_strong (hW : PrStrong V) {ℙ 𝕎 : ForcingNotion V} (G : Generic ℙ) (H : Generic 𝕎)
    (E : EndEmb G.Ext H.Ext) (hE : ∀ x, E (G.chkEmb x) = H.chkEmb x) :
    IsElemSub (E (Vs (succ omega))) (Vs (succ omega)) := by
  refine ⟨pr_map_subset E, fun c hc s hs => ?_⟩
  rw [← H.chkEmb.map_Vs_omega] at hc
  obtain ⟨c, hc', rfl⟩ := H.chkEmb.mem_map.1 hc
  rw [← E.map_FinSeq] at hs
  obtain ⟨s, hs', rfl⟩ := E.mem_map.1 hs
  obtain ⟨𝕋, K, F, hF⟩ := pr_exists_quotient E hE
  rw [← hE, ← E.map_Sat, E.mem_iff, pr_abs hW c hc' ℙ G 𝕋 K s hs']
  have hP : UP.{u} fun A (c : Fin 2 → A) => c 0 ∈ Sat (Vs (succ omega)) (c 1) := by prove_up
  refine (hP.map_iff F.toElementaryEmbedding ![K.chkEmb s, K.chkEmb (G.chkEmb c)]).symm.trans ?_
  change F (K.chkEmb _) ∈ Sat _ (F (K.chkEmb _)) ↔ _
  rw [hF, hF]

end Woodin2019
