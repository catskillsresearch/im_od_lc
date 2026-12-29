module
public import ImOdLc.Poveda.Factor

/-!
# Canonical conditions for atomic relations

For two representatives `r, s` and a relation `R`, the canonical condition is the part of the
meet of their domains on which `R` holds. If the substructure contains this condition and the
corresponding club function (`Env.Ready`), and the relation holds between the images under
`k_G`, then `G` forces the relation (Claim 2.17.2 of Poveda (2026)). Operations realizing
`Env.Ready` are not built here.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Poveda

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

open Rep

/-- An atomic relation between representatives. -/
structure Atm (k : Kind) (δ : Cardinal.{u}) (U : ZFSet.{u}) where
  r : Rep k δ.ord U
  s : Rep k δ.ord U
  R : ZFSet.{u} → ZFSet.{u} → Prop

namespace Atm
variable {k : Kind} {δ : Cardinal.{u}} {U : ZFSet.{u}} (A : Atm k δ U)

abbrev S : ZFSet.{u} := supp A.r.D ∪ supp A.s.D

/-- The canonical condition. -/
abbrev can : ZFSet.{u} := res (meet k A.r.D A.s.D) fun z => A.R (A.r.ap z) (A.s.ap z)

/-- Its clean property. -/
abbrev cl : (tower k δ.ord).C → Prop := Env.cB A.r A.s A.R

theorem can_sub : A.can ⊆ ZFSet.powerset A.S := fun _ m => ZFSet.sep_subset (ZFSet.sep_subset m)

theorem can_cond (hδ : IsStronglyInaccessible δ) (h : StationaryIn A.S A.can) :
    ∃ c : (tower k δ.ord).C, Cond.get c = A.can ∧ A.cl c := by
  obtain ⟨x, hx⟩ := nonempty_of_supp (tcond A.r.dom).2.1.1
  obtain ⟨st, e⟩ := h.stat ⟨x, ZFSet.mem_union.2 (Or.inl hx)⟩
  have cm : Cond k δ.ord A.can := ⟨V_subset_of_mem A.can_sub (limit_powerset_mem hδ.isLimitOrd
    (union_V (union_mem_V (tcond A.r.dom).1) (union_mem_V (tcond A.s.dom).1))), st,
    fun z hz => (mem_meet.1 (ZFSet.sep_subset hz)).2.1⟩
  obtain ⟨c, hc⟩ := exists_C cm
  have e' : supp (Cond.get c) = A.S := by rw [hc]; exact e
  refine ⟨c, hc, ?_, ?_, fun z hz => (ZFSet.mem_sep.1 (show z ∈ A.can from hc ▸ hz)).2⟩
  · exact ⟨fun y m => e' ▸ ZFSet.mem_union.2 (Or.inl m), fun z hz => (mem_meet.1 (ZFSet.sep_subset (show z ∈ A.can from hc ▸ hz))).2.2.1⟩
  · exact ⟨fun y m => e' ▸ ZFSet.mem_union.2 (Or.inr m), fun z hz => (mem_meet.1 (ZFSet.sep_subset (show z ∈ A.can from hc ▸ hz))).2.2.2⟩

theorem S_V : A.S ∈ V δ.ord := union_V (union_mem_V (tcond A.r.dom).1) (union_mem_V (tcond A.s.dom).1)

def avOp (l : List ZFSet.{u}) : ZFSet.{u} := into A.S (avoid A.S A.can l)

end Atm

namespace Env
variable {k : Kind} {δ : Cardinal.{u}} {U : ZFSet.{u}} (N : Env k δ)

/-- The substructure is equipped for the atom `A` at `p`. -/
structure Ready (A : Atm k δ U) (p : N.Kp.C) : Prop where
  can : Cond k δ.ord A.can → A.can ∈ N.val' p
  av : ∀ l, (∀ y ∈ l, y ∈ N.val' p) → A.avOp l ∈ N.val' p

/-- Backward direction of Claim 2.17.2 for one atom. -/
theorem intro_atm {A : Atm k δ U} {p} (rd : N.Ready A p)
    (hr : N.g A.r.dom p) (hs : N.g A.s.dom p) (hR : A.R (N.kv A.r p) (N.kv A.s p)) : N.br.L A.cl p := by
  let z := N.val' p ∩ A.S
  have sl : supp A.r.D ⊆ A.S := fun _ m => ZFSet.mem_union.2 (Or.inl m)
  have sr : supp A.s.D ⊆ A.S := fun _ m => ZFSet.mem_union.2 (Or.inr m)
  have hz : z ∈ A.can := by
    refine ZFSet.mem_sep.2 ⟨mem_meet.2 ⟨fun _ m => (ZFSet.mem_inter.1 m).2, N.upCov.model_ok (Str.isMod p), ?_, ?_⟩, ?_⟩
    · rw [inter_inter_of_sub sl]; exact hr.2.2
    · rw [inter_inter_of_sub sr]; exact hs.2.2
    · show A.R (A.r.ap (N.val' p ∩ A.S)) (A.s.ap (N.val' p ∩ A.S))
      rwa [A.r.deter.up sl, A.s.deter.up sr]
  have hst : StationaryIn A.S A.can := by
    by_contra n
    obtain ⟨g1, g2⟩ := avoid_spec A.can_sub n
    refine g2 ⟨z, hz, fun l hl => ?_⟩
    have m1 := g1 l fun y m => (ZFSet.mem_inter.1 (hl y m)).2
    have := rd.av l fun y m => (ZFSet.mem_inter.1 (hl y m)).1
    rw [Atm.avOp, into_eq m1] at this
    exact ZFSet.mem_inter.2 ⟨this, m1⟩
  obtain ⟨c, hc, cc⟩ := A.can_cond N.hδ hst
  obtain ⟨x, hx⟩ := nonempty_of_supp (tcond A.r.dom).2.1.1
  obtain ⟨_, e⟩ := hst.stat ⟨x, ZFSet.mem_union.2 (Or.inl hx)⟩
  have cd : Cond k δ.ord A.can := hc ▸ tcond c
  refine N.L_g (v := A.cl) (b := c) ⟨?_, ?_⟩ cc
  · rw [hc]; exact rd.can cd
  · rw [hc]; refine ⟨cd, ?_⟩; unfold Cap supp; rw [e]; exact hz

end Env

end

end ImOdLc.Poveda
