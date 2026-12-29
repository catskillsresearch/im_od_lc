module
public import ImOdLc.Poveda.Pullback

/-!
# The factor map on representatives

Claim 2.17.2 of Poveda (2026) for the two-level poset: the map `k_G(r) = r(𝒳)` carries the
relations of the induced ultrapower to those of `V`. Surjectivity is isolated as a property
of the environment and verified for the full tower.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Poveda

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

open Bridge Rep Name

namespace Env
variable {k : Kind} {δ : Cardinal.{u}} (N : Env k δ) {U : ZFSet.{u}}

abbrev Lo (N : Env k δ) : Poset.{u} := (lowStr N.hδ k).poset
abbrev proj (p : N.Kp.C) : N.Lo.C := N.upPair.Pi p

theorem lv (p : N.Kp.C) : Str.val (A := lowStr N.hδ k) (N.proj p) = N.val' p ∩ V (top δ.ord) := Str.val_mk' _

theorem projection : Proj N.Lo N.Kp N.proj :=
  ⟨N.upPair.Pi_mono, fun h => let ⟨d, m, e⟩ := N.upPair.projection h
    ⟨d, m, Str.le_iff.2 (e ▸ EndExt.refl _ _)⟩⟩

/-- `G` read in the lower poset, seen from above. -/
theorem lowG_iff (b : (tower k δ.ord).C) (p : N.Kp.C) : lowG N.hδ k (Cond.get b) (N.proj p) ↔ N.g b p := by
  have hd : Cond.get b ∈ V (top δ.ord) := V_mono (lt_top _).le (tcond b).1
  have es : (N.val' p ∩ V (top δ.ord)) ∩ supp (Cond.get b) = N.val' p ∩ supp (Cond.get b) :=
    inter_inter_of_sub (supp_V hd)
  unfold lowG g InG Cap
  have := N.lv p
  erw [this]
  rw [es, ZFSet.mem_inter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hd⟩, h.2⟩⟩

abbrev kv (r : Rep k δ.ord U) (p : N.Kp.C) : ZFSet.{u} := r.ap (N.val' p)

theorem ap_stab {r : Rep k δ.ord U} {p q} (h : N.g r.dom p) (m : N.Kp.le q p) : N.kv r q = N.kv r p := by
  show r.ap _ = r.ap _; rw [← r.deter (N.val' q), ← r.deter (N.val' p)]
  exact congrArg r.ap (N.upCov.inter_stays m h.1 (tcond r.dom).1)

theorem g_up {c b : (tower k δ.ord).C} {p} (h : N.g c p) (hb : Cond.get b ∈ N.val' p)
    (l : (tower k δ.ord).le c b) : N.g b p := N.upCov.claim_2_15_2_up h hb (tcond b) l

theorem cap_stab {c p q} (h : N.g c p) : N.Kp.le q p → N.val' q ∩ supp (Cond.get c) ∈ Cond.get c :=
  fun m => (N.g_open c _ _ h m).2.2



theorem pt_le {c d : (tower k δ.ord).C} (l : (tower k δ.ord).le c d) (x : ZFSet.{u}) :
    x ∩ supp (Cond.get c) ∩ supp (Cond.get d) = x ∩ supp (Cond.get d) := inter_inter_of_sub (le_supp l)

theorem ap_below {c} (r : Rep k δ.ord U) (l : (tower k δ.ord).le c r.dom) (x : ZFSet.{u}) :
    r.ap (x ∩ supp (Cond.get c)) = r.ap x := by
  rw [← r.deter, pt_le l, r.deter]

/-- Clean transfer of a unary atomic relation (Claim 2.17.2). -/
abbrev cU (r : Rep k δ.ord U) (Q : ZFSet.{u} → Prop) : (tower k δ.ord).C → Prop :=
  fun c => (tower k δ.ord).le c r.dom ∧ ∀ z ∈ Cond.get c, Q (r.ap z)

abbrev cB (r s : Rep k δ.ord U) (R : ZFSet.{u} → ZFSet.{u} → Prop) : (tower k δ.ord).C → Prop :=
  fun c => (tower k δ.ord).le c r.dom ∧ (tower k δ.ord).le c s.dom ∧ ∀ z ∈ Cond.get c, R (r.ap z) (s.ap z)

theorem oU (r : Rep k δ.ord U) (Q : ZFSet.{u} → Prop) : (tower k δ.ord).IsOpen (cU r Q) :=
  fun _ _ a m => ⟨(tower k δ.ord).trans m a.1, (r.det Q).persist (le_supp a.1) m a.2⟩

theorem oB (r s : Rep k δ.ord U) (R : ZFSet.{u} → ZFSet.{u} → Prop) : (tower k δ.ord).IsOpen (cB r s R) :=
  fun _ _ a m => ⟨(tower k δ.ord).trans m a.1, (tower k δ.ord).trans m a.2.1,
    (det2 r s R a.1 a.2.1).persist incl_refl m a.2.2⟩

theorem kU {r : Rep k δ.ord U} {Q} {p} {w : N.Kp.Val} (hw : Reg w) (h : N.br.L (cU r Q) p)
    (f : ∀ q, N.Kp.le q p → (∃ c, (tower k δ.ord).le c r.dom ∧ N.g c q) → Q (N.kv r q) → w q) : w p :=
  N.L_gelim hw h fun q m c g a => f q m ⟨c, a.1, g⟩ (by have := a.2 _ g.2.2; rwa [ap_below r a.1] at this)

theorem kB {r s : Rep k δ.ord U} {R} {p} {w : N.Kp.Val} (hw : Reg w) (h : N.br.L (cB r s R) p)
    (f : ∀ q, N.Kp.le q p → (∃ c, (tower k δ.ord).le c r.dom ∧ (tower k δ.ord).le c s.dom ∧ N.g c q) →
      R (N.kv r q) (N.kv s q) → w q) : w p :=
  N.L_gelim hw h fun q m c g a => f q m ⟨c, a.1, a.2.1, g⟩ (by
    have := a.2.2 _ g.2.2; rwa [ap_below r a.1, ap_below s a.2.1] at this)

end Env

end

end ImOdLc.Poveda
