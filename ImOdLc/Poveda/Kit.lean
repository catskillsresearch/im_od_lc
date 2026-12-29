module
public import ImOdLc.Poveda.TwoLevel

/-!
# The induced filter and the decision kit

Concrete realization of the transfer of values: the filter `G` of Lemma 2.15 of Poveda
(2026) inside the poset of models, the pullback of values of the lower poset along the
projection of Lemma 2.6, and the operations putting into every submodel the predense sets that
decide the gates it can name.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Poveda

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

open Bridge Rep

/-- The set of tower conditions having a property. -/
def cset (k : Kind) (δ : Ordinal.{u}) (D : (tower k δ).C → Prop) : ZFSet.{u} :=
  ZFSet.range fun c : {c : (tower k δ).C // D c} => Cond.get c.1

theorem exists_C {k : Kind} {δ : Ordinal.{u}} {b : ZFSet.{u}} (h : Cond k δ b) : ∃ c : (tower k δ).C, Cond.get c = b := ⟨_, Cond.get_mk' h⟩

theorem mem_cset {k : Kind} {δ : Ordinal.{u}} {D : (tower k δ).C → Prop} {b : ZFSet.{u}} :
    b ∈ cset k δ D ↔ ∃ c, D c ∧ Cond.get c = b := by simp [cset]

theorem predense_cset {k : Kind} {δ : Ordinal.{u}} {D : (tower k δ).C → Prop}
    (h : (tower k δ).Dense D) : Predense k δ (cset k δ D) := by
  refine ⟨fun b m => ?_, fun b cb => ?_⟩
  · obtain ⟨c, _, rfl⟩ := mem_cset.1 m; exact tcond c
  · obtain ⟨c, l, d⟩ := h (Cond.mk' cb)
    rw [tle, Cond.get_mk'] at l
    exact ⟨_, mem_cset.2 ⟨c, d, rfl⟩, _, tcond c, l, Le.refl _⟩

/-- An injective coding of a small type by ordinals below `(mk I).ord`. -/
def ocode (I : Type u) (i : I) : ZFSet.{u} :=
  let e : I ≃ (#I).ord.ToType := (Cardinal.eq.1 (by rw [Cardinal.mk_toType, Cardinal.card_ord])).some
  (Ordinal.ToType.mk.symm (e i)).1.toZFSet

theorem ocode_lt {I : Type u} (i : I) : (ocode I i).rank < (#I).ord := by
  unfold ocode; dsimp only; rw [Ordinal.rank_toZFSet]; exact (Ordinal.ToType.mk.symm _).2

theorem ocode_inj (I : Type u) : Function.Injective (ocode I) := by
  intro i j h; unfold ocode at h; dsimp only at h
  exact Equiv.injective _ ((Ordinal.ToType.mk.symm).injective (Subtype.ext (Ordinal.toZFSet_injective h)))

theorem mem_V_of_code {I : Type u} {γ : Ordinal.{u}} (h : (#I).ord ≤ γ) (i : I) : ocode I i ∈ V γ :=
  mem_V_iff.2 ((ocode_lt i).trans_le h)

/-- Decoding, with a default. -/
def odec {I : Type u} (d : I) (x : ZFSet.{u}) : I := @Function.invFun _ _ ⟨d⟩ (ocode I) x

theorem odec_code {I : Type u} (d i : I) : odec d (ocode I i) = i :=
  @Function.leftInverse_invFun _ _ ⟨d⟩ _ (ocode_inj I) i

namespace Env
variable {k : Kind} {δ : Cardinal.{u}} (N : Env k δ)

abbrev val' (p : N.Kp.C) : ZFSet.{u} := Str.val (A := N.K0) p

abbrev g (b : (tower k δ.ord).C) (p : N.Kp.C) : Prop := InG k N.K0 (Cond.get b) p

theorem g_open (b : (tower k δ.ord).C) : N.Kp.IsOpen (N.g b) := N.upCov.inG_open _

theorem g_reg {b} {p} (h : N.g b p) : reg (N.g b) p := fun q m => ⟨q, N.Kp.refl q, N.g_open b _ _ h m⟩

theorem g_elim {b} {p} {w : N.Kp.Val} (hw : Reg w) (h : reg (N.g b) p)
    (f : ∀ q, N.Kp.le q p → N.g b q → w q) : w p :=
  hw.dense fun q m => let ⟨r, n, x⟩ := h q m; ⟨r, n, f r (N.Kp.trans n m) x⟩

theorem dirG {a : N.Kp.C} {p q : ZFSet.{u}}
    (hp : InG k N.K0 p a) (hq : InG k N.K0 q a) :
    InG k N.K0 (meet k p q) a ∧ Le (meet k p q) p ∧ Le (meet k p q) q := by
  have hΘ := N.hΘ
  refine N.upCov.claim_2_15_2_dir (fun X hX b bX d dX cb cd l hl hg => ?_)
    (fun X hX b bX d dX cm => up_aux hX 2 [b, d] (by simp [bX, dX]) rfl (low_top hΘ cm.1)) hp hq
  have m := hg l fun y h => (hl y h).2
  exact up_aux hX 3 (b :: d :: l) (by simp [bX, dX]; exact fun y h => (hl y h).1) (into_eq m)
    (low_top hΘ (V_transitive (union_V (union_mem_V cb.1) (union_mem_V cd.1)) m))

/-- The bridge given by the filter `G` of Lemma 2.15. -/
abbrev br : Bridge (tower k δ.ord) N.Kp where
  G b := reg (N.g b)
  rG _ := reg_reg _
  dir {b c p} h h' q m := by
    obtain ⟨r, n, x⟩ := h q m
    obtain ⟨s, o, y⟩ := h' r (N.Kp.trans n m)
    obtain ⟨z, z1, z2⟩ := N.dirG (N.g_open b _ _ x o) y
    have cz : Cond k δ.ord (meet k (Cond.get b) (Cond.get c)) := z.2.1
    obtain ⟨d, e⟩ := exists_C cz
    exact ⟨s, N.Kp.trans o n, d, N.g_reg (by unfold g; rwa [e]), tle.2 (e ▸ z1), tle.2 (e ▸ z2)⟩

theorem L_g {v : (tower k δ.ord).Val} {p} {b} (h : N.g b p) (x : v b) : N.br.L v p := L_mk (N.g_reg h) x

theorem L_gelim {v : (tower k δ.ord).Val} {p} {w : N.Kp.Val} (hw : Reg w) (h : N.br.L v p)
    (f : ∀ q, N.Kp.le q p → ∀ b, N.g b q → v b → w q) : w p :=
  L_elim hw h fun _ m b gb x => N.g_elim hw gb fun r n y => f r (N.Kp.trans n m) b y x

/-- Pointwise value at an available point: `G` meets this. -/
theorem capture {A : ZFSet.{u}} (hA : Predense k δ.ord A) {p} (h : A ∈ N.val' p) {w : N.Kp.Val}
    (hw : Reg w) (f : ∀ q, N.Kp.le q p → ∀ b, Cond.get b ∈ A → N.g b q → w q) : w p :=
  hw.dense fun q m => by
    obtain ⟨r, n, b, x, y, z⟩ := N.upCov.capturing hA (N.upCov.mem_stays m h)
    obtain ⟨d, rfl⟩ := exists_C (hA.1 b y)
    exact ⟨r, n, f r (N.Kp.trans n m) d y ⟨x, hA.1 _ y, z⟩⟩

end Env

/-! ## The kit -/

/-- Keys of gates: a tag and a list of indices. -/
abbrev Key (I : Type u) := ULift.{u} ℕ × List I

def kcode {I : Type u} (q : Key I) : List ZFSet.{u} := q.2.map (ocode I)
def kdec {I : Type u} (d : I) (t : ℕ) (l : List ZFSet.{u}) : Key I := (⟨t⟩, l.map (odec d))

theorem kdec_code {I : Type u} (d : I) (q : Key I) : kdec d q.1.down (kcode q) = q := by
  simp [kdec, kcode, Function.comp_def, odec_code]

namespace Gates
variable {T : Poset.{u}} {I : Type u} (Γ : Gates T (Key I) I)

/-- Conditions deciding `q`. -/
def decides (q : Key I) (b : T.C) : Prop := (∃ i, Γ.cln q i b) ∨ neg (Γ.val q) b

theorem decides_dense (S : Γ.Sound) (q : Key I) : T.Dense (Γ.decides q) := fun b => by
  rcases decide_dense _ (S.rval q) b with ⟨c, l, h | h⟩
  · obtain ⟨d, m, i, x, y⟩ := Reg.exists_of_ex ((S.eq q c).1 h)
    obtain ⟨e, n, z⟩ := x d (T.refl d)
    exact ⟨e, T.trans n (T.trans m l), Or.inl ⟨i, z, (S.rlits q i).mono y n⟩⟩
  · exact ⟨c, l, Or.inr h⟩

def sel (d : I) (q : Key I) (b : T.C) : I := if h : ∃ i, Γ.cln q i b then h.choose else d

/-- Dependencies mention no new indices. -/
def Scoped : Prop := ∀ q i, ∀ j ∈ (Γ.lhs q i).2.2 ++ (Γ.rhs q i).2.2, j ∈ q.2 ∨ j = i

end Gates

/-- A chosen condition with underlying set `b`. -/
def ofC {k : Kind} {δ : Ordinal.{u}} (c0 : (tower k δ).C) (b : ZFSet.{u}) : (tower k δ).C :=
  @Classical.epsilon _ ⟨c0⟩ fun c => Cond.get c = b

theorem tC_ext {k : Kind} {δ : Ordinal.{u}} {c d : (tower k δ).C} (h : Cond.get c = Cond.get d) : c = d :=
  Subtype.ext ((equivShrink _).symm.injective (Subtype.ext h))

theorem ofC_get {k : Kind} {δ : Ordinal.{u}} (c0 c : (tower k δ).C) : ofC c0 (Cond.get c) = c :=
  tC_ext (@Classical.epsilon_spec _ (fun d => Cond.get d = Cond.get c) ⟨c, rfl⟩)

section
variable {k : Kind} {δ : Cardinal.{u}} {I : Type u} (Γ : Gates (tower k δ.ord) (Key I) I) (i0 : I)
  (c0 : (tower k δ.ord).C)

/-- For tag `t`, operation `2t` gives the deciding set and `2t+1` selects the witness. -/
def kitOps : Ops.{u} := fun n l =>
  if n % 2 = 0 then cset k δ.ord (Γ.decides (kdec i0 (n / 2) l))
  else match l with
    | [] => ∅
    | b :: l => ocode I (Γ.sel i0 (kdec i0 (n / 2) l) (ofC c0 b))

theorem cset_mem_W {k : Kind} {δ : Cardinal.{u}} (D : (tower k δ.ord).C → Prop) : cset k δ.ord D ∈ W δ :=
  mem_W fun _ m => let ⟨c, _, e⟩ := mem_cset.1 m; e ▸ (tcond c).1

namespace Env
variable (N : Env k δ)

abbrev pres (i : I) (p : N.Kp.C) : Prop := ocode I i ∈ N.val' p
abbrev avail (q : Key I) (p : N.Kp.C) : Prop := ∀ i ∈ q.2, N.pres i p

theorem up_st {x : ZFSet.{u}} {p q : N.Kp.C} (m : N.Kp.le q p) (h : x ∈ N.val' p) : x ∈ N.val' q :=
  N.upCov.mem_stays m h

theorem kargs {q : Key I} {p : N.Kp.C} (h : N.avail q p) : ∀ y ∈ kcode q, y ∈ N.val' p := by
  intro y m
  obtain ⟨i, mi, rfl⟩ := List.mem_map.1 m; exact h i mi

variable {Γ}

/-- The kit supports the gates. `hc` embeds the kit into the operations of `N`. -/
theorem ksupp (S : Γ.Sound) (sc : Γ.Scoped) (hγ : (#I).ord ≤ N.Θ)
    (hc : ∀ n l, N.c (2 * n) l = kitOps Γ i0 c0 n l) : Γ.Supp N.br N.pres N.avail := by
  have go : ∀ {q : Key I} {p : N.Kp.C} {w : N.Kp.Val}, N.avail q p → Reg w →
      (∀ r, N.Kp.le r p → ∀ b, Γ.decides q b → N.g b r → w r) → w p := fun {q p w} a hw f => by
    refine N.capture (predense_cset (Γ.decides_dense S q))
      (up_c (Str.isMod p) (2 * (2 * q.1.down)) (kcode q) (N.kargs a) ?_
        (W_top N.hΘ (cset_mem_W _))) hw fun r m b mb gb => ?_
    · rw [hc]; simp [kitOps, kdec_code]
    · obtain ⟨c, d, e⟩ := mem_cset.1 mb
      exact f r m b (tC_ext e ▸ d) gb
  have dep : ∀ {q : Key I} {i j p}, N.avail q p → N.pres i p →
      j ∈ (Γ.lhs q i).2.2 ++ (Γ.rhs q i).2.2 → N.pres j p := fun a h mj =>
    (sc _ _ _ mj).elim (a _) fun e => e ▸ h
  refine ⟨fun _ _ _ a m i mi => N.up_st m (a i mi), fun _ _ _ a m => N.up_st m a, fun a h j mj => dep a h (List.mem_append_left _ mj),
    fun a h j mj => dep a h (List.mem_append_right _ mj), fun {q p} a => ?_, fun {q p} a => ?_⟩
  · refine go a (reg_reg _) fun r _ b d gb => d.elim (fun ⟨i, x⟩ => ?_) fun x =>
      disj_right (reg_reg _) (N.L_g gb x)
    exact disj_left (reg_reg _) (N.L_g gb (S.cln_val (pt_mk (S.oat q i) x.1) x.2))
  · intro p' m' hv
    refine go (fun i mi => N.up_st m' (a i mi)) (reg_reg _) fun r m b d gb => ?_
    rcases d with x | x
    · have xs : Γ.cln q (Γ.sel i0 q b) b := by
        unfold Gates.sel; rw [dite_eq_left x]; exact x.choose_spec
      refine fun s o => ⟨s, N.Kp.refl s, Γ.sel i0 q b, N.up_st o ?_, (reg_reg _).mono (N.L_g (v := Γ.cln q _) gb xs) o⟩
      refine up_c (Str.isMod r) (2 * (2 * q.1.down + 1)) (Cond.get b :: kcode q) ?_ ?_
        (V_mono (hγ.trans (lt_top _).le) (mem_V_of_code le_rfl _))
      · intro y my
        rcases List.mem_cons.1 my with rfl | my
        exacts [gb.1, N.up_st (N.Kp.trans m m') (N.kargs a y my)]
      · rw [hc]; simp [kitOps, kdec_code, ofC_get, show (2 * q.1.down + 1) / 2 = q.1.down by omega]
    · exact (L_absurd (v := Γ.val q) (S.rval q) ((reg_reg _).mono hv m) (N.L_g gb x)).elim

end Env
end

end

end ImOdLc.Poveda
