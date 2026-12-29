module
public import ImOdLc.Berkeley.Statements

/-!
# Clubs and the countable tower
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Berkeley

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

open Poveda (holds Det holds_iff holds_intro part_split select not_both_parts le_supp tcond tle union_V)

theorem ctb_of_ok {z : ZFSet.{u}} (h : Kind.countable.ok z) : (z : Set ZFSet.{u}).Countable := by
  have h' : SizeLt ℵ₁ (z : Set ZFSet.{u}) := sizeLt_coe.2 h
  have : #↥(z : Set ZFSet.{u}) < ℵ₁ := by simpa [SizeLt] using h'
  exact Cardinal.le_aleph0_iff_set_countable.1 (Cardinal.lt_aleph_one_iff.1 this)

theorem ok_of_ctb {z : ZFSet.{u}} (h : (z : Set ZFSet.{u}).Countable) : Kind.countable.ok z := by
  refine sizeLt_coe.1 ?_
  have : #↥(z : Set ZFSet.{u}) < ℵ₁ := Cardinal.lt_aleph_one_iff.2 (Cardinal.le_aleph0_iff_set_countable.2 h)
  simpa [SizeLt] using this

/-- The `n`-th output of an algebra, or `d`. -/
def Alg.nth (A : Alg.{u}) (d : ZFSet.{u}) (n : ℕ) (l : List ZFSet.{u}) : ZFSet.{u} :=
  if h : (A.out l).Nonempty then (A.ctb l).exists_eq_range h |>.choose n else d

theorem Alg.mem_nth (A : Alg.{u}) {l : List ZFSet.{u}} {y : ZFSet.{u}} (hy : y ∈ A.out l) (d : ZFSet.{u}) :
    ∃ n, A.nth d n l = y := by
  have h : (A.out l).Nonempty := ⟨y, hy⟩
  obtain ⟨n, hn⟩ : y ∈ Set.range ((A.ctb l).exists_eq_range h).choose := by
    rw [← ((A.ctb l).exists_eq_range h).choose_spec]; exact hy
  exact ⟨n, by rw [Alg.nth, dite_eq_left h]; exact hn⟩

/-- Every point set that is stationary on `Y ⊇ X` and consists of countable sets meets a
club on `X`. -/
theorem Club.meets {X Y a : ZFSet.{u}} {P : ZFSet.{u} → Prop} (hc : Club X P) (hXY : X ⊆ Y)
    (hY : ∃ d, d ∈ Y) (st : StationaryIn Y a) (ok : ∀ z ∈ a, Kind.countable.ok z) :
    ∃ z ∈ a, P (z ∩ X) := by
  obtain ⟨A, hA⟩ := hc
  obtain ⟨d, hd⟩ := hY
  obtain ⟨z, hz, _, cl⟩ := st.exists_closed hd (fun n => clamp Y d (A.nth d n))
    fun _ _ _ => clamp_mem hd _ _
  have sub : z ⊆ Y := ZFSet.mem_powerset.1 (st.1 hz)
  refine ⟨z, hz, hA _ ⟨fun _ m => (ZFSet.mem_inter.1 m).2,
    (ctb_of_ok (ok z hz)).mono fun _ m => (ZFSet.mem_inter.1 m).1⟩ fun l hl y hy hyX => ?_⟩
  obtain ⟨n, e⟩ := A.mem_nth hy d
  have := cl n l fun x hx => (ZFSet.mem_inter.1 (hl x hx)).1
  rw [clamp_eq (f := A.nth d n) (by rw [e]; exact hXY hyX), e] at this
  exact ZFSet.mem_inter.2 ⟨this, hyX⟩

/-- A nonstationary set of countable subsets of `Y` is avoided by a club. -/
theorem club_avoid {Y a : ZFSet.{u}} (hs : a ⊆ ZFSet.powerset Y) (h : ¬ StationaryIn Y a) :
    Club Y fun z => z ∉ a := by
  obtain ⟨op, av⟩ := Poveda.avoid_spec hs h
  exact ⟨⟨fun l => {Poveda.avoid Y a l}, fun _ => Set.countable_singleton _⟩, fun z hz c m =>
    av ⟨z, m, fun l hl => c l hl _ rfl (op l fun x hx => hz.1 (hl x hx))⟩⟩

/-- The countable subsets of `Y` whose trace on `⋃ a` lies in `a`. -/
def liftC (a Y : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => Kind.countable.ok z ∧ z ∩ supp a ∈ a) (ZFSet.powerset Y)

theorem mem_liftC {a Y z : ZFSet.{u}} :
    z ∈ liftC a Y ↔ z ⊆ Y ∧ Kind.countable.ok z ∧ z ∩ supp a ∈ a := by
  rw [liftC, ZFSet.mem_sep, ZFSet.mem_powerset]

theorem liftC_stat {a Y : ZFSet.{u}} (st : Stationary a) (ok : ∀ z ∈ a, Kind.countable.ok z)
    (hY : supp a ⊆ Y) : StationaryIn Y (liftC a Y) := by
  refine ⟨ZFSet.sep_subset, fun f hf => ?_⟩
  let F : Ops.{u} := fun _ => f
  obtain ⟨z, hz, tr⟩ := st.lift F
  have zs : (z : Set ZFSet.{u}) ⊆ Y := fun _ m => hY (subset_supp hz m)
  have cl : Cl F (reify Y (hull F z)) := fun n l hl => by
    have hl' : ∀ x ∈ l, x ∈ Y ∧ x ∈ hull F z := fun x hx => mem_reify.1 (hl x hx)
    exact mem_reify.2 ⟨hf l fun x hx => (hl' x hx).1, cl_hull F z n l fun x hx => (hl' x hx).2⟩
  have e : reify Y (hull F z) ∩ supp a = z := ZFSet.ext fun x => by
    rw [ZFSet.mem_inter, mem_reify]
    exact ⟨fun ⟨⟨_, k⟩, s⟩ => tr x k s, fun m => ⟨⟨zs m, sub_hull F _ m⟩, subset_supp hz m⟩⟩
  exact ⟨_, mem_liftC.2 ⟨ZFSet.sep_subset, Kind.ok_hull (ok z hz) F, (e.symm ▸ hz : reify Y (hull F z) ∩ supp a ∈ a)⟩, cl 0⟩

section
variable {κ : Cardinal.{u}}

/-- Extend a condition so that its support includes `X`. -/
theorem widen (hκ : IsStronglyInaccessible κ) (c : (Q κ).C) {X : ZFSet.{u}}
    (hX : X ∈ (V κ.ord : ZFSet.{u})) :
    ∃ d, (Q κ).le d c ∧ X ⊆ supp (Cond.get d) := by
  obtain ⟨v, st, ok⟩ := tcond c
  let Y := supp (Cond.get c) ∪ X
  have l : supp (Cond.get c) ⊆ Y := GFn.sub_l _ _
  obtain ⟨x, hx⟩ := nonempty_of_supp st.1
  obtain ⟨st', e⟩ := (liftC_stat st ok l).stat ⟨x, l hx⟩
  have cd : Cond .countable κ.ord (liftC (Cond.get c) Y) :=
    ⟨V_subset_of_mem ZFSet.sep_subset (limit_powerset_mem hκ.isLimitOrd (union_V (union_mem_V v) hX)),
      st', fun z hz => (mem_liftC.1 hz).2.1⟩
  refine ⟨Cond.mk' cd, ?_, ?_⟩
  · rw [tle, Cond.get_mk']
    exact ⟨fun _ m => by show _ ∈ ZFSet.sUnion _; rw [e]; exact l m, fun z hz => (mem_liftC.1 hz).2.2⟩
  · rw [Cond.get_mk']; intro _ m; show _ ∈ ZFSet.sUnion _; rw [e]; exact GFn.sub_r _ _ m

theorem det_on (X : ZFSet.{u}) (P : ZFSet.{u} → Prop) : Det X fun z => P (z ∩ X) := fun z => by
  simp only [inter_inter_of_sub (show X ⊆ X from fun _ m => m)]

/-- The value of "`P` holds of the trace of the generic point on `X`". -/
def forcesOn (κ : Cardinal.{u}) (X : ZFSet.{u}) (P : ZFSet.{u} → Prop) : (Q κ).Val :=
  reg fun c => X ⊆ supp (Cond.get c) ∧ TForces c fun z => P (z ∩ X)

theorem Club.forces {X : ZFSet.{u}} {P : ZFSet.{u} → Prop} (hc : Club X P) {c : (Q κ).C}
    (hs : X ⊆ supp (Cond.get c)) : TForces c fun z => P (z ∩ X) := by
  refine (holds_iff (det_on X P) hs).2 fun hp => ?_
  obtain ⟨z, hz, p⟩ := hc.meets hs (nonempty_of_supp (tcond c).2.1.1) hp
    fun z hz => (tcond c).2.2 z (ZFSet.sep_subset hz)
  exact (ZFSet.mem_sep.1 hz).2 p

/-- The support `X` padded to be nonempty. -/
def pad (X : ZFSet.{u}) : ZFSet.{u} := insert ∅ X

/-- A condition of the tower on which `P` holds of the trace on `X`, when `P` is stationary. -/
theorem Stat.cond (hκ : IsStronglyInaccessible κ) {X : ZFSet.{u}} (hX : X ∈ (V κ.ord : ZFSet.{u}))
    {P : ZFSet.{u} → Prop} (h : Stat X P) :
    ∃ c : (Q κ).C, X ⊆ supp (Cond.get c) ∧ TForces c fun z => P (z ∩ X) := by
  have l : X ⊆ pad X := fun _ m => ZFSet.mem_insert_iff.2 (Or.inr m)
  let a := ZFSet.sep (fun z => Kind.countable.ok z ∧ P (z ∩ X)) (ZFSet.powerset (pad X))
  have st : StationaryIn (pad X) a := by
    by_contra n
    exact h (Club.proj l ((club_avoid ZFSet.sep_subset n).mono fun z hz k p =>
      k (ZFSet.mem_sep.2 ⟨ZFSet.mem_powerset.2 hz.1, ok_of_ctb hz.2, p⟩)))
  obtain ⟨st', e⟩ := st.stat ⟨∅, ZFSet.mem_insert _ _⟩
  have cd : Cond .countable κ.ord a :=
    ⟨V_subset_of_mem ZFSet.sep_subset (limit_powerset_mem hκ.isLimitOrd
      (limit_insert_mem hκ.isLimitOrd (limit_empty_mem hκ.isLimitOrd) hX)), st',
      fun z hz => (ZFSet.mem_sep.1 hz).2.1⟩
  have s : X ⊆ supp (Cond.get (Cond.mk' cd)) := by
    rw [Cond.get_mk']; intro _ m; show _ ∈ ZFSet.sUnion _; rw [e]; exact l m
  exact ⟨_, s, holds_intro (det_on X P) s fun z hz =>
    (ZFSet.mem_sep.1 (show z ∈ a by rwa [Cond.get_mk'] at hz)).2.2⟩

theorem forcesOn_elim {X : ZFSet.{u}} {P : ZFSet.{u} → Prop} {c : (Q κ).C} (h : forcesOn κ X P c) :
    ∃ d, (Q κ).le d c ∧ X ⊆ supp (Cond.get d) ∧ TForces d fun z => P (z ∩ X) := h c ((Q κ).refl c)

theorem forcesOn_intro {X : ZFSet.{u}} {P : ZFSet.{u} → Prop} {c : (Q κ).C}
    (hs : X ⊆ supp (Cond.get c)) (h : TForces c fun z => P (z ∩ X)) : forcesOn κ X P c :=
  fun d l => ⟨d, (Q κ).refl d, fun _ m => le_supp l (hs m), (reg_reg _).mono h l⟩

theorem forces_contra {X : ZFSet.{u}} {P R : ZFSet.{u} → Prop} {c : (Q κ).C}
    (hs : X ⊆ supp (Cond.get c)) (h : TForces c fun z => P (z ∩ X))
    (k : TForces c fun z => R (z ∩ X)) (n : ∀ a, P a → R a → False) : False := by
  obtain ⟨d, l, hd⟩ := h c ((Q κ).refl c)
  obtain ⟨e, m, he⟩ := k d l
  obtain ⟨z, hz⟩ := (tcond e).2.1.nonempty
  exact n _ ((det_on X P).persist (fun _ x => le_supp l (hs x)) m hd z hz) (he z hz)

theorem valid_forcesOn (hκ : IsStronglyInaccessible κ) {X : ZFSet.{u}}
    (hX : X ∈ (V κ.ord : ZFSet.{u})) {P : ZFSet.{u} → Prop} :
    Valid (forcesOn κ X P) ↔ Club X P := by
  constructor
  · intro v
    by_contra n
    obtain ⟨c, _, t0⟩ := Stat.cond hκ hX (P := fun a => ¬ P a) (fun k => n (k.mono fun _ _ => not_not.1))
    obtain ⟨d, l, s, t⟩ := forcesOn_elim (v c)
    exact forces_contra (R := fun a => ¬ P a) s t ((reg_reg _).mono t0 l) fun _ p q => q p
  · intro hc c d _
    obtain ⟨e, l, s⟩ := widen hκ d hX
    exact ⟨e, l, s, hc.forces s⟩

theorem valid_neg_forcesOn (hκ : IsStronglyInaccessible κ) {X : ZFSet.{u}}
    (hX : X ∈ (V κ.ord : ZFSet.{u})) {P : ZFSet.{u} → Prop} :
    Valid (neg (forcesOn κ X P)) ↔ Club X fun a => ¬ P a := by
  constructor
  · intro v
    by_contra n
    obtain ⟨c, s, t⟩ := Stat.cond hκ hX n
    exact v c c ((Q κ).refl c) (forcesOn_intro s t)
  · intro hc c d _ h
    obtain ⟨e, _, s, t⟩ := forcesOn_elim h
    exact forces_contra (R := fun a => ¬ P a) s t (hc.forces s) fun _ p q => q p

end

/-- The correspondence between clubs and the countable tower recalled in the proof of
Theorem 2.8. -/
theorem clubTower {κ : Cardinal.{u}} (hκ : IsSupercompact κ) : ClubTower κ := fun _ hX _ _ =>
  have i := hκ.isMeasurable.isStronglyInaccessible
  ⟨valid_forcesOn i hX, valid_neg_forcesOn i hX⟩

end

end ImOdLc.Berkeley
