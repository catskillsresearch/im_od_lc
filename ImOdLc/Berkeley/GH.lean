module
public import ImOdLc.Berkeley.ClubTower

/-!
# The Galvin–Hajnal order and the tower
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Berkeley

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

open Poveda (holds Det holds_iff holds_intro select not_both_parts le_supp tcond union_V)

section
variable {δ : Cardinal.{u}}

theorem GFn.ap_det (f : GFn.{u}) {X : ZFSet.{u}} (h : f.X ⊆ X) (z : ZFSet.{u}) : f.ap (z ∩ X) = f.ap z :=
  f.ap_inter h z

theorem det2 {f g : GFn.{u}} {X : ZFSet.{u}} (hf : f.X ⊆ X) (hg : g.X ⊆ X) (R : Ordinal.{u} → Ordinal.{u} → Prop) :
    Det X fun z => R (f.ap z) (g.ap z) := fun z => by simp only [f.ap_det hf, g.ap_det hg]

theorem covers_mono {f : GFn.{u}} {c d : (Q δ).C} (h : Covers c f) (l : (Q δ).le d c) : Covers d f :=
  ⟨h.1, fun _ m => le_supp l (h.2 m)⟩

theorem tlt_mono {f g : GFn.{u}} {c d : (Q δ).C} (h : TLt c g f) (l : (Q δ).le d c) : TLt d g f :=
  ⟨covers_mono h.1 l, covers_mono h.2.1 l, (reg_reg _).mono h.2.2 l⟩

theorem hasVal_iff {f : GFn.{u}} {ξ : Ordinal.{u}} {c : (Q δ).C} : HasVal δ f ξ c ↔
    reg (fun c => Covers c f) c ∧ (∀ η < ξ, ex (fun g => conj (fun c => TLt c g f) (HasVal δ g η)) c) ∧
    ∀ g d, (Q δ).le d c → TLt d g f → ex (fun η : Set.Iio ξ => HasVal δ g η.1) d := by
  conv_lhs => unfold HasVal; rw [WellFounded.fix_eq]
  exact and_congr_right fun _ => and_congr_left' ⟨fun h η l => h ⟨η, l⟩, fun h η => h η.1 η.2⟩

theorem reg_hasVal (f : GFn.{u}) (ξ : Ordinal.{u}) : Reg (HasVal δ f ξ) :=
  ⟨fun h l => let ⟨a, b, k⟩ := hasVal_iff.1 h
    hasVal_iff.2 ⟨(reg_reg _).mono a l, fun η m => (reg_reg _).mono (b η m) l,
      fun g d n => k g d ((Q δ).trans n l)⟩,
   fun h => hasVal_iff.2 ⟨(reg_reg _).dense fun d l => let ⟨e, m, k⟩ := h d l; ⟨e, m, (hasVal_iff.1 k).1⟩,
      fun η n => (reg_reg _).dense fun d l => let ⟨e, m, k⟩ := h d l; ⟨e, m, (hasVal_iff.1 k).2.1 η n⟩,
      fun g _ l t => (reg_reg _).dense fun e m => let ⟨e', n, k⟩ := h e ((Q δ).trans m l)
        ⟨e', n, (hasVal_iff.1 k).2.2 g e' ((Q δ).refl e') (tlt_mono t ((Q δ).trans n m))⟩⟩⟩

theorem not_hasVal_lt (ξ : Ordinal.{u}) : ∀ {η : Ordinal.{u}} {f : GFn.{u}} {c : (Q δ).C}, η < ξ →
    HasVal δ f ξ c → HasVal δ f η c → False := by
  induction ξ using WellFoundedLT.induction with
  | _ ξ ih =>
    intro η f c l a b
    obtain ⟨d, ld, g, t, v⟩ := Reg.exists_of_ex ((hasVal_iff.1 a).2.1 η l)
    obtain ⟨e, le, ⟨θ, hθ⟩, w⟩ := Reg.exists_of_ex ((hasVal_iff.1 b).2.2 g d ld t)
    exact ih η l hθ ((reg_hasVal g η).mono v le) w

theorem hasVal_unique {f : GFn.{u}} {ξ η : Ordinal.{u}} {c : (Q δ).C}
    (a : HasVal δ f ξ c) (b : HasVal δ f η c) : ξ = η := by
  rcases lt_trichotomy ξ η with l | l | l
  · exact (not_hasVal_lt _ l b a).elim
  · exact l
  · exact (not_hasVal_lt _ l a b).elim

theorem hasVal_lt {f g : GFn.{u}} {ξ η : Ordinal.{u}} {c : (Q δ).C} (t : TLt c g f)
    (a : HasVal δ g η c) (b : HasVal δ f ξ c) : η < ξ := by
  obtain ⟨e, le, ⟨θ, hθ⟩, w⟩ := Reg.exists_of_ex ((hasVal_iff.1 b).2.2 g c ((Q δ).refl c) t)
  rwa [hasVal_unique ((reg_hasVal g η).mono a le) w]

/-- If `g < f` is forced and `f` has a value, then `g` has a smaller one somewhere below. -/
theorem hasVal_below {f g : GFn.{u}} {ξ : Ordinal.{u}} {c : (Q δ).C} (t : TLt c g f)
    (b : HasVal δ f ξ c) : ∃ d, (Q δ).le d c ∧ ∃ η < ξ, HasVal δ g η d :=
  let ⟨d, l, ⟨η, h⟩, w⟩ := Reg.exists_of_ex ((hasVal_iff.1 b).2.2 g c ((Q δ).refl c) t); ⟨d, l, η, h, w⟩

theorem tlt_congr_left {f g g' : GFn.{u}} {c : (Q δ).C} (t : TLt c g f) (cg : Covers c g')
    (e : TForces c fun z => g.ap z = g'.ap z) : TLt c g' f := by
  refine ⟨cg, t.2.1, fun d l => ?_⟩
  obtain ⟨d1, l1, h1⟩ := t.2.2 d l
  obtain ⟨d2, l2, h2⟩ := e d1 ((Q δ).trans l1 l)
  refine ⟨d2, (Q δ).trans l2 l1, fun z hz => ?_⟩
  have := (det2 t.1.2 t.2.1.2 (· < ·)).persist (fun _ m => le_supp l1 (le_supp l m)) l2 h1 z hz
  rwa [h2 z hz] at this

theorem tlt_congr_right {f f' g : GFn.{u}} {c : (Q δ).C} (t : TLt c g f) (cf : Covers c f')
    (e : TForces c fun z => f.ap z = f'.ap z) : TLt c g f' := by
  refine ⟨t.1, cf, fun d l => ?_⟩
  obtain ⟨d1, l1, h1⟩ := t.2.2 d l
  obtain ⟨d2, l2, h2⟩ := e d1 ((Q δ).trans l1 l)
  refine ⟨d2, (Q δ).trans l2 l1, fun z hz => ?_⟩
  have := (det2 t.1.2 t.2.1.2 (· < ·)).persist (fun _ m => le_supp l1 (le_supp l m)) l2 h1 z hz
  rwa [h2 z hz] at this

theorem forces_symm {f g : GFn.{u}} {c : (Q δ).C} (e : TForces c fun z => f.ap z = g.ap z) :
    TForces c fun z => g.ap z = f.ap z := fun d l =>
  let ⟨e', m, h⟩ := e d l; ⟨e', m, fun z hz => (h z hz).symm⟩

theorem hasVal_congr {f f' : GFn.{u}} {ξ : Ordinal.{u}} {c : (Q δ).C} (cf : Covers c f) (cf' : Covers c f')
    (e : TForces c fun z => f.ap z = f'.ap z) (h : HasVal δ f ξ c) : HasVal δ f' ξ c := by
  obtain ⟨_, b, k⟩ := hasVal_iff.1 h
  refine hasVal_iff.2 ⟨fun d l => ⟨d, (Q δ).refl d, covers_mono cf' l⟩, fun η m d l => ?_, fun g d l t => ?_⟩
  · obtain ⟨d', l', g, t, v⟩ := b η m d l
    have L := (Q δ).trans l' l
    exact ⟨d', l', g, tlt_congr_right t (covers_mono cf' L) ((reg_reg _).mono e L), v⟩
  · exact k g d l (tlt_congr_right t (covers_mono cf l) (forces_symm ((reg_reg _).mono e l)))

/-- A comparison on a club is forced below any condition covering both supports. -/
theorem cmp_forces {R : Ordinal.{u} → Ordinal.{u} → Prop} {f g : GFn.{u}} (h : GFn.Cmp R f g)
    {c : (Q δ).C} (cf : Covers c f) (cg : Covers c g) : TForces c fun z => R (f.ap z) (g.ap z) := by
  have := Club.forces (c := c) h (GFn.union_sub cf.2 cg.2)
  simpa only [f.ap_det (GFn.sub_l f.X g.X), g.ap_det (GFn.sub_r f.X g.X)] using this

theorem widen2 (hδ : IsStronglyInaccessible δ) (c : (Q δ).C) {f g : GFn.{u}} (hf : f.Below δ)
    (hg : g.Below δ) : ∃ d, (Q δ).le d c ∧ Covers d f ∧ Covers d g := by
  obtain ⟨d, l, s⟩ := widen hδ c (union_V hf.1 hg.1)
  exact ⟨d, l, ⟨hf, fun _ m => s (GFn.sub_l _ _ m)⟩, ⟨hg, fun _ m => s (GFn.sub_r _ _ m)⟩⟩

/-- If no condition forces a comparison, its negation holds on a club. -/
theorem cmp_of_not_forced (hδ : IsStronglyInaccessible δ) {R : Ordinal.{u} → Ordinal.{u} → Prop}
    {f g : GFn.{u}} (hf : f.Below δ) (hg : g.Below δ)
    (n : ∀ c : (Q δ).C, Covers c f → Covers c g → (TForces c fun z => R (g.ap z) (f.ap z)) → False) :
    GFn.Cmp (fun x y => ¬ R y x) f g := by
  by_contra k
  obtain ⟨c, s, t⟩ := Stat.cond hδ (union_V hf.1 hg.1) k
  rw [show (fun z => R (g.ap (z ∩ (f.X ∪ g.X))) (f.ap (z ∩ (f.X ∪ g.X)))) = fun z => R (g.ap z) (f.ap z) from
    funext fun z => by rw [f.ap_det (GFn.sub_l _ _), g.ap_det (GFn.sub_r _ _)]] at t
  exact n c ⟨hf, fun _ m => s (GFn.sub_l _ _ m)⟩ ⟨hg, fun _ m => s (GFn.sub_r _ _ m)⟩ t

/-- Transitivity of forced comparisons. -/
theorem forces_trans {R S T : Ordinal.{u} → Ordinal.{u} → Prop} {f g h : GFn.{u}} {c : (Q δ).C}
    (cf : Covers c f) (cg : Covers c g) (a : TForces c fun z => R (f.ap z) (g.ap z))
    (b : TForces c fun z => S (g.ap z) (h.ap z)) (k : ∀ x y z, R x y → S y z → T x z) :
    TForces c fun z => T (f.ap z) (h.ap z) := fun d l => by
  obtain ⟨d1, l1, h1⟩ := a d l
  obtain ⟨d2, l2, h2⟩ := b d1 ((Q δ).trans l1 l)
  exact ⟨d2, (Q δ).trans l2 l1, fun z hz => k _ _ _
    ((det2 cf.2 cg.2 R).persist (fun _ m => le_supp l1 (le_supp l m)) l2 h1 z hz) (h2 z hz)⟩

theorem hasVal_mono {f g : GFn.{u}} {ξ η : Ordinal.{u}} {c : (Q δ).C} (cf : Covers c f) (cg : Covers c g)
    (t : TForces c fun z => f.ap z ≤ g.ap z) (a : HasVal δ f η c) (b : HasVal δ g ξ c) : η ≤ ξ := by
  by_contra n
  obtain ⟨d, l, h, th, v⟩ := Reg.exists_of_ex ((hasVal_iff.1 a).2.1 ξ (not_le.1 n))
  have th' : TLt d h g := ⟨th.1, covers_mono cg l, forces_trans (T := (· < ·)) th.1 (covers_mono cf l) th.2.2 ((reg_reg _).mono t l) fun _ _ _ => lt_of_lt_of_le⟩
  exact lt_irrefl _ (hasVal_lt th' v ((reg_hasVal g ξ).mono b l))

/-- (GH) for functions with fixed values: the order of the values is the Galvin–Hajnal order. -/
theorem cmp_lt_of_rep (hδ : IsStronglyInaccessible δ) {f g : GFn.{u}} {ξ η : Ordinal.{u}}
    (hf : Represents δ f η) (hg : Represents δ g ξ) (l : η < ξ) : GFn.lt f g :=
  (cmp_of_not_forced hδ (R := (· ≤ ·)) hf.1 hg.1 fun c cf cg t =>
    not_le.2 l (hasVal_mono cg cf t (hg.2 c) (hf.2 c))).mono fun _ _ => not_le.1

theorem cmp_le_of_rep (hδ : IsStronglyInaccessible δ) {f g : GFn.{u}} {ξ η : Ordinal.{u}}
    (hf : Represents δ f η) (hg : Represents δ g ξ) (l : η ≤ ξ) : GFn.le f g :=
  (cmp_of_not_forced hδ (R := (· < ·)) hf.1 hg.1 fun c cf cg t =>
    not_lt.2 l (hasVal_lt ⟨cg, cf, t⟩ (hg.2 c) (hf.2 c))).mono fun _ _ => not_lt.1

/-- `Q_<δ`-canonical functions are prewellordered by the Galvin–Hajnal order. -/
theorem gh_tri (hδ : IsSupercompact δ) (f g : GFn.{u}) (hf : QCanonFn δ f) (hg : QCanonFn δ g) :
    GFn.lt f g ∨ GFn.le g f := by
  obtain ⟨η, hf⟩ := hf; obtain ⟨ξ, hg⟩ := hg
  have i := hδ.isMeasurable.isStronglyInaccessible
  exact (lt_or_ge η ξ).imp (cmp_lt_of_rep i hf hg) (cmp_le_of_rep i hg hf)

theorem represents_congr (hδ : IsStronglyInaccessible δ) {f g : GFn.{u}} {ξ : Ordinal.{u}}
    (e : GFn.Cmp (· = ·) g f) (hf : f.Below δ) (hg : Represents δ g ξ) : Represents δ f ξ :=
  ⟨hf, fun _ => (reg_hasVal f ξ).dense fun d _ =>
    let ⟨d', l, cg, cf⟩ := widen2 hδ d hg.1 hf
    ⟨d', l, hasVal_congr cg cf (cmp_forces e cg cf) (hg.2 d')⟩⟩

theorem GFn.Below.mono {κ : Cardinal.{u}} {f : GFn.{u}} (h : f.Below κ) (l : κ ≤ δ) : f.Below δ :=
  ⟨V_mono (Cardinal.ord_le_ord.2 l) h.1, h.2.trans_le l⟩

/-- `Q_<δ`-canonicity respects agreement on a club. -/
theorem gh_congr (hδ : IsSupercompact δ) {f g : GFn.{u}} (a : GFn.le f g) (b : GFn.le g f)
    (hf : f.Below δ) (hg : QCanonFn δ g) : QCanonFn δ f :=
  let ⟨ξ, r⟩ := hg
  ⟨ξ, represents_congr hδ.isMeasurable.isStronglyInaccessible (GFn.Cmp.of_on (R := (· = ·)) (Z := g.X ∪ f.X) (GFn.sub_l _ _) (GFn.sub_r _ _)
    ((Club.and b (GFn.Cmp.on (R := (· ≤ ·)) a (GFn.sub_r g.X f.X) (GFn.sub_l g.X f.X))).mono fun _ _ k => le_antisymm k.1 k.2)) hf r⟩

end

end

end ImOdLc.Berkeley
