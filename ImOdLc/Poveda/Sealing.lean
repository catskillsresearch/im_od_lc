module
public import ImOdLc.Stubs.Sealing

/-!
# Tower Sealing and the failure of Ultimate-L

Section 3 of Poveda (2026): Lemma 3.3, Theorems 3.4 and 3.7, and Corollary 3.8.
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Poveda

noncomputable section

open Tower Forcing Forcing.Poset UB
open Classical

/-- **Lemma 3.3**: if `P` adds no reals then `1 ⊩_P Γ∞ ⊆ Γ∞^G`. -/
theorem lemma_3_3 {P : Poset.{u}} (hP : NoNewReals P) :
    Valid (FSub (famOf GammaInfinity.{u}) (gamma P)) := fun _ _ _ _ h =>
  FName.sat_elim (reg_nub _) h fun _ _ _ e h' =>
    ex_elim (reg_nub _) h' fun _ o B e' =>
      nub_congr (SName.eq_symm (SName.eq_trans ((SName.reg_eq _ _).mono e o) e'))
        (lemma_3_3_tree hP ((Stubs.theorem_3_2 _).1 B.2) _)

/-- `V ⊨ □_{ω₁} φ(Γ∞)`. -/
theorem box_gamma : Form.ub.Box.{u} ℵ₁ ⟨GammaInfinity.{u}⟩ := fun _ hP p =>
  (ubArena_full _ p).2 (lemma_3_3 (noNewReals_of_closed hP) p)

/-- Below `c`, `j(Γ)` is contained in the family represented on `c` by the constant
function with value `Γ`. -/
theorem jFam_sub_fam {k : Kind} {δ : Ordinal.{u}} (c : (tower k δ).C) (Γ : Set (Set BaireReal)) :
    FSub (jFam k δ Γ) (URep.fam c fun _ => Γ) c := fun _ _ m0 h =>
  FName.sat_elim ((URep.fam c fun _ => Γ).reg _) h fun _ o _ e h' =>
    ex_elim ((URep.fam c fun _ => Γ).reg _) h' fun t l r a => by
      have tc := (tower k δ).trans l ((tower k δ).trans o m0)
      refine (URep.fam c fun _ => Γ).congr _ _ t (SName.eq_symm (SName.eq_trans ((SName.reg_eq _ _).mono e l) a.1))
        (URep.fam_intro (c := c) (F := fun _ => Γ) r fun d m => ?_)
      obtain ⟨g, n, l1, hg⟩ := a.2 d m
      exact ⟨g, n, l1, (tower k δ).trans n ((tower k δ).trans m tc),
        fun z _ ⟨w, hw, ez, _⟩ => hg z ⟨w, hw, ez⟩⟩

/-- The forward inclusion of Theorem 3.4, `j(Γ∞) ⊆ Γ∞^J`, from supercompactness alone
(Remark 3.5). -/
theorem theorem_3_4_forward (k : Kind) {δ : Cardinal.{u}} (hδ : IsSupercompact δ) :
    Valid (FSub (jGamma k δ.ord) (gamma (tower k δ.ord))) := fun c A d m h =>
  (ubArena_full _ c).1 (theorem_2_1 hδ .ub c (fun _ => ⟨GammaInfinity.{u}⟩) fun _ _ => box_gamma)
    A d m (jFam_sub_fam c _ A d m h)

/-- **Theorem 3.4** (Tower Sealing). -/
theorem theorem_3_4 (hS : SteelReverseInclusion.{u}) {δ : Cardinal.{u}} (hδ : IsSupercompact δ)
    (hW : ClassOfWoodins.{u}) : TowerSealing δ := fun k c A =>
  ⟨theorem_3_4_forward k hδ c A, hS δ hδ hW k c A⟩

theorem sname_ext {P : Poset.{u}} {A B : SName P} (h : Valid (A.eq B)) : A = B := by
  have : A.mem = B.mem := funext fun x => val_ext fun p => ⟨(h p x).1 p (P.refl p), (h p x).2 p (P.refl p)⟩
  cases A; cases B; cases this; rfl

theorem fname_ext {P : Poset.{u}} {A B : FName P} (h : Valid (FEq A B)) : A = B := by
  have : A.mem = B.mem := funext fun x => val_ext fun p => ⟨(h p x).1 p (P.refl p), (h p x).2 p (P.refl p)⟩
  cases A; cases B; cases this; rfl

theorem exhausts_congr {W : Poset.{u}} {R R' : SName W} {F F' : FName W} {r : W.C}
    (hR : Valid (R.eq R')) (hF : Valid (FEq F F')) (h : Exhausts R' F' r) : Exhausts R F r := by
  rw [sname_ext hR, fname_ext hF]; exact h

/-- The countable tower is nonempty. -/
theorem nonempty_countable {δ : Cardinal.{u}} (hδ : IsSupercompact δ) :
    Nonempty (tower .countable δ.ord).C := by
  have hi := hδ.isMeasurable.isStronglyInaccessible
  obtain ⟨h1, h2, _⟩ := pdom_cond hi.isLimitOrd (Ordinal.omega0_pos.trans hi.omega_lt)
  refine ⟨Cond.mk' ⟨h1, h2, fun z hz => ?_⟩⟩
  refine (ZFSet.card_mono (y := ((0 : Ordinal.{u}) + 1).toZFSet) (ZFSet.mem_powerset.1 hz)).trans_lt ?_
  rw [Ordinal.card_toZFSet]
  simp

/-- **Theorem 3.7**: `Γ∞ = L(ℝ, Γ∞) ∩ P(ℝ)`. -/
theorem theorem_3_7 (hS : SteelReverseInclusion.{u}) (hA : UltraAbsoluteness.{u})
    {δ : Cardinal.{u}} (hδ : IsSupercompact δ) (hW : ClassOfWoodins.{u}) :
    GammaInfinityExhausts.{u} := by
  obtain ⟨C, hR, hG⟩ := Stubs.collapse_agreement hδ hW
  obtain ⟨c⟩ := nonempty_countable hδ
  obtain ⟨r, _⟩ := C.E.π.onto c
  -- the agreement transfers Weak Sealing from `V[H]` to `V[J]`
  have hJ : ExhaustsOf C.E.π r := exhausts_congr hR hG (Stubs.weak_sealing hδ hW C.ρ r)
  -- by Tower Sealing the same holds of the images under `j`
  have hreals := sname_ext (Stubs.tower_reals hδ)
  have hseal : jFam .countable δ.ord GammaInfinity.{u} = gamma _ := fname_ext (theorem_3_4 hS hδ hW .countable)
  have hM : MHolds .countable δ.ord ExhaustsAt.{u} GammaInfinity.{u} (C.E.π.map r) := by
    refine hA δ hδ C _ r (Stubs.tower_reals hδ _) ?_
    rw [hreals, hseal]
    exact hJ
  -- elementarity of `j`
  exact elementarity hM

/-- **Corollary 3.8**: under `V = Ultimate-L` there is no supercompact cardinal. -/
theorem corollary_3_8 (hS : SteelReverseInclusion.{u}) (hA : UltraAbsoluteness.{u}) :
    PovedaRefutation.{u} := fun ⟨_, hδ⟩ hU =>
  Stubs.ultimateL_not_exhausts hU (theorem_3_7 hS hA hδ hU.1)

end

end ImOdLc.Poveda
