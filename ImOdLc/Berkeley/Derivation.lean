module
public import ImOdLc.Stubs.Berkeley
public import ImOdLc.Berkeley.GH

/-!
# Derivations of the Berkeley results
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Berkeley

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

theorem ofZF_bdd (x : ZFSet.{u}) : Bdd (ofZF x) :=
  ⟨x.rank, fun α h => by simpa using ZFSet.rank_lt_of_mem (show α.toZFSet ∈ x from h)⟩

theorem mem_C {η : Ordinal.{u}} {x : ZFSet.{u}} : x ∈ C η ↔ x ⊆ η.toZFSet ∧ Canon (ofZF x) := by
  rw [C, ZFSet.mem_sep, ZFSet.mem_powerset]; rfl

theorem ordSet_of_sub {η : Ordinal.{u}} {x : ZFSet.{u}} (h : x ⊆ η.toZFSet) : IsOrdSet x :=
  fun _ m => (ZFSet.isOrdinal_toZFSet η).mem (h m)

theorem C_sub_N {η : Ordinal.{u}} {x : ZFSet.{u}} (h : x ∈ C η) : x ∈ (N : ZFClass.{u}) := by
  refine ⟨η, 0, ?_⟩
  rw [stageP, Ordinal.limitRecOn_zero]
  exact transClosure_transitive _ _ (subset_transClosure _ (ZFSet.mem_singleton.2 rfl)) h

/-- **Theorem 2.7**. -/
theorem theorem_2_7 {κ : Cardinal.{u}} (h2 : Stmt23_2 κ) (h6 : Stmt26 κ) : Stmt27.{u} := fun η =>
  ZFSet.ext fun x => by
    rw [mem_C, powerIn, ZFSet.mem_sep, ZFSet.mem_powerset]
    refine and_congr_right fun hx => ⟨fun c => C_sub_N (mem_C.2 ⟨hx, c⟩), fun n => (h2 _).2 ?_⟩
    refine ⟨{ξ | Valid (jMem κ (ofZF x) ξ)}, ofZF_bdd x, fun ξ c => ⟨fun d _ t => ?_, fun d _ t => ?_⟩⟩
    · rcases h6.1 x n (ordSet_of_sub hx) ξ with v | v
      · exact v
      · exact (v d d ((Q κ).refl d) t).elim
    · exact (t : Valid _) d

/-- The core of **Theorem 2.8**: subsets of `P_{ω₁}(C_η)` in `N` are decided by the club filter. -/
theorem decided_on_C (hsc : ClassOfSC.{u}) (ct : ∀ κ : Cardinal.{u}, IsSupercompact κ → ClubTower κ)
    (h6 : ∀ κ : Cardinal.{u}, IsSupercompact κ → Stmt26 κ) (η : Ordinal.{u}) (A : ZFSet.{u})
    (n : A ∈ (N : ZFClass.{u})) (sub : A ⊆ Pw (C η)) : Decided (C η) (· ∈ A) := by
  obtain ⟨κ, l, hk⟩ := hsc (C η).rank.card
  have m : C η ∈ (V κ.ord : ZFSet.{u}) := mem_V_iff.2 (Cardinal.lt_ord.2 l)
  exact (h6 κ hk).2 η m A n sub |>.imp (ct κ hk _ m A sub).1.1 (ct κ hk _ m A sub).2.1

/-- **Corollary 2.9**. -/
theorem corollary_2_9 (h : Stmt28.{u}) : OmegaOneSCIn (N : ZFClass.{u}) := fun X m => ⟨_, h X m⟩

theorem beta_sub (η : Ordinal.{u}) {U : ZFSet.{u}} (h : U ∈ beta η) :
    U ∈ (N : ZFClass.{u}) ∧ NMeasure N η U := (ZFSet.mem_sep.1 h).2

/-- **Proposition 3.1**. -/
theorem proposition_3_1 (h7 : Stmt27.{u}) {η : Ordinal.{u}} (mw : MartinWoodin η) {U : ZFSet.{u}}
    (hU : NMeasure N η U) : U ∈ (N : ZFClass.{u}) := by
  let X := C η ∪ beta η
  have inC : ∀ {V' S}, NMeasure N η V' → S ∈ V' → S ∈ C η := fun hV m => by
    rw [h7 η]; exact ZFSet.mem_sep.2 ⟨ZFSet.mem_powerset.2 (hV.1.sub _ m).2, (hV.1.sub _ m).1⟩
  let side : ZFSet.{u} → ZFSet.{u} := fun S =>
    if S ∈ U then S else if S ∈ C η then η.toZFSet \ S else η.toZFSet
  have sideU : ∀ S, side S ∈ U := fun S => by
    simp only [side]; split_ifs with a b
    · exact a
    · rw [h7 η] at b
      obtain ⟨b1, b2⟩ := ZFSet.mem_sep.1 b
      by_contra nd; exact a ((hU.1.ultra S b2 (ZFSet.mem_powerset.1 b1)).2 nd)
    · exact hU.1.top
  have pick : ∀ σ, Ctbl X σ → ∃ α < η, ∀ S ∈ σ, S ∈ C η → (S ∈ U ↔ α.toZFSet ∈ S) := by
    intro σ hσ
    obtain ⟨x, hx, mem'⟩ := hU.2 (side '' σ) (hσ.2.image side) (by rintro _ ⟨S, _, rfl⟩; exact sideU S)
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
    refine ⟨α, hα, fun S s c => ?_⟩
    have := mem' _ ⟨S, s, rfl⟩
    by_cases m : S ∈ U
    · simp only [side, m, ite_true] at this; exact iff_of_true m this
    · simp only [side, m, c, ite_true, ite_false] at this
      exact iff_of_false m (ZFSet.mem_sdiff.1 this).2
  let P : ZFSet.{u} → ZFSet.{u} → Prop := fun V' σ => V' ∈ beta η ∧ ∀ S ∈ σ, S ∈ U ↔ S ∈ V'
  let r : ZFSet.{u} → ZFSet.{u} := fun σ => Classical.epsilon fun V' => V' ∈ σ ∧ P V' σ
  have cl : Club X fun σ => r σ ∈ σ ∧ P (r σ) σ := mw.mono fun σ hσ mw' => by
    obtain ⟨α, hα, pk⟩ := pick σ hσ
    obtain ⟨V', sV, bV, ag⟩ := mw' α hα
    have mV := (beta_sub η bV).2
    refine Classical.epsilon_spec (p := fun V' => V' ∈ σ ∧ P V' σ) ⟨V', sV, bV, fun S s => ?_⟩
    by_cases c : S ∈ C η
    · exact (pk S s c).trans ⟨fun t => ((ag S s).2 ⟨c, t⟩).2, fun t => ((ag S s).1 ⟨c, t⟩).2⟩
    · exact iff_of_false (fun t => c (inC hU t)) (fun t => c (inC mV t))
  obtain ⟨V', _, st⟩ := cl.not_neg.press r fun _ _ t => t.1
  obtain ⟨_, _, ⟨_, bV, _⟩, e0⟩ := st.exists
  rw [e0] at bV
  have eq : U = V' := ZFSet.ext fun S => by
    by_cases c : S ∈ C η
    · obtain ⟨_, _, ⟨⟨_, _, ag⟩, e1⟩, m1⟩ := (st.and_club (club_mem (GFn.sub_l _ _ c))).exists
      rw [e1] at ag; exact ag S m1
    · exact iff_of_false (fun t => c (inC hU t)) (fun t => c (inC (beta_sub η bV).2 t))
  exact eq ▸ (beta_sub η bV).1

end

end ImOdLc.Berkeley
