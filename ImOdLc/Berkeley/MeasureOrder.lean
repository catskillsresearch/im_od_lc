module
public import ImOdLc.Berkeley.Derivation
public import ImOdLc.Berkeley.ZFTools

/-!
# The well-ordering of measures
-/

@[expose] public section

universe u v w

open Order Cardinal

namespace ImOdLc.Berkeley

noncomputable section

open Tower Forcing Forcing.Poset
open Classical

/-- `α` lies in every member of `U` that belongs to `σ`. -/
def InAll (U σ α : ZFSet.{u}) : Prop := ∀ S ∈ σ, S ∈ U → α ∈ S

/-- `α` is the least ordinal below `η` lying in every member of `U ∩ σ`. -/
def LeastPt (η U σ α : ZFSet.{u}) : Prop :=
  α ∈ η ∧ InAll U σ α ∧ ∀ β ∈ α, ¬ InAll U σ β

/-- The comparison of Proposition 3.2 at `σ`. -/
def LeastLt (η U₀ U₁ σ : ZFSet.{u}) : Prop :=
  ∃ α ∈ η, ∃ β ∈ η, LeastPt η U₀ σ α ∧ LeastPt η U₁ σ β ∧ α ∈ β

end
end ImOdLc.Berkeley

namespace ImOdLc.UniformDef
open Berkeley
variable {𝒞 : ZFClass.{u} → Prop} [TransitiveCollection 𝒞] {α : Type}

theorem inAll (U σ a' : α) : UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) => InAll (a U) (a σ) (a a')) := by
  unfold InAll; definability

theorem leastPt (η U σ a' : α) : UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) =>
    LeastPt (a η) (a U) (a σ) (a a')) := by
  unfold LeastPt; definability

theorem leastLt (η U V' σ : α) : UniformDef 𝒞 (fun _ (a : α → ZFSet.{u}) =>
    LeastLt (a η) (a U) (a V') (a σ)) := by
  unfold LeastLt; definability

end ImOdLc.UniformDef

namespace ImOdLc.Berkeley
noncomputable section
open Classical

theorem mem_clubIn {W : ZFClass.{u}} {X A : ZFSet.{u}} : A ∈ clubIn W X ↔ A ∈ W ∧ InClubFilter X A :=
  ⟨fun h => (ZFSet.mem_sep.1 h).2, fun h => ZFSet.mem_sep.2 ⟨ZFSet.mem_powerset.2 h.2.1, h⟩⟩

/-- A subset of `P_{ω₁}(X)` in `W` is decided when the club filter is an ultrafilter. -/
theorem decided_of_nf {W : ZFClass.{u}} {X A : ZFSet.{u}} (h : NormalFineIn W X (clubIn W X))
    (hA : A ∈ W) (s : A ⊆ Pw X) : Decided X (· ∈ A) := by
  by_cases m : A ∈ clubIn W X
  · exact Or.inl (mem_clubIn.1 m).2.2
  · have := (mem_clubIn.1 (not_not.1 (mt (h.ultra A hA s).2 m))).2.2
    exact Or.inr (this.mono fun _ _ k => (ZFSet.mem_sdiff.1 k).2)

theorem empty_not_clubIn {W : ZFClass.{u}} {X : ZFSet.{u}} : (∅ : ZFSet.{u}) ∉ clubIn W X := fun m =>
  let ⟨_, _, k⟩ := (mem_clubIn.1 m).2.2.exists; ZFSet.notMem_empty _ k

theorem diff_empty' (x : ZFSet.{u}) : SDiff.sdiff x ∅ = x := ZFSet.ext fun _ => by simp
theorem pw_mem_clubIn {W : ZFClass.{u}} (hW : ModelsZFClass W) {X : ZFSet.{u}}
    (h : NormalFineIn W X (clubIn W X)) : Pw X ∈ clubIn W X := by
  have k := not_not.1 (mt (h.ultra ∅ hW.empty fun _ k => (ZFSet.notMem_empty _ k).elim).2 empty_not_clubIn)
  rwa [diff_empty'] at k

theorem C_mem_N (η : Ordinal.{u}) : C η ∈ (N : ZFClass.{u}) := by
  refine ⟨η, 0, ?_⟩
  rw [stageP, Ordinal.limitRecOn_zero]
  exact subset_transClosure _ (ZFSet.mem_singleton.2 rfl)

theorem least_spec {η : Ordinal.{u}} {U σ : ZFSet.{u}} (hU : NMeasure N η U) (hσ : Ctbl (C η) σ) :
    LeastPt η.toZFSet U σ (least η U σ).toZFSet := by
  let S : Set Ordinal.{u} := {α | α < η ∧ ∀ S ∈ σ, S ∈ U → α.toZFSet ∈ S}
  have ne : S.Nonempty := by
    obtain ⟨x, hx, m⟩ := hU.2 {A ∈ (σ : Set ZFSet.{u}) | A ∈ U} (hσ.2.mono fun _ k => k.1) fun _ k => k.2
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hx
    exact ⟨α, hα, fun A a b => m A ⟨a, b⟩⟩
  obtain ⟨l, k⟩ := csInf_mem ne
  refine ⟨Ordinal.toZFSet_mem_toZFSet_iff.2 l, k, fun b hb k' => ?_⟩
  obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hb
  exact not_le.2 hβ (csInf_le' (show β ∈ S from ⟨hβ.trans l, k'⟩))

theorem LeastPt.eq {η : Ordinal.{u}} {U σ a : ZFSet.{u}} (hU : NMeasure N η U) (hσ : Ctbl (C η) σ)
    (h : LeastPt η.toZFSet U σ a) : a = (least η U σ).toZFSet := by
  have k := least_spec hU hσ
  obtain ⟨α, _, rfl⟩ := Ordinal.mem_toZFSet_iff.1 h.1
  rcases lt_trichotomy α (least η U σ) with l | l | l
  · exact (k.2.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.2 l) h.2.1).elim
  · rw [l]
  · exact (h.2.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.2 l) k.2.1).elim

theorem leastLt_iff {η : Ordinal.{u}} {U V' σ : ZFSet.{u}} (hU : NMeasure N η U) (hV : NMeasure N η V')
    (hσ : Ctbl (C η) σ) : LeastLt η.toZFSet U V' σ ↔ least η U σ < least η V' σ := by
  constructor
  · rintro ⟨a, _, b, _, ha, hb, l⟩
    rwa [ha.eq hU hσ, hb.eq hV hσ, Ordinal.toZFSet_mem_toZFSet_iff] at l
  · intro l
    have a := least_spec hU hσ; have b := least_spec hV hσ
    exact ⟨_, a.1, _, b.1, a, b, Ordinal.toZFSet_mem_toZFSet_iff.2 l⟩

/-- **Proposition 3.2**: the order comparing least elements of intersections well-orders
`β^N(η)`. -/
theorem proposition_3_2 (hz : ZFInner (N : ZFClass.{u})) (h7 : Stmt27.{u}) (h8 : Stmt28.{u})
    (η : Ordinal.{u}) : Stmt32 η := by
  have hW := hz.2
  have := hW.transitiveCollection
  have nf := h8 _ (C_mem_N η)
  have top := (nf.sub _ (pw_mem_clubIn hW nf)).1
  let r : beta η → beta η → Prop := fun a b => MeasLt η a.1 b.1
  have ms : ∀ a : beta η, NMeasure N η a.1 := fun a => (beta_sub η a.2).2
  have irr : ∀ a, ¬ r a a := fun a h => let ⟨_, _, l⟩ := Club.exists h; lt_irrefl _ l
  have tr : ∀ a b c, r a b → r b c → r a c := fun _ _ _ h k => Club.imp h k fun _ _ => lt_trans
  have tot : ∀ a b, a ≠ b → r a b ∨ r b a := by
    intro a b ne
    let A := ZFSet.sep (LeastLt η.toZFSet a.1 b.1) (Pw (C η))
    have hA : A ∈ (N : ZFClass.{u}) := hW.sep _ (par3 (hz.1.ordinals η) (beta_sub η a.2).1 (beta_sub η b.2).1) top _
      (fun v => LeastLt (v (some 0)) (v (some 1)) (v (some 2)) (v none)) (by definability) fun _ _ => Iff.rfl
    rcases decided_of_nf nf hA ZFSet.sep_subset with h | h
    · exact Or.inl (h.mono fun σ hσ k => (leastLt_iff (ms a) (ms b) hσ).1 (ZFSet.mem_sep.1 k).2)
    · right
      have diff : ∃ S ∈ C η, ¬ (S ∈ a.1 ↔ S ∈ b.1) := by
        by_contra n
        push Not at n
        refine ne (Subtype.ext (ZFSet.ext fun S => ?_))
        by_cases c : S ∈ C η
        · exact n S c
        · have out : ∀ d : beta η, S ∉ d.1 := fun d m => c (by
            rw [h7 η]; exact ZFSet.mem_sep.2 ⟨ZFSet.mem_powerset.2 ((ms d).1.sub _ m).2, ((ms d).1.sub _ m).1⟩)
          exact iff_of_false (out a) (out b)
      obtain ⟨S, c, d⟩ := diff
      have c' : η.toZFSet \ S ∈ C η := by
        rw [h7 η]
        exact ZFSet.mem_sep.2 ⟨ZFSet.mem_powerset.2 fun _ k => (ZFSet.mem_sdiff.1 k).1,
          zf_diff hW (hz.1.ordinals η) (C_sub_N c)⟩
      refine ((h.and (club_mem c)).and (club_mem c')).mono fun σ hσ ⟨⟨k, m⟩, m'⟩ => ?_
      have nl : ¬ least η a.1 σ < least η b.1 σ := fun l =>
        k (ZFSet.mem_sep.2 ⟨mem_Pw.2 hσ, (leastLt_iff (ms a) (ms b) hσ).2 l⟩)
      refine lt_of_le_of_ne (not_lt.1 nl) fun e => d ?_
      have key : ∀ (x y : beta η), least η x.1 σ = least η y.1 σ → S ∈ x.1 → S ∈ y.1 := fun x y e mx => by
        by_contra my
        have mc : η.toZFSet \ S ∈ y.1 := not_not.1 (mt ((ms y).1.ultra S (C_sub_N c) (mem_C.1 c).1).2 my)
        have i1 := (least_spec (ms x) hσ).2.1 S m mx
        rw [e] at i1
        exact (ZFSet.mem_sdiff.1 ((least_spec (ms y) hσ).2.1 _ m' mc)).2 i1
      exact ⟨key a b e.symm, key b a e⟩
  have wf : WellFounded r := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    refine ⟨fun ⟨s, hs⟩ => ?_⟩
    obtain ⟨σ, _, h⟩ := (Club.iInter (P := fun n σ => least η (s (n+1)).1 σ < least η (s n).1 σ) hs).exists
    exact (wellFounded_iff_isEmpty_descending_chain.1 wellFounded_lt).false ⟨fun n => least η (s n).1 σ, h⟩
  have : Std.Irrefl r := ⟨irr⟩
  have : IsTrans _ r := ⟨tr⟩
  have : Std.Trichotomous r := ⟨fun a b h k => by by_contra ne; exact (tot a b ne).elim h k⟩
  exact ({ wf := wf } : IsWellOrder (beta η) r)

end

end ImOdLc.Berkeley
