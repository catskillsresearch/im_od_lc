module

public import SetModel.Embeddings.PredicateSatisfaction
public import Woodin2019.Section4.ProjectiveForcing

/-!
# Strong cardinals and projective sealing: the definitions (Section 4)

* `IsStrongC κ`: `κ` is a strong cardinal.
* `ProjElem E`: `V[G]_{ω+1} ≺ V[H]_{ω+1}`.
* `ProjSealed V`: projective sealing holds in `V`.
* `ProjSealed.isElemSub`: then `V_{ω+1} ≺ V[H]_{ω+1}` for every generic extension `V[H]` of `V`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-- `κ` is a **strong cardinal**: for every ordinal `l` there is an elementary embedding with critical
point `κ` that sends `κ` above `l` and has a target that contains `V_l`. The embedding is given by its
restriction to a level `V_θ` with `|θ| > κ`. -/
def IsStrongC [IsZF V] (κ : V) : Prop := IsOrd κ ∧ omega ∈ κ ∧ ∀ l, IsOrd l →
  ∃ θ N j, IsOrd θ ∧ ¬ θ ≼ᶜ κ ∧ IsTrans N ∧ IsElemEmb j (Vs θ) N ∧ IsCrit j κ ∧ l ∈ app j κ ∧
    Vs l ⊆ N

@[defn] protected theorem DP.isStrongC [IsZF V] {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsStrongC (f c) := by unfold IsStrongC; prove_def

/-- The inclusion `V[G]_{ω+1} ≺ V[H]_{ω+1}`, for `V` in the role of `V[G]`, `W` in the role of `V[H]`,
and the inclusion `E`. -/
def ProjElem [IsZF V] {W : Type u} [L.Structure W] [IsZF W] (E : EndEmb V W) : Prop :=
  IsElemSub (E (Vs (succ omega))) (Vs (succ omega))

variable (V) in
/-- **Projective sealing** (Remark 4.4): if `V[G] ⊆ V[H]` are generic extensions of `V` then
`V[G]_{ω+1} ≺ V[H]_{ω+1}`. -/
def ProjSealed [IsZFC V] : Prop :=
  ∀ (ℙ 𝕎 : ForcingNotion V) (G : Generic ℙ) (H : Generic 𝕎) (E : EndEmb G.Ext H.Ext),
    (∀ x, E (G.chkEmb x) = H.chkEmb x) → ProjElem E

/-- If projective sealing holds in `V`, then `V_{ω+1} ≺ V[H]_{ω+1}` for every generic extension `V[H]`: the
universe `V` is an extension of itself by the forcing notion with one condition. -/
theorem ProjSealed.isElemSub [IsZFC V] (h : ProjSealed V) {𝕎 : ForcingNotion V} (H : Generic 𝕎) :
    IsElemSub (H.chkEmb (Vs (succ omega))) (Vs (succ omega)) := by
  let T : Generic (prTriv V) := prTrivG
  have hg : ∀ q, H.chkEmb q ∈ H.chkEmb (prTriv V).P ↔ q ∈ T := fun q => H.chkEmb.mem_iff
  let E : EndEmb T.Ext H.Ext := Generic.evEmb H.chkEmb hg
  have hE : ∀ x, E (T.chkEmb x) = H.chkEmb x := fun x => Generic.evEmb_chk H.chkEmb hg x
  have h1 : T.chkEmb (Vs (succ omega)) = Vs (succ omega) := T.chkEmb.eq_of fun w => by
    obtain ⟨x, rfl⟩ := pr_chk_surjective T w
    have h2 := T.chkEmb.mem_Vs_iff (α := succ omega) (x := x) isOrd_omega.succ
    rw [T.chkEmb.map_succ, T.chkEmb.map_omega] at h2
    rw [h2]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, h3⟩ => T.chkEmb.inj h3 ▸ hy⟩
  have h3 := h _ _ T H E hE
  rwa [ProjElem, ← h1, hE] at h3

end Woodin2019
