module

public import SetModel.Suslin.LargerModel
public import Woodin2019.Section2.ConstructibleUB

/-!
# A larger model of determinacy above `L(A, ℝ)`

Let there be a proper class of Woodin cardinals, and let `A` be universally Baire. By Theorem 2.4(1)
the sets of reals of `L(A, ℝ)` are universally Baire.

* `ub_exists_semiscales`: some universally Baire set `B` carries a semiscale with universally Baire
  relations, its complement does so as well, and every set of reals of `L(A, ℝ)` is a continuous
  preimage of `B`.
* `ub_exists_larger`: there is a universally Baire set `C` such that `L(A, ℝ) ⊆ L(C, ℝ)` and every set
  of reals of `L(A, ℝ)` is Suslin and co-Suslin in `L(C, ℝ)`.

## References

* P. B. Larson, *Extensions of the axiom of determinacy*.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {A : V}

/-- The set `B` and its complement carry semiscales with universally Baire relations, and every set of
reals of `L(A, ℝ)` is a continuous preimage of `B`. -/
def UbSemi (V : Type u) [L.Structure V] [IsZF V] (A B R₁ R₂ ψ₁ ψ₂ : V) : Prop :=
  IsUB B ∧ IsUB R₁ ∧ IsUB R₂ ∧ (IsSemiscale ψ₁ B ∧ CodesRel R₁ ψ₁ B) ∧
    (IsSemiscale ψ₂ (Rl V \ B) ∧ CodesRel R₂ ψ₂ (Rl V \ B)) ∧ ((∃ b, b ∈ B) ∧ ∃ c, c ∈ Rl V \ B) ∧
      ∀ F, InL (opair A (Rl V)) F → F ⊆ Rl V → ∃ f, IsCts f ∧ F = pre (Rl V) f B

/-- The existence of `UbSemi` in countable models. Some universally Baire set is not in `L(A, ℝ)`,
because not every set of reals of `L(A, ℝ)` is Suslin there, and by the Wadge lemma every set of reals
of `L(A, ℝ)` is a continuous preimage of it. -/
theorem ub_exists_semiscales_countable [Countable V] (hW : ManyWoodin V) (hA : IsUB A) :
    ∃ B R₁ R₂ ψ₁ ψ₂, UbSemi V A B R₁ R₂ ψ₁ ψ₂ := by
  have hSA : ∀ F, InL (opair A (Rl V)) F → F ⊆ Rl V → IsUB F :=
    fun F hF hFR => theorem2_4_1 hW hA hFR hF
  obtain ⟨e, hev⟩ : ∃ e : EndEmb (classSub (InL (opair A (Rl V)))) V, ∀ z, e z = z :=
    ⟨InL.emb _, fun _ => rfl⟩
  have he : e (Rl _) = Rl V := (hev _).trans (InL.coe_Rl A)
  -- a universally Baire set `B` that is not in `L(A, ℝ)`
  obtain ⟨B, hB, hBA⟩ : ∃ B : V, IsUB B ∧ ¬ InL (opair A (Rl V)) B := by
    by_contra hcon
    push Not at hcon
    have h1 := InL.ad hW hSA
    obtain ⟨E, hE, h2⟩ := h1.exists_not_isSuslin (A := InL.set A) fun E _ => InL.isODR hA.1 E
    have h3 := e.subset_iff.2 hE
    rw [he] at h3
    obtain ⟨R, hR, ψ, hψ, h4⟩ :=
      (hSA (e E) (by rw [hev]; exact E.property) h3).exists_semiscale hW
    obtain ⟨ψ', h5, -⟩ := e.exists_isSemiscale he (B := E) (R := ⟨R, hcon R hR⟩) hψ (by rwa [hev])
    exact h2 (h5.isSuslin h1.ccRl)
  obtain ⟨R₁, hR₁, ψ₁, hψ₁, h1⟩ := hB.exists_semiscale hW
  obtain ⟨R₂, hR₂, ψ₂, hψ₂, h2⟩ := hB.compl.exists_semiscale hW
  refine ⟨B, R₁, R₂, ψ₁, ψ₂, hB, hR₁, hR₂, ⟨hψ₁, h1⟩, ⟨hψ₂, h2⟩, ⟨?_, ?_⟩, fun F hF hFR => ?_⟩
  · by_contra h3
    push Not at h3
    refine hBA ?_
    rw [eq_empty_iff.2 h3, ← e.map_empty, hev]
    exact (∅ : classSub (InL (opair A (Rl V)))).property
  · by_contra h3
    push Not at h3
    refine hBA ((Subset.antisymm hB.1 fun x hx => ?_ : B = Rl V) ▸ inL_right _ _)
    by_contra h4
    exact h3 x (mem_sdiff.2 ⟨hx, h4⟩)
  · refine (IsUB.wadge hW (hSA F hF hFR) hB).resolve_right fun ⟨f, hf, h1⟩ => hBA ?_
    obtain ⟨g, -, rfl⟩ := e.exists_isCts he hf
    have h2 : e (SetModel.pre (Rl _) g (Rl _ \ ⟨F, hF⟩)) = B := by
      rw [e.map_pre, e.map_sdiff, he, hev ⟨F, hF⟩, h1]
    rw [← h2, hev]; exact (SetModel.pre (Rl _) g (Rl _ \ ⟨F, hF⟩)).property

theorem ub_exists_semiscales (hW : ManyWoodin V) (hA : IsUB A) :
    ∃ B R₁ R₂ ψ₁ ψ₂, UbSemi V A B R₁ R₂ ψ₁ ψ₂ := by
  refine ub_transfer (P := fun A c => ManyWoodin A → IsUB (c 0) →
    ∃ B R₁ R₂ ψ₁ ψ₂, UbSemi A (c 0) B R₁ R₂ ψ₁ ψ₂) ?_ ?_ ![A] hW hA
  · refine UP.manyWoodin.imp ?_
    unfold UbSemi SetModel.CodesRel SetModel.IsCts SetModel.pre
    prove_up
  · intro W _ _ _ c hW hA
    exact ub_exists_semiscales_countable hW hA

/-- **A larger model.** Let there be a proper class of Woodin cardinals. Then for every universally
Baire set `A` there is a universally Baire set `C` such that `L(A, ℝ) ⊆ L(C, ℝ)`, and every set of
reals of `L(A, ℝ)` is Suslin and co-Suslin in `L(C, ℝ)`. The set `C` codes a set `B` and the relations
of semiscales on `B` and on its complement. -/
theorem ub_exists_larger (hW : ManyWoodin V) (hA : IsUB A) :
    ∃ B : V, IsUB B ∧ ∃ h : ∀ z, InL (opair A (Rl V)) z → InL (opair B (Rl V)) z,
    (clsEmb h fun _ _ hx hy => hx.mem hy).IsLarger := by
  have hSA : ∀ C : V, IsUB C → ∀ F, InL (opair C (Rl V)) F → F ⊆ Rl V → IsUB F :=
    fun C hC F hF hFR => theorem2_4_1 hW hC hFR hF
  obtain ⟨e, hev⟩ : ∃ e : EndEmb (classSub (InL (opair A (Rl V)))) V, ∀ z, e z = z :=
    ⟨InL.emb _, fun _ => rfl⟩
  have he : e (Rl _) = Rl V := (hev _).trans (InL.coe_Rl A)
  obtain ⟨B, R₁, R₂, ψ₁, ψ₂, hB, hR₁, hR₂, ⟨hψ₁, h1⟩, ⟨hψ₂, h2⟩, ⟨⟨b, hb⟩, c, hc⟩, hWa⟩ :=
    ub_exists_semiscales hW hA
  have hbR := hB.1 b hb
  have hcR := (mem_sdiff.1 hc).1
  have h0 := empty_mem_omega (V := V)
  obtain ⟨r₁, hr₁⟩ : ∃ r, r ∈ R₁ := ⟨_, (h1 ∅ b b h0 hb hb).2 (Subset.refl _)⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r, r ∈ R₂ := ⟨_, (h2 ∅ c c h0 hc hc).2 (Subset.refl _)⟩
  have hr₁R := hR₁.1 _ hr₁
  have hr₂R := hR₂.1 _ hr₂
  obtain ⟨C, hC, hmC⟩ := hB.exists_join hR₁ hR₂
  obtain ⟨e', hev'⟩ : ∃ e : EndEmb (classSub (InL (opair C (Rl V)))) V, ∀ z, e z = z :=
    ⟨InL.emb _, fun _ => rfl⟩
  have he' : e' (Rl _) = Rl V := (hev' _).trans (InL.coe_Rl C)
  have hget : ∀ {f D : V}, IsCts f → D ⊆ Rl V → (∀ x, x ∈ Rl V → (app f x ∈ C ↔ x ∈ D)) →
      ∃ d, e' d = D := fun {f D} hf hD h3 => by
    obtain ⟨g, hg, rfl⟩ := e'.exists_isCts he' hf
    refine ⟨SetModel.pre (Rl _) g ⟨C, inL_left C (Rl V)⟩, ?_⟩
    rw [e'.map_pre, he', hev' ⟨C, inL_left C (Rl V)⟩]
    exact SetModel.ext fun x =>
      mem_pre.trans ⟨fun ⟨hx, h5⟩ => (h3 x hx).1 h5, fun hx => ⟨hD x hx, (h3 x (hD x hx)).2 hx⟩⟩
  obtain ⟨b', hb'⟩ := hget (isCts_jn_left (jn_mem hr₁R hr₂R)) hB.1 fun x hx => by
    rw [app_lam hx, hmC x r₁ r₂ hx hr₁R hr₂R, and_iff_left ⟨hr₁, hr₂⟩]
  obtain ⟨s₁, hs₁⟩ := hget ((isCts_jn_right hbR).comp (isCts_jn_left hr₂R)) hR₁.1 fun x hx => by
    rw [app_lam hx, app_lam hx, app_lam (jn_mem hx hr₂R), hmC b x r₂ hbR hx hr₂R, and_iff_right hb,
      and_iff_left hr₂]
  obtain ⟨s₂, hs₂⟩ := hget ((isCts_jn_right hbR).comp (isCts_jn_right hr₁R)) hR₂.1 fun x hx => by
    rw [app_lam hx, app_lam hx, app_lam (jn_mem hr₁R hx), hmC b r₁ x hbR hr₁R hx, and_iff_right hb,
      and_iff_right hr₁]
  have had := InL.ad hW (hSA C hC)
  -- `B` is Suslin and co-Suslin in `L(C, ℝ)`
  have hbS : SCS b' := by
    obtain ⟨ψ, h3, -⟩ := e'.exists_isSemiscale he' (B := b') (R := s₁) (ψ := ψ₁) (by rwa [hb'])
      (by rwa [hb', hs₁])
    obtain ⟨ψ', h4, -⟩ :=
      e'.exists_isSemiscale he' (B := Rl _ \ b') (R := s₂) (ψ := ψ₂)
        (by rwa [e'.map_sdiff, he', hb']) (by rwa [e'.map_sdiff, he', hb', hs₂])
    exact ⟨h3.isSuslin had.ccRl, h4.isSuslin had.ccRl⟩
  have hWb : ∀ F, InL (opair A (Rl V)) F → F ⊆ Rl V → ∃ d, SCS d ∧ e' d = F := fun F hF hFR => by
    obtain ⟨f, hf, rfl⟩ := hWa F hF hFR
    obtain ⟨g, hg, rfl⟩ := e'.exists_isCts he' hf
    exact ⟨_, hbS.pre hg, by rw [e'.map_pre, he', hb']⟩
  have hAC : InL (opair C (Rl V)) A := by
    obtain ⟨d, -, h3⟩ := hWb A (inL_left _ _) hA.1
    rw [← h3, hev']; exact d.property
  have hsub : ∀ z, InL (opair A (Rl V)) z → InL (opair C (Rl V)) z :=
    fun z => InL.trans (InL.opair_mem hAC (inL_right _ _))
  have hcl : ∀ z, e' (clsEmb hsub (fun _ _ hx hy => hx.mem hy) z) = e z := fun z => by
    rw [hev', hev, coe_clsEmb]
  refine ⟨C, hC, hsub, had, InL.dc hC.1, e'.inj ((hcl _).trans (he.trans he'.symm)),
    fun α hα => ⟨⟨α, InL.ord _ ?_⟩, Subtype.ext (coe_clsEmb _ _ _)⟩, fun E hE => ?_⟩
  · rw [← hev' α]; exact e'.isOrd_iff.2 hα
  · have h3 := e.subset_iff.2 hE
    rw [he, hev] at h3
    obtain ⟨d, hd, h4⟩ := hWb E E.property h3
    rwa [← e'.inj (h4.trans ((hev E).symm.trans (hcl E).symm))]

end Woodin2019
