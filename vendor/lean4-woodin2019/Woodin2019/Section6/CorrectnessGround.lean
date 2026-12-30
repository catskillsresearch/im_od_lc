module

public import Woodin2019.Section6.Uniqueness

/-!
# Definability of a model in a larger model

Let `e : V → U` be an embedding of `V` as a transitive class of `U` that contains the ordinals of `U`. If
the class `e[V]` has the `δ`-cover and the `δ`-approximation property in `U`, for an uncountable regular
cardinal `δ` of `U`, then `e[V]` is an inner model of `U`: it is definable in `U` with a parameter
(`isInnerModel_crRange`). This is the theorem of Laver and Woodin on the definability of the ground model,
with the proof of Hamkins by the cover and approximation properties.

* `crRange e`: the class `e[V]`.
* `IsCoverSet A p δ`: the closure properties of a set `A` that the proof uses. The set `p` contains the
  elements of `A` that are relations on an ordinal in `p`. The sets `e(V_Θ)` have these properties, and
  every relation on an ordinal that belongs to such a set `A` belongs to `e[V]`
  (`IsCoverSet.rel_mem`), by the argument of Lemma 6.12.

## References

* R. Laver, *Certain very large cardinals are not created in small forcing extensions*, 2007.
* J. D. Hamkins, *Extensions with the approximation and cover properties have no new large cardinals*,
  2003.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Defs

variable {V U : Type u} [L.Structure V] [L.Structure U] {n : ℕ}

/-- The class of the images of the elements of `V` under the embedding `e : V → U`. -/
def crRange (e : EndEmb V U) (x : U) : Prop := ∃ v, x = e v

variable [IsZF U]

/-- The closure properties of a set `A` from which the argument of Lemma 6.12 shows that the relations
on ordinals in `A` belong to a class with the `δ`-cover and the `δ`-approximation property. -/
def IsCoverSet (A p δ : U) : Prop :=
  (∀ θ σ, IsOrd θ → θ ∈ A → σ ⊆ θ → SizeLt σ δ → ∃ τ, τ ∈ A ∧ τ ⊆ θ ∧ σ ⊆ τ ∧ SizeLt τ δ) ∧
  (∀ θ T, IsOrd θ → θ ∈ A → (∀ ξ, ξ ∈ δ → app T ξ ∈ A ∧ app T ξ ⊆ θ) →
    (∀ ξ η, η ∈ δ → ξ ∈ η → app T ξ ⊆ app T η) → bigU δ (app T) ∈ A) ∧
  ∀ τ E, τ ∈ A → E ∈ A → (∀ a, a ∈ τ → IsOrd a) → col τ τ ∈ p → relCol τ E ∈ p

@[defn] protected theorem DP.isRelCollapse {f g h : (Fin n → U) → U} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => IsRelCollapse (f c) (g c) (h c) := by
  unfold IsRelCollapse; prove_def

@[defn] protected theorem DP.isCoverSet {f g h : (Fin n → U) → U} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => IsCoverSet (f c) (g c) (h c) := by
  unfold IsCoverSet; prove_def

end Defs

variable {V U : Type u} [L.Structure V] [L.Structure U]

/-- The embedding `e : V → U` as an isomorphism of `V` with the class `e[V]`. -/
noncomputable def crRangeEquiv [IsZF V] [IsZF U] (e : EndEmb V U) : V ≃[L] classSub (crRange e) :=
  equivOfMem (Equiv.ofBijective (fun v => (⟨e v, v, rfl⟩ : classSub (crRange e)))
    ⟨fun _ _ h => e.inj (congrArg Subtype.val h), fun ⟨_, v, hv⟩ => ⟨v, Subtype.ext hv.symm⟩⟩)
    fun x y => by rw [← SetModel.coe_mem_coe]; exact e.mem_iff

/-- Every ordinal is less than a limit ordinal. -/
theorem cr_exists_isLim [IsZF V] {α : V} (hα : IsOrd α) : ∃ μ : V, IsLim μ ∧ α ∈ μ :=
  let ⟨μ, h1, h2, _⟩ := exists_add_omega hα
  ⟨μ, h1, h2⟩

theorem map_relCol [IsZF V] [IsZF U] (e : EndEmb V U) (τ E : V) :
    e (relCol τ E) = relCol (e τ) (e E) := e.eq_of fun u => by
  rw [mem_relCol]
  constructor
  · rintro ⟨a, b, ha, hb, h, rfl⟩
    obtain ⟨a, ha', rfl⟩ := e.mem_map.1 ha
    obtain ⟨b, hb', rfl⟩ := e.mem_map.1 hb
    rw [← e.map_opair, e.mem_iff] at h
    exact ⟨opair (col τ a) (col τ b), mem_relCol.2 ⟨a, b, ha', hb', h, rfl⟩, by
      rw [e.map_opair, e.map_col, e.map_col]⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, b, ha, hb, h, rfl⟩ := mem_relCol.1 hw
    exact ⟨e a, e b, e.mem_iff.2 ha, e.mem_iff.2 hb, by rw [← e.map_opair]; exact e.mem_iff.2 h, by
      rw [e.map_opair, e.map_col, e.map_col]⟩

theorem map_relPull [IsZF V] [IsZF U] (e : EndEmb V U) (τ F : V) :
    e (relPull τ F) = relPull (e τ) (e F) := e.eq_of fun u => by
  constructor
  · intro hu
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_sep).1 hu).1
    obtain ⟨-, h⟩ := opair_mem_relPull.1 hu
    obtain ⟨a, ha', rfl⟩ := e.mem_map.1 ha
    obtain ⟨b, hb', rfl⟩ := e.mem_map.1 hb
    rw [← e.map_col, ← e.map_col, ← e.map_opair, e.mem_iff] at h
    exact ⟨opair a b, opair_mem_relPull.2 ⟨⟨ha', hb'⟩, h⟩, by rw [e.map_opair]⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_sep).1 hw).1
    obtain ⟨-, h⟩ := opair_mem_relPull.1 hw
    rw [e.map_opair]
    refine opair_mem_relPull.2 ⟨⟨e.mem_iff.2 ha, e.mem_iff.2 hb⟩, ?_⟩
    rw [← e.map_col, ← e.map_col, ← e.map_opair, e.mem_iff]; exact h

section Main

variable [IsZFC V] [IsZFC U] {e : EndEmb V U} {δ p A : U}

/-- **The main step.** Let `e[V]` have the `δ`-cover and the `δ`-approximation property, and let `A` be a set
with the closure properties `IsCoverSet A p δ`, for a set `p ⊆ e[V]` that contains the ordinals less than
`δ⁺`. Then every relation on an ordinal that belongs to `A` belongs to `e[V]`. A chain of length `δ` of
small covers, alternately in `e[V]` and in `A`, has a union `τ` that belongs to both, and the image of the
relation under the transitive collapse of `τ` belongs to `p`. -/
theorem IsCoverSet.rel_mem (hA : IsCoverSet A p δ) (hδ : IsReg δ) (hω : omega ∈ δ)
    (hc : HasCover (crRange e) δ) (ha : HasApprox (crRange e) δ) (hp : ∀ x, x ∈ p → crRange e x)
    (hp' : cardSucc δ ⊆ p) {θ : V} {E : U} (hθ : IsOrd θ) (hAθ : e θ ∈ A) (hE : E ∈ A)
    (hEθ : E ⊆ prod (e θ) (e θ)) : crRange e E := by
  have hθ' : IsOrd (e θ) := e.isOrd_iff.2 hθ
  have hS := hδ.smallCard hω
  have hδO : IsOrd δ := hδ.1.1
  have htr : ∀ {x y : U}, crRange e x → y ∈ x → crRange e y := by
    rintro _ y ⟨v, rfl⟩ hy
    obtain ⟨w, -, rfl⟩ := e.mem_map.1 hy
    exact ⟨w, rfl⟩
  have hin : ∀ {x y : U}, crRange e x → crRange e y → crRange e (x ∩ y) := by
    rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩; exact ⟨v ∩ w, (e.map_inter v w).symm⟩
  refine ha E (fun x hx => htr ⟨prod θ θ, (e.map_prod θ θ).symm⟩ (hEθ x hx)) fun s hs hsδ => ?_
  -- the field `σ` of the small part of `E`
  obtain ⟨σ, hσθ, hσ, hσ'⟩ := exists_small_field hδ hω hEθ hsδ
  have hdom : ∀ x, x ∈ sep (power (e θ)) (fun x => SizeLt x δ) ↔ x ⊆ e θ ∧ SizeLt x δ := fun x => by
    rw [mem_sep, mem_power]
  obtain ⟨C, -, hC⟩ := exists_fn (R := fun x τ => τ ∈ e (power θ) ∧ x ⊆ τ ∧ SizeLt τ δ)
    (sep (power (e θ)) fun x => SizeLt x δ) fun x hx => by
      obtain ⟨h1, h2⟩ := (hdom x).1 hx
      obtain ⟨_, ⟨t, rfl⟩, h4, h5⟩ := hc x (fun y hy => htr ⟨θ, rfl⟩ (h1 y hy)) h2
      refine ⟨e (t ∩ θ), e.mem_iff.2 (mem_power.2 fun y hy => (mem_inter.1 hy).2), ?_, ?_⟩ <;>
        rw [e.map_inter]
      · exact fun y hy => mem_inter.2 ⟨h4 y hy, h1 y hy⟩
      · exact SmallCard.subset (fun y hy => (mem_inter.1 hy).1) h5
  obtain ⟨D, -, hD⟩ := exists_fn (R := fun x τ => τ ∈ A ∧ τ ⊆ e θ ∧ x ⊆ τ ∧ SizeLt τ δ)
    (sep (power (e θ)) fun x => SizeLt x δ) fun x hx => by
      obtain ⟨h1, h2⟩ := (hdom x).1 hx
      exact hA.1 (e θ) x hθ' hAθ h1 h2
  have hC1 : ∀ x, x ⊆ e θ → SizeLt x δ → crRange e (app C x) ∧ app C x ⊆ e θ ∧ x ⊆ app C x ∧
      SizeLt (app C x) δ := fun x h1 h2 => by
    obtain ⟨h3, h4, h5⟩ := hC x ((hdom x).2 ⟨h1, h2⟩)
    obtain ⟨t, ht, h6⟩ := e.mem_map.1 h3
    exact ⟨⟨t, h6⟩, h6 ▸ e.subset_iff.2 (mem_power.1 ht), h4, h5⟩
  -- the chain
  let T : U → U := recV fun α g => app D (app C (σ ∪ bigU α (app g)))
  have hTd : ∀ {m : ℕ} {f : (Fin m → U) → U}, DT f → DT fun c => T (f c) := fun hf => by
    change DT fun c => recV _ _; prove_def
  let S : U → U := fun α => app C (σ ∪ bigU α T)
  have hSd : ∀ {m : ℕ} {f : (Fin m → U) → U}, DT f → DT fun c => S (f c) := fun hf => by
    change DT fun c => app C (σ ∪ bigU _ T); prove_def
  have hT : ∀ α, T α = app D (S α) := fun α => by
    change recV _ α = app D (app C _)
    rw [recV_eq]
    congr 3
    exact bigU_congr fun β hβ => app_lam hβ
  have key : ∀ α, IsOrd α → α ∈ δ → T α ∈ A ∧ (T α ⊆ e θ ∧ SizeLt (S α) δ ∧
      SizeLt (T α) δ) ∧ (σ ⊆ S α ∧ S α ⊆ T α) ∧ ∀ β, β ∈ α → T β ⊆ S α := by
    intro α hα
    refine IsOrd.induction (P := fun α => α ∈ δ → T α ∈ A ∧ (T α ⊆ e θ ∧
      SizeLt (S α) δ ∧ SizeLt (T α) δ) ∧ (σ ⊆ S α ∧ S α ⊆ T α) ∧ ∀ β, β ∈ α → T β ⊆ S α)
      (fun α hα ih hαδ => ?_) hα
    have h1 := hC1 (σ ∪ bigU α T) (fun x hx => ?_) ?_
    · have h2 := hD (S α) ((hdom _).2 ⟨h1.2.1, h1.2.2.2⟩)
      rw [← hT] at h2
      exact ⟨h2.1, ⟨h2.2.1, h1.2.2.2, h2.2.2.2⟩, ⟨fun x hx => h1.2.2.1 x
        (mem_union.2 (.inl hx)), h2.2.2.1⟩, fun β hβ x hx => h1.2.2.1 x
        (mem_union.2 (.inr ((mem_bigU).2 ⟨β, hβ, hx⟩)))⟩
    · rcases mem_union.1 hx with hx | hx
      · exact hσθ x hx
      · obtain ⟨β, hβ, hx⟩ := (mem_bigU).1 hx
        exact (ih β hβ (hδO.trans hβ hαδ)).2.1.1 x hx
    · exact hS.union hσ (hS.bigU ⟨α, hαδ, .refl α⟩ (hTd (.var 0)) fun β hβ =>
        (ih β hβ (hδO.trans hβ hαδ)).2.1.2.2)
  replace key := fun α hα => key α (hδO.mem hα) hα
  have hSN : ∀ α, α ∈ δ → crRange e (S α) := fun α hα =>
    (hC1 _ (fun x hx => (key α hα).2.1.1 x (by
      rcases mem_union.1 hx with hx | hx
      · exact (key α hα).2.2.1.2 x ((key α hα).2.2.1.1 x hx)
      · obtain ⟨β, hβ, hx⟩ := (mem_bigU).1 hx
        exact (key α hα).2.2.1.2 x ((key α hα).2.2.2 β hβ x hx)))
      (hS.union hσ (hS.bigU ⟨α, hα, .refl α⟩ (hTd (.var 0)) fun β hβ =>
        (key β (hδO.trans hβ hα)).2.1.2.2))).1
  have hlim := hδ.isCard.isLim (hδO.1 _ hω)
  -- the union of the chain belongs to `e[V]` and to `A`
  have hτT : bigU δ (app (lam δ T)) = bigU δ T := bigU_congr fun β hβ => app_lam hβ
  have hτS : bigU δ (app (lam δ S)) = bigU δ T := SetModel.ext fun x => by
    rw [mem_bigU, mem_bigU]
    constructor
    · rintro ⟨ξ, hξ, hx⟩
      rw [app_lam hξ] at hx
      exact ⟨ξ, hξ, (key ξ hξ).2.2.1.2 x hx⟩
    · rintro ⟨ξ, hξ, hx⟩
      have h1 := hlim.2.2 ξ hξ
      exact ⟨succ ξ, h1, by
        rw [app_lam h1]; exact (key _ h1).2.2.2 ξ (mem_succ.2 (.inr rfl)) x hx⟩
  have hSmono : ∀ ξ η, η ∈ δ → ξ ∈ η → app (lam δ S) ξ ⊆ app (lam δ S) η := fun ξ η hη hξ x hx => by
    rw [app_lam (hδO.trans hξ hη)] at hx
    rw [app_lam hη]
    exact (key η hη).2.2.2 ξ hξ x ((key ξ (hδO.trans hξ hη)).2.2.1.2 x hx)
  have hNτ : crRange e (bigU δ T) := by
    refine hτS ▸ ha _ (fun x hx => ?_) fun s hs hsδ => ?_
    · obtain ⟨ξ, hξ, hx⟩ := (mem_bigU).1 hx
      rw [app_lam hξ] at hx
      exact htr (hSN ξ hξ) hx
    · obtain ⟨η, hη, he⟩ := exists_inter_eq hδ hω hSmono hsδ
      rw [app_lam hη] at he
      exact he ▸ hin (hSN η hη) hs
  have hPτ : bigU δ T ∈ A := hτT ▸ hA.2.1 (e θ) (lam δ T) hθ' hAθ
    (fun ξ hξ => by rw [app_lam hξ]; exact ⟨(key ξ hξ).1, (key ξ hξ).2.1.1⟩)
    fun ξ η hη hξ x hx => by
      rw [app_lam (hδO.trans hξ hη)] at hx
      rw [app_lam hη]
      exact (key η hη).2.2.1.2 x ((key η hη).2.2.2 ξ hξ x hx)
  have hτθ : bigU δ T ⊆ e θ := fun x hx => by
    obtain ⟨ξ, hξ, hx⟩ := (mem_bigU).1 hx
    exact (key ξ hξ).2.1.1 x hx
  have hωδ : omega ⊆ δ := hδO.1 _ hω
  have hτδ : bigU δ T ≼ᶜ δ := bigU_leC_card (leC_of_subset hωδ) (.refl δ) (hTd (.var 0))
    fun ξ hξ => by
      obtain ⟨α, hα, h1⟩ := (key ξ hξ).2.1.2.2
      exact h1.trans (leC_of_subset (hδO.1 _ hα))
  have hστ : σ ⊆ bigU δ T := fun x hx => by
    have h0 : (∅ : U) ∈ δ := hωδ _ empty_mem_omega
    exact (mem_bigU).2 ⟨∅, h0, (key _ h0).2.2.1.2 x ((key _ h0).2.2.1.1 x hx)⟩
  generalize bigU δ T = τ at hNτ hPτ hτθ hτδ hστ
  -- the collapse of `τ`
  have hτO : ∀ a, a ∈ τ → IsOrd a := fun a h => hθ'.mem (hτθ a h)
  have hβ : col τ τ ∈ cardSucc δ := by
    refine ((cardSucc_spec (leC_of_subset hωδ)).2 _).2 ⟨isOrd_otp hτO, LeC.trans ?_ hτδ⟩
    rw [col_eq]
    exact (repl_leC _).trans (leC_of_subset fun x hx => (mem_inter.1 hx).1)
  obtain ⟨f, hf⟩ := hp _ (hA.2.2 τ E hPτ hE hτO (hp' _ hβ))
  obtain ⟨t, rfl⟩ := hNτ
  have h1 := map_relPull e t f
  rw [← hf, relPull_relCol hτO] at h1
  rw [inter_eq_of_subset_prod (Subset.trans hσ' fun w hw => by
    obtain ⟨a, b, h2, h3, rfl⟩ := mem_prod.1 hw
    exact opair_mem_prod.2 ⟨hστ a h2, hστ b h3⟩)]
  exact hin ⟨_, h1.symm⟩ hs

/-- If a relation on an ordinal belongs to `e[V]`, then the values of its collapse belong to `e[V]`. -/
theorem crRange_app_collapse {θ E : V} {c α : U} (hc : IsRelCollapse (e θ) (e E) c) (hα : α ∈ e θ) :
    crRange e (app c α) := by
  -- the relation is well-founded in `V`, by the rank of the values of `c`
  obtain ⟨d, hd⟩ := exists_collapse (S := θ) (R := fun b a => opair b a ∈ E) (by prove_def)
    fun B hB ⟨x₀, hx₀⟩ => by
      obtain ⟨γ, -, ⟨x, hx, h1⟩, hmin⟩ := (isOrd_rk (app c (e x₀))).exists_least
        (P := fun γ => ∃ y, y ∈ e B ∧ rk (app c y) = γ) ⟨_, e.mem_iff.2 hx₀, rfl⟩
      obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
      refine ⟨x, hx', fun y hy h2 => hmin (rk (app c (e y))) ?_ ⟨_, e.mem_iff.2 hy, rfl⟩⟩
      rw [← h1]
      exact rk_mem ((hc.2 _ (e.mem_iff.2 (hB x hx')) _).2 ⟨e y, e.mem_iff.2 (hB y hy), by
        rw [← e.map_opair]; exact e.mem_iff.2 h2, rfl⟩)
  have key : ∀ x, ∀ a, a ∈ e θ → app c a = x → app (e d) a = x := by
    refine mem_induction (P := fun x => ∀ a, a ∈ e θ → app c a = x → app (e d) a = x)
      (by prove_def) fun x ih a ha hx => SetModel.ext fun z => ?_
    subst hx
    rw [hc.2 a ha]
    obtain ⟨a, ha', rfl⟩ := e.mem_map.1 ha
    rw [← e.map_app, e.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨b, hb, h, rfl⟩ := (hd a ha' w).1 hw
      have h2 : opair (e b) (e a) ∈ e E := by rw [← e.map_opair]; exact e.mem_iff.2 h
      refine ⟨e b, e.mem_iff.2 hb, h2, ?_⟩
      rw [e.map_app]
      exact ih _ ((hc.2 _ ha _).2 ⟨_, e.mem_iff.2 hb, h2, rfl⟩) _ (e.mem_iff.2 hb) rfl
    · rintro ⟨b, hb, h, rfl⟩
      obtain ⟨b, hb', rfl⟩ := e.mem_map.1 hb
      refine ⟨app d b, (hd a ha' _).2 ⟨b, hb', e.mem_iff.1 (by rw [e.map_opair]; exact h), rfl⟩, ?_⟩
      rw [e.map_app]
      exact (ih _ ((hc.2 _ ha _).2 ⟨_, hb, h, rfl⟩) _ hb rfl).symm
  obtain ⟨a, -, rfl⟩ := e.mem_map.1 hα
  exact ⟨app d a, (key _ _ hα rfl).symm.trans (e.map_app d a).symm⟩

/-- The set `e(V_Θ)` has the closure properties `IsCoverSet A p δ`, for `p = e(V_μ)` and limit ordinals
`μ` and `Θ` with `μ ≤ Θ`. -/
theorem isCoverSet_map_Vs (hδ : IsReg δ) (hω : omega ∈ δ) (hc : HasCover (crRange e) δ)
    (ha : HasApprox (crRange e) δ) {μ Θ : V} (hμ : IsLim μ) (hΘ : IsLim Θ) :
    IsCoverSet (e (Vs Θ)) (e (Vs μ)) δ := by
  have htr : ∀ {x : U} {v : V}, x ∈ e v → crRange e x := fun hy => by
    obtain ⟨w, -, rfl⟩ := e.mem_map.1 hy
    exact ⟨w, rfl⟩
  refine ⟨fun θ σ hθ hθA hσ hs => ?_, fun θ T hθ hθA hT hmono => ?_, fun τ E hτ hE hO hτμ => ?_⟩
  · obtain ⟨θ, hθ', rfl⟩ := e.mem_map.1 hθA
    obtain ⟨_, ⟨t, rfl⟩, h1, h2⟩ := hc σ (fun x hx => htr (hσ x hx)) hs
    refine ⟨e (t ∩ θ), e.mem_iff.2 (isTrans_mem_Vs hΘ (fun x hx => (mem_inter.1 hx).2) hθ'), ?_⟩
    rw [e.map_inter]
    exact ⟨fun x hx => (mem_inter.1 hx).2, fun x hx => mem_inter.2 ⟨h1 x hx, hσ x hx⟩,
      SmallCard.subset (fun x hx => (mem_inter.1 hx).1) h2⟩
  · obtain ⟨θ, hθ', rfl⟩ := e.mem_map.1 hθA
    have h1 : bigU δ (app T) ⊆ e θ := fun x hx => by
      obtain ⟨ξ, hξ, hx⟩ := (mem_bigU).1 hx
      exact (hT ξ hξ).2 x hx
    obtain ⟨t, ht⟩ : crRange e (bigU δ (app T)) := by
      refine ha _ (fun x hx => htr (h1 x hx)) fun s hs hsδ => ?_
      obtain ⟨η, hη, he⟩ := exists_inter_eq hδ hω hmono hsδ
      obtain ⟨a, h2⟩ := htr (hT η hη).1
      obtain ⟨s, rfl⟩ := hs
      exact ⟨a ∩ s, by rw [he, h2, e.map_inter]⟩
    rw [ht]
    exact e.mem_iff.2 (isTrans_mem_Vs hΘ (e.subset_iff.1 (ht ▸ h1)) hθ')
  · obtain ⟨τ, -, rfl⟩ := e.mem_map.1 hτ
    obtain ⟨E, -, rfl⟩ := e.mem_map.1 hE
    rw [← e.map_col, e.mem_iff] at hτμ
    rw [← map_relCol]
    refine e.mem_iff.2 (isTrans_mem_Vs hμ (fun w hw => ?_) (prod_mem_Vs hμ hτμ hτμ))
    obtain ⟨a, b, h1, h2, -, rfl⟩ := mem_relCol.1 hw
    exact opair_mem_prod.2 ⟨col_mem_col h1 h1, col_mem_col h2 h2⟩

/-- **Definability of the ground model** (Laver, Woodin). Let `e : V → U` be an embedding of `V` as a
transitive class of `U` that contains the ordinals of `U`. If `e[V]` has the `δ`-cover and the
`δ`-approximation property, for an uncountable regular cardinal `δ` of `U`, then `e[V]` is an inner model
of `U`. In particular it is definable in `U` with a parameter. -/
theorem isInnerModel_crRange (hO : ∀ a : U, IsOrd a → ∃ b, a = e b) (hδ : IsReg δ) (hω : omega ∈ δ)
    (hc : HasCover (crRange e) δ) (ha : HasApprox (crRange e) δ) : IsInnerModel (crRange e) := by
  have hreg := cardSucc_spec (leC_of_subset (hδ.1.1.1 _ hω))
  obtain ⟨μ₀, hμ₀⟩ := hO _ hreg.1.isOrd
  have hμ₀O : IsOrd μ₀ := e.isOrd_iff.1 (hμ₀ ▸ hreg.1.isOrd)
  obtain ⟨μ, hμ, hμ₀μ⟩ := cr_exists_isLim hμ₀O
  have hiff : ∀ x, crRange e x ↔ ∃ θ E c A, IsOrd θ ∧ IsRelCollapse θ E c ∧
      (∃ α, α ∈ θ ∧ app c α = x) ∧ θ ∈ A ∧ E ∈ A ∧ E ⊆ prod θ θ ∧ IsCoverSet A (e (Vs μ)) δ := by
    intro x
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨θ, E, c, h1, -, -, h2, h3, ⟨α, h4, h5⟩, -⟩ :=
        (isInnerModel_true (V := V)).exists_code (x := v) trivial
      obtain ⟨Θ, hΘ, h6⟩ := cr_exists_isLim (isOrd_rk (opair θ E))
      have h7 : opair θ E ∈ Vs Θ := (mem_Vs hΘ.1).2 h6
      obtain ⟨h8, h9⟩ := (isTrans_Vs hΘ.1).of_opair_mem h7
      refine ⟨e θ, e E, e c, e (Vs Θ), e.isOrd_iff.2 h1, ⟨e.isFn_iff.2 h3.1, ?_⟩,
        ⟨e α, e.mem_iff.2 h4, by rw [← e.map_app, h5]⟩, e.mem_iff.2 h8, e.mem_iff.2 h9,
        by rw [← e.map_prod]; exact e.subset_iff.2 h2, isCoverSet_map_Vs hδ hω hc ha hμ hΘ⟩
      refine e.forall_mem.2 fun a ha z => ?_
      rw [← e.map_app, e.mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨b, hb, h, rfl⟩ := (h3.2 a ha w).1 hw
        exact ⟨e b, e.mem_iff.2 hb, by rw [← e.map_opair]; exact e.mem_iff.2 h, e.map_app c b⟩
      · rintro ⟨b, hb, h, rfl⟩
        obtain ⟨b, hb', rfl⟩ := e.mem_map.1 hb
        exact ⟨app c b, (h3.2 a ha _).2 ⟨b, hb', e.mem_iff.1 (by rw [e.map_opair]; exact h), rfl⟩,
          (e.map_app c b).symm⟩
    · rintro ⟨θ, E, c, A, hθ, h1, ⟨α, hα, rfl⟩, h2, h3, h4, h5⟩
      obtain ⟨θ, rfl⟩ := hO θ hθ
      obtain ⟨E, rfl⟩ := h5.rel_mem hδ hω hc ha (fun x hx => by
        obtain ⟨w, -, rfl⟩ := e.mem_map.1 hx
        exact ⟨w, rfl⟩) (fun x hx => by
          rw [hμ₀] at hx
          obtain ⟨w, hw, rfl⟩ := e.mem_map.1 hx
          exact e.mem_iff.2 (ord_mem_Vs hμ (hμ.1.trans hw hμ₀μ))) (e.isOrd_iff.1 hθ) h2 h3 h4
      exact crRange_app_collapse h1 hα
  refine ⟨?_, ?_, hO, ?_⟩
  · simp only [hiff]
    prove_def
  · rintro _ y ⟨v, rfl⟩ hy
    obtain ⟨w, -, rfl⟩ := e.mem_map.1 hy
    exact ⟨w, rfl⟩
  · exact IsZFC.of_equiv (W := V) (crRangeEquiv e)

end Main

end Woodin2019
