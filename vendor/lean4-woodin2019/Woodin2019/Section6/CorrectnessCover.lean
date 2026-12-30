module

public import Woodin2019.Section6.BukovskyNewSubset
public import Woodin2019.Section6.CorrectnessGround

/-!
# Cover and approximation for generic extensions and intermediate models

The cover and approximation properties of the class `e[V]`, for an embedding `e : V → U` of `V` as a
transitive class of `U` that contains the ordinals of `U`.

* `hasCover_chk`, `hasApprox_chk`: the ground model `V` has both properties in `V[G]`, for a forcing notion
  of size less than the uncountable regular cardinal `δ`.
* `hasCover_comp`, `hasApprox_comp`: the properties of a composition of embeddings.
* `hasCover_of_comp`, `hasApprox_of_comp`: the properties in an intermediate model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Emb

variable {V U : Type u} [L.Structure V] [L.Structure U]

/-- A set of elements of `e[V]` is a subset of an element of `e[V]`. -/
theorem cr_exists_superset [IsZF V] [IsZF U] {e : EndEmb V U} (hO : ∀ a : U, IsOrd a → ∃ b, a = e b)
    {X : U} (hX : ∀ x, x ∈ X → crRange e x) : ∃ B, X ⊆ e B := by
  obtain ⟨β, hβ⟩ := hO _ (isOrd_rk X)
  have hβO : IsOrd β := e.isOrd_iff.1 (hβ ▸ isOrd_rk X)
  refine ⟨Vs β, fun x hx => ?_⟩
  obtain ⟨v, rfl⟩ := hX x hx
  have h1 := rk_mem hx
  rw [hβ, ← e.map_rk, e.mem_iff] at h1
  exact e.mem_iff.2 ((mem_Vs hβO).2 h1)

/-- If `e(δ)` is a cardinal and `e(x)` has size less than `e(δ)`, then `x` has size less than `δ`. -/
theorem cr_sizeLt_of_map [IsZFC V] [IsZF U] {e : EndEmb V U} {x δ : V} (hδ : IsCard (e δ))
    (h : SizeLt (e x) (e δ)) : SizeLt x δ := by
  obtain ⟨μ, hμ, h1, h2⟩ := exists_card x
  refine ⟨μ, ?_, h1⟩
  refine (hμ.1.mem_or_subset (e.isOrd_iff.1 hδ.1)).resolve_right fun h3 => ?_
  obtain ⟨α, hα, h4⟩ := h
  exact hδ.2 α hα ((e.leC ((leC_of_subset h3).trans h2)).trans h4)

end Emb

section Small

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {ℙ : ForcingNotion V} (G : Generic ℙ)
  {δ : V}

omit [Countable V] in
/-- The ground model has the `δ`-cover property in an extension by a forcing notion of size less than
`δ`. -/
theorem hasCover_chk (hδ : SmallCard δ) (hP : SizeLt ℙ.P δ) :
    HasCover (crRange G.chkEmb) (G.chkEmb δ) := fun σ hσ hσδ => by
  obtain ⟨B, hB⟩ := cr_exists_superset
    (fun a ha => let ⟨b, hb⟩ := G.exists_eq_chk_of_isOrd ha; ⟨b, hb.symm⟩) hσ
  obtain ⟨C, -, h1, h2⟩ := IsCC.exists_cover_set hδ (fun A hA => SmallCard.subset hA.1 hP) hB hσδ
  obtain ⟨α, hα, h3⟩ := h1
  exact ⟨_, ⟨C, rfl⟩, h2, _, G.chkEmb.mem_iff.2 hα, G.chkEmb.leC h3⟩

/-- The ground model has the `δ`-approximation property in an extension by a forcing notion of size less
than `δ`. For a set `X` in the extension and a condition `p` that does not decide the elements of `X`, let
`F(p)` be an element for which the statement `F(p) ∈ X` is not decided. The set of the `F(p)` has size less
than `δ`, and a condition of the filter that forces a value for its intersection with `X` decides all
these statements. -/
theorem hasApprox_chk (hP : SizeLt ℙ.P δ) :
    HasApprox (crRange G.chkEmb) (G.chkEmb δ) := fun X hX h => by
  obtain ⟨B, hB⟩ := cr_exists_superset
    (fun a ha => let ⟨b, hb⟩ := G.exists_eq_chk_of_isOrd ha; ⟨b, hb.symm⟩) hX
  obtain ⟨τ, rfl⟩ := G.val_surjective X
  -- the conditions that force `x ∈ X`, and those that force `x ∉ X`
  let Q : V → V → Prop := fun p x => p ∈ ℙ.P ∧ ∀ H : Generic ℙ, p ∈ H → H.chkEmb x ∈ H.val τ
  let Q' : V → V → Prop := fun p x => p ∈ ℙ.P ∧ ∀ H : Generic ℙ, p ∈ H → ¬ H.chkEmb x ∈ H.val τ
  have hU : UP.{u} fun _ (c : Fin 2 → _) => c 0 ∈ c 1 := by prove_up
  have hU' : UP.{u} fun _ (c : Fin 2 → _) => ¬ c 0 ∈ c 1 := by prove_up
  have hQ : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
    fun hf hg => (UP.forced ℙ hU).subst (t := ![_, fun c => chk _, fun _ => τ]) fun i => by
      fin_cases i
      · exact hf
      · exact DT.chk hg
      · exact DT.const _
  have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q' (f c) (g c) :=
    fun hf hg => (UP.forced ℙ hU').subst (t := ![_, fun c => chk _, fun _ => τ]) fun i => by
      fin_cases i
      · exact hf
      · exact DT.chk hg
      · exact DT.const _
  have hdec : ∀ x, ∃ p, p ∈ G ∧ (Q p x ∨ Q' p x) := fun x => by
    by_cases hx : G.chkEmb x ∈ G.val τ
    · obtain ⟨q, hq, h1⟩ := hU.exists_forced G ![chk x, τ] hx
      exact ⟨q, hq, .inl ⟨G.mem_P hq, h1⟩⟩
    · obtain ⟨q, hq, h1⟩ := hU'.exists_forced G ![chk x, τ] hx
      exact ⟨q, hq, .inr ⟨G.mem_P hq, h1⟩⟩
  -- the elements that are not decided
  obtain ⟨F, -, hF⟩ := exists_fn (R := fun p x => (∃ y, y ∈ B ∧ ¬ (Q p y ∨ Q' p y)) →
      x ∈ B ∧ ¬ (Q p x ∨ Q' p x)) ℙ.P fun p _ => by
    by_cases h1 : ∃ y, y ∈ B ∧ ¬ (Q p y ∨ Q' p y)
    · obtain ⟨y, hy⟩ := h1; exact ⟨y, fun _ => hy⟩
    · exact ⟨∅, fun h2 => (h1 h2).elim⟩
  let s : V := repl ℙ.P (app F)
  have hs : SizeLt s δ := SmallCard.repl (by prove_def) hP
  obtain ⟨a, ha⟩ := h (G.chkEmb s) ⟨s, rfl⟩
    (let ⟨α, hα, h3⟩ := hs; ⟨_, G.chkEmb.mem_iff.2 hα, G.chkEmb.leC h3⟩)
  have hU2 : UP.{u} fun _ (c : Fin 3 → _) => c 0 ∩ c 1 = c 2 := by prove_up
  obtain ⟨q, hq, h1⟩ := hU2.exists_forced G ![τ, chk s, chk a] ha
  -- the condition `q` decides every statement `x ∈ X`
  have h2 : ∀ y, y ∈ B → Q q y ∨ Q' q y := by
    by_contra h2
    push Not at h2
    obtain ⟨y, hy, h2⟩ := h2
    obtain ⟨-, h3⟩ := hF q (G.mem_P hq) ⟨y, hy, fun h => h.elim h2.1 h2.2⟩
    have h4 : app F q ∈ s := (mem_repl (by prove_def)).2 ⟨q, G.mem_P hq, rfl⟩
    refine h3 ?_
    by_cases h5 : app F q ∈ a
    · refine .inl ⟨G.mem_P hq, fun H hH => ?_⟩
      have h6 : H.val τ ∩ H.chkEmb s = H.chkEmb a := h1 H hH
      exact (mem_inter.1 (h6 ▸ H.chkEmb.mem_iff.2 h5 : _ ∈ H.val τ ∩ H.chkEmb s)).1
    · refine .inr ⟨G.mem_P hq, fun H hH h7 => h5 ?_⟩
      have h6 : H.val τ ∩ H.chkEmb s = H.chkEmb a := h1 H hH
      exact H.chkEmb.mem_iff.1 (h6 ▸ mem_inter.2 ⟨h7, H.chkEmb.mem_iff.2 h4⟩)
  refine ⟨sep B (Q q), (G.chkEmb.eq_of fun u => ⟨fun hu => ?_, ?_⟩).symm⟩
  · obtain ⟨y, hy, rfl⟩ := G.chkEmb.mem_map.1 (hB u hu)
    exact ⟨y, (mem_sep (hQ (.const _) (.var 0))).2 ⟨hy, (h2 y hy).resolve_right fun h3 =>
      h3.2 G hq hu⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ((mem_sep (hQ (.const _) (.var 0))).1 hy).2.2 G hq

end Small

section Comp

variable {A B C : Type u} [L.Structure A] [L.Structure B] [L.Structure C] [IsZFC A] [IsZFC B] [IsZFC C]
  {f : EndEmb A B} {g : EndEmb B C}

omit [IsZFC A] [IsZFC B] [IsZFC C] in
/-- An intermediate model contains the ordinals of the larger model. -/
theorem cr_ord_of_comp [IsZF A] [IsZF B] [IsZF C] (hO : ∀ a : C, IsOrd a → ∃ b, a = g.comp f b) :
    (∀ a : B, IsOrd a → ∃ b, a = f b) ∧ ∀ a : C, IsOrd a → ∃ b, a = g b := by
  refine ⟨fun a ha => ?_, fun a ha => let ⟨b, hb⟩ := hO a ha; ⟨f b, hb⟩⟩
  obtain ⟨b, hb⟩ := hO (g a) (g.isOrd_iff.2 ha)
  exact ⟨b, g.inj hb⟩

omit [IsZFC A] [IsZFC C] in
/-- The `δ`-cover property of a composition of embeddings. -/
theorem hasCover_comp [IsZF A] [IsZF C] {δ : B} (hO : ∀ a : C, IsOrd a → ∃ b, a = g.comp f b)
    (hδ : IsCard (g δ)) (hf : HasCover (crRange f) δ) (hg : HasCover (crRange g) (g δ)) :
    HasCover (crRange (g.comp f)) (g δ) := fun σ hσ hσδ => by
  obtain ⟨D, hD⟩ := cr_exists_superset hO hσ
  have hσ' : ∀ x, x ∈ σ → crRange g x := fun x hx => let ⟨v, hv⟩ := hσ x hx; ⟨f v, hv⟩
  obtain ⟨_, ⟨t, rfl⟩, h1, h2⟩ := hg σ hσ' hσδ
  obtain ⟨_, ⟨r, rfl⟩, h3, α, hα, h4⟩ := hf (t ∩ f D) (fun x hx => by
    obtain ⟨d, -, rfl⟩ := f.mem_map.1 (mem_inter.1 hx).2; exact ⟨d, rfl⟩)
    (.mono (leC_of_subset fun x hx => (mem_inter.1 hx).1) (cr_sizeLt_of_map hδ h2))
  refine ⟨_, ⟨r, rfl⟩, fun x hx => ?_, _, g.mem_iff.2 hα, g.leC h4⟩
  obtain ⟨d, hd, rfl⟩ := (g.comp f).mem_map.1 (hD x hx)
  exact g.mem_iff.2 (h3 _ (mem_inter.2 ⟨g.mem_iff.1 (h1 _ hx), f.mem_iff.2 hd⟩))

omit [IsZFC A] [IsZFC C] in
/-- The `δ`-approximation property of a composition of embeddings. -/
theorem hasApprox_comp [IsZF A] [IsZF C] {δ : B} (hO : ∀ a : C, IsOrd a → ∃ b, a = g.comp f b)
    (hδ : IsCard (g δ)) (hfc : HasCover (crRange f) δ) (hfa : HasApprox (crRange f) δ)
    (hg : HasApprox (crRange g) (g δ)) : HasApprox (crRange (g.comp f)) (g δ) := fun X hX h => by
  obtain ⟨D, hD⟩ := cr_exists_superset hO hX
  obtain ⟨Y, rfl⟩ : crRange g X := by
    refine hg X (fun x hx => let ⟨v, hv⟩ := hX x hx; ⟨f v, hv⟩) fun s hs hsδ => ?_
    obtain ⟨s, rfl⟩ := hs
    obtain ⟨_, ⟨r, rfl⟩, h3, α, hα, h4⟩ := hfc (s ∩ f D) (fun x hx => by
      obtain ⟨d, -, rfl⟩ := f.mem_map.1 (mem_inter.1 hx).2; exact ⟨d, rfl⟩)
      (.mono (leC_of_subset fun x hx => (mem_inter.1 hx).1) (cr_sizeLt_of_map hδ hsδ))
    obtain ⟨a, ha⟩ := h (g.comp f r) ⟨r, rfl⟩ ⟨_, g.mem_iff.2 hα, g.leC h4⟩
    refine ⟨f a ∩ s, SetModel.ext fun x => ?_⟩
    rw [g.map_inter]
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨h5, h6⟩ := mem_inter.1 hx
      refine mem_inter.2 ⟨?_, h6⟩
      change x ∈ g.comp f a
      rw [← ha]
      refine mem_inter.2 ⟨h5, ?_⟩
      obtain ⟨d, hd, rfl⟩ := (g.comp f).mem_map.1 (hD x h5)
      exact g.mem_iff.2 (h3 _ (mem_inter.2 ⟨g.mem_iff.1 h6, f.mem_iff.2 hd⟩))
    · obtain ⟨h5, h6⟩ := mem_inter.1 hx
      change x ∈ g.comp f a at h5
      rw [← ha] at h5
      exact mem_inter.2 ⟨(mem_inter.1 h5).1, h6⟩
  obtain ⟨y, rfl⟩ := hfa Y (fun x hx => by
    obtain ⟨v, hv⟩ := hX _ (g.mem_iff.2 hx)
    exact ⟨v, g.inj hv⟩) fun s hs hsδ => by
      obtain ⟨r, rfl⟩ := hs
      obtain ⟨α, hα, h4⟩ := hsδ
      obtain ⟨a, ha⟩ := h (g.comp f r) ⟨r, rfl⟩ ⟨_, g.mem_iff.2 hα, g.leC h4⟩
      exact ⟨a, g.inj (by rw [g.map_inter]; exact ha)⟩
  exact ⟨y, rfl⟩

omit [IsZFC B] [IsZFC C] in
/-- The `δ`-cover property goes down to intermediate models. -/
theorem hasCover_of_comp [IsZF B] [IsZF C] {δ : A} (hδ : IsCard (g (f δ)))
    (h : HasCover (crRange (g.comp f)) (g (f δ))) : HasCover (crRange f) (f δ) := fun σ hσ hσδ => by
  obtain ⟨α, hα, h1⟩ := hσδ
  obtain ⟨_, ⟨t, rfl⟩, h2, h3⟩ := h (g σ) (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := g.mem_map.1 hx
    obtain ⟨v, rfl⟩ := hσ y hy
    exact ⟨v, rfl⟩) ⟨_, g.mem_iff.2 hα, g.leC h1⟩
  obtain ⟨β, hβ, h4⟩ := cr_sizeLt_of_map (e := g.comp f) hδ h3
  exact ⟨_, ⟨t, rfl⟩, g.subset_iff.1 h2, _, f.mem_iff.2 hβ, f.leC h4⟩

omit [IsZFC A] [IsZFC B] [IsZFC C] in
/-- The `δ`-approximation property goes down to intermediate models. -/
theorem hasApprox_of_comp [IsZF A] [IsZF B] [IsZF C] {δ : B}
    (h : HasApprox (crRange (g.comp f)) (g δ))
    (hs : ∀ x : B, SizeLt (g x) (g δ) → SizeLt x δ) : HasApprox (crRange f) δ := fun X hX h1 => by
  obtain ⟨x, hx⟩ := h (g X) (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := g.mem_map.1 hx
    obtain ⟨v, rfl⟩ := hX y hy
    exact ⟨v, rfl⟩) fun s hs' hsδ => by
      obtain ⟨s, rfl⟩ := hs'
      obtain ⟨a, ha⟩ := h1 (f s) ⟨s, rfl⟩ (hs _ hsδ)
      exact ⟨a, by rw [EndEmb.comp_apply, ← g.map_inter, ha]; rfl⟩
  exact ⟨x, g.inj hx⟩

end Comp

end Woodin2019
