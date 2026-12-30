module

public import SetModel.Forcing.NameRank
public import SetModel.Forcing.Quotient
public import SetModel.Forcing.UniformRelation

/-!
# Quotients and iterations of generic extensions (Section 4)

* `pr_exists_equiv`: an end embedding of a model of ZF in `V[G]` whose range contains `V` and `G` is an
  isomorphism.
* `pr_exists_quotient`: if `V[h] ⊆ V[G]`, then `V[G]` is a generic extension of `V[h]`.
* `pr_exists_iteration`: a generic extension of `V[G]` is a generic extension of `V`.
* `pr_exists_iteration_bound`: the forcing notions for the extensions of `V[G]` by the elements of a level of
  `V[G]` belong to one level of `V`.
* `UP.pr_box`: the statement that a property holds in all generic extensions is uniformly definable.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- An end embedding of a model of ZF in the generic extension `V[G]` is an isomorphism if its range
contains `V` and `G`. -/
theorem pr_exists_equiv {ℙ : ForcingNotion V} {G : Generic ℙ} {W : Type u} [L.Structure W] [IsZF W]
    (E : EndEmb W G.Ext) (hV : ∀ x, ∃ w, E w = G.chkEmb x) (hG : ∃ g, E g = G.gen) :
    ∃ F : W ≃[L] G.Ext, ∀ x, F x = E x := by
  let N : G.Ext → Prop := fun w => ∃ y, E y = w
  let f : W ≃ classSub N := Equiv.ofBijective (fun y => ⟨E y, y, rfl⟩)
    ⟨fun y z hyz => E.inj (congrArg Subtype.val hyz), fun ⟨w, y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩
  have : IsZF (classSub N) := IsZF.of_equiv
    (equivOfMem f fun x y => by rw [← SetModel.coe_mem_coe]; exact E.mem_iff)
  have h1 : ∀ w, N w := G.mem_of_isZF (N := N) (fun x y ⟨w, hw⟩ hy => by
    obtain ⟨z, -, rfl⟩ := E.mem_map.1 (hw ▸ hy)
    exact ⟨z, rfl⟩) hV hG
  exact ⟨equivOfMem (Equiv.ofBijective E ⟨E.inj, h1⟩) fun _ _ => E.mem_iff, fun _ => rfl⟩

variable [Countable V]

/-- If `V[h] ⊆ V[G]`, then `V[G]` is a generic extension of `V[h]`. -/
theorem pr_exists_quotient {ℙ 𝕎 : ForcingNotion V} {G : Generic ℙ} {h : Generic 𝕎} (E : EndEmb h.Ext G.Ext)
    (hE : ∀ x, E (h.chkEmb x) = G.chkEmb x) : ∃ (𝕋 : ForcingNotion h.Ext) (K : Generic 𝕋)
      (F : K.Ext ≃[L] G.Ext), ∀ x, F (K.chkEmb x) = E x := by
  obtain ⟨𝕋, -, K, hK⟩ := G.exists_quotient h (s := E h.gen) fun x => by
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := E.mem_map.1 hx
      obtain ⟨q, hq, rfl⟩ := h.mem_gen.1 hy
      exact ⟨q, hq, hE q⟩
    · rintro ⟨q, hq, rfl⟩
      rw [← hE, E.mem_iff]
      exact h.chk_mem_gen.2 hq
  have hg : ∀ q, E q ∈ G.gen ↔ q ∈ K := fun q => by
    rw [hK, G.mem_gen]
    exact exists_congr fun p => and_congr_right fun _ => by
      change E q = G.chkEmb p ↔ _
      rw [← hE, E.eq_iff]
  let E' : EndEmb K.Ext G.Ext := Generic.evEmb E hg
  have hE' : ∀ x, E' (K.chkEmb x) = E x := fun x => Generic.evEmb_chk E hg x
  obtain ⟨F, hF⟩ := pr_exists_equiv E' (fun x => ⟨K.chkEmb (h.chkEmb x), (hE' _).trans (hE x)⟩)
    ⟨K.gen, SetModel.ext fun w => by
      rw [E'.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨q, hq, rfl⟩ := K.mem_gen.1 hy
        change E' (K.chkEmb q) ∈ _
        rw [hE']; exact (hg q).2 hq
      · intro hw
        obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hw
        exact ⟨_, K.chk_mem_gen.2 ((hK _).2 ⟨p, hp, rfl⟩), ((hE' _).trans (hE p)).symm⟩⟩
  exact ⟨𝕋, K, F, fun x => (hF _).trans (hE' x)⟩

open Iteration in
theorem pr_itP_subset {𝕎 : ForcingNotion V} {q₀ N A : V} : itP 𝕎 q₀ N A ⊆ prod 𝕎.P N := fun z hz => by
  rw [itP, mem_sep] at hz; exact hz.1

open Iteration in
theorem pr_itR_subset {𝕎 : ForcingNotion V} {q₀ N A R : V} :
    itR 𝕎 q₀ N A R ⊆ prod (itP 𝕎 q₀ N A) (itP 𝕎 q₀ N A) := fun z hz => by
  rw [itR, mem_sep] at hz; exact hz.1

open Iteration in
/-- A generic extension of `V[G]` by a forcing notion with the name `A` is a generic extension of `V` by a
forcing notion whose conditions are pairs of a condition and an element of a set `N` of names that contains the
possible elements of `A`. -/
theorem pr_exists_iteration_of {𝕎 : ForcingNotion V} {G : Generic 𝕎} {𝕊 : ForcingNotion G.Ext}
    (H : Generic 𝕊) {A R N : V} (hA : G.val A = 𝕊.P) (hR : G.val R = 𝕊.R)
    (hN' : ∀ c s, NE 𝕎.P A c s → c ∈ N) :
    ∃ (ℙ : ForcingNotion V) (K : Generic ℙ) (F : H.Ext ≃[L] K.Ext), ℙ.P ⊆ prod 𝕎.P N ∧
      ℙ.R ⊆ prod ℙ.P ℙ.P ∧ ∀ x, F (H.chkEmb (G.chkEmb x)) = K.chkEmb x := by
  have hU : UP.{u} fun _ (c : Fin 2 → _) => IsPoset (c 0) (c 1) := by prove_up
  obtain ⟨q₀, hq₀, h0⟩ :=
    hU.exists_forced G ![A, R] (by change IsPoset (G.val A) (G.val R); rw [hA, hR]; exact 𝕊.isPoset)
  obtain ⟨K, hK⟩ : ∃ K, K = itG (hq := G.mem_P hq₀) (hN := hN') (h0 := h0) G hq₀ hA.symm hR.symm H :=
    ⟨_, rfl⟩
  obtain ⟨E, hE⟩ := exists_emb K hK
  -- the filter `K` belongs to the range of the embedding
  let k : H.Ext := sep (H.chkEmb (G.chkEmb (itP 𝕎 q₀ N A))) fun z =>
    pfst z ∈ H.chkEmb G.gen ∧ ev (H.chkEmb G.gen) (psnd z) ∈ H.gen
  have hk : ∀ q s, H.chkEmb (G.chkEmb (opair q s)) ∈ k ↔ opair q s ∈ K := fun q s => by
    rw [hK]
    refine (mem_sep).trans (Iff.trans ?_ mem_itG.symm)
    rw [H.chkEmb.mem_iff, G.chkEmb.mem_iff]
    refine and_congr_right fun _ => ?_
    rw [G.chkEmb.map_opair, H.chkEmb.map_opair, pfst_opair, psnd_opair, H.chkEmb.mem_iff,
      ← H.chkEmb.map_ev, G.ev_gen]
    exact and_congr G.chk_mem_gen H.chk_mem_gen
  obtain ⟨F, hF⟩ := pr_exists_equiv E (fun x => ⟨_, hE x⟩) ⟨k, SetModel.ext fun w => by
    rw [E.mem_map, K.mem_gen]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨y, hy', rfl⟩ := H.chkEmb.mem_map.1 ((mem_sep).1 hy).1
      obtain ⟨z, hz, rfl⟩ := G.chkEmb.mem_map.1 hy'
      obtain ⟨q, s, rfl⟩ := exists_of_mem_itP hz
      exact ⟨_, (hk q s).1 hy, hE _⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨q, s, rfl⟩ := exists_of_mem_itP (K.mem_P hz)
      exact ⟨_, (hk q s).2 hz, (hE _).symm⟩⟩
  exact ⟨_, K, F, pr_itP_subset, pr_itR_subset, fun x => (hF _).trans (hE x)⟩

/-- A generic extension of the generic extension `V[G]` is a generic extension of `V`. -/
theorem pr_exists_iteration {𝕎 : ForcingNotion V} {G : Generic 𝕎} {𝕊 : ForcingNotion G.Ext} (H : Generic 𝕊) :
    ∃ (ℙ : ForcingNotion V) (K : Generic ℙ) (F : H.Ext ≃[L] K.Ext),
      ∀ x, F (H.chkEmb (G.chkEmb x)) = K.chkEmb x := by
  obtain ⟨A, hA⟩ := G.val_surjective 𝕊.P
  obtain ⟨R, hR⟩ := G.val_surjective 𝕊.R
  obtain ⟨N, hN, hN'⟩ := exists_nclosed 𝕎.P A
  obtain ⟨ℙ, K, F, -, -, hF⟩ := pr_exists_iteration_of H hA hR (hN' A hN)
  exact ⟨ℙ, K, F, hF⟩

omit [Countable V] in
/-- The set `V_μ` is closed under the possible elements of names. -/
theorem pr_nclosed_Vs {P μ : V} (hμ : IsLim μ) : NClosed P (Vs μ) := fun b hb c s hc => by
  have h0 : ∀ {x y : V}, y ∈ Vs μ → x ∈ y → x ∈ Vs μ := fun hy hx => isTrans_Vs hμ.1 _ hy _ hx
  have h2 : ∀ {u v : V}, opair u v ∈ Vs μ → u ∈ Vs μ ∧ v ∈ Vs μ := fun {u v} h => by
    have h1 : upair u v ∈ Vs μ := h0 h (mem_upair.2 (.inr rfl))
    exact ⟨h0 h1 (mem_upair.2 (.inl rfl)), h0 h1 (mem_upair.2 (.inr rfl))⟩
  obtain ⟨-, ⟨τ, rfl, hτ⟩ | ⟨x, y, rfl, rfl, hy⟩⟩ := hc
  · exact (h2 (h0 (h2 hb).2 hτ)).1
  · exact opair_mem_Vs hμ (h2 hb).1 (h0 (h2 hb).2 hy)

/-- **A bound for iterations.** For an ordinal `l` there is an ordinal `θ` such that the generic extensions of
`V[G]` by forcing notions in `V[G]_l` are generic extensions of `V` by forcing notions in `V_θ`. -/
theorem pr_exists_iteration_bound {𝕎 : ForcingNotion V} {G : Generic 𝕎} {μ θ : V} (hμ : IsReg μ)
    (hP : 𝕎.P ∈ Vs μ) (hθ : IsLim θ) (hμθ : μ ∈ θ) {𝕊 : ForcingNotion G.Ext} (H : Generic 𝕊)
    (h𝕊 : 𝕊.P ∈ Vs (G.chkEmb μ)) (h𝕊' : 𝕊.R ∈ Vs (G.chkEmb μ)) :
    ∃ (ℙ : ForcingNotion V) (K : Generic ℙ) (F : H.Ext ≃[L] K.Ext), ℙ.P ∈ Vs θ ∧ ℙ.R ∈ Vs θ ∧
      ∀ x, F (H.chkEmb (G.chkEmb x)) = K.chkEmb x := by
  obtain ⟨A, hA, hA'⟩ := G.exists_name_of_isReg hμ hP h𝕊
  obtain ⟨R, -, hR'⟩ := G.exists_name_of_isReg hμ hP h𝕊'
  obtain ⟨ℙ, K, F, h1, h2, hF⟩ := pr_exists_iteration_of H hA'.symm hR'.symm (pr_nclosed_Vs hμ.1 A hA)
  have h3 : ℙ.P ∈ Vs θ := isTrans_mem_Vs hθ h1 (prod_mem_Vs hθ
    (Vs_mono hμ.1.1 hθ.1 (hθ.1.1 _ hμθ) _ hP) (Vs_mem_Vs hθ hμθ))
  exact ⟨ℙ, K, F, h3, isTrans_mem_Vs hθ h2 (prod_mem_Vs hθ h3 h3), hF⟩

omit [IsZF V] [Countable V] in
/-- For a uniformly definable property `Q` one formula says in all countable models that `Q` holds in all
generic extensions. -/
theorem UP.pr_box {n : ℕ} {Q : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hQ : UP Q) :
    ∃ R : ∀ A : ZModel.{u}, (Fin n → A) → Prop, UP R ∧ ∀ (A : ZModel.{u}) [Countable A] (c : Fin n → A),
      R A c ↔ ∀ (𝕎 : ForcingNotion A) (H : Generic 𝕎), Q ⟨H.Ext⟩ fun i => H.chkEmb (c i) := by
  obtain ⟨χ, hχ⟩ := hQ
  refine ⟨fun A c => ∀ P : A, ∀ R : A, IsPoset P R → ∀ p, p ∈ P → Forces P R χ p fun i => chk (c i),
    ?_, fun A _ c => ⟨fun h 𝕎 H => ?_, fun h P R hP p hp => ?_⟩⟩
  · have h1 := UP.forces χ (m := n + 3) (f := fun _ c => c (Fin.last n).castSucc.castSucc)
      (g := fun _ c => c (Fin.last (n + 1)).castSucc) (h := fun _ c => c (Fin.last (n + 2)))
      (v := fun i _ c => chk (c i.castSucc.castSucc.castSucc)) (.var _) (.var _) (.var _)
      fun i => UT.chk (.var _)
    have h2 : UP.{u} fun _ (c : Fin (n + 2) → _) =>
        IsPoset (c (Fin.last n).castSucc) (c (Fin.last (n + 1))) := by prove_up
    refine UP.all (UP.all (h2.imp (UP.all (UP.imp ?_ ?_))))
    · exact UP.mem (.var _) (.var _)
    · exact h1
  · obtain ⟨p, hp⟩ := H.exists_mem
    exact (hχ ⟨H.Ext⟩ _).2 ((forces_iff.1 (h 𝕎.P 𝕎.R 𝕎.isPoset p (H.mem_P hp))).2 H hp)
  · exact (forces_iff (ℙ := ⟨P, R, hP⟩)).2 ⟨hp, fun H _ => (hχ ⟨H.Ext⟩ _).1 (h ⟨P, R, hP⟩ H)⟩

end Woodin2019
