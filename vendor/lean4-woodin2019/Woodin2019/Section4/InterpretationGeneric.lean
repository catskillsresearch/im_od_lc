module

public import Woodin2019.Section4.InterpretationReal
public import Woodin2019.Section4.WoodinGeneric
public import SetModel.Forcing.Quotient
public import SetModel.Forcing.SymmetricChain

/-!
# Interpretations between generic extensions (Section 4)

Let `V[G] ⊆ V[H]` be generic extensions of `V`.

* `ld_exists_quotient_equiv`: the model `V[H]` is a generic extension of `V[G]`.
* `ld_exists_interp_ext`: every universally Baire set `A` of `V[G]` has an interpretation `A_H` in `V[H]`, and
  `A_H` is universally Baire in `V[H]`.
* `real_elem_ext`: if there is a proper class of Woodin cardinals, then `(ℝ_G, A)` is an elementary
  substructure of `(ℝ_H, A_H)` for the real formulas.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {V : Type u} [L.Structure V]

/-- **The quotient.** Let `V[G] ⊆ V[H]` be generic extensions of `V`. Then `V[H]` is a generic extension of
`V[G]`. -/
theorem ld_exists_quotient_equiv [IsZF V] [Countable V] {ℙ ℙ' : ForcingNotion V} (G : Generic ℙ)
    (H : Generic ℙ') (E : EndEmb G.Ext H.Ext) (hE : ∀ x, E (G.chkEmb x) = H.chkEmb x) :
    ∃ (𝕋 : ForcingNotion G.Ext) (K : Generic 𝕋) (F : H.Ext ≃[L] K.Ext), ∀ x, F (E x) = K.chkEmb x := by
  have hG : IsImg H.chkEmb G (E G.gen) := fun u => by
    constructor
    · intro hu
      obtain ⟨w, hw, rfl⟩ := E.mem_map.1 hu
      obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hw
      exact ⟨p, hp, hE p⟩
    · rintro ⟨p, hp, rfl⟩
      exact hE p ▸ E.mem_iff.2 (G.chk_mem_gen.2 hp)
  obtain ⟨𝕋, -, K, hK⟩ := H.exists_quotient G hG
  have hH : IsImg (K.chkEmb.comp G.chkEmb) H K.gen := fun u => by
    rw [K.mem_gen]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (hK t).1 ht
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, (hK _).2 ⟨p, hp, rfl⟩, rfl⟩
  have h1 : ∀ x, hH.emb (H.chkEmb x) = K.chkEmb (G.chkEmb x) := fun x => hH.emb_chk x
  have h2 : hH.emb (E G.gen) = K.chkEmb G.gen := hH.emb.eq_of fun u => by
    constructor
    · intro hu
      obtain ⟨w, hw, rfl⟩ := K.chkEmb.mem_map.1 hu
      obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hw
      exact ⟨H.chkEmb p, (hG _).2 ⟨p, hp, rfl⟩, (h1 p).symm⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (hG w).1 hw
      exact h1 p ▸ K.chkEmb.mem_iff.2 (G.chk_mem_gen.2 hp)
  have h3 : ∀ x, hH.emb (E x) = K.chkEmb x := fun x => by
    obtain ⟨a, rfl⟩ := G.val_surjective x
    rw [← G.ev_gen, E.map_ev, hH.emb.map_ev, h2, hE, h1, K.chkEmb.map_ev]
  have h4 : Function.Surjective hH.emb := fun y => by
    obtain ⟨b, rfl⟩ := K.val_surjective y
    exact ⟨ev H.gen (E b), by rw [hH.emb.map_ev, hH.emb_gen, h3, K.ev_gen]⟩
  exact ⟨𝕋, K, equivOfMem (Equiv.ofBijective hH.emb ⟨fun _ _ => hH.emb.eq_iff.1, h4⟩) fun _ _ => hH.emb.mem_iff,
    h3⟩

/-- **Interpretations in larger extensions.** Let `V[G] ⊆ V[H]` be generic extensions of `V`, and let `A` be
universally Baire in `V[G]`. Then `A` has an interpretation in `V[H]`, and it is universally Baire in `V[H]`. It
is unique by `IsInterp.unique`. -/
theorem ld_exists_interp_ext [IsZFC V] [Countable V] {ℙ ℙ' : ForcingNotion V} (G : Generic ℙ)
    (H : Generic ℙ') (E : EndEmb G.Ext H.Ext) (hE : ∀ x, E (G.chkEmb x) = H.chkEmb x) {A : G.Ext}
    (hA : IsUB A) : IsInterp E A (interp E A) ∧ IsUB (interp E A) := by
  obtain ⟨𝕋, K, F, hF⟩ := ld_exists_quotient_equiv G H E hE
  let F' : EndEmb H.Ext K.Ext := EndEmb.mk F (fun _ _ => mem_equiv F) F.injective fun _ u _ =>
    ⟨F.symm u, (F.apply_symm_apply u).symm⟩
  have hF' : ∀ x, F' (E x) = K.chkEmb x := hF
  obtain ⟨⟨B₀, hB₀⟩, -, h1⟩ := remark4_1 hA K
  have h2 := h1 _ hB₀
  obtain ⟨lam, S, T, hlam, hS, hT, h3, h4, h5, rfl⟩ := hB₀
  simp only [← hF'] at h5 h2
  have h6 : IsInterp E A (proj (E S) (E lam)) :=
    ⟨lam, S, T, hlam, hS, hT, h3, h4, ubCompl_down E F' hS hT h5, rfl⟩
  have h7 : F (proj (E S) (E lam)) = proj (F' (E S)) (F' (E lam)) := ext fun y => by
    obtain ⟨x, rfl⟩ := F.surjective y
    rw [mem_equiv]
    exact (F'.mem_proj_iff (E.isTreeOn hS)).symm
  have h8 : IsUB (proj (E S) (E lam)) :=
    (UP.map_iff (P := fun _ c => IsUB (c 0)) (by prove_up) F.toElementaryEmbedding
      ![proj (E S) (E lam)]).1 (by rw [← h7] at h2; exact h2)
  have h9 : ∃ B, IsInterp E A B := ⟨_, h6⟩
  have h10 : interp E A = proj (E S) (E lam) := by
    rw [interp, dite_eq_left h9]; exact h9.choose_spec.unique h6
  rw [h10]
  exact ⟨h6, h8⟩

/-- **Real formulas in larger extensions.** Suppose that there is a proper class of Woodin cardinals. Let
`V[G] ⊆ V[H]` be generic extensions of `V`, and let `A` be universally Baire in `V[G]`. Then `(ℝ_G, A)` is an
elementary substructure of `(ℝ_H, A_H)` for the real formulas. -/
theorem real_elem_ext [IsZFC V] [Countable V] (hW : ManyWoodin V) {ℙ ℙ' : ForcingNotion V} (G : Generic ℙ)
    (H : Generic ℙ') (E : EndEmb G.Ext H.Ext) (hE : ∀ x, E (G.chkEmb x) = H.chkEmb x) {A : G.Ext}
    (hA : IsUB A) {n : ℕ} (φ : RF n) {c : Fin n → G.Ext} (hc : ∀ i, c i ∈ Rl G.Ext) :
    φ.Real (interp E A) (fun i => E (c i)) ↔ φ.Real A c :=
  IsInterp.real_elem (ld_manyWoodin_ext hW G) (fun _ hA => ⟨_, (ld_exists_interp_ext G H E hE hA).1⟩) hA
    (ld_exists_interp_ext G H E hE hA).1 φ hc

end Woodin2019
