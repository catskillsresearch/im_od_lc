module

public import SetModel.UniversallyBaire.BelowLimit
public import Woodin2019.Section6.CorrectnessBaire

/-!
# Universally Baire sets of a transitive submodel with the same reals

Let `e : W → U` be an embedding of a countable model of ZF as a transitive class of a countable model `U` of
ZF that has the same reals.

* `cr_compl_proj_down`: trees of `W` that complement each other in the extensions of `U` by a forcing notion of
  `W` complement each other in the extensions of `W`.
* `cr_isUB_of_trees`: if a set of reals `A` of `U` has complementing trees in `W` for every forcing notion of
  `U`, then `A` belongs to `W`, and it is universally Baire in `W`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] [Countable W] [Countable U]
  (e : EndEmb W U)

omit [Countable U] in
theorem cr_not_compl_forced {ℙ : ForcingNotion W} {S T α : W} (G : Generic ℙ)
    (h : ¬ proj (G.chkEmb S) (G.chkEmb α) = Rl G.Ext \ proj (G.chkEmb T) (G.chkEmb α)) :
    ∃ q, q ∈ G ∧ ∀ H : Generic ℙ, q ∈ H →
      ¬ proj (H.chkEmb S) (H.chkEmb α) = Rl H.Ext \ proj (H.chkEmb T) (H.chkEmb α) := by
  have hQ : UP.{u} fun A (c : Fin 3 → A) => ¬ proj (c 0) (c 2) = Rl A \ proj (c 1) (c 2) :=
    UP.compl_proj.not
  exact UP.exists_forced hQ G ![chk S, chk T, chk α] h

/-- Trees of `W` that complement each other in the extensions of `U` by a forcing notion of `W` complement
each other in the extensions of `W`. -/
theorem cr_compl_proj_down {ℙ : ForcingNotion W} {S T α : W} (hα : IsOrd α) (hS : IsTreeOn S α)
    (hT : IsTreeOn T α) (h : ∀ K : Generic (e.mapF ℙ), proj (K.chkEmb (e S)) (K.chkEmb (e α)) =
      Rl K.Ext \ proj (K.chkEmb (e T)) (K.chkEmb (e α))) (G : Generic ℙ) :
    proj (G.chkEmb S) (G.chkEmb α) = Rl G.Ext \ proj (G.chkEmb T) (G.chkEmb α) := by
  by_contra hcon
  obtain ⟨q, hq, h1⟩ := cr_not_compl_forced G hcon
  obtain ⟨K, hK⟩ := exists_generic (e.mapF ℙ) (p := e q) (e.mem_iff.2 (G.mem_P hq))
  obtain ⟨E, hE⟩ := K.exists_pullEmb e
  let k := K.pull e
  have h2 := h K
  rw [← hE, ← hE, ← hE] at h2
  exact h1 k hK (E.compl_proj (k.chkEmb.isOrd_iff.2 hα) (k.chkEmb.isTreeOn hS) (k.chkEmb.isTreeOn hT) h2)

/-- If a set of reals `A` of `U` has complementing trees in `W` for every forcing notion of `U`, and `W` has the
reals of `U`, then `A` belongs to `W`, and it is universally Baire in `W`. -/
theorem cr_isUB_of_trees (hR : ∀ x : U, IsFunc x omega omega → ∃ y, x = e y) {A : U}
    (h : ∀ 𝕊 : ForcingNotion U, ∃ T₀ T₁ α : W, IsCompl 𝕊 A (e T₀) (e T₁) (e α)) :
    ∃ B, IsUB B ∧ e B = A := by
  have hpr : ∀ {𝕊 : ForcingNotion U} {T₀ T₁ α : W}, IsCompl 𝕊 A (e T₀) (e T₁) (e α) →
      IsOrd α ∧ IsTreeOn T₀ α ∧ IsTreeOn T₁ α ∧ e (proj T₀ α) = A ∧ e (Rl W \ proj T₀ α) = Rl U \ A ∧
        e (proj T₁ α) = Rl U \ A := fun {𝕊 T₀ T₁ α} h1 => by
    have hα := e.isOrd_iff.1 h1.isOrd
    have ht : ∀ {T : W}, IsTreeOn (e T) (e α) → IsTreeOn T α := fun h => (e.isTreeOn_iff).1 h
    have hp : ∀ {T : W}, IsTreeOn T α → e (proj T α) = proj (e T) (e α) := fun {T} hT =>
      e.eq_of fun x => ⟨fun hx => by
        obtain ⟨y, rfl⟩ := hR x (mem_proj.1 hx).1
        exact ⟨y, (e.mem_proj_iff_of_ord hT (.of_ord hα)).1 hx, rfl⟩, fun ⟨y, hy, h⟩ =>
          h ▸ (e.mem_proj_iff_of_ord hT (.of_ord hα)).2 hy⟩
    have h2 := (hp (ht h1.tree₀)).trans h1.proj₀
    refine ⟨hα, ht h1.tree₀, ht h1.tree₁, h2, e.eq_of fun x => ⟨fun hx => ?_, ?_⟩,
      (hp (ht h1.tree₁)).trans h1.proj₁⟩
    · obtain ⟨hx, hxA⟩ := mem_sdiff.1 hx
      obtain ⟨y, rfl⟩ := hR x (mem_Rl.1 hx)
      exact ⟨y, mem_sdiff.2 ⟨e.mem_Rl_iff.1 hx, fun h => hxA (h2 ▸ e.mem_iff.2 h)⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hy, hyA⟩ := mem_sdiff.1 hy
      exact mem_sdiff.2 ⟨e.mem_Rl_iff.2 hy, fun h => hyA (by rw [← h2] at h; exact e.mem_iff.1 h)⟩
  -- a forcing notion of `U`, to define `B`
  obtain ⟨S₀, S₁, β, h0⟩ := h (levyCol ∅)
  obtain ⟨-, -, -, hB, hB', -⟩ := hpr h0
  refine ⟨proj S₀ β, cr_isUB_of_isCompl (fun x hx => mem_Rl.2 (mem_proj.1 hx).1) fun ℙ => ?_, hB⟩
  obtain ⟨T₀, T₁, α, h1⟩ := h (e.mapF ℙ)
  obtain ⟨hα, ht₀, ht₁, h2, -, h3⟩ := hpr h1
  exact ⟨T₀, T₁, α, hα, ht₀, ht₁, e.inj (h2.trans hB.symm), e.inj (h3.trans hB'.symm),
    cr_compl_proj_down e hα ht₀ ht₁ h1.generic⟩

end Woodin2019
