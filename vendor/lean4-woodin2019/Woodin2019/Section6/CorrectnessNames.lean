module

public import Woodin2019.Section6.CorrectnessGround
public import Woodin2019.Section6.CorrectnessChoice
public import Woodin2019.Section6.CorrectnessCollapse

/-!
# The extension of a submodel by a filter that is generic over a larger model

Let `M` be a transitive submodel of `U`, given by `i : M → U`, and let `K` be a filter that is generic over `U`.

* `crGen i K`: the class `M[K]` of the values of the names in `M`.
* `exists_crPull`: if the forcing notion belongs to `M`, then `M[K]` is the generic extension of `M` by the filter
  that `K` gives.
* `isZF_crGen`: then `M[K]` is a model of ZF.
* `isZFC_ext`: let `Y` be a set of `M` such that every element of `M` belongs to `L(Z, Y)` for a transitive
  well-orderable set `Z`. If the elements of `Y` have their elements in such a set, and `Y` is well-orderable in the
  generic extension of `M`, then this extension satisfies the axiom of choice.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

variable {M U : Type u} [L.Structure M] [L.Structure U] [IsZF M] [IsZF U]

/-- The class `M[K]` of the values of the names in the submodel `M` of `U`. -/
def crGen (i : EndEmb M U) {ℙ : ForcingNotion U} (K : Generic ℙ) (z : K.Ext) : Prop :=
  ∃ τ, z = K.val (i τ)

variable {i : EndEmb M U} {ℙ : ForcingNotion M} {ℙ' : ForcingNotion U}

/-- A filter that is generic over `U` for a forcing notion of `M` gives a filter `H` that is generic over `M`, and
`M[K]` is the image of the extension `M[H]` under an embedding of `M[H]` in `U[K]`. -/
theorem exists_crPull (h : ℙ' = i.mapF ℙ) (K : Generic ℙ') :
    ∃ (H : Generic ℙ) (E : EndEmb H.Ext K.Ext), (∀ p, p ∈ H ↔ i p ∈ K) ∧
      (∀ x, E (H.chkEmb x) = K.chkEmb (i x)) ∧ (∀ a, E (H.val a) = K.val (i a)) ∧
        crRange E = crGen i K := by
  obtain ⟨H, hH, E, hE⟩ := K.exists_pull i h
  have hg : E H.gen = K.gen := E.eq_of fun u => by
    rw [K.mem_gen]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q, rfl⟩ : ∃ q, p = i q := by
        have h1 := K.mem_P hp
        rw [h] at h1
        obtain ⟨q, -, h2⟩ := i.mem_map.1 h1; exact ⟨q, h2⟩
      exact ⟨H.chkEmb q, H.mem_gen.2 ⟨q, (hH q).2 hp, rfl⟩, (hE q).symm⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨q, hq, rfl⟩ := H.mem_gen.1 hv
      exact ⟨i q, (hH q).1 hq, hE q⟩
  have hv : ∀ a, E (H.val a) = K.val (i a) := fun a => by
    rw [← H.ev_gen, E.map_ev, hg, hE, K.ev_gen]
  refine ⟨H, E, hH, hE, hv, funext fun z => propext ⟨?_, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := H.val_surjective x
    exact ⟨a, hv a⟩
  · rintro ⟨a, rfl⟩; exact ⟨H.val a, (hv a).symm⟩

theorem isZF_crGen (h : ℙ' = i.mapF ℙ) (K : Generic ℙ') : IsZF (classSub (crGen i K)) := by
  obtain ⟨H, E, -, -, -, hE⟩ := exists_crPull h K
  rw [← hE]; exact IsZF.of_equiv (crRangeEquiv E)

/-- The elements of an element of `M[K]` belong to `M[K]`. -/
theorem crGen.mem (h : ℙ' = i.mapF ℙ) {K : Generic ℙ'} {x y : K.Ext} (hx : crGen i K x) (hy : y ∈ x) :
    crGen i K y := by
  obtain ⟨H, E, -, -, -, hE⟩ := exists_crPull h K
  rw [← hE] at hx ⊢
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, -, rfl⟩ := E.mem_map.1 hy; exact ⟨y, rfl⟩

/-- The submodel `M` computes `Coll(ω₁, X)` correctly, if it contains the `ω`-sequences of its elements. -/
theorem crCol_eq_mapF {M U : Type u} [L.Structure M] [L.Structure U] [IsZF M] [IsZFC U] {i : EndEmb M U}
    {κ X : M} (hi : CrClosed i) (hκ : IsOmega1 (i κ)) : crCol (i κ) (i X) = i.mapF (crCol κ X) := by
  have h1 := hi.map_crColP (X := X) hκ
  have h2 := hi.map_crColR (X := X) hκ
  have key : ∀ {P R P' R' : U} (h : IsPoset P R) (h' : IsPoset P' R'), P' = P → R' = R →
      (⟨P, R, h⟩ : ForcingNotion U) = ⟨P', R', h'⟩ := by
    rintro P R _ _ h h' rfl rfl; rfl
  exact key _ _ h1 h2

/-- Let `Y` be a set of `M` such that every element of `M` belongs to `L(Z, Y)` for a transitive well-orderable set
`Z`, and let the elements of the elements of `Y` belong to a transitive well-orderable set `T`. If `Y` is
well-orderable in a generic extension of `M`, then this extension satisfies the axiom of choice. -/
theorem isZFC_ext {Y T : M} (hT : IsTrans T) (hTw : WellOrderable T) (hY : ∀ y, y ∈ Y → y ⊆ T)
    (hM : ∀ y : M, ∃ Z, IsTrans Z ∧ WellOrderable Z ∧ InL (opair Z Y) y) (H : Generic ℙ)
    (hw : WellOrderable (H.chkEmb Y)) : IsZFC H.Ext := by
  let j := H.chkEmb
  have hs : ∀ x : H.Ext, WellOrderable (upair x x) := fun x =>
    wellOrderable_of_surj (X := succ ∅) (.of_ord isOrd_empty.succ) (F := fun _ => x) (by prove_def)
      fun y hy => ⟨∅, by simp, by simpa using hy⟩
  -- the elements of `M` are well-orderable in the extension
  have h1 : ∀ y : M, WellOrderable (j y) := fun y => by
    obtain ⟨Z, hZ, hZw, h⟩ := hM y
    refine wellOrderable_of_inL (X := j (opair Z Y)) ?_
      ((j.inL_iff fun α hα => H.exists_eq_chk_of_isOrd hα).2 h)
    let X := opair Z Y
    let B : M := (upair X X ∪ (upair (upair Z Z) (upair Z Z) ∪ (upair (upair Z Y) (upair Z Y) ∪
      (upair Z Z ∪ upair Y Y)))) ∪ (Z ∪ (Y ∪ T))
    have hB : IsTrans B := fun x hx z hz => by
      simp only [B, X, mem_union, mem_upair, or_self] at hx ⊢
      rcases hx with (rfl | rfl | rfl | rfl | rfl) | hx | hx | hx
      · rw [opair, mem_upair] at hz
        rcases hz with rfl | rfl <;> simp
      · rw [mem_upair, or_self] at hz; simp [hz]
      · rw [mem_upair] at hz; rcases hz with rfl | rfl <;> simp
      · exact .inr (.inl hz)
      · exact .inr (.inr (.inl hz))
      · exact .inr (.inl (hZ x hx z hz))
      · exact .inr (.inr (.inr (hY x hx z hz)))
      · exact .inr (.inr (.inr (hT x hx z hz)))
    have h2 : WellOrderable (j B) := by
      simp only [B, j.map_union, j.map_upair]
      exact wellOrderable_union (wellOrderable_union (hs _) (wellOrderable_union (hs _)
        (wellOrderable_union (hs _) (wellOrderable_union (hs _) (hs _)))))
          (wellOrderable_union (hZw.map j) (wellOrderable_union hw (hTw.map j)))
    refine WellOrderable.subset ?_ h2
    rw [← j.map_upair, ← j.map_tc, j.subset_iff]
    exact tc_subset hB fun z hz => mem_union.2 (.inl (mem_union.2 (.inl hz)))
  refine isZFC_of_wellOrderable fun x => ?_
  obtain ⟨a, rfl⟩ := H.val_surjective x
  obtain ⟨S, ha, hS⟩ := exists_nclosed ℙ.P a
  refine wellOrderable_of_surj (h1 S) (F := ev H.gen) (by prove_def) fun y hy => ?_
  obtain ⟨c, s, hc, -, rfl⟩ := H.mem_val.1 hy
  exact ⟨j c, j.mem_iff.2 (hS a ha c s hc), (H.ev_gen c).symm⟩

end Woodin2019
