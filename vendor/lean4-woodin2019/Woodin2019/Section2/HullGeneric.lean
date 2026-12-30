module

public import Woodin2019.Section2.CollapseExtension
public import Woodin2019.Section4.SealingFromTowers

/-!
# Generic filters over the first submodel of a hull pair

Let `X ⊆ Y` be a hull pair, `κ ∈ X` inaccessible, and let `g ∈ Y` be a filter on `Col(ω, <κ)` that
is generic over the trace of `X` on `V_κ` (`CGen`). Then `g ∩ X` is generic over `X`
(`ub_exists_generic_of_cGen`), its image under the collapse of `X` belongs to the extension by one
of the filters of the hull pair (`ub_exists_img`), and a name `τ ∈ X` of a real gives the same real
for `g` and for the image of `g ∩ X` (`ub_rdn_eq`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel SetModel.NameSpace

namespace Woodin2019

universe u

variable {A N : Type u} [L.Structure A] [L.Structure N] [IsZFC A] [IsZFC N] {i : EndEmb A N}
  {δ l : A} (P : HullPair i δ l)

include P in
/-- A filter that is generic over the trace of `X` on `V_κ` gives a generic filter over `X`. -/
theorem ub_exists_generic_of_cGen {κ : P.X} (hκ : IsInacc κ) {g : A}
    (hg : IsFilt (colP (κ : A)) (colR (κ : A)) g)
    (hgen : CGen (colP (κ : A)) (colR (κ : A)) (P.tr (Vs (κ : A))) g) :
    ∃ H : Generic (levyCol κ), ∀ s : P.X, s ∈ H ↔ (s : A) ∈ g := by
  have hκ' : IsLim κ := hκ.1.1
  have hP : ∀ s : P.X, (s : A) ∈ colP (κ : A) ↔ s ∈ colP κ := fun s =>
    UP.map_iff (P := fun _ c => c 0 ∈ colP (c 1)) (by prove_up) (Sub.inc P.X) ![s, κ]
  have hL : ∀ p q : P.X, Le (colP (κ : A)) (colR (κ : A)) (p : A) (q : A) ↔
      Le (colP κ) (colR κ) p q := fun p q =>
    UP.map_iff (P := fun _ c => Le (colP (c 2)) (colR (c 2)) (c 0) (c 1)) (by unfold Le; prove_up)
      (Sub.inc P.X) ![p, q, κ]
  refine Seal.exists_generic_of_compat (ℙ := levyCol κ)
    (G := {s : P.X | (s : A) ∈ g}) (fun p hp => (hP p).1 (hg.1 _ hp))
    (fun p q hp hpq => hg.2.2.1 _ _ hp ((hL p q).2 hpq)) (fun p q hp hq => ?_) fun D hD => ?_
  · obtain ⟨r, -, h1, h2⟩ := hg.2.2.2 _ _ hp hq
    exact (UP.map_iff (P := fun _ c => ∃ r, Le (colP (c 2)) (colR (c 2)) r (c 0) ∧
      Le (colP (c 2)) (colR (c 2)) r (c 1)) (by unfold Le; prove_up) (Sub.inc P.X) ![p, q, κ]).1
        ⟨r, h1, h2⟩
  · obtain ⟨γ, hγ, h1⟩ := hκ.exists_closure_point (Q := fun q _ => q ∈ D) (by prove_def)
    have hγκ : γ ⊆ κ := hκ'.1.1 γ hγ
    have hE : D ∩ colP γ ∈ Vs κ := hκ.smallCard.mem_Vs
      (SmallCard.subset (fun z hz => (mem_inter.1 hz).2) (hκ.sizeLt_colP hγ)) fun z hz =>
        Seal.colP_subset_Vs hκ z (colP_mono hγκ z (mem_inter.1 hz).2)
    have hEP : D ∩ colP γ ⊆ colP κ := fun z hz => colP_mono hγκ z (mem_inter.1 hz).2
    have hEd : ∀ q, q ∈ colP κ → ∃ d, d ∈ D ∩ colP γ ∧ ∃ r, Le (colP κ) (colR κ) r q ∧
        Le (colP κ) (colR κ) r d := fun q hq => by
      have h2 := inter_colS_mem hq γ
      obtain ⟨d, hd, hdq⟩ := hD _ (colP_mono hγκ _ h2)
      obtain ⟨e, he, h3, h4⟩ := h1 _ h2 ∅ empty_mem_omega ⟨d, hdq.1, (le_colR.1 hdq).2.2, hd⟩
      have h5 := union_mem_colP (hκ'.1.mem hγ) hγκ he (Subset.refl _) hq h3
      exact ⟨e, mem_inter.2 ⟨h4, he⟩, e ∪ q, le_colR.2 ⟨h5, hq, fun z hz => mem_union.2 (.inr hz)⟩,
        le_colR.2 ⟨h5, colP_mono hγκ _ he, fun z hz => mem_union.2 (.inl hz)⟩⟩
    obtain ⟨d', h2, h3, h4⟩ := hgen ((D ∩ colP γ : P.X) : A)
      (P.mem_tr.2 ⟨(UP.map_iff (P := fun _ c => c 0 ∈ Vs (c 1)) (by prove_up) (Sub.inc P.X)
        ![D ∩ colP γ, κ]).2 hE, (D ∩ colP γ : P.X).property⟩)
      ((UP.map_iff (P := fun _ c => c 0 ⊆ colP (c 1)) (by prove_up) (Sub.inc P.X)
        ![D ∩ colP γ, κ]).2 hEP)
      ((UP.map_iff (P := fun _ c => ∀ q, q ∈ colP (c 1) → ∃ d, d ∈ c 0 ∧ ∃ r,
        Le (colP (c 1)) (colR (c 1)) r q ∧ Le (colP (c 1)) (colR (c 1)) r d)
        (by unfold Le; prove_up) (Sub.inc P.X) ![D ∩ colP γ, κ]).2 hEd)
    have h5 : (⟨d', (P.mem_tr.1 h3).2⟩ : P.X) ∈ D ∩ colP γ := Sub.coe_mem.1 h2
    exact ⟨⟨d', (P.mem_tr.1 h3).2⟩, (mem_inter.1 h5).1, h4⟩

/-- The filter over `X` that is the trace of an element `g` of `Y` is given by a name and one of the
filters of the hull pair. -/
theorem ub_exists_img {κ : P.X} (hκ : κ ∈ P.lX) (hω : omega ∈ P.lX) {g : A}
    (hgY : g ∈ P.Y) {H : Generic (levyCol κ)} (hH : ∀ s : P.X, s ∈ H ↔ (s : A) ∈ g) :
    ∃ n₀ s₀ : N, n₀ ∈ (omega : N) ∧ IsImg P.cX H s₀ ∧ InExt P.cX (app P.g n₀) s₀ := by
  have hl : IsLim P.lX := P.isLim_lX
  have hC : colP κ ∈ Vs P.lX := colP_mem_Vs hl hω hκ
  have hCc : ((colP κ : P.X) : A) = colP (κ : A) :=
    UT.map_eq (f := fun _ c => colP (c 0)) (by prove_up) (Sub.inc P.X) ![κ]
  have hC' : ((colP κ : P.X) : A) ∈ Vs l :=
    (UP.map_iff (P := fun _ c => c 0 ∈ Vs (c 1)) (by prove_up) (Sub.inc P.X) ![colP κ, P.lX]).2 hC
  have htY := P.tr_mem _ (colP κ : P.X).property hC'
  let E : A := g ∩ P.tr (colP κ : P.X)
  have hEY : E ∈ P.Y := UT.mem_sub (f := fun _ c => c 0 ∩ c 1) (by prove_up) P.Y
    ![g, P.tr (colP κ : P.X)] fun j => by fin_cases j; exacts [hgY, htY]
  have hE : ∀ z, z ∈ E ↔ ∃ q : P.X, q ∈ H ∧ z = q := fun z => by
    rw [mem_inter, P.mem_tr]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨⟨z, h3⟩, (hH _).2 h1, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(hH q).1 hq, Sub.coe_mem.2 (H.mem_P hq), q.property⟩
  obtain ⟨s, hs⟩ : ∃ s : P.Y, IsEnumOf s (⟨E, hEY⟩ : P.Y) := by
    refine (UP.map_iff (P := fun _ c => ∃ s, IsEnumOf s (c 0)) (by unfold IsEnumOf; prove_up)
      (Sub.inc P.Y) ![⟨E, hEY⟩]).1 (exists_isEnumOf ?_ ?_)
    · exact (leC_of_subset fun z hz => (mem_inter.1 hz).2).trans (P.ctbl_tr _)
    · obtain ⟨p, hp⟩ := H.exists_mem; exact ⟨p, (hE _).2 ⟨p, hp, rfl⟩⟩
  have hs' : IsEnumOf (s : A) E := (UP.map_iff (P := fun _ c => IsEnumOf (c 0) (c 1))
    (by unfold IsEnumOf; prove_up) (Sub.inc P.Y) ![s, ⟨E, hEY⟩]).2 hs
  obtain ⟨n, hn, a, ha⟩ := P.exists_name s.property (colP κ : P.X).property
    (hs'.1.isFn.isFunc fun k hk => (mem_inter.1 (hs'.1.app_mem hk)).2)
  have hgn : IsImg P.cX (P.gen hn) (app P.g (P.cX n)) := fun u => P.mem_g hn
  refine ⟨P.cX n, ran (ev (app P.g (P.cX n)) (P.cX a)), P.cX.mem_omega_iff.2 hn, fun u => ?_,
    (IsImg.inExt_iff hgn).2 ?_⟩
  · rw [mem_ran]
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨k', z, hk', hz, h1⟩ := (ha _).1 hk
      obtain ⟨-, rfl⟩ := opair_inj.1 h1
      obtain ⟨q, hq, h2⟩ := (hE _).1 (hs'.1.app_mem hk')
      exact ⟨z, by rwa [show z = q from Subtype.ext (hz.trans h2)], rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨k, hk, hkq⟩ := hs'.2 _ ((hE _).2 ⟨q, hq, rfl⟩)
      exact ⟨_, (ha _).2 ⟨⟨k, P.omega_sub hk⟩, q, hk, hkq.symm, rfl⟩⟩
  · obtain ⟨b, hb⟩ := (IsImg.inExt_iff hgn).1 ⟨a, rfl⟩
    exact ⟨ran b, by rw [(IsImg.emb hgn).map_ran, ← hb]⟩

/-- The name `τ ∈ X` of a real gives the same real for the filter `g ∈ Y` and for the image of the
trace of `g` on `X`. -/
theorem ub_rdn_eq {κ τ : P.X} {g : A} (hg : g ∈ spc (colP (κ : A)) (colR (κ : A)) τ)
    {H : Generic (levyCol κ)} (hH : ∀ s : P.X, s ∈ H ↔ (s : A) ∈ g) {s₀ : N}
    (hs₀ : IsImg P.cX H s₀) {r : P.Y} (hr : (r : A) = rdn (τ : A) g) :
    rdn (P.cX τ) s₀ = P.cY r := by
  obtain ⟨hgF, hgR⟩ := mem_spc.1 hg
  have hrR : r ∈ Rl P.Y := P.mem_Rl_Y.2 (by rw [hr]; exact mem_Rl.2 hgR)
  have h1 : IsFunc (P.cY r) omega omega := mem_Rl.1 (P.cY_mem_Rl.2 hrR)
  have hτ : ∀ q k m : P.X, opair (q : A) (opair (k : A) (m : A)) ∈ (τ : A) ↔
      opair q (opair k m) ∈ τ := fun q k m =>
    UP.map_iff (P := fun _ c => opair (c 0) (opair (c 1) (c 2)) ∈ c 3) (by prove_up) (Sub.inc P.X)
      ![q, k, m, τ]
  have h2 : ∀ {k m q : P.X}, k ∈ (omega : P.X) → m ∈ (omega : P.X) → q ∈ H →
      opair q (opair k m) ∈ τ → opair (P.cX k) (P.cX m) ∈ P.cY r := fun {k m q} hk hm hq h => by
    rw [← P.cY_j_nat hk, ← P.cY_j_nat hm, ← P.cY.map_opair, P.cY.mem_iff, ← Sub.coe_mem, hr]
    have h3 : ((opair (P.j k) (P.j m) : P.Y) : A) = opair (k : A) (m : A) :=
      UT.map_eq (f := fun _ c => opair (c 0) (c 1)) (by prove_up) (Sub.inc P.Y) ![P.j k, P.j m]
    rw [h3]
    exact opair_mem_rdn.2 ⟨⟨P.mem_omega_X.1 hk, P.mem_omega_X.1 hm⟩, q, (hH q).1 hq,
      (hτ q k m).2 h⟩
  have h3 : ∀ k, k ∈ (omega : P.X) → ∃ m, m ∈ (omega : P.X) ∧ ∃ q, q ∈ H ∧
      opair q (opair k m) ∈ τ := fun k hk => by
    obtain ⟨q, hq, h4⟩ := H.meets' (D := fun q => (∃ m, m ∈ (omega : P.X) ∧
        ∃ q', Le (colP κ) (colR κ) q q' ∧ opair q' (opair k m) ∈ τ) ∨
        ∀ r m q', m ∈ (omega : P.X) → Le (colP κ) (colR κ) r q → Le (colP κ) (colR κ) r q' →
          opair q' (opair k m) ∉ τ) (by prove_def) fun p hp => by
      by_cases h4 : ∃ r m q', m ∈ (omega : P.X) ∧ Le (colP κ) (colR κ) r p ∧
          Le (colP κ) (colR κ) r q' ∧ opair q' (opair k m) ∈ τ
      · obtain ⟨r, m, q', hm, h5, h6, h7⟩ := h4
        exact ⟨r, h5, .inl ⟨m, hm, q', h6, h7⟩⟩
      · exact ⟨p, (levyCol κ).isPoset.refl hp,
          .inr fun r m q' hm h5 h6 h7 => h4 ⟨r, m, q', hm, h5, h6, h7⟩⟩
    rcases h4 with ⟨m, hm, q', h5, h6⟩ | h4
    · exact ⟨m, hm, q', H.up hq h5, h6⟩
    · exfalso
      obtain ⟨⟨-, hm⟩, q', hq', h5⟩ :=
        opair_mem_rdn.1 (hgR.opair_app_mem (P.mem_omega_X.1 hk))
      obtain ⟨r, -, h6, h7⟩ := hgF.2.2.2 _ _ ((hH q).1 hq) hq'
      exact (UP.map_iff (P := fun A c => ∀ r m q' : A, m ∈ (omega : A) →
        Le (colP (c 0)) (colR (c 0)) r (c 1) → Le (colP (c 0)) (colR (c 0)) r q' →
          opair q' (opair (c 2) m) ∉ c 3) (by unfold Le; prove_up) (Sub.inc P.X)
          ![κ, q, k, τ]).2 h4 r _ q' hm h6 h7 h5
  have hNat : ∀ {n : N}, n ∈ (omega : N) → ∃ k, k ∈ (omega : P.X) ∧ n = P.cX k :=
    fun hn => P.exists_nat hn
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨k', m', hk', hm', rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
    obtain ⟨-, q', hq', h4⟩ := opair_mem_rdn.1 hz
    obtain ⟨k, hk, rfl⟩ := hNat hk'
    obtain ⟨m, hm, rfl⟩ := hNat hm'
    obtain ⟨q, hq, rfl⟩ := (hs₀ _).1 hq'
    rw [← P.cX.map_opair, ← P.cX.map_opair, P.cX.mem_iff] at h4
    exact h2 hk hm hq h4
  · obtain ⟨k', m', hk', hm', rfl⟩ := mem_prod.1 (h1.1 z hz)
    obtain ⟨k, hk, rfl⟩ := hNat hk'
    obtain ⟨m, hm, q, hq, h4⟩ := h3 k hk
    obtain ⟨b, -, hb⟩ := h1.2 _ hk'
    have h5 := (hb _ hz).trans (hb _ (h2 hk hm hq h4)).symm
    rw [h5]
    exact opair_mem_rdn.2 ⟨⟨hk', h5 ▸ hm'⟩, _, (hs₀ _).2 ⟨q, hq, rfl⟩, by
      rw [← P.cX.map_opair, ← P.cX.map_opair, P.cX.mem_iff]; exact h4⟩

end Woodin2019
