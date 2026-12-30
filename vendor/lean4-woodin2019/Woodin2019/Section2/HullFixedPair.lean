module

public import Woodin2019.Section2.HullFixed

/-!
# Hull pairs that do not move given measurable cardinals

Hull pairs (`HullPair`) exist for which the embedding of the collapse of `X` in the collapse of `Y`
does not move the images of finitely many given measurable cardinals above the supremum `l` of the
Woodin cardinals (`ub_exists_hullPair`). The proof takes a submodel that captures the predense sets of
the countable towers (`exists_captureChain`) and extends it by `ub_exists_fixed`, which does not
change the trace on `V_l`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace Woodin2019

universe u

section Pair

variable {A V : Type u} [L.Structure A] [L.Structure V] [IsZF A] [IsZF V] {i : EndEmb A V} {δ l : A}

/-- Let `W` contain `V_l`, the ordinal `ν` and the relations between the subsets of an element of `V_l`
and the elements of `ν`. If the trace of `X` on `W` satisfies the condition of `ub_exists_fixed` on
the order types, then the ordinal `ν` has the same image in the two collapses. -/
theorem ub_cX_eq_cY (P : HullPair i δ l) {ν W : A} (hν : ν ∈ P.X) (hνo : IsOrd ν)
    (hWl : Vs l ⊆ W) (hl : IsOrd l)
    (hWF : ∀ w, w ∈ Vs l → ∀ F, F ⊆ prod (power w) ν → F ∈ W)
    (h : col (ubT l ν (P.tr W)) ν ⊆ col (P.tr W) ν) : P.cX ⟨ν, hν⟩ = P.cY ⟨ν, P.le hν⟩ := by
  have hiν : IsOrd (i ν) := i.isOrd_iff.2 hνo
  refine Subset.antisymm ?_ ?_
  · rw [P.cX_apply, P.cY_apply]
    refine ub_col_mono hiν fun z hz _ => ?_
    obtain ⟨a, rfl⟩ := P.of_mem_x z hz
    exact P.mem_y.2 (P.le (P.mem_x.1 hz))
  · rw [P.cX_apply, P.cY_apply]
    have h1 := i.subset_iff.2 h
    rw [i.map_col, i.map_col] at h1
    refine Subset.trans (ub_col_mono hiν fun z hz hzν => ?_)
      (Subset.trans h1 (ub_col_mono hiν fun z hz _ => ?_))
    · obtain ⟨a, rfl⟩ := P.of_mem_y z hz
      have haν : a ∈ ν := i.mem_iff.1 hzν
      obtain ⟨F, w, hF, hw, hwl, hFw⟩ := P.rep a (P.mem_y.1 hz)
      have hwV := isTrans_Vs hl w hwl
      let F' : A := sep (prod (power w) ν) fun q => psnd q = app F (pfst q)
      have hF' : F' ∈ P.X := UT.mem_sub (f := fun B (c : Fin 3 → B) =>
        sep (prod (power (c 0)) (c 1)) fun q => psnd q = app (c 2) (pfst q)) (by prove_up) P.X
        ![w, ν, F] fun j => by fin_cases j <;> assumption
      have hF'W : F' ∈ P.tr W := P.mem_tr.2 ⟨hWF w hwl _ fun z hz => ((mem_sep).1 hz).1, hF'⟩
      have hwW : w ∈ P.tr W := P.mem_tr.2 ⟨hWl w hwl, hw⟩
      have htr : P.tr W ∩ w = P.tr w := SetModel.ext fun z => by
        rw [mem_inter, P.mem_tr, P.mem_tr]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hWl z (hwV z h.1), h.2⟩, h.1⟩⟩
      refine i.mem_iff.2 (mem_ubT.2 ⟨haν, F', hF'W, w, hwW, hwl, ?_⟩)
      rw [htr]
      refine (app_eq_of ((mem_sep).2 ⟨opair_mem_prod.2 ⟨mem_power.2 fun z hz => (P.mem_tr.1 hz).1,
        haν⟩, by simpa using hFw⟩) fun c hc => ?_).symm
      have h2 := ((mem_sep).1 hc).2
      simp only [pfst_opair, psnd_opair] at h2
      rw [h2, ← hFw]
    · obtain ⟨a, ha, rfl⟩ := i.mem_map.1 hz
      exact P.mem_x.2 (P.mem_tr.1 ha).2

theorem map_ubT (hi : i.Full) (hl : IsOrd l) (ν X : A) : i (ubT l ν X) = ubT (i l) (i ν) (i X) :=
  i.map_sep fun ξ _ => by
    rw [i.exists_mem]
    refine exists_congr fun F => and_congr_right fun _ => ?_
    rw [i.exists_mem]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    rw [← hi.map_Vs hl, i.mem_iff, ← i.map_inter, ← i.map_app, i.eq_iff]

/-- The set of the subsets `Z` of `W` such that `Z = W` or `Z` has a trace in `b` and satisfies the
condition of `ub_exists_fixed` on the order types, for the ordinals `f(k)` with `k ∈ n`. -/
noncomputable def ubCond (l W b f n : A) : A := sep (power W) fun Z => Z = W ∨ (Z ∩ sUnion b ∈ b ∧
  ∀ k, k ∈ n → col (ubT l (app f k) Z) (app f k) ⊆ col Z (app f k))

theorem mem_ubCond {l W b f n Z : A} : Z ∈ ubCond l W b f n ↔ Z ⊆ W ∧ (Z = W ∨
    (Z ∩ sUnion b ∈ b ∧ ∀ k, k ∈ n → col (ubT l (app f k) Z) (app f k) ⊆ col Z (app f k))) := by
  rw [ubCond, mem_sep, mem_power]

theorem sUnion_ubCond (l W b f n : A) : sUnion (ubCond l W b f n) = W := SetModel.ext fun z => by
  rw [mem_sUnion]
  exact ⟨fun ⟨Z, hZ, hz⟩ => (mem_ubCond.1 hZ).1 z hz, fun hz =>
    ⟨W, mem_ubCond.2 ⟨Subset.refl _, .inl rfl⟩, hz⟩⟩

theorem map_ubCond (hi : i.Full) (hl : IsOrd l) (W b f n : A) :
    i (ubCond l W b f n) = ubCond (i l) (i W) (i b) (i f) (i n) := by
  rw [ubCond, ubCond, ← hi.map_power]
  refine i.map_sep fun Z _ => ?_
  rw [i.eq_iff, ← i.map_sUnion, ← i.map_inter, i.mem_iff, i.forall_mem]
  simp only [← i.map_app, ← map_ubT hi hl, ← i.map_col, i.subset_iff]

end Pair

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **Hull pairs that do not move given measurable cardinals.** Let `δ_0 < δ_1 < …` be Woodin
cardinals with the supremum `l`, below an inaccessible cardinal `μ`, let `b` be a condition of the
countable tower at `δ_0`, and let `f(0), …, f(n - 1)` be inaccessible cardinals between `l` and `μ` that
have a measure. There is a hull pair of submodels of `V_μ`, with a given parameter `c₀` and `f` in `X`,
such that `b` belongs to the first filter and each `f(k)` has the same image in the two collapses. -/
theorem ub_exists_hullPair {μ : V} (hμ : IsInacc μ) [IsZF (setSub (Vs μ))]
    {δ l b c₀ f : setSub (Vs μ)} (hδ : ∀ n, n ∈ (omega : V) → HasStrongEmb (app (δ : V) n))
    (hinc : ∀ n, n ∈ (omega : V) → app (δ : V) n ∈ app (δ : V) (succ n))
    (hsup : ∀ ξ, ξ ∈ (l : V) ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app (δ : V) n)
    (hb : (b : V) ∈ condQ (app (δ : V) ∅)) {n : V} (hn : n ∈ (omega : V))
    (hf : ∀ k, k ∈ n → (l : V) ∈ app (f : V) k ∧ ∃ D, UbMeas (app (f : V) k) D) :
    ∃ P : HullPair (setEmb (isTrans_Vs hμ.isLim.1)) δ l,
      (b ∈ P.X ∧ c₀ ∈ P.X ∧ f ∈ P.X ∧ P.tr (sUnion b) ∈ b) ∧
      ∀ ν : P.X, (∃ k, k ∈ n ∧ ((ν : setSub (Vs μ)) : V) = app (f : V) k) →
        P.cX ν = P.cY ⟨ν, P.le ν.property⟩ := by
  have hμl := hμ.isLim
  have hμo := hμl.1
  have hT := isTrans_Vs hμo
  have hlim : ∀ n, n ∈ (omega : V) → IsLim (app (δ : V) n) := fun n hn => (hδ n hn).1.1.1
  have h0 := empty_mem_omega (V := V)
  have hll : IsLim (l : V) := isLim_of_sup hlim hinc hsup
  have hlμ : (l : V) ∈ μ := by have h := (mem_Vs hμo).1 l.property; rwa [rk_ord hll.1] at h
  have hδl : ∀ n, n ∈ (omega : V) → app (δ : V) n ∈ (l : V) := fun n hn =>
    (hsup _).2 ⟨_, succ_mem_omega hn, hinc n hn⟩
  let e := setEmb hT
  have he : e.Full := full_setEmb_Vs hμl
  have hlo : IsOrd l := e.isOrd_iff.1 hll.1
  -- a level `V_θ` that contains the ordinals `f(k)`
  have hnμ : n ∈ μ := hμo.trans hn hμ.2.1
  let n' : setSub (Vs μ) := ⟨n, ord_mem_Vs hμl hnμ⟩
  have hfo : ∀ k, k ∈ n → IsOrd (app (f : V) k) := fun k hk => (hf k hk).2.choose_spec.1.1.1.1
  obtain ⟨θ, hθμ, hθ, hαθ, -⟩ := hμ.smallCard.exists_isLim
    ((mem_Vs hμo).1 (upair_mem_Vs hμl f.property l.property))
  have hlθ : (l : V) ∈ θ := hθ.1.trans (by
    have h1 : rk (l : V) ∈ rk (upair (f : V) l) := rk_mem (mem_upair.2 (.inr rfl))
    rwa [rk_ord hll.1] at h1) hαθ
  have hfθ : ∀ k, k ∈ n → app (f : V) k ∈ θ := fun k hk => by
    have h1 : rk (f : V) ∈ rk (upair (f : V) l) := rk_mem (mem_upair.2 (.inl rfl))
    refine (hfo k hk).mem_of_subset_of_mem hθ.1 (fun z hz => ?_) (hθ.1.trans h1 hαθ)
    obtain ⟨y, hy, hzy⟩ := mem_app.1 hz
    obtain ⟨p, hp, hyp⟩ := mem_sUnion.1 (mem_sUnion_sUnion_right hy)
    obtain ⟨q, hq, hpq⟩ := mem_sUnion.1 hp
    have hro := isOrd_rk (f : V)
    rw [← rk_ord ((hfo k hk).mem hz)]
    exact hro.trans (rk_mem hzy) (hro.trans (rk_mem hyp) (hro.trans (rk_mem hpq) (rk_mem hq)))
  let θ' : setSub (Vs μ) := ⟨θ, ord_mem_Vs hμl hθμ⟩
  have hθ' : IsLim θ' := e.isLim_iff.1 hθ
  let W : setSub (Vs μ) := Vs θ'
  have hW : (W : V) = Vs θ := he.map_Vs hθ'.1
  let b' : setSub (Vs μ) := ubCond l W b f n'
  have hb' : (b' : V) = ubCond (l : V) (Vs θ) b f n := by
    rw [← hW]; exact map_ubCond he hlo W b f n'
  let c₀' : setSub (Vs μ) := opair c₀ (opair f b)
  -- the function that gives the measures
  obtain ⟨Λ, hΛ, hμΛ, -⟩ := exists_add_omega hμo
  obtain ⟨M, hM, hM'⟩ := exists_fn (R := fun ν D => UbMeas ν D) (sep μ fun ν => ∃ D, UbMeas ν D)
    fun ν hν => ((mem_sep).1 hν).2
  have hMΛ : M ∈ Vs Λ := by
    have h1 : IsFunc M (sep μ fun ν => ∃ D, UbMeas ν D) (power (power μ)) := hM.isFunc fun ν hν =>
      mem_power.2 fun Z hZ => mem_power.2 (Subset.trans ((hM' ν hν).2.sub Z hZ)
        (hμo.1 ν ((mem_sep).1 hν).1))
    have h2 : μ ∈ Vs Λ := ord_mem_Vs hΛ hμΛ
    exact isTrans_mem_Vs hΛ h1.1 (prod_mem_Vs hΛ (isTrans_mem_Vs hΛ
      (fun z hz => ((mem_sep).1 hz).1) h2) (power_mem_Vs hΛ (power_mem_Vs hΛ h2)))
  have hlΛ : (l : V) ∈ Λ := hΛ.1.trans hlμ hμΛ
  obtain ⟨g, c, X, hB, hX, hpX, hXω, hXb, hcap⟩ :=
    exists_captureChain hδ hinc hΛ (Vs_mono hμo hΛ.1 (hΛ.1.1 _ hμΛ) _ δ.property) hb
      (c₀ := opair (opair (opair (δ : V) l) (opair (Vs μ) (opair (b' : V) c₀')))
        (opair (opair ∅ (Vs (l : V))) (opair M f)))
      (opair_mem_Vs hΛ (hullPair_param_mem hμl hΛ hμΛ δ l b' c₀') (opair_mem_Vs hΛ
        (opair_mem_Vs hΛ (ord_mem_Vs hΛ (empty_mem_lim hΛ)) (Vs_mem_Vs hΛ hlΛ))
        (opair_mem_Vs hΛ hMΛ (Vs_mono hμo hΛ.1 (hΛ.1.1 _ hμΛ) _ f.property))))
  have hsk := isElem_iff.1 hX
  have hpair : ∀ {x y : V}, opair x y ∈ X → x ∈ X ∧ y ∈ X :=
    fun h => ⟨by simpa using hsk.fst hB h, by simpa using hsk.snd hB h⟩
  obtain ⟨hp1, hp2⟩ := hpair hpX
  obtain ⟨hp3, hp4⟩ := hpair hp2
  obtain ⟨h0X, hVX⟩ := hpair hp3
  obtain ⟨hMX, hfX⟩ := hpair hp4
  have hωX : omega ⊆ X := fun k hk => omega_induction (P := fun k => k ∈ X) (by prove_def) h0X
    (fun k _ ih => hsk.succ_mem hΛ hB ih) hk
  -- the extension that does not move the ordinals `f(k)`
  have hfin : repl n (app (f : V)) ∈ fins (repl n (app (f : V))) :=
    repl_mem_fins (X := Vs (omega : V)) (fins_of_subset (Vs_mem_fins hn) fun k hk => by
      have h1 := isOrd_of_mem_omega hn
      exact (mem_Vs h1).2 (by rwa [rk_ord (h1.mem hk)])) fun k hk => (mem_repl).2 ⟨k, hk, rfl⟩
  have hfμ : ∀ k, k ∈ n → app (f : V) k ∈ μ := fun k hk => hμo.trans (hfθ k hk) hθμ
  obtain ⟨Y, ⟨hY, hYω⟩, hXY, hYl, hYf⟩ := ub_exists_fixed hΛ hB hll.1 hX hXω hVX hMX hfin
    (fun ν hν => by
      obtain ⟨k, hk, rfl⟩ := (mem_repl).1 hν
      exact hsk.app_mem hΛ hB hfX (hωX k (isOrd_omega.trans hk hn))) fun ν hν => by
      obtain ⟨k, hk, rfl⟩ := (mem_repl).1 hν
      exact ⟨(hf k hk).1, hM' _ ((mem_sep).2 ⟨hfμ k hk, (hf k hk).2⟩)⟩
  have hYw : ∀ w, w ⊆ Vs (l : V) → Y ∩ w = X ∩ w := fun w hw => SetModel.ext fun z => by
    rw [mem_inter, mem_inter]
    exact ⟨fun h => ⟨hYl z h.1 (hw z h.2), h.2⟩, fun h => ⟨hXY z h.1, h.2⟩⟩
  have hδV : ∀ m, m ∈ (omega : V) → Vs (app (δ : V) m) ⊆ Vs (l : V) := fun m hm =>
    Vs_mono (hlim m hm).1 hll.1 (hll.1.1 _ (hδl m hm))
  have hUl : ∀ {a}, a ∈ Vs (l : V) → sUnion a ⊆ Vs (l : V) := fun ha =>
    isTrans_Vs hll.1 _ (sUnion_mem_Vs hll ha)
  have hbl : (b : V) ∈ Vs (l : V) := hδV _ h0 _ (mem_condQ.1 hb).1
  have hlW : Vs (l : V) ⊆ Vs θ := Vs_mono hll.1 hθ.1 (hθ.1.1 _ hlθ)
  have hcapY : ∀ m, m ∈ (omega : V) → CapturesAll (condQ (app (δ : V) m)) Y := by
    intro m hm D hD hDp
    have h1 : D ∈ Vs (l : V) := by
      refine isTrans_mem_Vs hll (fun z hz => ?_) (Vs_mem_Vs hll (hδl m hm))
      exact (mem_condQ.1 (hDp.1 z hz)).1
    obtain ⟨a, haD, haX, ha⟩ := hcap m hm D (hYl D hD h1) hDp
    refine ⟨a, haD, hXY a haX, ?_⟩
    rwa [hYw _ (hUl (hδV m hm _ (mem_condQ.1 (hDp.1 a haD)).1))]
  have hYb : Y ∩ sUnion (b' : V) ∈ (b' : V) := by
    rw [hb', sUnion_ubCond]
    refine mem_ubCond.2 ⟨fun z hz => (mem_inter.1 hz).2, .inr ⟨?_, fun k hk => ?_⟩⟩
    · rw [show Y ∩ Vs θ ∩ sUnion (b : V) = X ∩ sUnion (b : V) from SetModel.ext fun z => by
        rw [← hYw _ (hUl hbl)]
        simp only [mem_inter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hlW _ (hUl hbl z h.2)⟩, h.2⟩⟩]
      exact hXb
    · refine Subset.trans (ub_col_mono (hfo k hk) fun z hz _ => ?_)
        (Subset.trans (hYf _ ((mem_repl).2 ⟨k, hk, rfl⟩)) (ub_col_mono (hfo k hk) fun z hz hz' => ?_))
      · obtain ⟨h1, F, hF, w, hw, hwl, rfl⟩ := mem_ubT.1 hz
        refine mem_ubT.2 ⟨h1, F, (mem_inter.1 hF).1, w, (mem_inter.1 hw).1, hwl, ?_⟩
        congr 1
        refine SetModel.ext fun z => ?_
        simp only [mem_inter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
          ⟨⟨h.1, hlW _ (isTrans_Vs hll.1 _ hwl z h.2)⟩, h.2⟩⟩
      · exact mem_inter.2 ⟨hz, ord_mem_Vs hθ (hθ.1.trans hz' (hfθ k hk))⟩
  obtain ⟨P, h1, h2, h3⟩ := exists_hullPair_of (b := b') (c₀ := c₀') hμ hΛ hB hY hYω (hXY _ hp1) hYb hcapY hlim
    (fun n hn => (hlim _ (succ_mem_omega hn)).1.1 _ (hinc n hn)) hll
    ((hsup _).2 ⟨_, h0, (hδ _ h0).1.smallCard.2.1⟩) hsup
  have hfst : ∀ {x y : setSub (Vs μ)}, opair x y ∈ P.X → x ∈ P.X ∧ y ∈ P.X := fun {x y} h => by
    have h4 := UT.mem_sub (f := fun B (c : Fin 1 → B) => pfst (c 0)) (by prove_up) P.X
      ![opair x y] fun j => by fin_cases j; exact h
    have h5 := UT.mem_sub (f := fun B (c : Fin 1 → B) => psnd (c 0)) (by prove_up) P.X
      ![opair x y] fun j => by fin_cases j; exact h
    exact ⟨by simpa using h4, by simpa using h5⟩
  obtain ⟨hc₀, h4⟩ := hfst h2
  obtain ⟨hfP, hbP⟩ := hfst h4
  rw [sUnion_ubCond] at h3
  obtain ⟨-, h3⟩ := mem_ubCond.1 h3
  have hlθ' : l ∈ θ' := e.mem_iff.1 hlθ
  have hbW : sUnion b ⊆ W := by
    have h5 : b ∈ Vs θ' := e.mem_iff.1 (by rw [he.map_Vs hθ'.1]; exact hlW _ hbl)
    exact isTrans_Vs hθ'.1 _ (sUnion_mem_Vs hθ' h5)
  have hωl : omega ∈ (l : V) := (hsup _).2 ⟨_, h0, (hδ _ h0).1.smallCard.2.1⟩
  rcases h3 with h3 | ⟨h3, h5⟩
  · -- the trace of a countable submodel on `V_θ` is not `V_θ`
    have h6 : power (omega : setSub (Vs μ)) ⊆ P.tr W := by
      rw [h3]
      refine isTrans_Vs hθ'.1 _ (power_mem_Vs hθ' (ord_mem_Vs hθ' (e.mem_iff.1 ?_)))
      rw [e.map_omega]; exact hθ.1.trans hωl hlθ
    exact (not_power_leC _ ((leC_of_subset h6).trans (P.ctbl_tr W))).elim
  · have h7 : P.tr W ∩ sUnion b = P.tr (sUnion b) := SetModel.ext fun z => by
      rw [mem_inter, P.mem_tr, P.mem_tr]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hbW z h.1, h.2⟩, h.1⟩⟩
    refine ⟨P, ⟨hbP, hc₀, hfP, h7 ▸ h3⟩, fun ν ⟨k, hk, hν⟩ => ?_⟩
    have hkμ : k ∈ Vs μ := ord_mem_Vs hμl (hμo.trans hk hnμ)
    have h8 : (ν : setSub (Vs μ)) = app f ⟨k, hkμ⟩ := e.inj (hν.trans (e.map_app f ⟨k, hkμ⟩).symm)
    have h9 : (ν : setSub (Vs μ)) ∈ θ' := e.mem_iff.1 (by
      change ((ν : setSub (Vs μ)) : V) ∈ θ
      rw [hν]; exact hfθ k hk)
    have h10 := h5 ⟨k, hkμ⟩ (e.mem_iff.1 hk)
    rw [← h8] at h10
    have hlW' : Vs l ⊆ W := Vs_mono hlo hθ'.1 (hθ'.1.1 _ hlθ')
    exact ub_cX_eq_cY P ν.property (hθ'.1.mem h9) hlW' hlo (fun w hw F hF =>
      isTrans_mem_Vs hθ' hF (prod_mem_Vs hθ' (power_mem_Vs hθ' (hlW' w hw)) (ord_mem_Vs hθ' h9))) h10

end Woodin2019
