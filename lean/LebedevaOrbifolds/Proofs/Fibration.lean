module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Basic
public import LebedevaOrbifolds.Defs.ExternalHyps
public import LebedevaOrbifolds.Proofs.Basics
public import LebedevaOrbifolds.Proofs.MidpointCore
public import LebedevaOrbifolds.Proofs.LaneBHelpers
public import LebedevaOrbifolds.Proofs.TorusAndCliff
public import LebedevaOrbifolds.Proofs.CocompactReduction

@[expose] public section

/-!
# Universal Unweighted `ℚ`-Reducible Fibration (Theorem 2.6 / C14) and Minimal Counterexample (C21)

This module proves:
- `C14`: `thm_2_6_fibration_proved` (Theorem 2.6)
- `C21`: `cor_1_3_minimal_counterexample_proved` (Corollary 1.3)
-/

namespace LebedevaOrbifolds.Proofs

open LebedevaOrbifolds

private lemma rational_subspace_real_finrank_and_proj_discrete {n : ℕ}
    {Γ : Subgroup (EucIsom n)} (hΓ : IsCocompactCryst Γ)
    (U₁ : Submodule ℚ (Euc n)) (hUle : U₁ ≤ rationalSpace Γ) :
    let V₁ : Submodule ℝ (Euc n) := Submodule.span ℝ (U₁ : Set (Euc n))
    Module.finrank ℝ V₁ = Module.finrank ℚ U₁ ∧
    Module.finrank ℝ (V₁ᗮ : Submodule ℝ (Euc n)) = n - Module.finrank ℚ U₁ ∧
    (Submodule.span ℝ ((fun v : Euc n => (V₁ᗮ.orthogonalProjectionOnto v).1) '' (transLattice Γ : Set (Euc n))) = V₁ᗮ) ∧
    (Submodule.span ℝ ((transLattice Γ : Set (Euc n)) ∩ (V₁ : Set (Euc n))) = V₁) ∧
    (∀ R : ℝ, ((fun v : Euc n => V₁ᗮ.orthogonalProjectionOnto v) ''
      {v : Euc n | v ∈ transLattice Γ ∧ ‖V₁ᗮ.orthogonalProjectionOnto v‖ ≤ R}).Finite) := by
  intro V₁
  rcases LaneB.exists_latticeBasis_of_cocompact hΓ with ⟨b, hb⟩
  have hfinQ := LaneB.rationalSpace_finite_and_finrank hΓ
  have : Module.Finite ℚ (rationalSpace Γ) := hfinQ.1
  let U₁' : Submodule ℚ (rationalSpace Γ) :=
    { carrier := {x : rationalSpace Γ | x.1 ∈ U₁}
      zero_mem' := U₁.zero_mem
      add_mem' := fun ha hb => U₁.add_mem ha hb
      smul_mem' := fun q _ hx => U₁.smul_mem q hx }
  have hU₁'_dim : Module.finrank ℚ U₁' = Module.finrank ℚ U₁ := by
    let e : U₁' ≃ₗ[ℚ] U₁ :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, hUle x.2⟩, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  rcases Submodule.exists_isCompl U₁' with ⟨U₂', hcompl⟩
  let n₁ := Module.finrank ℚ U₁'
  let n₂ := Module.finrank ℚ U₂'
  have hsum_dim : n₁ + n₂ = n := by
    have := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hfinQ.2] at this; exact this
  let bu := Module.finBasis ℚ U₁'
  let bw := Module.finBasis ℚ U₂'
  let fullVec : Fin n₁ ⊕ Fin n₂ → rationalSpace Γ := Sum.elim (fun i => (bu i).1) (fun j => (bw j).1)
  have hfull_liQ : LinearIndependent ℚ fullVec := by
    rw [linearIndependent_iff']
    intro s c hc
    have hsplit : ∑ i ∈ s.filter (fun x => Sum.isLeft x), c i • fullVec i +
        ∑ j ∈ s.filter (fun x => !Sum.isLeft x), c j • fullVec j = 0 := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by simp_all))]
      convert hc using 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        cases hx : Sum.isLeft x
        · exact Or.inr ⟨h, by simp⟩
        · exact Or.inl ⟨h, by simp⟩
    have hL : ∑ i ∈ s.filter (fun x => Sum.isLeft x), c i • fullVec i ∈ U₁' :=
      Submodule.sum_mem _ fun x hx => by
        cases x with
        | inl i => exact Submodule.smul_mem _ _ (bu i).2
        | inr j => simp only [Finset.mem_filter, Sum.isLeft_inr, Bool.false_eq_true, and_false] at hx
    have hR : ∑ j ∈ s.filter (fun x => !Sum.isLeft x), c j • fullVec j ∈ U₂' :=
      Submodule.sum_mem _ fun x hx => by
        cases x with
        | inl i => simp only [Finset.mem_filter, Sum.isLeft_inl, Bool.not_true, Bool.false_eq_true, and_false] at hx
        | inr j => exact Submodule.smul_mem _ _ (bw j).2
    have hL0 : ∑ i ∈ s.filter (fun x => Sum.isLeft x), c i • fullVec i = 0 := by
      have hneg : ∑ i ∈ s.filter (fun x => Sum.isLeft x), c i • fullVec i =
          -(∑ j ∈ s.filter (fun x => !Sum.isLeft x), c j • fullVec j) := eq_neg_of_add_eq_zero_left hsplit
      have hbot : ∑ i ∈ s.filter (fun x => Sum.isLeft x), c i • fullVec i ∈ U₁' ⊓ U₂' :=
        ⟨hL, hneg ▸ U₂'.neg_mem hR⟩
      rw [hcompl.inf_eq_bot] at hbot
      exact (Submodule.mem_bot ℚ).mp hbot
    have hR0 : ∑ j ∈ s.filter (fun x => !Sum.isLeft x), c j • fullVec j = 0 := by
      rw [hL0, zero_add] at hsplit; exact hsplit
    intro x hx
    cases x with
    | inl i =>
      have hli := bu.linearIndependent
      rw [linearIndependent_iff'] at hli
      let s1 : Finset (Fin n₁) := Finset.univ.filter (fun a => Sum.inl a ∈ s)
      have hsum1 : ∑ a ∈ s1, c (Sum.inl a) • bu a = 0 := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        have heq : ∑ a ∈ s1, c (Sum.inl a) • (bu a).1 =
            ∑ y ∈ s.filter (fun z => Sum.isLeft z), c y • fullVec y := by
          refine Finset.sum_bij (fun a _ => Sum.inl a) (fun a ha => by simp [s1] at ha; simp [ha])
            (fun _ _ _ _ h => Sum.inl.inj h)
            (fun y hy => by cases y with
              | inl a => exact ⟨a, by simp [s1]; exact (Finset.mem_filter.mp hy).1, rfl⟩
              | inr b => simp at hy)
            (fun _ _ => rfl)
        simpa [heq] using hL0
      exact hli s1 (fun a => c (Sum.inl a)) hsum1 i (by simp [s1, hx])
    | inr j =>
      have hli := bw.linearIndependent
      rw [linearIndependent_iff'] at hli
      let s2 : Finset (Fin n₂) := Finset.univ.filter (fun a => Sum.inr a ∈ s)
      have hsum2 : ∑ a ∈ s2, c (Sum.inr a) • bw a = 0 := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        have heq : ∑ a ∈ s2, c (Sum.inr a) • (bw a).1 =
            ∑ y ∈ s.filter (fun z => !Sum.isLeft z), c y • fullVec y := by
          refine Finset.sum_bij (fun a _ => Sum.inr a) (fun a ha => by simp [s2] at ha; simp [ha])
            (fun _ _ _ _ h => Sum.inr.inj h)
            (fun y hy => by cases y with
              | inl a => simp at hy
              | inr b => exact ⟨b, by simp [s2]; exact (Finset.mem_filter.mp hy).1, rfl⟩)
            (fun _ _ => rfl)
        simpa [heq] using hR0
      exact hli s2 (fun a => c (Sum.inr a)) hsum2 j (by simp [s2, hx])
  have hfull_spanQ : Submodule.span ℚ (Set.range fullVec) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hsup : x ∈ U₁' ⊔ U₂' := hcompl.sup_eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hsup with ⟨x1, hx1, x2, hx2, rfl⟩
    have hx1_eq : x1 = ∑ i : Fin n₁, bu.repr ⟨x1, hx1⟩ i • (bu i).1 := by
      have h := congrArg Subtype.val (bu.sum_repr ⟨x1, hx1⟩)
      rw [AddSubmonoidClass.coe_finsetSum] at h
      exact h.symm
    have hx2_eq : x2 = ∑ j : Fin n₂, bw.repr ⟨x2, hx2⟩ j • (bw j).1 := by
      have h := congrArg Subtype.val (bw.sum_repr ⟨x2, hx2⟩)
      rw [AddSubmonoidClass.coe_finsetSum] at h
      exact h.symm
    rw [hx1_eq, hx2_eq]
    refine Submodule.add_mem _
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩))
  let bQ : Module.Basis (Fin n₁ ⊕ Fin n₂) ℚ (rationalSpace Γ) :=
    Module.Basis.mk hfull_liQ (by rw [hfull_spanQ])
  have hb_in_Q : ∀ r : Fin n, b r ∈ rationalSpace Γ := fun r => by
    apply Submodule.subset_span
    show b r ∈ transLattice Γ
    rw [hb]; intro j; by_cases h : j = r
    · subst h; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [h]⟩
  have hfull_spanR : Submodule.span ℝ (Set.range (fun z => (fullVec z).1)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
    have hbr : (⟨b r, hb_in_Q r⟩ : rationalSpace Γ) = ∑ z, bQ.repr ⟨b r, hb_in_Q r⟩ z • fullVec z := by
      simpa [bQ] using (bQ.sum_repr ⟨b r, hb_in_Q r⟩).symm
    have hbr' : b r = ∑ z, (bQ.repr ⟨b r, hb_in_Q r⟩ z : ℝ) • (fullVec z).1 := by
      have := congrArg Subtype.val hbr
      simpa [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, Rat.cast_smul_eq_qsmul] using this
    rw [hbr']
    exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, rfl⟩)
  have hfull_card : Fintype.card (Fin n₁ ⊕ Fin n₂) = Module.finrank ℝ (Euc n) := by
    simp [hsum_dim]
  let bR : Module.Basis (Fin n₁ ⊕ Fin n₂) ℝ (Euc n) :=
    basisOfTopLeSpanOfCardEqFinrank (fun z => (fullVec z).1) (by rw [hfull_spanR]) hfull_card
  have hV₁_eq_span : V₁ = Submodule.span ℝ (Set.range (fun i : Fin n₁ => (bu i).1.1)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      have hx_eq : (⟨⟨x, hUle hx⟩, hx⟩ : U₁') = ∑ i : Fin n₁, bu.repr ⟨⟨x, hUle hx⟩, hx⟩ i • bu i :=
        (bu.sum_repr _).symm
      have hx' : x = ∑ i : Fin n₁, (bu.repr ⟨⟨x, hUle hx⟩, hx⟩ i : ℝ) • (bu i).1.1 := by
        have h1 := congrArg (fun z : U₁' => z.1) hx_eq
        rw [AddSubmonoidClass.coe_finsetSum] at h1
        have h2 := congrArg Subtype.val h1
        rw [AddSubmonoidClass.coe_finsetSum] at h2
        refine h2.trans (Finset.sum_congr rfl fun i _ => ?_)
        exact (Rat.cast_smul_eq_qsmul ℝ _ _).symm
      rw [hx']
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span (bu i).2
  have hV₁_dim : Module.finrank ℝ V₁ = Module.finrank ℚ U₁ := by
    rw [← hU₁'_dim, hV₁_eq_span]
    have hfun : ((bR : Fin n₁ ⊕ Fin n₂ → Euc n) ∘ Sum.inl) = (fun i : Fin n₁ => (bu i).1.1) := by
      funext i; simp [bR, fullVec]
    have hli : LinearIndependent ℝ (fun i : Fin n₁ => (bu i).1.1) := by
      rw [← hfun]
      exact bR.linearIndependent.comp Sum.inl Sum.inl_injective
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hV₁perp_dim : Module.finrank ℝ (V₁ᗮ : Submodule ℝ (Euc n)) = n - Module.finrank ℚ U₁ := by
    have h := Submodule.finrank_add_finrank_orthogonal V₁
    rw [hV₁_dim, finrank_euclideanSpace_fin] at h; omega
  let pw : Fin n₂ → V₁ᗮ := fun j => V₁ᗮ.orthogonalProjectionOnto (bw j).1.1
  have hpw_li : LinearIndependent ℝ pw := by
    rw [linearIndependent_iff']
    intro s c hc j hj
    have hsum_V1 : ∑ a ∈ s, c a • (bw a).1.1 ∈ V₁ := by
      have h0 : V₁ᗮ.orthogonalProjectionOnto (∑ a ∈ s, c a • (bw a).1.1) = 0 := by
        simpa [pw, map_sum, map_smul] using hc
      rw [orthProj_eq_zero_iff, Submodule.orthogonal_orthogonal] at h0; exact h0
    rw [hV₁_eq_span] at hsum_V1
    rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hsum_V1 with ⟨d, hd⟩
    have hcomb : ∑ z : Fin n₁ ⊕ Fin n₂,
        (Sum.elim (fun i => d i) (fun a => if a ∈ s then -c a else 0) z) • bR z = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [bR, coe_basisOfTopLeSpanOfCardEqFinrank, fullVec, Sum.elim_inl, Sum.elim_inr,
        ite_smul, zero_smul]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp only [neg_smul, Finset.sum_neg_distrib]
      rw [hd]; abel
    have hzero := (linearIndependent_iff'.mp bR.linearIndependent) Finset.univ _ hcomb (Sum.inr j) (Finset.mem_univ _)
    simp [hj] at hzero; exact hzero
  have hpw_card : Fintype.card (Fin n₂) = Module.finrank ℝ V₁ᗮ := by
    rw [Fintype.card_fin, hV₁perp_dim, ← hU₁'_dim]; omega
  let bPerp : Module.Basis (Fin n₂) ℝ V₁ᗮ :=
    Module.Basis.mk hpw_li (le_of_eq (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hpw_li, hpw_card])).symm)
  let D : ℕ := ∏ r : Fin n, ∏ z : Fin n₁ ⊕ Fin n₂, (bQ.repr ⟨b r, hb_in_Q r⟩ z).den
  have hD_pos : 0 < D := Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _
  have hD_mul_int : ∀ (r : Fin n) (z : Fin n₁ ⊕ Fin n₂),
      ∃ m : ℤ, ((D : ℝ)) * (bQ.repr ⟨b r, hb_in_Q r⟩ z : ℝ) = (m : ℝ) := by
    intro r z
    set q := bQ.repr ⟨b r, hb_in_Q r⟩ z
    have hdvd : q.den ∣ D :=
      (Finset.dvd_prod_of_mem (fun z' => (bQ.repr ⟨b r, hb_in_Q r⟩ z').den) (Finset.mem_univ z)).trans
        (Finset.dvd_prod_of_mem (fun r' => ∏ z', (bQ.repr ⟨b r', hb_in_Q r'⟩ z').den) (Finset.mem_univ r))
    rcases hdvd with ⟨t, ht⟩
    refine ⟨(t : ℤ) * q.num, ?_⟩
    have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
    have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt q.den_pos)
    rw [ht, hq_eq]; push_cast; field_simp [hden_ne]
  have hproj_int : ∀ v ∈ transLattice Γ, ∀ j : Fin n₂,
      ∃ m : ℤ, (D : ℝ) * (bPerp.repr (V₁ᗮ.orthogonalProjectionOnto v) j) = (m : ℝ) := by
    intro v hv j
    choose kv hkv using (hb v).mp hv
    have hv_eq : v = ∑ r : Fin n, (kv r : ℝ) • b r := by
      conv_lhs => rw [← b.sum_repr v]
      exact Finset.sum_congr rfl fun r _ => by rw [hkv r]
    have hbr_eq : ∀ r : Fin n, b r = ∑ z, (bQ.repr ⟨b r, hb_in_Q r⟩ z : ℝ) • (fullVec z).1 := fun r => by
      have := congrArg Subtype.val (bQ.sum_repr ⟨b r, hb_in_Q r⟩).symm
      simpa [bQ, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, Rat.cast_smul_eq_qsmul] using this
    have hproj_br : ∀ r : Fin n, V₁ᗮ.orthogonalProjectionOnto (b r) =
        ∑ j' : Fin n₂, (bQ.repr ⟨b r, hb_in_Q r⟩ (Sum.inr j') : ℝ) • bPerp j' := by
      intro r
      conv_lhs => rw [hbr_eq r]
      rw [map_sum, Fintype.sum_sum_type]
      have hleft0 : ∑ i : Fin n₁, V₁ᗮ.orthogonalProjectionOnto
          ((bQ.repr ⟨b r, hb_in_Q r⟩ (Sum.inl i) : ℝ) • (fullVec (Sum.inl i)).1) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, show V₁ᗮ.orthogonalProjectionOnto (fullVec (Sum.inl i)).1 = 0 from by
          rw [orthProj_eq_zero_iff, Submodule.orthogonal_orthogonal]
          exact Submodule.subset_span (bu i).2, smul_zero]
      rw [hleft0, zero_add]
      refine Finset.sum_congr rfl fun j' _ => by
        rw [map_smul]; congr 1; exact (Module.Basis.mk_apply hpw_li _ j').symm
    have hproj_v : V₁ᗮ.orthogonalProjectionOnto v =
        ∑ j' : Fin n₂, (∑ r : Fin n, (kv r : ℝ) * (bQ.repr ⟨b r, hb_in_Q r⟩ (Sum.inr j') : ℝ)) • bPerp j' := by
      rw [hv_eq, map_sum]
      simp_rw [map_smul, hproj_br, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j' _ => by rw [Finset.sum_smul]
    have hrepr_j : bPerp.repr (V₁ᗮ.orthogonalProjectionOnto v) j =
        ∑ r : Fin n, (kv r : ℝ) * (bQ.repr ⟨b r, hb_in_Q r⟩ (Sum.inr j) : ℝ) := by
      rw [hproj_v, map_sum]
      simp [Finsupp.coe_finsetSum, Finset.sum_apply, Module.Basis.repr_self, Finsupp.single_apply]
    rw [hrepr_j, Finset.mul_sum]
    choose mr hmr using fun r => hD_mul_int r (Sum.inr j)
    refine ⟨∑ r : Fin n, kv r * mr r, ?_⟩
    push_cast
    exact Finset.sum_congr rfl fun r _ => by rw [← hmr r]; ring
  have hrat : ∀ y ∈ rationalSpace Γ, ∀ r : Fin n, ∃ q : ℚ, b.repr y r = (q : ℝ) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem w hw => intro r; rcases (hb w).mp hw r with ⟨k, hk⟩; exact ⟨k, by simpa using hk⟩
    | zero => intro r; exact ⟨0, by simp⟩
    | add x y _ _ ihx ihy =>
      intro r; rcases ihx r with ⟨qx, hqx⟩; rcases ihy r with ⟨qy, hqy⟩
      exact ⟨qx + qy, by simp [map_add, hqx, hqy]⟩
    | smul c x _ ihx =>
      intro r; rcases ihx r with ⟨qx, hqx⟩
      exact ⟨c * qx, by rw [← Rat.cast_smul_eq_qsmul ℝ c x, map_smul]; simp [hqx]⟩
  have hclear : ∀ y ∈ rationalSpace Γ, ∃ M : ℕ, 0 < M ∧ (M : ℝ) • y ∈ transLattice Γ := by
    intro y hy
    choose qy hqy using hrat y hy
    let M : ℕ := ∏ r : Fin n, (qy r).den
    have hM_pos : 0 < M := Finset.prod_pos fun _ _ => Rat.den_pos _
    refine ⟨M, hM_pos, ?_⟩
    rw [hb]; intro r
    rcases Finset.dvd_prod_of_mem (fun r => (qy r).den) (Finset.mem_univ r) with ⟨t, ht⟩
    refine ⟨(t : ℤ) * (qy r).num, ?_⟩
    dsimp only [M]
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hqy r, ht]
    have hq_eq : ((qy r) : ℝ) = ((qy r).num : ℝ) / ((qy r).den : ℝ) := by exact_mod_cast (Rat.num_div_den (qy r)).symm
    have hden_ne : ((qy r).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (qy r).den_pos)
    rw [hq_eq]; push_cast; field_simp [hden_ne]
  refine ⟨hV₁_dim, hV₁perp_dim, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨v, _, rfl⟩; exact (V₁ᗮ.orthogonalProjectionOnto v).2
    · intro x hx
      have hx_eq : (⟨x, hx⟩ : V₁ᗮ) = ∑ j : Fin n₂, bPerp.repr ⟨x, hx⟩ j • bPerp j :=
        (bPerp.sum_repr ⟨x, hx⟩).symm
      have hx' : x = ∑ j : Fin n₂, bPerp.repr ⟨x, hx⟩ j • (V₁ᗮ.orthogonalProjectionOnto (bw j).1.1).1 := by
        have := congrArg Subtype.val hx_eq
        simpa [AddSubmonoidClass.coe_finsetSum, bPerp, pw] using this
      rw [hx']
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      rcases hclear (bw j).1.1 (bw j).1.2 with ⟨Mj, hMj_pos, hMj_mem⟩
      have hMj_ne : (Mj : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hMj_pos)
      have heq : (V₁ᗮ.orthogonalProjectionOnto (bw j).1.1).1 =
          ((Mj : ℝ)⁻¹) • (V₁ᗮ.orthogonalProjectionOnto ((Mj : ℝ) • (bw j).1.1)).1 := by
        rw [map_smul]; simp [inv_smul_smul₀ hMj_ne]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(Mj : ℝ) • (bw j).1.1, hMj_mem, rfl⟩)
  · apply le_antisymm
    · rw [Submodule.span_le]; exact Set.inter_subset_right
    · rw [hV₁_eq_span, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rcases hclear (bu i).1.1 (bu i).1.2 with ⟨Mi, hMi_pos, hMi_mem⟩
      have hMi_ne : (Mi : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hMi_pos)
      have hmem : ((Mi : ℝ)⁻¹) • ((Mi : ℝ) • (bu i).1.1) ∈
          Submodule.span ℝ ((transLattice Γ : Set (Euc n)) ∩ (V₁ : Set (Euc n))) :=
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨hMi_mem, V₁.smul_mem _ (Submodule.subset_span (bu i).2)⟩)
      rw [← hV₁_eq_span]
      rwa [inv_smul_smul₀ hMi_ne] at hmem
  · intro R
    have hcoord_bdd : ∀ j : Fin n₂, ∃ C : ℝ, ∀ y : V₁ᗮ, ‖y‖ ≤ R → |bPerp.repr y j| ≤ C := by
      intro j
      let f : V₁ᗮ →L[ℝ] ℝ := (bPerp.coord j).toContinuousLinearMap
      refine ⟨‖f‖ * max R 0, fun y hy => ?_⟩
      calc |bPerp.repr y j| = ‖f y‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f‖ * ‖y‖ := f.le_opNorm y
        _ ≤ ‖f‖ * max R 0 := mul_le_mul_of_nonneg_left (hy.trans (le_max_left R 0)) (norm_nonneg f)
    choose Cj hCj using hcoord_bdd
    let B : Fin n₂ → Set ℤ := fun j =>
      Set.Icc (-(⌊(D : ℝ) * Cj j + 2⌋ + 1)) (⌊(D : ℝ) * Cj j + 2⌋ + 1)
    have hBfin : (Set.pi Set.univ B).Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
    let mkVec : (Fin n₂ → ℤ) → V₁ᗮ := fun c => ∑ j : Fin n₂, ((c j : ℝ) / (D : ℝ)) • bPerp j
    refine (hBfin.image mkVec).subset ?_
    rintro _ ⟨v, ⟨hv, hvR⟩, rfl⟩
    choose mv hmv using hproj_int v hv
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
    refine ⟨mv, fun j _ => ?_, ?_⟩
    · have h1 : |bPerp.repr (V₁ᗮ.orthogonalProjectionOnto v) j| ≤ Cj j := hCj j (V₁ᗮ.orthogonalProjectionOnto v) hvR
      have h2 : |(mv j : ℝ)| ≤ (D : ℝ) * Cj j := by
        rw [← hmv j, abs_mul, abs_of_pos (Nat.cast_pos.mpr hD_pos)]
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg D)
      have hfl := Int.lt_floor_add_one ((D : ℝ) * Cj j + 2)
      rw [abs_le] at h2
      have hub : (mv j : ℝ) ≤ ((⌊(D : ℝ) * Cj j + 2⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith
      have hlb : ((-(⌊(D : ℝ) * Cj j + 2⌋ + 1) : ℤ) : ℝ) ≤ (mv j : ℝ) := by push_cast; linarith
      exact ⟨by exact_mod_cast hlb, by exact_mod_cast hub⟩
    · change mkVec mv = V₁ᗮ.orthogonalProjectionOnto v
      conv_rhs => rw [← bPerp.sum_repr (V₁ᗮ.orthogonalProjectionOnto v)]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; rw [← hmv j, mul_div_cancel_left₀ _ hD_ne]

private noncomputable def restrictOrthSub {n m : ℕ}
    (W : Submodule ℝ (Euc n)) (ι : W ≃ₗᵢ[ℝ] Euc m)
    (G : Subgroup (Orth n)) (hW : ∀ g ∈ G, ∀ v ∈ W, g v ∈ W) : G →* Orth m where
  toFun g :=
    { toFun := fun y => ι ⟨g.1 (ι.symm y).1, hW g.1 g.2 _ (ι.symm y).2⟩
      invFun := fun y => ι ⟨g.1⁻¹ (ι.symm y).1, hW g.1⁻¹ (G.inv_mem g.2) _ (ι.symm y).2⟩
      map_add' := fun a b => by
        rw [← map_add]; congr 1; apply Subtype.ext
        change g.1 (ι.symm (a + b)).1 = g.1 (ι.symm a).1 + g.1 (ι.symm b).1
        rw [map_add]; exact map_add g.1 _ _
      map_smul' := fun c a => by
        rw [← map_smul]; congr 1; apply Subtype.ext
        change g.1 (ι.symm (c • a)).1 = c • g.1 (ι.symm a).1
        rw [map_smul]; exact map_smul g.1 c _
      left_inv := fun y => by
        dsimp only; rw [LinearIsometryEquiv.symm_apply_apply]
        have : (⟨g.1⁻¹ (g.1 (ι.symm y).1), hW g.1⁻¹ (G.inv_mem g.2) _ (hW g.1 g.2 _ (ι.symm y).2)⟩ : W) = ι.symm y := by
          apply Subtype.ext; change g.1⁻¹ (g.1 (ι.symm y).1) = (ι.symm y).1; simp
        rw [this]; exact ι.apply_symm_apply y
      right_inv := fun y => by
        dsimp only; rw [LinearIsometryEquiv.symm_apply_apply]
        have : (⟨g.1 (g.1⁻¹ (ι.symm y).1), hW g.1 g.2 _ (hW g.1⁻¹ (G.inv_mem g.2) _ (ι.symm y).2)⟩ : W) = ι.symm y := by
          apply Subtype.ext; change g.1 (g.1⁻¹ (ι.symm y).1) = (ι.symm y).1; simp
        rw [this]; exact ι.apply_symm_apply y
      norm_map' := fun y => by
        change ‖ι ⟨g.1 (ι.symm y).1, _⟩‖ = ‖y‖
        rw [ι.norm_map]; change ‖g.1 (ι.symm y).1‖ = ‖y‖; rw [g.1.norm_map]; exact ι.symm.norm_map y }
  map_one' := by
    apply LinearIsometryEquiv.ext; intro y
    change ι ⟨(1 : Orth n) (ι.symm y).1, _⟩ = y
    have : (⟨(1 : Orth n) (ι.symm y).1, hW 1 G.one_mem _ (ι.symm y).2⟩ : W) = ι.symm y := by
      apply Subtype.ext; rfl
    rw [this]; exact ι.apply_symm_apply y
  map_mul' g₁ g₂ := by
    apply LinearIsometryEquiv.ext; intro y
    change ι ⟨(g₁.1 * g₂.1) (ι.symm y).1, _⟩ = ι ⟨g₁.1 (ι.symm (ι ⟨g₂.1 (ι.symm y).1, _⟩)).1, _⟩
    congr 1; apply Subtype.ext
    change (g₁.1 * g₂.1) (ι.symm y).1 = g₁.1 (ι.symm (ι ⟨g₂.1 (ι.symm y).1, _⟩)).1
    rw [LinearIsometryEquiv.symm_apply_apply]; rfl

set_option maxHeartbeats 600000 in
theorem thm_2_6_fibration_proved {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ)
    (U₁ : Submodule ℚ (Euc n))
    (hUinv : IsGInvariantQSubspace Γ U₁)
    (_hUneBot : U₁ ≠ ⊥)
    (_hUneTop : U₁ ≠ rationalSpace Γ) :
    let n₁ := Module.finrank ℚ U₁
    let n₂ := n - n₁
    ∃ (ΓB : Subgroup (EucIsom n₂))
      (Γf : MaxFiniteClasses ΓB → Subgroup (EucIsom n₁)),
      IsCocompactCryst ΓB ∧
      Finite (MaxFiniteClasses ΓB) ∧
      (∃ (qB : pointGroup Γ →* pointGroup ΓB), Function.Surjective qB) ∧
      (∀ α : MaxFiniteClasses ΓB,
        IsCocompactCryst (Γf α) ∧
        Finite (MaxFiniteClasses (Γf α)) ∧
        ∃ (H : Subgroup (pointGroup Γ)) (qf : H →* pointGroup (Γf α)),
          Function.Surjective qf) ∧
      Finite (MaxFiniteClasses Γ) ∧
      M Γ ≤ ∑ᶠ α : MaxFiniteClasses ΓB, M (Γf α) ∧
      (∀ B : ℕ, (∀ α : MaxFiniteClasses ΓB, M (Γf α) ≤ B) → M Γ ≤ M ΓB * B) := by
  intro n₁ n₂
  let V₁ : Submodule ℝ (Euc n) := Submodule.span ℝ (U₁ : Set (Euc n))
  rcases rational_subspace_real_finrank_and_proj_discrete hΓ U₁ hUinv.1 with
    ⟨hV₁_dim, hV₁perp_dim, hproj_span, hL1_span, hproj_disc⟩
  have hV₁_Ginv : ∀ g ∈ pointGroup Γ, ∀ v ∈ V₁, g v ∈ V₁ := by
    intro g hg v hv
    induction hv using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (hUinv.2 g hg x hx)
    | zero => rw [map_zero]; exact V₁.zero_mem
    | add x y _ _ ihx ihy => rw [map_add]; exact V₁.add_mem ihx ihy
    | smul c x _ ihx => rw [map_smul]; exact V₁.smul_mem c ihx
  have hV₁perp_Ginv : ∀ g ∈ pointGroup Γ, ∀ v ∈ V₁ᗮ, g v ∈ V₁ᗮ := by
    intro g hg v hv u hu
    have hu' : g⁻¹ u ∈ V₁ := hV₁_Ginv g⁻¹ ((pointGroup Γ).inv_mem hg) u hu
    calc @inner ℝ (Euc n) _ u (g v)
        = @inner ℝ (Euc n) _ (g (g⁻¹ u)) (g v) := by simp
      _ = @inner ℝ (Euc n) _ (g⁻¹ u) v := g.inner_map_map _ _
      _ = 0 := hv _ hu'
  let ι₁ : V₁ ≃ₗᵢ[ℝ] Euc n₁ := submoduleIsoEuc V₁ hV₁_dim
  let ιB : (V₁ᗮ : Submodule ℝ (Euc n)) ≃ₗᵢ[ℝ] Euc n₂ := submoduleIsoEuc V₁ᗮ hV₁perp_dim
  let pB : Euc n →ₗ[ℝ] V₁ᗮ := V₁ᗮ.orthogonalProjectionOnto.toLinearMap
  have hpB_inv : ∀ (γ : Γ) (x : Euc n), pB (γ.1 x) = pB (γ.1 (pB x).1) := by
    intro γ x
    have hdiff : x - (pB x).1 ∈ V₁ := by
      have : x - (pB x).1 ∈ (V₁ᗮ)ᗮ := sub_orthProj_mem V₁ᗮ x
      rwa [Submodule.orthogonal_orthogonal] at this
    have hgx : γ.1 x - γ.1 (pB x).1 = linearPart γ.1 (x - (pB x).1) := by
      rw [isom_apply_eq γ.1 x, isom_apply_eq γ.1 (pB x).1, map_sub]; abel
    have h0 : pB (γ.1 x - γ.1 (pB x).1) = 0 := by
      change V₁ᗮ.orthogonalProjectionOnto _ = 0
      rw [orthProj_eq_zero_iff, Submodule.orthogonal_orthogonal, hgx]
      exact hV₁_Ginv (linearPart γ.1) ⟨γ.1, γ.2, rfl⟩ _ hdiff
    rw [map_sub] at h0; exact sub_eq_zero.mp h0
  let q0Fun : Γ → EucIsom n₂ := fun γ =>
    { toFun := fun y => ιB (pB (γ.1 (ιB.symm y).1))
      invFun := fun y => ιB (pB (γ.1⁻¹ (ιB.symm y).1))
      left_inv := fun y => by
        dsimp only
        rw [LinearIsometryEquiv.symm_apply_apply]
        have hinv : (γ⁻¹ : Γ).1 = γ.1⁻¹ := rfl
        rw [← hinv, ← hpB_inv γ⁻¹ (γ.1 (ιB.symm y).1), hinv]
        change ιB (V₁ᗮ.orthogonalProjectionOnto (γ.1⁻¹ (γ.1 (ιB.symm y).1))) = y
        simp
      right_inv := fun y => by
        dsimp only
        rw [LinearIsometryEquiv.symm_apply_apply, ← hpB_inv γ (γ.1⁻¹ (ιB.symm y).1)]
        change ιB (V₁ᗮ.orthogonalProjectionOnto (γ.1 (γ.1⁻¹ (ιB.symm y).1))) = y
        simp
      isometry_toFun := Isometry.of_dist_eq fun y₁ y₂ => by
        rw [ιB.dist_map, dist_eq_norm, dist_eq_norm]
        have hsub : (pB (γ.1 (ιB.symm y₁).1) - pB (γ.1 (ιB.symm y₂).1)).1 =
            linearPart γ.1 ((ιB.symm y₁).1 - (ιB.symm y₂).1) := by
          rw [← map_sub]
          have hd : γ.1 (ιB.symm y₁).1 - γ.1 (ιB.symm y₂).1 =
              linearPart γ.1 ((ιB.symm y₁).1 - (ιB.symm y₂).1) := by
            rw [isom_apply_eq γ.1 (ιB.symm y₁).1, isom_apply_eq γ.1 (ιB.symm y₂).1, map_sub]; abel
          rw [hd]
          exact congrArg Subtype.val (orthProj_self V₁ᗮ
            ⟨linearPart γ.1 _, hV₁perp_Ginv _ ⟨γ.1, γ.2, rfl⟩ _ (V₁ᗮ.sub_mem (ιB.symm y₁).2 (ιB.symm y₂).2)⟩)
        change ‖(pB (γ.1 (ιB.symm y₁).1) - pB (γ.1 (ιB.symm y₂).1)).1‖ = ‖y₁ - y₂‖
        rw [hsub, (linearPart γ.1).norm_map]
        simpa [dist_eq_norm] using ιB.symm.dist_map y₁ y₂ }
  let q0 : Γ →* EucIsom n₂ :=
    { toFun := q0Fun
      map_one' := by
        apply IsometryEquiv.ext; intro y
        change ιB (V₁ᗮ.orthogonalProjectionOnto (ιB.symm y).1) = y
        rw [orthProj_self V₁ᗮ, ιB.apply_symm_apply]
      map_mul' := fun γ₁ γ₂ => by
        apply IsometryEquiv.ext; intro y
        change ιB (pB ((γ₁ * γ₂).1 (ιB.symm y).1)) =
          ιB (pB (γ₁.1 (ιB.symm (ιB (pB (γ₂.1 (ιB.symm y).1)))).1))
        rw [LinearIsometryEquiv.symm_apply_apply]
        exact congrArg ιB (hpB_inv γ₁ (γ₂.1 (ιB.symm y).1)) }
  let ΓB : Subgroup (EucIsom n₂) := q0.range
  let q : Γ →* ΓB := q0.rangeRestrict
  have hq_surj : Function.Surjective q := q0.rangeRestrict_surjective
  have hq0_lin : ∀ (γ : Γ) (y : Euc n₂),
      linearPart (q0 γ) y = ιB ⟨linearPart γ.1 (ιB.symm y).1,
        hV₁perp_Ginv _ ⟨γ.1, γ.2, rfl⟩ _ (ιB.symm y).2⟩ := by
    intro γ y
    have h1 : q0 γ y - q0 γ 0 = ιB ⟨linearPart γ.1 (ιB.symm y).1,
        hV₁perp_Ginv _ ⟨γ.1, γ.2, rfl⟩ _ (ιB.symm y).2⟩ := by
      change ιB (pB (γ.1 (ιB.symm y).1)) - ιB (pB (γ.1 (ιB.symm 0).1)) = _
      rw [← map_sub, ← map_sub]
      congr 1; apply Subtype.ext
      have hd : γ.1 (ιB.symm y).1 - γ.1 0 = linearPart γ.1 (ιB.symm y).1 := by
        rw [isom_apply_eq γ.1 _]; abel
      simp only [map_zero, Submodule.coe_zero, hd]
      exact congrArg Subtype.val (orthProj_self V₁ᗮ
        ⟨linearPart γ.1 (ιB.symm y).1, hV₁perp_Ginv _ ⟨γ.1, γ.2, rfl⟩ _ (ιB.symm y).2⟩)
    simpa [linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply] using h1
  have hqB_exists : ∃ (qB : pointGroup Γ →* pointGroup ΓB), Function.Surjective qB := by
    let restrictB : pointGroup Γ →* Orth n₂ := restrictOrthSub V₁ᗮ ιB (pointGroup Γ) hV₁perp_Ginv
    have hmem : ∀ g : pointGroup Γ, restrictB g ∈ pointGroup ΓB := by
      rintro ⟨g, ⟨γ, hγ, rfl⟩⟩
      refine ⟨q0 ⟨γ, hγ⟩, ⟨⟨γ, hγ⟩, rfl⟩, ?_⟩
      apply LinearIsometryEquiv.ext; intro y; exact hq0_lin ⟨γ, hγ⟩ y
    let qB : pointGroup Γ →* pointGroup ΓB :=
      { toFun := fun g => ⟨restrictB g, hmem g⟩
        map_one' := Subtype.ext (map_one restrictB)
        map_mul' := fun a b => Subtype.ext (map_mul restrictB a b) }
    refine ⟨qB, ?_⟩
    rintro ⟨g, ⟨f, ⟨γ, rfl⟩, rfl⟩⟩
    refine ⟨⟨linearPart γ.1, ⟨γ.1, γ.2, rfl⟩⟩, Subtype.ext ?_⟩
    apply LinearIsometryEquiv.ext; intro y; exact (hq0_lin γ y).symm
  have hΓB_cryst : IsCocompactCryst ΓB := by
    rcases hqB_exists with ⟨qB, hqB_surj⟩
    have : Finite (pointGroup Γ) := hΓ.2.2.to_subtype
    have hGB_fin : (pointGroup ΓB : Set (Orth n₂)).Finite := by
      have : Finite (pointGroup ΓB) := Finite.of_surjective qB hqB_surj; exact Set.toFinite _
    refine ⟨?_, ?_, hGB_fin⟩
    · intro R
      have hrep : ∀ g : pointGroup Γ, ∃ γ : Γ, linearPart γ.1 = g.1 := fun g => by
        rcases g.2 with ⟨f, hf, hfg⟩; exact ⟨⟨f, hf⟩, hfg⟩
      choose rep hrep_eq using hrep
      let _ : Fintype (pointGroup Γ) := Fintype.ofFinite _
      let C : ℝ := Finset.sup' Finset.univ ⟨⟨1, (pointGroup Γ).one_mem⟩, Finset.mem_univ _⟩
        (fun g : pointGroup Γ => ‖pB ((rep g).1 0)‖)
      have hC : ∀ g : pointGroup Γ, ‖pB ((rep g).1 0)‖ ≤ C :=
        fun g => Finset.le_sup' (f := fun g : pointGroup Γ => ‖pB ((rep g).1 0)‖) (Finset.mem_univ g)
      let T : Set V₁ᗮ := pB '' {v : Euc n | v ∈ transLattice Γ ∧ ‖pB v‖ ≤ R + C}
      have hTfin : T.Finite := hproj_disc (R + C)
      let S : Set (EucIsom n₂) :=
        (fun p : V₁ᗮ × pointGroup Γ => transIsom (ιB p.1) * q0 (rep p.2)) '' (T ×ˢ Set.univ)
      have hSfin : S.Finite := (hTfin.prod Set.finite_univ).image _
      have hsub : (Subtype.val '' {γb : ΓB | ‖γb.1 0‖ ≤ R}) ⊆ S := by
        rintro _ ⟨⟨f, ⟨γ, rfl⟩⟩, hR, rfl⟩
        change ‖q0 γ 0‖ ≤ R at hR
        let g : pointGroup Γ := ⟨linearPart γ.1, ⟨γ.1, γ.2, rfl⟩⟩
        let d : Γ := γ * (rep g)⁻¹
        have hd_lin : linearPart d.1 = 1 := by
          change linearPart (γ.1 * (rep g).1⁻¹) = 1
          rw [map_mul, map_inv, hrep_eq g]; exact mul_inv_cancel _
        have hd_trans : d.1 = transIsom (d.1 0) := by
          apply IsometryEquiv.ext; intro x; rw [isom_apply_eq d.1 x, hd_lin]; simp
        have hd0_lat : d.1 0 ∈ transLattice Γ := by
          show transIsom (d.1 0) ∈ Γ; rw [← hd_trans]; exact d.2
        have hq0_d : q0 d = transIsom (ιB (pB (d.1 0))) := by
          apply IsometryEquiv.ext; intro y
          change ιB (pB (d.1 (ιB.symm y).1)) = y + ιB (pB (d.1 0))
          have h1 : d.1 (ιB.symm y).1 = (ιB.symm y).1 + d.1 0 := by
            conv_lhs => rw [hd_trans]
            rfl
          have hself : pB (ιB.symm y).1 = ιB.symm y := orthProj_self V₁ᗮ (ιB.symm y)
          rw [h1, map_add, hself, map_add, ιB.apply_symm_apply]
        have hq0_γ : q0 γ = transIsom (ιB (pB (d.1 0))) * q0 (rep g) := by
          have : γ = d * rep g := by simp [d]
          rw [this, map_mul, hq0_d]
        have hnorm : ‖pB (d.1 0)‖ ≤ R + C := by
          have h0 : q0 γ 0 = ιB (pB ((rep g).1 0)) + ιB (pB (d.1 0)) := by
            rw [hq0_γ]; change q0 (rep g) 0 + ιB (pB (d.1 0)) = _; simp [q0, q0Fun]
          have h1 : ‖ιB (pB (d.1 0))‖ ≤ ‖q0 γ 0‖ + ‖ιB (pB ((rep g).1 0))‖ := by
            have := norm_sub_le (ιB (pB ((rep g).1 0)) + ιB (pB (d.1 0))) (ιB (pB ((rep g).1 0)))
            rw [add_sub_cancel_left] at this
            rw [← h0] at this
            exact this
          rw [ιB.norm_map, ιB.norm_map] at h1
          have hCg := hC g
          linarith
        exact ⟨(pB (d.1 0), g), ⟨⟨d.1 0, ⟨hd0_lat, hnorm⟩, rfl⟩, trivial⟩, hq0_γ.symm⟩
      exact (hSfin.subset hsub).of_finite_image Subtype.val_injective.injOn
    · rw [eq_top_iff]
      intro y _
      have hlat : ∀ v ∈ transLattice Γ, ιB (pB v) ∈ transLattice ΓB := by
        intro v hv
        refine ⟨⟨transIsom v, hv⟩, ?_⟩
        apply IsometryEquiv.ext; intro z
        change ιB (pB ((ιB.symm z).1 + v)) = z + ιB (pB v)
        rw [map_add, show pB (ιB.symm z).1 = ιB.symm z from orthProj_self V₁ᗮ _, map_add, ιB.apply_symm_apply]
      have hyV : (ιB.symm y).1 ∈ Submodule.span ℝ ((fun v : Euc n => (pB v).1) '' (transLattice Γ : Set (Euc n))) := by
        have heq : Submodule.span ℝ ((fun v : Euc n => (pB v).1) '' (transLattice Γ : Set (Euc n))) = V₁ᗮ := hproj_span
        rw [heq]; exact (ιB.symm y).2
      have hmap : ∀ u ∈ Submodule.span ℝ ((fun v : Euc n => (pB v).1) '' (transLattice Γ : Set (Euc n))),
          ∃ hu : u ∈ V₁ᗮ, ιB ⟨u, hu⟩ ∈ Submodule.span ℝ (transLattice ΓB : Set (Euc n₂)) := by
        intro u hu
        induction hu using Submodule.span_induction with
        | mem w hw =>
          rcases hw with ⟨v, hv, rfl⟩
          exact ⟨(pB v).2, Submodule.subset_span (hlat v hv)⟩
        | zero => exact ⟨V₁ᗮ.zero_mem, by change ιB 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _⟩
        | add a b _ _ iha ihb =>
          rcases iha with ⟨ha', hma⟩; rcases ihb with ⟨hb', hmb⟩
          refine ⟨V₁ᗮ.add_mem ha' hb', ?_⟩
          change ιB (⟨a, ha'⟩ + ⟨b, hb'⟩) ∈ _
          rw [map_add]; exact Submodule.add_mem _ hma hmb
        | smul c a _ iha =>
          rcases iha with ⟨ha', hma⟩
          refine ⟨V₁ᗮ.smul_mem c ha', ?_⟩
          change ιB (c • ⟨a, ha'⟩) ∈ _
          rw [map_smul]; exact Submodule.smul_mem _ c hma
      rcases hmap (ιB.symm y).1 hyV with ⟨_, hmy⟩
      simpa using hmy
  have hfin_ΓB : Finite (MaxFiniteClasses ΓB) := LaneB.finite_maxFiniteClasses_of_cocompact hΓB_cryst
  have hfin_Γ : Finite (MaxFiniteClasses Γ) := LaneB.finite_maxFiniteClasses_of_cocompact hΓ
  have hfiber_data : ∀ α : MaxFiniteClasses ΓB,
      ∃ (Mα : Subgroup ΓB) (hMα : IsMaximalFinite ΓB Mα) (Γfα : Subgroup (EucIsom n₁))
        (Γα : Subgroup (EucIsom n)) (ψα : Γα →* Γfα),
        Quotient.mk (conjSetoid ΓB) ⟨Mα, hMα⟩ = α ∧
        (∀ γ : Γ, γ.1 ∈ Γα ↔ q γ ∈ Mα) ∧
        Γα ≤ Γ ∧
        Function.Surjective ψα ∧
        (ψα.ker : Set Γα).Finite ∧
        IsCocompactCryst Γfα ∧
        Finite (MaxFiniteClasses Γfα) ∧
        (∃ (H : Subgroup (pointGroup Γ)) (qf : H →* pointGroup Γfα), Function.Surjective qf) := by
    intro α
    induction α using Quotient.inductionOn' with
    | h Mα =>
      rcases cartan_fixed_point Mα.1 Mα.2.1 with ⟨bα, hbα⟩
      let xα : Euc n := (ιB.symm bα).1
      let Γα_sub : Subgroup Γ := Mα.1.comap q
      let Γα : Subgroup (EucIsom n) := Γα_sub.map Γ.subtype
      have hΓα_le : Γα ≤ Γ := by rintro _ ⟨γ, _, rfl⟩; exact γ.2
      have hΓα_iff : ∀ γ : Γ, γ.1 ∈ Γα ↔ q γ ∈ Mα.1 := fun γ => by
        constructor
        · rintro ⟨γ', hγ', heq⟩; have : γ' = γ := Subtype.ext heq; rwa [← this]
        · intro h; exact ⟨γ, h, rfl⟩
      have hfib_inv : ∀ γ ∈ Γα, ∀ v ∈ V₁, γ (xα + v) - xα ∈ V₁ := by
        intro γ hγ v hv
        let g : Γ := ⟨γ, hΓα_le hγ⟩
        have hfix : (q g).1 bα = bα := hbα (q g) ((hΓα_iff g).mp hγ)
        have hp : pB (γ (xα + v) - xα) = 0 := by
          rw [map_sub, hpB_inv g (xα + v)]
          have hv0 : pB v = 0 := by
            change V₁ᗮ.orthogonalProjectionOnto v = 0
            rw [orthProj_eq_zero_iff, Submodule.orthogonal_orthogonal]; exact hv
          have hxv : pB (xα + v) = ιB.symm bα := by rw [map_add, hv0, add_zero]; exact orthProj_self V₁ᗮ _
          rw [hxv]
          have h2 : pB (γ (ιB.symm bα).1) = ιB.symm bα := by
            have hfix' : ιB (pB (γ (ιB.symm bα).1)) = bα := hfix
            apply ιB.injective
            rw [ιB.apply_symm_apply]
            exact hfix'
          rw [h2, show pB xα = ιB.symm bα from orthProj_self V₁ᗮ _, sub_self]
        change V₁ᗮ.orthogonalProjectionOnto _ = 0 at hp
        rw [orthProj_eq_zero_iff, Submodule.orthogonal_orthogonal] at hp; exact hp
      let ψ0Fun : Γα → EucIsom n₁ := fun γ =>
        { toFun := fun y => ι₁ ⟨γ.1 (xα + (ι₁.symm y).1) - xα, hfib_inv γ.1 γ.2 (ι₁.symm y).1 (ι₁.symm y).2⟩
          invFun := fun y => ι₁ ⟨γ.1⁻¹ (xα + (ι₁.symm y).1) - xα, hfib_inv γ.1⁻¹ (Γα.inv_mem γ.2) (ι₁.symm y).1 (ι₁.symm y).2⟩
          left_inv := fun y => by
            have h1 : xα + (γ.1 (xα + (ι₁.symm y).1) - xα) = γ.1 (xα + (ι₁.symm y).1) := by abel
            simp [h1]
          right_inv := fun y => by
            have h1 : xα + (γ.1⁻¹ (xα + (ι₁.symm y).1) - xα) = γ.1⁻¹ (xα + (ι₁.symm y).1) := by abel
            simp [h1]
          isometry_toFun := Isometry.of_dist_eq fun y₁ y₂ => by
            rw [ι₁.dist_map]
            change dist (γ.1 (xα + (ι₁.symm y₁).1) - xα) (γ.1 (xα + (ι₁.symm y₂).1) - xα) = dist y₁ y₂
            rw [dist_sub_right, γ.1.dist_eq, dist_add_left]
            exact ι₁.symm.dist_map y₁ y₂ }
      let ψ0 : Γα →* EucIsom n₁ :=
        { toFun := ψ0Fun
          map_one' := by apply IsometryEquiv.ext; intro y; simp [ψ0Fun]
          map_mul' := fun a b => by
            apply IsometryEquiv.ext; intro y
            change ι₁ ⟨(a * b).1 (xα + (ι₁.symm y).1) - xα, _⟩ =
              ι₁ ⟨a.1 (xα + (ι₁.symm (ι₁ ⟨b.1 (xα + (ι₁.symm y).1) - xα, _⟩)).1) - xα, _⟩
            congr 1; apply Subtype.ext; simp }
      let Γfα : Subgroup (EucIsom n₁) := ψ0.range
      let ψα : Γα →* Γfα := ψ0.rangeRestrict
      have hψ_ker_fin : (ψα.ker : Set Γα).Finite := by
        have hΓα_disc : IsDiscreteIsomGroup Γα := fun R => by
          let incl : Γα → Γ := fun γ => ⟨γ.1, hΓα_le γ.2⟩
          have hinj : Function.Injective incl := fun a b h =>
            Subtype.ext (congrArg (Subtype.val : Γ → EucIsom n) h)
          exact (hΓ.1 R).preimage hinj.injOn
        refine (pointStab_finite hΓα_disc xα).subset fun γ hγ => ?_
        have h0 : ψ0 γ 0 = 0 := congrArg (fun f : Γfα => f.1 0) hγ
        have h1 : ι₁ ⟨γ.1 xα - xα, by simpa using hfib_inv γ.1 γ.2 0 V₁.zero_mem⟩ = ι₁ 0 := by
          simpa [ψ0, ψ0Fun] using h0
        exact sub_eq_zero.mp (congrArg Subtype.val (ι₁.injective h1))
      have hψ0_lin : ∀ (γ : Γα) (y : Euc n₁),
          linearPart (ψ0 γ) y = ι₁ ⟨linearPart γ.1 (ι₁.symm y).1,
            hV₁_Ginv _ ⟨γ.1, hΓα_le γ.2, rfl⟩ _ (ι₁.symm y).2⟩ := by
        intro γ y
        have h1 : ψ0 γ y - ψ0 γ 0 = ι₁ ⟨linearPart γ.1 (ι₁.symm y).1,
            hV₁_Ginv _ ⟨γ.1, hΓα_le γ.2, rfl⟩ _ (ι₁.symm y).2⟩ := by
          change ι₁ ⟨γ.1 (xα + (ι₁.symm y).1) - xα, _⟩ - ι₁ ⟨γ.1 (xα + (ι₁.symm 0).1) - xα, _⟩ = _
          rw [← map_sub]; congr 1; apply Subtype.ext
          change (γ.1 (xα + (ι₁.symm y).1) - xα) - (γ.1 (xα + (ι₁.symm 0).1) - xα) = linearPart γ.1 (ι₁.symm y).1
          simp only [map_zero, Submodule.coe_zero, add_zero]
          rw [isom_apply_eq γ.1 (xα + (ι₁.symm y).1), isom_apply_eq γ.1 xα, map_add]; abel
        simpa [linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply] using h1
      let H : Subgroup (pointGroup Γ) :=
        { carrier := {g : pointGroup Γ | ∃ γ : Γα, linearPart γ.1 = g.1}
          one_mem' := ⟨1, map_one _⟩
          mul_mem' := by
            rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
            exact ⟨a * b, by rw [show (a * b).1 = a.1 * b.1 from rfl, map_mul, ha, hb]; rfl⟩
          inv_mem' := by
            rintro _ ⟨a, ha⟩
            exact ⟨a⁻¹, by rw [show (a⁻¹ : Γα).1 = a.1⁻¹ from rfl, map_inv, ha]; rfl⟩ }
      let restrictF : H →* Orth n₁ :=
        (restrictOrthSub V₁ ι₁ (pointGroup Γ) hV₁_Ginv).comp H.subtype
      have hresF_mem : ∀ g : H, restrictF g ∈ pointGroup Γfα := by
        intro g; rcases g.2 with ⟨γ, hγ⟩
        refine ⟨ψ0 γ, ⟨γ, rfl⟩, ?_⟩
        apply LinearIsometryEquiv.ext; intro y
        rw [hψ0_lin γ y]
        change ι₁ ⟨linearPart γ.1 (ι₁.symm y).1, _⟩ = ι₁ ⟨g.1.1 (ι₁.symm y).1, _⟩
        congr 1; apply Subtype.ext
        change linearPart γ.1 (ι₁.symm y).1 = g.1.1 (ι₁.symm y).1
        rw [hγ]
      let qf : H →* pointGroup Γfα :=
        { toFun := fun g => ⟨restrictF g, hresF_mem g⟩
          map_one' := Subtype.ext (map_one restrictF)
          map_mul' := fun a b => Subtype.ext (map_mul restrictF a b) }
      have hqf_surj : Function.Surjective qf := by
        rintro ⟨g, ⟨f, ⟨γ, rfl⟩, rfl⟩⟩
        refine ⟨⟨⟨linearPart γ.1, ⟨γ.1, hΓα_le γ.2, rfl⟩⟩, ⟨γ, rfl⟩⟩, Subtype.ext ?_⟩
        apply LinearIsometryEquiv.ext; intro y; exact (hψ0_lin γ y).symm
      have hΓfα_cryst : IsCocompactCryst Γfα := by
        have : Finite (pointGroup Γ) := hΓ.2.2.to_subtype
        have : Finite H := inferInstance
        have : Finite (pointGroup Γfα) := Finite.of_surjective qf hqf_surj
        refine ⟨?_, ?_, Set.toFinite _⟩
        · intro R
          have hsub2 : (Subtype.val '' {f : Γfα | ‖f.1 0‖ ≤ R}) ⊆
              (fun γ : Γα => ψ0 γ) '' {γ : Γα | ‖γ.1 0‖ ≤ R + 2 * ‖xα‖} := by
            rintro _ ⟨⟨f, ⟨γ, rfl⟩⟩, hR, rfl⟩
            change ‖ψ0 γ 0‖ ≤ R at hR
            refine ⟨γ, ?_, rfl⟩
            have hnorm : ‖γ.1 xα - xα‖ ≤ R := by
              have h0 : ψ0 γ 0 = ι₁ ⟨γ.1 xα - xα, by simpa using hfib_inv γ.1 γ.2 0 V₁.zero_mem⟩ := by
                change ι₁ ⟨γ.1 (xα + (ι₁.symm 0).1) - xα, _⟩ = _
                congr 1; apply Subtype.ext; simp
              have hn : ‖ψ0 γ 0‖ = ‖γ.1 xα - xα‖ := by rw [h0, ι₁.norm_map]; rfl
              rwa [← hn]
            have hd : ‖γ.1 0 - γ.1 xα‖ = ‖xα‖ := by
              have := γ.1.dist_eq 0 xα; simpa [dist_eq_norm, norm_neg] using this
            calc ‖γ.1 0‖ = ‖(γ.1 0 - γ.1 xα) + (γ.1 xα - xα) + xα‖ := by abel_nf
              _ ≤ ‖(γ.1 0 - γ.1 xα) + (γ.1 xα - xα)‖ + ‖xα‖ := norm_add_le _ _
              _ ≤ (‖γ.1 0 - γ.1 xα‖ + ‖γ.1 xα - xα‖) + ‖xα‖ := by gcongr; exact norm_add_le _ _
              _ ≤ ‖xα‖ + R + ‖xα‖ := by rw [hd]; linarith
              _ = R + 2 * ‖xα‖ := by ring
          have hfin_ball : {γ : Γα | ‖γ.1 0‖ ≤ R + 2 * ‖xα‖}.Finite := by
            let incl : Γα → Γ := fun γ => ⟨γ.1, hΓα_le γ.2⟩
            have hinj : Function.Injective incl := fun a b h =>
              Subtype.ext (congrArg (Subtype.val : Γ → EucIsom n) h)
            exact (hΓ.1 (R + 2 * ‖xα‖)).preimage hinj.injOn
          exact ((hfin_ball.image _).subset hsub2).of_finite_image Subtype.val_injective.injOn
        · rw [eq_top_iff]
          intro y _
          have hL1_lat' : ∀ (v : Euc n) (hv : v ∈ transLattice Γ) (hv1 : v ∈ V₁),
              ι₁ ⟨v, hv1⟩ ∈ transLattice Γfα := by
            intro v hv hv1
            have hv_ker : q ⟨transIsom v, hv⟩ = 1 := by
              apply Subtype.ext; apply IsometryEquiv.ext; intro z
              change ιB (pB ((ιB.symm z).1 + v)) = z
              have hv0 : pB v = 0 := by
                change V₁ᗮ.orthogonalProjectionOnto v = 0
                rw [orthProj_eq_zero_iff, Submodule.orthogonal_orthogonal]; exact hv1
              rw [map_add, hv0, add_zero, show pB (ιB.symm z).1 = ιB.symm z from orthProj_self V₁ᗮ _,
                ιB.apply_symm_apply]
            have hv_Γα : transIsom v ∈ Γα := (hΓα_iff ⟨transIsom v, hv⟩).mpr (hv_ker ▸ Mα.1.one_mem)
            refine ⟨⟨transIsom v, hv_Γα⟩, ?_⟩
            apply IsometryEquiv.ext; intro z
            change ι₁ ⟨xα + (ι₁.symm z).1 + v - xα, _⟩ = z + ι₁ ⟨v, hv1⟩
            have h2 : (⟨xα + (ι₁.symm z).1 + v - xα, hfib_inv (transIsom v) hv_Γα (ι₁.symm z).1 (ι₁.symm z).2⟩ : V₁) =
                ι₁.symm z + ⟨v, hv1⟩ := by
              apply Subtype.ext
              change xα + (ι₁.symm z).1 + v - xα = (ι₁.symm z).1 + v
              abel
            rw [h2, map_add, ι₁.apply_symm_apply]
          have hyV : (ι₁.symm y).1 ∈ Submodule.span ℝ ((transLattice Γ : Set (Euc n)) ∩ (V₁ : Set (Euc n))) := by
            have heq : Submodule.span ℝ ((transLattice Γ : Set (Euc n)) ∩ (V₁ : Set (Euc n))) = V₁ := hL1_span
            rw [heq]; exact (ι₁.symm y).2
          have hmap : ∀ u ∈ Submodule.span ℝ ((transLattice Γ : Set (Euc n)) ∩ (V₁ : Set (Euc n))),
              ∃ hu : u ∈ V₁, ι₁ ⟨u, hu⟩ ∈ Submodule.span ℝ (transLattice Γfα : Set (Euc n₁)) := by
            intro u hu
            induction hu using Submodule.span_induction with
            | mem w hw => exact ⟨hw.2, Submodule.subset_span (hL1_lat' w hw.1 hw.2)⟩
            | zero => exact ⟨V₁.zero_mem, by change ι₁ 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _⟩
            | add a b _ _ iha ihb =>
              rcases iha with ⟨ha', hma⟩; rcases ihb with ⟨hb', hmb⟩
              refine ⟨V₁.add_mem ha' hb', ?_⟩
              change ι₁ (⟨a, ha'⟩ + ⟨b, hb'⟩) ∈ _
              rw [map_add]; exact Submodule.add_mem _ hma hmb
            | smul c a _ iha =>
              rcases iha with ⟨ha', hma⟩
              refine ⟨V₁.smul_mem c ha', ?_⟩
              change ι₁ (c • ⟨a, ha'⟩) ∈ _
              rw [map_smul]; exact Submodule.smul_mem _ c hma
          rcases hmap (ι₁.symm y).1 hyV with ⟨_, hmy⟩
          simpa using hmy
      exact ⟨Mα.1, Mα.2, Γfα, Γα, ψα, rfl, hΓα_iff, hΓα_le, ψ0.rangeRestrict_surjective,
        hψ_ker_fin, hΓfα_cryst, LaneB.finite_maxFiniteClasses_of_cocompact hΓfα_cryst,
        ⟨H, qf, hqf_surj⟩⟩
  choose Mα hMα Γf Γα ψα hMα_cls hΓα_iff hΓα_le hψ_surj hψ_ker hΓf_cryst hΓf_fin hΓf_subq using hfiber_data
  have hinj_ex : ∃ emb : MaxFiniteClasses Γ → Σ α : MaxFiniteClasses ΓB, MaxFiniteClasses (Γf α),
      Function.Injective emb := by
    have hmap_ex : ∀ c : MaxFiniteClasses Γ, ∃ p : Σ α : MaxFiniteClasses ΓB, MaxFiniteClasses (Γf α),
        ∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F) (Fα : Subgroup (Γα p.1)) (hFα : IsMaximalFinite (Γα p.1) Fα),
          Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = c ∧
          F.map Γ.subtype = Fα.map (Γα p.1).subtype ∧
          maxFiniteClassesEquivOfSurj (ψα p.1) (hψ_surj p.1) (hψ_ker p.1)
            (Quotient.mk (conjSetoid (Γα p.1)) ⟨Fα, hFα⟩) = p.2 := by
      intro c
      induction c using Quotient.inductionOn' with
      | h F =>
        have hqF_fin : ((F.1.map q : Subgroup ΓB) : Set ΓB).Finite := F.2.1.image q
        rcases LaneB.exists_maximalFinite_ge hΓB_cryst.2.2 hqF_fin with ⟨M', hM'max, hqF_le⟩
        let α : MaxFiniteClasses ΓB := Quotient.mk (conjSetoid ΓB) ⟨M', hM'max⟩
        have hconjB : IsConjSubgroup (Mα α) M' := Quotient.exact (hMα_cls α)
        rcases hconjB with ⟨γb, hγb⟩
        rcases hq_surj γb with ⟨γ, rfl⟩
        let F' : Subgroup Γ := F.1.map (MulAut.conj γ⁻¹).toMonoidHom
        have hF'conj : IsConjSubgroup F.1 F' := by
          refine ⟨γ⁻¹, fun x => ?_⟩
          constructor
          · rintro ⟨f, hf, rfl⟩; simpa [MulAut.conj_apply, mul_assoc] using hf
          · intro hx; exact ⟨γ * x * γ⁻¹, hx, by simp [mul_assoc]⟩
        have hF'max : IsMaximalFinite Γ F' := by
          refine ⟨F.2.1.image _, fun H hH hle => ?_⟩
          let H0 : Subgroup Γ := H.map (MulAut.conj γ).toMonoidHom
          have hFH0 : F.1 ≤ H0 := fun f hf => ⟨γ⁻¹ * f * γ, hle ⟨f, hf, rfl⟩, by simp [MulAut.conj_apply, mul_assoc]⟩
          have hH0eq := F.2.2 H0 (hH.image _) hFH0
          apply le_antisymm _ hle
          intro h hh
          have : γ * h * γ⁻¹ ∈ F.1 := by rw [← hH0eq]; exact ⟨h, hh, rfl⟩
          exact ⟨γ * h * γ⁻¹, this, by simp [mul_assoc]⟩
        have hF'in : ∀ f ∈ F', f.1 ∈ Γα α := by
          rintro _ ⟨f, hf, rfl⟩
          rw [hΓα_iff]
          show q (γ⁻¹ * f * γ) ∈ Mα α
          rw [map_mul, map_mul, map_inv]
          exact (hγb (q f)).mp (hqF_le ⟨f, hf, rfl⟩)
        let Fα : Subgroup (Γα α) :=
          { carrier := {x : Γα α | ⟨x.1, hΓα_le α x.2⟩ ∈ F'}
            one_mem' := by show (1 : Γ) ∈ F'; exact F'.one_mem
            mul_mem' := fun ha hb => F'.mul_mem ha hb
            inv_mem' := fun ha => F'.inv_mem ha }
        have hFα_max : IsMaximalFinite (Γα α) Fα := by
          let incl : Γα α → Γ := fun x => ⟨x.1, hΓα_le α x.2⟩
          have hinj : Function.Injective incl := fun a b h =>
            Subtype.ext (congrArg (Subtype.val : Γ → EucIsom n) h)
          refine ⟨show (incl ⁻¹' (F' : Set Γ)).Finite from hF'max.1.preimage hinj.injOn, fun H hH hle => ?_⟩
          let HΓ : Subgroup Γ :=
            { carrier := {x : Γ | ∃ y : Γα α, y ∈ H ∧ y.1 = x.1}
              one_mem' := ⟨1, H.one_mem, rfl⟩
              mul_mem' := by
                rintro x y ⟨a, ha, hax⟩ ⟨b, hb, hby⟩
                exact ⟨a * b, H.mul_mem ha hb, by change a.1 * b.1 = x.1 * y.1; rw [hax, hby]⟩
              inv_mem' := by
                rintro x ⟨a, ha, hax⟩
                exact ⟨a⁻¹, H.inv_mem ha, by change a.1⁻¹ = x.1⁻¹; rw [hax]⟩ }
          have hHΓ_fin : (HΓ : Set Γ).Finite := by
            have heq : (HΓ : Set Γ) = incl '' (H : Set (Γα α)) := by
              ext x; constructor
              · rintro ⟨y, hy, hyx⟩; exact ⟨y, hy, Subtype.ext hyx⟩
              · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
            rw [heq]; exact hH.image _
          have hF'le : F' ≤ HΓ := fun x hx => ⟨⟨x.1, hF'in x hx⟩, hle hx, rfl⟩
          have hHΓeq := hF'max.2 HΓ hHΓ_fin hF'le
          apply le_antisymm _ hle
          intro y hy
          have : (⟨y.1, hΓα_le α y.2⟩ : Γ) ∈ F' := by rw [← hHΓeq]; exact ⟨y, hy, rfl⟩
          exact this
        let eqvα := maxFiniteClassesEquivOfSurj (ψα α) (hψ_surj α) (hψ_ker α)
        refine ⟨⟨α, eqvα (Quotient.mk (conjSetoid (Γα α)) ⟨Fα, hFα_max⟩)⟩,
          F', hF'max, Fα, hFα_max, Quotient.sound (isConjSubgroup_symm hF'conj), ?_, rfl⟩
        ext e
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x.1, hF'in x hx⟩, hx, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y.1, hΓα_le α y.2⟩, hy, rfl⟩
    choose emb hemb using hmap_ex
    refine ⟨emb, fun c₁ c₂ heq => ?_⟩
    rcases hemb c₁ with ⟨F₁, hF₁, Fα₁, hFα₁, hc₁, hsub₁, hcls₁⟩
    rcases hemb c₂ with ⟨F₂, hF₂, Fα₂, hFα₂, hc₂, hsub₂, hcls₂⟩
    revert Fα₁ hFα₁ hsub₁ hcls₁
    rw [heq]
    intro Fα₁ hFα₁ hsub₁ hcls₁
    have hclseq : Quotient.mk (conjSetoid (Γα (emb c₂).1)) ⟨Fα₁, hFα₁⟩ =
        Quotient.mk (conjSetoid (Γα (emb c₂).1)) ⟨Fα₂, hFα₂⟩ :=
      (maxFiniteClassesEquivOfSurj (ψα (emb c₂).1) (hψ_surj (emb c₂).1) (hψ_ker (emb c₂).1)).injective
        (hcls₁.trans hcls₂.symm)
    rcases Quotient.exact hclseq with ⟨δ, hδ⟩
    let δΓ : Γ := ⟨δ.1, hΓα_le (emb c₂).1 δ.2⟩
    have hconjΓ : IsConjSubgroup F₁ F₂ := by
      refine ⟨δΓ, fun x => ?_⟩
      have hmem1 : ∀ y : Γ, y ∈ F₁ ↔ ∃ z ∈ Fα₁, z.1 = y.1 := fun y => by
        have := Set.ext_iff.mp (congrArg (fun S : Subgroup (EucIsom n) => (S : Set (EucIsom n))) hsub₁) y.1
        constructor
        · intro hy; rcases this.mp ⟨y, hy, rfl⟩ with ⟨z, hz, hzy⟩; exact ⟨z, hz, hzy⟩
        · rintro ⟨z, hz, hzy⟩; rcases this.mpr ⟨z, hz, hzy⟩ with ⟨y', hy', hy'y⟩
          have : y' = y := Subtype.ext hy'y; rwa [← this]
      have hmem2 : ∀ y : Γ, y ∈ F₂ ↔ ∃ z ∈ Fα₂, z.1 = y.1 := fun y => by
        have := Set.ext_iff.mp (congrArg (fun S : Subgroup (EucIsom n) => (S : Set (EucIsom n))) hsub₂) y.1
        constructor
        · intro hy; rcases this.mp ⟨y, hy, rfl⟩ with ⟨z, hz, hzy⟩; exact ⟨z, hz, hzy⟩
        · rintro ⟨z, hz, hzy⟩; rcases this.mpr ⟨z, hz, hzy⟩ with ⟨y', hy', hy'y⟩
          have : y' = y := Subtype.ext hy'y; rwa [← this]
      rw [hmem2 x, hmem1 (δΓ⁻¹ * x * δΓ)]
      constructor
      · rintro ⟨z, hz, hzx⟩
        refine ⟨δ⁻¹ * z * δ, (hδ z).mp hz, ?_⟩
        change δ.1⁻¹ * z.1 * δ.1 = δ.1⁻¹ * x.1 * δ.1; rw [hzx]
      · rintro ⟨z, hz, hzx⟩
        refine ⟨δ * z * δ⁻¹, (hδ (δ * z * δ⁻¹)).mpr (by simpa [mul_assoc] using hz), ?_⟩
        change δ.1 * z.1 * δ.1⁻¹ = x.1
        have := congrArg (fun u => δ.1 * u * δ.1⁻¹) hzx
        simpa [δΓ, mul_assoc] using this
    rw [← hc₁, ← hc₂]
    exact Quotient.sound hconjΓ
  rcases hinj_ex with ⟨emb, hemb_inj⟩
  let _ : Fintype (MaxFiniteClasses Γ) := Fintype.ofFinite _
  let _ : Fintype (MaxFiniteClasses ΓB) := Fintype.ofFinite _
  let _ : ∀ α, Fintype (MaxFiniteClasses (Γf α)) := fun α => Fintype.ofFinite _
  have hM_le_sum : M Γ ≤ ∑ᶠ α : MaxFiniteClasses ΓB, M (Γf α) := by
    rw [M, finsum_eq_sum_of_fintype]
    have hcard := Nat.card_le_card_of_injective emb hemb_inj
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma] at hcard
    simpa [M, Nat.card_eq_fintype_card] using hcard
  refine ⟨ΓB, Γf, hΓB_cryst, hfin_ΓB, hqB_exists,
    fun α => ⟨hΓf_cryst α, hΓf_fin α, hΓf_subq α⟩,
    hfin_Γ, hM_le_sum, ?_⟩
  intro B hB
  calc M Γ ≤ ∑ᶠ α : MaxFiniteClasses ΓB, M (Γf α) := hM_le_sum
    _ = ∑ α : MaxFiniteClasses ΓB, M (Γf α) := finsum_eq_sum_of_fintype _
    _ ≤ ∑ _α : MaxFiniteClasses ΓB, B := Finset.sum_le_sum fun α _ => hB α
    _ = Fintype.card (MaxFiniteClasses ΓB) * B := by simp
    _ = M ΓB * B := by rw [M, Nat.card_eq_fintype_card]

theorem cor_1_3_minimal_counterexample_proved {n : ℕ} (hn : 1 ≤ n)
    (Γ : Subgroup (EucIsom n))
    (hdisc : IsDiscreteIsomGroup Γ)
    (hBZ : BieberbachZassenhausProp n Γ)
    (hIHM : IHM n)
    (hfin : Finite (MaxFiniteClasses Γ))
    (hgt : 2 ^ n < M Γ) :
    IsCocompactCryst Γ ∧
    IsQIrreducible Γ ∧
    (∃ g₁ ∈ pointGroup Γ, ∃ g₂ ∈ pointGroup Γ, g₁ * g₂ ≠ g₂ * g₁) ∧
    3 * commutantDim Γ ≤ n ∧
    (Nat.Prime n → commutantDim Γ = 1) := by
  rcases thm_2_1_cocompact_core Γ hdisc hBZ with
    ⟨k, hk, _, _, Γbar, _, _, _, _, hΓbar, _, _, _, hM, _, hkn⟩
  have hkeq : k = n := by
    by_contra hne
    have hlt : k < n := lt_of_le_of_ne hk hne
    have hle : M Γbar ≤ 2 ^ k := (hIHM k hlt Γbar hΓbar).2
    have hpow : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hlt
    omega
  have hΓ : IsCocompactCryst Γ := hkn hkeq
  have hirr : IsQIrreducible Γ := by
    refine ⟨?_, ?_⟩
    · intro hbot
      have hdim := (LaneB.rationalSpace_finite_and_finrank hΓ).2
      rw [hbot, finrank_bot] at hdim; omega
    · intro U₁ hUinv
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hUneBot, hUneTop⟩
      have hfinQ := LaneB.rationalSpace_finite_and_finrank hΓ
      have : Module.Finite ℚ (rationalSpace Γ) := hfinQ.1
      let U₁' : Submodule ℚ (rationalSpace Γ) :=
        { carrier := {x : rationalSpace Γ | x.1 ∈ U₁}
          zero_mem' := U₁.zero_mem
          add_mem' := fun ha hb => U₁.add_mem ha hb
          smul_mem' := fun q _ hx => U₁.smul_mem q hx }
      have hdim_eq : Module.finrank ℚ U₁' = Module.finrank ℚ U₁ := by
        let e : U₁' ≃ₗ[ℚ] U₁ :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, hUinv.1 x.2⟩, x.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact e.finrank_eq
      have hn1_pos : 0 < Module.finrank ℚ U₁ := by
        rw [← hdim_eq]
        have hne : U₁' ≠ ⊥ := fun h => hUneBot (by
          rw [Submodule.eq_bot_iff]; intro x hx
          have : (⟨x, hUinv.1 hx⟩ : rationalSpace Γ) ∈ (⊥ : Submodule ℚ (rationalSpace Γ)) := h ▸ hx
          exact congrArg Subtype.val ((Submodule.mem_bot ℚ).mp this))
        exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
      have hn1_lt : Module.finrank ℚ U₁ < n := by
        have hlt : U₁' < ⊤ := by
          rw [lt_top_iff_ne_top]
          intro htop
          apply hUneTop
          apply le_antisymm hUinv.1
          intro x hx
          have : (⟨x, hx⟩ : rationalSpace Γ) ∈ U₁' := htop ▸ Submodule.mem_top
          exact this
        calc Module.finrank ℚ U₁
            = Module.finrank ℚ U₁' := hdim_eq.symm
          _ < Module.finrank ℚ (⊤ : Submodule ℚ (rationalSpace Γ)) := Submodule.finrank_lt_finrank_of_lt hlt
          _ = Module.finrank ℚ (rationalSpace Γ) := finrank_top ℚ (rationalSpace Γ)
          _ = n := hfinQ.2
      have hn2_lt : n - Module.finrank ℚ U₁ < n := by omega
      rcases thm_2_6_fibration_proved Γ hΓ U₁ hUinv hUneBot hUneTop with
        ⟨ΓB, Γf, hΓB, _, _, hΓf, _, _, hMmul⟩
      have hMB : M ΓB ≤ 2 ^ (n - Module.finrank ℚ U₁) := (hIHM _ hn2_lt ΓB hΓB).2
      have hMf : ∀ α, M (Γf α) ≤ 2 ^ Module.finrank ℚ U₁ :=
        fun α => (hIHM _ hn1_lt (Γf α) (hΓf α).1).2
      have hMle : M Γ ≤ 2 ^ n := by
        calc M Γ ≤ M ΓB * 2 ^ Module.finrank ℚ U₁ := hMmul _ hMf
          _ ≤ 2 ^ (n - Module.finrank ℚ U₁) * 2 ^ Module.finrank ℚ U₁ := Nat.mul_le_mul_right _ hMB
          _ = 2 ^ ((n - Module.finrank ℚ U₁) + Module.finrank ℚ U₁) := (pow_add _ _ _).symm
          _ = 2 ^ n := by rw [Nat.sub_add_cancel (le_of_lt hn1_lt)]
      omega
  have hnonab : ∃ g₁ ∈ pointGroup Γ, ∃ g₂ ∈ pointGroup Γ, g₁ * g₂ ≠ g₂ * g₁ := by
    by_contra hab
    push Not at hab
    have hW := (cor_2_4_abelian_proved Γ hΓ hab).2
    have hMW := (basic_M_eq_N_add_Mpos_proved Γ hfin).2
    omega
  have hcliff := thm_2_10_endo_cliff_of Γ hΓ hirr (cor_zero_dim_le_two_pow_proved Γ hΓ).2
  have he_pos : 1 ≤ commutantDim Γ := hcliff.1
  have he_dvd : commutantDim Γ ∣ n := hcliff.2.1
  have hnot_2e : ¬ n ≤ 2 * commutantDim Γ := by
    intro hle
    rcases hcliff.2.2.2 hle with ⟨_, _, hM1, _⟩ | ⟨_, _, _, hMN, hNle, _⟩
    · have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
    · omega
  have h3e : 3 * commutantDim Γ ≤ n := by
    rcases he_dvd with ⟨q, hq⟩
    have hq3 : 3 ≤ q := by nlinarith
    nlinarith
  have hprime : Nat.Prime n → commutantDim Γ = 1 := by
    intro hp
    rcases hp.eq_one_or_self_of_dvd (commutantDim Γ) he_dvd with h1 | hself
    · exact h1
    · omega
  exact ⟨hΓ, hirr, hnonab, h3e, hprime⟩

end LebedevaOrbifolds.Proofs
