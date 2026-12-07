module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Basic
public import LebedevaOrbifolds.Defs.TorusAndDescent
public import LebedevaOrbifolds.Proofs.LaneBHelpers
public import LebedevaOrbifolds.Proofs.TorusAndCliff
public import LebedevaOrbifolds.Proofs.CyclotomicBound
public import LebedevaOrbifolds.Proofs.Projection
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

@[expose] public section

/-!
# Proof of Weighted Normalizer Descent (Proposition 3.1, C27)

This module proves:
- `normalizer_weight_bound_of_IHW`: reusable normalizer-quotient weighted bound for any
  finite subgroup `J ≤ Γ` with `fixDim J < n` under `IHW n` (shared with `SplitReduction.lean`).
- `C27`: `prop_3_1_normalizer_descent_proved` (Proposition 3.1 / Theorem 1.6(a)):
  the weighted normalizer-descent budget inequality, the `H^1(R, L)` bound on `ℒ_Γ(R)`,
  and the prime-cyclic bound `|ℒ_Γ(C_p)| ≤ p^{(n - d_R) / (p - 1)}`.
-/

namespace LebedevaOrbifolds.Proofs

open LebedevaOrbifolds
open LebedevaOrbifolds.Proofs.LaneB

/-! ### 1. Reusable Normalizer-Quotient Weighted Bound -/

/-- Normalizer subgroup `N_Γ(J)` of a subgroup `J ≤ Γ`. -/
def subgroupNormalizer {n : ℕ} {Γ : Subgroup (EucIsom n)} (J : Subgroup Γ) : Subgroup Γ where
  carrier := {γ : Γ | ∀ j ∈ J, γ * j * γ⁻¹ ∈ J ∧ γ⁻¹ * j * γ ∈ J}
  one_mem' j hj := by simpa using And.intro hj hj
  mul_mem' {a b} ha hb j hj := by
    refine ⟨?_, ?_⟩
    · have h1 : (a * b) * j * (a * b)⁻¹ = a * (b * j * b⁻¹) * a⁻¹ := by group
      rw [h1]; exact (ha _ (hb j hj).1).1
    · have h2 : (a * b)⁻¹ * j * (a * b) = b⁻¹ * (a⁻¹ * j * a) * b := by group
      rw [h2]; exact (hb _ (ha j hj).2).2
  inv_mem' {a} ha j hj := by
    have h1 : a⁻¹ * j * a⁻¹⁻¹ = a⁻¹ * j * a := by group
    have h2 : a⁻¹⁻¹ * j * a⁻¹ = a * j * a⁻¹ := by group
    rw [h1, h2]
    exact ⟨(ha j hj).2, (ha j hj).1⟩

private theorem normalizer_preserves_fixDir {n : ℕ} {Γ : Subgroup (EucIsom n)}
    {J : Subgroup Γ} {γ : Γ} (hγ : γ ∈ subgroupNormalizer J) {v : Euc n} (hv : v ∈ fixDir J) :
    linearPart γ.1 v ∈ fixDir J := by
  intro j hj
  have hj' : γ⁻¹ * j * γ ∈ J := (hγ j hj).2
  have h1 := hv (γ⁻¹ * j * γ) hj'
  have hmul : linearPart (γ⁻¹ * j * γ).1 = (linearPart γ.1)⁻¹ * linearPart j.1 * linearPart γ.1 := by
    simp [map_mul, map_inv]
  rw [hmul] at h1
  have h2 := congrArg (fun w => linearPart γ.1 w) h1
  simpa using h2

private theorem normalizer_preserves_fixSet {n : ℕ} {Γ : Subgroup (EucIsom n)}
    {J : Subgroup Γ} {γ : Γ} (hγ : γ ∈ subgroupNormalizer J) {x : Euc n} (hx : x ∈ fixSet J) :
    γ.1 x ∈ fixSet J := by
  intro j hj
  have hj' : γ⁻¹ * j * γ ∈ J := (hγ j hj).2
  have h1 := hx (γ⁻¹ * j * γ) hj'
  have h2 := congrArg (fun z => γ.1 z) h1
  simpa [IsometryEquiv.mul_apply] using h2

/-- Cocompact crystallographic property of the normalizer restriction group `Δ_J` on `fixSet J`. -/
private theorem normalizer_res_cocompact {n dJ : ℕ} {Γ : Subgroup (EucIsom n)}
    (hΓ : IsCocompactCryst Γ) (J : Subgroup Γ) (hJ : (J : Set Γ).Finite)
    (hdimJ : Module.finrank ℝ (fixDir J) = dJ)
    (x₀ : Euc n) (hx₀ : x₀ ∈ fixSet J)
    (ιJ : fixDir J ≃ₗᵢ[ℝ] Euc dJ)
    (resJ : subgroupNormalizer J →* EucIsom dJ)
    (hres_apply : ∀ (γ : subgroupNormalizer J) (u : fixDir J),
      resJ γ (ιJ u) = ιJ ⟨γ.1.1 (x₀ + u.1) - x₀,
        (mem_fixSet_iff_sub_mem_fixDir hx₀ _).mp
          (normalizer_preserves_fixSet γ.2 ((mem_fixSet_iff_sub_mem_fixDir hx₀ _).mpr (by
            have : x₀ + u.1 - x₀ = u.1 := by abel
            rw [this]; exact u.2)))⟩) :
    IsCocompactCryst resJ.range := by
  classical
  -- Rational basis of fixDir J inside transLattice Γ
  let VJℚ : Submodule ℚ (Euc n) := rationalSpace Γ ⊓ (fixDir J).restrictScalars ℚ
  rcases finrank_and_lattice_basis_of_le_rationalSpace hΓ VJℚ inf_le_left with ⟨hdimV, bV, hbV_lat⟩
  have hVJ_dim : Module.finrank ℚ VJℚ = dJ := by
    have hfr := finrank_rational_fixDir hΓ hJ
    let Uℚ : Submodule ℚ (rationalSpace Γ) :=
      { carrier := {v : rationalSpace Γ | v.1 ∈ fixDir J}
        zero_mem' := (fixDir J).zero_mem
        add_mem' := fun {a b} ha hb => (fixDir J).add_mem ha hb
        smul_mem' := fun q {a} ha => by
          change q • a.1 ∈ fixDir J
          rw [← Rat.cast_smul_eq_qsmul ℝ]
          exact (fixDir J).smul_mem _ ha }
    let eQ : VJℚ ≃ₗ[ℚ] Uℚ :=
      { toFun := fun v => ⟨⟨v.1, v.2.1⟩, v.2.2⟩
        invFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hfr' : Module.finrank ℚ Uℚ = fixDim J := hfr
    rw [eQ.finrank_eq, hfr', fixDim, hdimJ]
  have hspan_eq : Submodule.span ℝ (VJℚ : Set (Euc n)) = fixDir J := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      intro v hv; exact hv.2
    · rw [hdimV, hVJ_dim, hdimJ]
  refine ⟨?_, ?_, ?_⟩
  · -- Discreteness: ‖γ 0‖ ≤ ‖resJ γ 0‖ + 2‖x₀‖
    intro R
    let S : Set Γ := {γ : Γ | ‖γ.1 0‖ ≤ R + 2 * ‖x₀‖}
    have hSfin : S.Finite := hΓ.1 (R + 2 * ‖x₀‖)
    have hcov : ∀ δ : resJ.range, ‖δ.1 0‖ ≤ R → ∃ γ ∈ S,
        ∃ hN : γ ∈ subgroupNormalizer J, resJ ⟨γ, hN⟩ = δ.1 := by
      intro δ hδR
      rcases δ.2 with ⟨γ, hγeq⟩
      have h0 : resJ γ 0 = ιJ ⟨γ.1.1 x₀ - x₀,
          (mem_fixSet_iff_sub_mem_fixDir hx₀ _).mp (normalizer_preserves_fixSet γ.2 hx₀)⟩ := by
        have h := hres_apply γ 0
        simpa using h
      have hnorm_x0 : ‖γ.1.1 x₀ - x₀‖ ≤ R := by
        have hn : ‖γ.1.1 x₀ - x₀‖ = ‖δ.1 0‖ := by
          rw [← hγeq, h0, ιJ.norm_map]; rfl
        rw [hn]; exact hδR
      have hnorm_0 : ‖γ.1.1 0‖ ≤ R + 2 * ‖x₀‖ := by
        have hdist : ‖γ.1.1 0 - γ.1.1 x₀‖ = ‖x₀‖ := by
          rw [← dist_eq_norm, γ.1.1.dist_eq, dist_eq_norm, zero_sub, norm_neg]
        have htri1 := norm_add_le (γ.1.1 0 - γ.1.1 x₀ + (γ.1.1 x₀ - x₀)) x₀
        have htri2 := norm_add_le (γ.1.1 0 - γ.1.1 x₀) (γ.1.1 x₀ - x₀)
        have hsum : γ.1.1 0 = (γ.1.1 0 - γ.1.1 x₀ + (γ.1.1 x₀ - x₀)) + x₀ := by abel
        rw [hsum]; linarith
      exact ⟨γ.1, hnorm_0, γ.2, hγeq⟩
    have hfin_img : (Set.range (fun γ : S =>
        if h : γ.1 ∈ subgroupNormalizer J then
          some (⟨resJ ⟨γ.1, h⟩, ⟨_, rfl⟩⟩ : resJ.range)
        else none)).Finite := by
      have : Finite S := hSfin.to_subtype
      exact Set.finite_range _
    refine Set.Finite.of_finite_image (f := some) ?_ (fun _ _ _ _ h => Option.some.inj h)
    refine hfin_img.subset ?_
    rintro _ ⟨δ, hδR, rfl⟩
    rcases hcov δ hδR with ⟨γ, hγS, hN, hγeq⟩
    refine ⟨⟨γ, hγS⟩, ?_⟩
    simp only [hN, ↓reduceDIte]
    congr 1; exact Subtype.ext hγeq
  · -- Full-rank translation lattice: every v ∈ transLattice Γ ∩ fixDir J centralizes J!
    rw [eq_top_iff]
    rintro y _
    have hlat_mem : ∀ i : Fin (Module.finrank ℚ VJℚ),
        ιJ ⟨(bV i : Euc n), hspan_eq ▸ (bV i).2⟩ ∈ transLattice resJ.range := fun i => by
      have hbi_fix : (bV i : Euc n) ∈ fixDir J := hspan_eq ▸ (bV i).2
      let γv : Γ := ⟨transIsom (bV i : Euc n), hbV_lat i⟩
      have hγv_norm : γv ∈ subgroupNormalizer J := by
        intro j hj
        have hcomm : ∀ w : Euc n, (transIsom (bV i : Euc n) * j.1 * (transIsom (bV i : Euc n))⁻¹) w = j.1 w := by
          intro w
          simp only [IsometryEquiv.mul_apply, ← transIsom_neg, transIsom_apply]
          have hlin := isom_sub_eq_linearPart j.1 (w + -(bV i : Euc n)) w
          have hsub : w + -(bV i : Euc n) - w = -(bV i : Euc n) := by abel
          rw [hsub, map_neg, hbi_fix j hj] at hlin
          have h1 : j.1 (w + -(bV i : Euc n)) = j.1 w - (bV i : Euc n) := by
            have := congrArg (· + j.1 w) hlin
            simpa [sub_eq_add_neg, add_assoc, add_comm] using this
          rw [h1]; abel
        have hcomm_inv : ∀ w : Euc n, ((transIsom (bV i : Euc n))⁻¹ * j.1 * transIsom (bV i : Euc n)) w = j.1 w := by
          intro w
          simp only [IsometryEquiv.mul_apply, ← transIsom_neg, transIsom_apply]
          have hlin := isom_sub_eq_linearPart j.1 (w + (bV i : Euc n)) w
          have hsub : w + (bV i : Euc n) - w = (bV i : Euc n) := by abel
          rw [hsub, hbi_fix j hj] at hlin
          have h1 : j.1 (w + (bV i : Euc n)) = j.1 w + (bV i : Euc n) := by
            have := congrArg (· + j.1 w) hlin
            simpa [sub_eq_add_neg, add_assoc, add_comm] using this
          rw [h1]; abel
        have heq1 : γv * j * γv⁻¹ = j := Subtype.ext (IsometryEquiv.ext hcomm)
        have heq2 : γv⁻¹ * j * γv = j := Subtype.ext (IsometryEquiv.ext hcomm_inv)
        rw [heq1, heq2]; exact ⟨hj, hj⟩
      have hres_t : resJ ⟨γv, hγv_norm⟩ = transIsom (ιJ ⟨(bV i : Euc n), hbi_fix⟩) := by
        apply IsometryEquiv.ext; intro z
        rw [← ιJ.apply_symm_apply z, hres_apply]
        simp only [transIsom_apply, ← map_add]
        congr 1; apply Subtype.ext
        change x₀ + (ιJ.symm z).1 + (bV i : Euc n) - x₀ = (ιJ.symm z).1 + (bV i : Euc n)
        abel
      show transIsom (ιJ ⟨(bV i : Euc n), hbi_fix⟩) ∈ resJ.range
      rw [← hres_t]
      exact ⟨_, rfl⟩
    let uV : Submodule.span ℝ (VJℚ : Set (Euc n)) := ⟨(ιJ.symm y).1, hspan_eq.symm ▸ (ιJ.symm y).2⟩
    have hy_eq : y = ∑ i : Fin (Module.finrank ℚ VJℚ),
        bV.repr uV i • ιJ ⟨(bV i : Euc n), hspan_eq ▸ (bV i).2⟩ := by
      have h1 := congrArg Subtype.val (bV.sum_repr uV)
      have h2 : ιJ.symm y = ∑ i : Fin (Module.finrank ℚ VJℚ),
          bV.repr uV i • (⟨(bV i : Euc n), hspan_eq ▸ (bV i).2⟩ : fixDir J) := by
        apply Subtype.ext
        change uV.1 = _
        rw [← h1, Submodule.coe_sum, Submodule.coe_sum]
        apply Finset.sum_congr rfl; intro i _; rfl
      have h3 := congrArg ιJ h2
      rw [ιJ.apply_symm_apply, map_sum] at h3
      rw [h3]
      apply Finset.sum_congr rfl
      intro i _
      exact map_smul ιJ (bV.repr uV i) _
    rw [hy_eq]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hlat_mem i)))
  · -- Finite point group (image of pointGroup Γ restricting to fixDir J)
    have : Finite (pointGroup Γ) := hΓ.2.2.to_subtype
    let toOrth : pointGroup Γ → Orth dJ := fun g =>
      if h : (∀ v ∈ fixDir J, g.1 v ∈ fixDir J) ∧ (∀ v ∈ fixDir J, g.1⁻¹ v ∈ fixDir J) then
        let gJ : fixDir J ≃ₗᵢ[ℝ] fixDir J :=
          { toFun := fun u => ⟨g.1 u.1, h.1 u.1 u.2⟩
            invFun := fun u => ⟨g.1⁻¹ u.1, h.2 u.1 u.2⟩
            map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
            left_inv := fun u => Subtype.ext (g.1.symm_apply_apply u.1)
            right_inv := fun u => Subtype.ext (g.1.apply_symm_apply u.1)
            norm_map' := fun u => g.1.norm_map u.1 }
        ιJ.symm.trans (gJ.trans ιJ)
      else 1
    refine (Set.finite_range toOrth).subset ?_
    rintro hJ' ⟨_, ⟨γ, rfl⟩, rfl⟩
    refine ⟨⟨linearPart γ.1.1, ⟨γ.1.1, γ.1.2, rfl⟩⟩, ?_⟩
    have hγpres : (∀ v ∈ fixDir J, linearPart γ.1.1 v ∈ fixDir J) ∧
        (∀ v ∈ fixDir J, (linearPart γ.1.1)⁻¹ v ∈ fixDir J) :=
      ⟨fun v hv => normalizer_preserves_fixDir γ.2 hv,
       fun v hv => by
        have hinv := normalizer_preserves_fixDir ((subgroupNormalizer J).inv_mem γ.2) hv
        simpa [map_inv] using hinv⟩
    have hto : toOrth ⟨linearPart γ.1.1, ⟨γ.1.1, γ.1.2, rfl⟩⟩ =
        ιJ.symm.trans (({ toFun := fun u => ⟨linearPart γ.1.1 u.1, hγpres.1 u.1 u.2⟩
                          invFun := fun u => ⟨(linearPart γ.1.1)⁻¹ u.1, hγpres.2 u.1 u.2⟩
                          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
                          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
                          left_inv := fun u => Subtype.ext ((linearPart γ.1.1).symm_apply_apply u.1)
                          right_inv := fun u => Subtype.ext ((linearPart γ.1.1).apply_symm_apply u.1)
                          norm_map' := fun u => (linearPart γ.1.1).norm_map u.1 } : fixDir J ≃ₗᵢ[ℝ] fixDir J).trans ιJ) :=
      dite_eq_left hγpres
    rw [hto]
    apply LinearIsometryEquiv.ext; intro y
    have hlin : linearPart (resJ γ) y = resJ γ y - resJ γ 0 := by
      rw [isom_apply_eq (resJ γ) y]; abel
    rw [hlin]
    conv_rhs => rw [← ιJ.apply_symm_apply y, show (0 : Euc dJ) = ιJ 0 from (map_zero ιJ).symm]
    rw [hres_apply, hres_apply, ← map_sub]
    change ιJ ⟨linearPart γ.1.1 (ιJ.symm y).1, hγpres.1 _ (ιJ.symm y).2⟩ = _
    congr 1; apply Subtype.ext
    have h1 := isom_sub_eq_linearPart γ.1.1 (x₀ + (ιJ.symm y).1) x₀
    have hsub : x₀ + (ιJ.symm y).1 - x₀ = (ιJ.symm y).1 := by abel
    rw [hsub] at h1
    change linearPart γ.1.1 (ιJ.symm y).1 =
      (γ.1.1 (x₀ + (ιJ.symm y).1) - x₀) - (γ.1.1 (x₀ + 0) - x₀)
    rw [add_zero, ← h1]; abel

/-- **Reusable Normalizer-Quotient Weighted Bound:**
under `IHW n`, for any finite subgroup `J ≤ Γ` with `fixDim J < n`, the total weight
`∑ 2^{d_F}` over all maximal finite classes `[F] ∈ ℳ(Γ)` admitting a representative `F`
with `J ◁ F` is at most `2 ^ fixDim J`. -/
theorem normalizer_weight_bound_of_IHW {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hΓ : IsCocompactCryst Γ) (hIHW : IHW n)
    (J : Subgroup Γ) (hJ : (J : Set Γ).Finite) (hdim : fixDim J < n) :
    let S : Set (MaxFiniteClasses Γ) :=
      {c | ∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F),
        Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = c ∧ J ≤ F ∧ ∀ f ∈ F, ∀ j ∈ J, f * j * f⁻¹ ∈ J}
    ∑ᶠ c : S, (2 : ℕ) ^ classDim c.1 ≤ 2 ^ fixDim J := by
  classical
  intro S
  let dJ := fixDim J
  rcases exists_mem_fixSet_of_finite hJ with ⟨x₀, hx₀⟩
  let ιJ : fixDir J ≃ₗᵢ[ℝ] Euc dJ := (stdOrthonormalBasis ℝ (fixDir J)).repr
  -- Build resJ : subgroupNormalizer J →* EucIsom dJ
  let resIsom : subgroupNormalizer J → EucIsom dJ := fun γ =>
    let gJ : fixDir J ≃ₗᵢ[ℝ] fixDir J :=
      { toFun := fun u => ⟨linearPart γ.1.1 u.1, normalizer_preserves_fixDir γ.2 u.2⟩
        invFun := fun u => ⟨(linearPart γ.1.1)⁻¹ u.1, by
          have h := normalizer_preserves_fixDir ((subgroupNormalizer J).inv_mem γ.2) u.2
          simpa [map_inv] using h⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
        left_inv := fun u => Subtype.ext ((linearPart γ.1.1).symm_apply_apply u.1)
        right_inv := fun u => Subtype.ext ((linearPart γ.1.1).apply_symm_apply u.1)
        norm_map' := fun u => (linearPart γ.1.1).norm_map u.1 }
    transIsom (ιJ ⟨γ.1.1 x₀ - x₀,
      (mem_fixSet_iff_sub_mem_fixDir hx₀ _).mp (normalizer_preserves_fixSet γ.2 hx₀)⟩) *
      (ιJ.symm.trans (gJ.trans ιJ)).toIsometryEquiv
  have hres_apply : ∀ (γ : subgroupNormalizer J) (u : fixDir J),
      resIsom γ (ιJ u) = ιJ ⟨γ.1.1 (x₀ + u.1) - x₀,
        (mem_fixSet_iff_sub_mem_fixDir hx₀ _).mp
          (normalizer_preserves_fixSet γ.2 ((mem_fixSet_iff_sub_mem_fixDir hx₀ _).mpr (by
            have : x₀ + u.1 - x₀ = u.1 := by abel
            rw [this]; exact u.2)))⟩ := by
    intro γ u
    simp only [resIsom, IsometryEquiv.mul_apply, transIsom_apply,
      LinearIsometryEquiv.coe_toIsometryEquiv, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply]
    rw [← map_add]
    congr 1; apply Subtype.ext
    have h1 := isom_sub_eq_linearPart γ.1.1 (x₀ + u.1) x₀
    have hsub : x₀ + u.1 - x₀ = u.1 := by abel
    rw [hsub] at h1
    change linearPart γ.1.1 u.1 + (γ.1.1 x₀ - x₀) = γ.1.1 (x₀ + u.1) - x₀
    rw [← h1]; abel
  let resJ : subgroupNormalizer J →* EucIsom dJ :=
    { toFun := resIsom
      map_one' := by
        apply IsometryEquiv.ext; intro y
        change resIsom 1 y = y
        conv_lhs => rw [← ιJ.apply_symm_apply y]
        rw [hres_apply]
        conv_rhs => rw [← ιJ.apply_symm_apply y]
        congr 1; apply Subtype.ext
        change (x₀ + (ιJ.symm y).1) - x₀ = (ιJ.symm y).1; abel
      map_mul' := fun γ₁ γ₂ => by
        apply IsometryEquiv.ext; intro y
        change resIsom (γ₁ * γ₂) y = resIsom γ₁ (resIsom γ₂ y)
        conv_lhs => rw [← ιJ.apply_symm_apply y]
        conv_rhs => rw [← ιJ.apply_symm_apply y]
        rw [hres_apply, hres_apply, hres_apply]
        congr 1; apply Subtype.ext
        change γ₁.1.1 (γ₂.1.1 (x₀ + (ιJ.symm y).1)) - x₀ =
          γ₁.1.1 (x₀ + (γ₂.1.1 (x₀ + (ιJ.symm y).1) - x₀)) - x₀
        have : x₀ + (γ₂.1.1 (x₀ + (ιJ.symm y).1) - x₀) = γ₂.1.1 (x₀ + (ιJ.symm y).1) := by abel
        rw [this] }
  let ΔJ : Subgroup (EucIsom dJ) := resJ.range
  let πJ : subgroupNormalizer J →* ΔJ := resJ.rangeRestrict
  have hπ_surj : Function.Surjective πJ := resJ.rangeRestrict_surjective
  have hΔJ_cryst : IsCocompactCryst ΔJ :=
    normalizer_res_cocompact hΓ J hJ rfl x₀ hx₀ ιJ resJ hres_apply
  -- Kernel of πJ fixes all of fixSet J pointwise, hence is finite!
  have hker_fix : ∀ γ ∈ πJ.ker, ∀ x ∈ fixSet J, γ.1.1 x = x := by
    intro γ hker x hx
    have hsub : x - x₀ ∈ fixDir J := (mem_fixSet_iff_sub_mem_fixDir hx₀ x).mp hx
    have h1 : resIsom γ (ιJ ⟨x - x₀, hsub⟩) = ιJ ⟨x - x₀, hsub⟩ := by
      have : resJ γ = 1 := congrArg Subtype.val hker
      change resJ γ _ = _; rw [this]; rfl
    rw [hres_apply] at h1
    have h2 := congrArg Subtype.val (ιJ.injective h1)
    change γ.1.1 (x₀ + (x - x₀)) - x₀ = x - x₀ at h2
    have hadd : x₀ + (x - x₀) = x := by abel
    rw [hadd] at h2
    exact sub_left_inj.mp h2
  have hker_fin : (πJ.ker : Set (subgroupNormalizer J)).Finite := by
    have hfinP := pointStab_finite hΓ.1 x₀
    refine Set.Finite.of_finite_image (f := fun γ : subgroupNormalizer J => γ.1) ?_
      (fun _ _ _ _ h => Subtype.ext h)
    refine hfinP.subset ?_
    rintro _ ⟨γ, hγker, rfl⟩
    exact hker_fix γ hγker x₀ hx₀
  -- Helper: linearPart (resJ γ) y = ιJ (linearPart γ.1 (ιJ.symm y))
  have hlin_res : ∀ (γ : subgroupNormalizer J) (y : Euc dJ),
      linearPart (resJ γ) y = ιJ ⟨linearPart γ.1.1 (ιJ.symm y).1,
        normalizer_preserves_fixDir γ.2 (ιJ.symm y).2⟩ := by
    intro γ y
    have hlin : linearPart (resJ γ) y = resIsom γ y - resIsom γ 0 := by
      change linearPart (resJ γ) y = resJ γ y - resJ γ 0
      rw [isom_apply_eq (resJ γ) y]; abel
    rw [hlin]
    conv_lhs => rw [← ιJ.apply_symm_apply y, show (0 : Euc dJ) = ιJ 0 from (map_zero ιJ).symm]
    rw [hres_apply, hres_apply, ← map_sub]
    congr 1; apply Subtype.ext
    have h1 := isom_sub_eq_linearPart γ.1.1 (x₀ + (ιJ.symm y).1) x₀
    have hsub : x₀ + (ιJ.symm y).1 - x₀ = (ιJ.symm y).1 := by abel
    rw [hsub] at h1
    change (γ.1.1 (x₀ + (ιJ.symm y).1) - x₀) - (γ.1.1 (x₀ + 0) - x₀) = linearPart γ.1.1 (ιJ.symm y).1
    rw [add_zero, ← h1]; abel
  -- Helper: any F maximal finite with J ◁ F descends to a maximal finite Fbar ≤ ΔJ with same fixDim!
  have hdesc : ∀ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F) (hJle : J ≤ F)
      (hJnorm : ∀ f ∈ F, ∀ j ∈ J, f * j * f⁻¹ ∈ J),
      let Fsub : Subgroup (subgroupNormalizer J) := F.comap (subgroupNormalizer J).subtype
      let Fbar : Subgroup ΔJ := Fsub.map πJ
      F ≤ subgroupNormalizer J ∧
      πJ.ker ≤ Fsub ∧
      IsMaximalFinite ΔJ Fbar ∧
      fixDim Fbar = fixDim F := by
    intro F hF hJle hJnorm Fsub Fbar
    have hFleN : F ≤ subgroupNormalizer J := fun f hf j hj => by
      refine ⟨hJnorm f hf j hj, ?_⟩
      have h1 := hJnorm f⁻¹ (F.inv_mem hf) j hj
      simpa [inv_inv] using h1
    have hker_le : πJ.ker ≤ Fsub := by
      rcases exists_mem_fixSet_of_finite hF.1 with ⟨xF, hxF⟩
      have hxFJ : xF ∈ fixSet J := fun j hj => hxF j (hJle hj)
      have hFeq : F = pointStab Γ xF := isMaximalFinite_eq_pointStab hΓ.1 hF hxF
      intro k hk
      show k.1 ∈ F
      rw [hFeq]
      exact hker_fix k hk xF hxFJ
    have hFbar_max : IsMaximalFinite ΔJ Fbar := by
      refine ⟨?_, fun Hbar hHfin hle => ?_⟩
      · have hFsub_fin : (Fsub : Set (subgroupNormalizer J)).Finite :=
          Set.Finite.of_finite_image (f := Subtype.val)
            (hF.1.subset (fun x ⟨y, hy, heq⟩ => heq ▸ hy))
            (fun _ _ _ _ h => Subtype.ext h)
        exact hFsub_fin.image _
      · -- Pull Hbar back to NJ: finite since Hbar and ker πJ are finite!
        let Hsub : Subgroup (subgroupNormalizer J) := Hbar.comap πJ
        have hHsub_fin : (Hsub : Set (subgroupNormalizer J)).Finite := by
          have : Finite Hbar := hHfin.to_subtype
          have : Finite πJ.ker := hker_fin.to_subtype
          let sec : Hbar → subgroupNormalizer J := fun h => (hπ_surj h.1).choose
          have hfin_prod : (Set.range (fun p : Hbar × πJ.ker => sec p.1 * p.2.1)).Finite :=
            Set.finite_range _
          refine hfin_prod.subset ?_
          intro x hx
          let h : Hbar := ⟨πJ x, hx⟩
          have hker_mem : (sec h)⁻¹ * x ∈ πJ.ker := by
            show πJ ((sec h)⁻¹ * x) = 1
            rw [map_mul, map_inv, (hπ_surj h.1).choose_spec]
            exact inv_mul_cancel _
          exact ⟨⟨h, ⟨(sec h)⁻¹ * x, hker_mem⟩⟩, by group⟩
        let H : Subgroup Γ := Hsub.map (subgroupNormalizer J).subtype
        have hF_le_H : F ≤ H := fun f hf =>
          ⟨⟨f, hFleN hf⟩, hle ⟨⟨f, hFleN hf⟩, hf, rfl⟩, rfl⟩
        have hH_eq_F : H = F := hF.2 H (hHsub_fin.image _) hF_le_H
        apply le_antisymm _ hle
        intro y hy
        rcases hπ_surj y with ⟨x, rfl⟩
        have hxH : x.1 ∈ H := ⟨x, hy, rfl⟩
        rw [hH_eq_F] at hxH
        exact ⟨x, hxH, rfl⟩
    have hFbar_dim : fixDim Fbar = fixDim F := by
      have hdir_le : fixDir F ≤ fixDir J := fun v hv j hj => hv j (hJle hj)
      let eDir : fixDir F ≃ₗ[ℝ] fixDir Fbar :=
        { toFun := fun v => ⟨ιJ ⟨v.1, hdir_le v.2⟩, by
            rintro _ ⟨x, hxF, rfl⟩
            change linearPart (resJ x) (ιJ ⟨v.1, hdir_le v.2⟩) = ιJ ⟨v.1, hdir_le v.2⟩
            rw [hlin_res, ιJ.symm_apply_apply]
            congr 1; apply Subtype.ext
            exact v.2 x.1 hxF⟩
          invFun := fun w => ⟨(ιJ.symm w.1).1, fun f hf => by
            let fN : subgroupNormalizer J := ⟨f, hFleN hf⟩
            have h1 := w.2 (πJ fN) ⟨fN, hf, rfl⟩
            change linearPart (resJ fN) w.1 = w.1 at h1
            rw [hlin_res] at h1
            have h2 := ιJ.injective (h1.trans (ιJ.apply_symm_apply w.1).symm)
            exact congrArg Subtype.val h2⟩
          map_add' := fun a b => Subtype.ext (by
            change ιJ (⟨a.1, hdir_le a.2⟩ + ⟨b.1, hdir_le b.2⟩) = _
            exact map_add ιJ _ _)
          map_smul' := fun c a => Subtype.ext (by
            change ιJ (c • (⟨a.1, hdir_le a.2⟩ : fixDir J)) = c • ιJ ⟨a.1, hdir_le a.2⟩
            exact map_smul ιJ c _)
          left_inv := fun v => Subtype.ext (by
            change (ιJ.symm (ιJ ⟨v.1, hdir_le v.2⟩)).1 = v.1
            rw [ιJ.symm_apply_apply])
          right_inv := fun w => Subtype.ext (ιJ.apply_symm_apply w.1) }
      exact eDir.finrank_eq.symm
    exact ⟨hFleN, hker_le, hFbar_max, hFbar_dim⟩
  -- Build injection Ψ : S → MaxFiniteClasses ΔJ preserving classDim!
  let Ψ : S → MaxFiniteClasses ΔJ := fun c =>
    let F := c.2.choose
    let hF := c.2.choose_spec.choose
    let hJle := c.2.choose_spec.choose_spec.2.1
    let hJnorm := c.2.choose_spec.choose_spec.2.2
    let hD := hdesc F hF hJle hJnorm
    Quotient.mk (conjSetoid ΔJ) ⟨(F.comap (subgroupNormalizer J).subtype).map πJ, hD.2.2.1⟩
  have hΨ_dim : ∀ c : S, classDim (Ψ c) = classDim c.1 := fun c => by
    set F := c.2.choose
    set hF := c.2.choose_spec.choose
    set hc := c.2.choose_spec.choose_spec.1
    set hJle := c.2.choose_spec.choose_spec.2.1
    set hJnorm := c.2.choose_spec.choose_spec.2.2
    have hD := hdesc F hF hJle hJnorm
    rw [← hc]
    exact hD.2.2.2
  have hΨ_inj : Function.Injective Ψ := by
    intro c₁ c₂ heq
    apply Subtype.ext
    set F₁ := c₁.2.choose
    set hF₁ := c₁.2.choose_spec.choose
    set hc₁ := c₁.2.choose_spec.choose_spec.1
    set hJle₁ := c₁.2.choose_spec.choose_spec.2.1
    set hJnorm₁ := c₁.2.choose_spec.choose_spec.2.2
    set F₂ := c₂.2.choose
    set hF₂ := c₂.2.choose_spec.choose
    set hc₂ := c₂.2.choose_spec.choose_spec.1
    set hJle₂ := c₂.2.choose_spec.choose_spec.2.1
    set hJnorm₂ := c₂.2.choose_spec.choose_spec.2.2
    have hD₁ := hdesc F₁ hF₁ hJle₁ hJnorm₁
    have hD₂ := hdesc F₂ hF₂ hJle₂ hJnorm₂
    rcases Quotient.exact heq with ⟨γbar, hγbar⟩
    rcases hπ_surj γbar with ⟨γ, rfl⟩
    rw [← hc₁, ← hc₂]
    apply Quotient.sound
    refine ⟨γ.1, fun x => ?_⟩
    constructor
    · intro hxF₂
      let xN : subgroupNormalizer J := ⟨x, hD₂.1 hxF₂⟩
      have hxbar : πJ xN ∈ (F₂.comap (subgroupNormalizer J).subtype).map πJ := ⟨xN, hxF₂, rfl⟩
      have hconj_bar : (πJ γ)⁻¹ * πJ xN * πJ γ ∈ (F₁.comap (subgroupNormalizer J).subtype).map πJ :=
        (hγbar (πJ xN)).mp hxbar
      rcases hconj_bar with ⟨y, hyF₁, hy_eq⟩
      have hker_mem : y⁻¹ * (γ⁻¹ * xN * γ) ∈ πJ.ker := by
        show πJ (y⁻¹ * (γ⁻¹ * xN * γ)) = 1
        rw [map_mul, map_inv, map_mul, map_mul, map_inv, hy_eq]
        exact inv_mul_cancel _
      have hmem_F₁ : y⁻¹ * (γ⁻¹ * xN * γ) ∈ F₁.comap (subgroupNormalizer J).subtype := hD₁.2.1 hker_mem
      have hprod : y * (y⁻¹ * (γ⁻¹ * xN * γ)) ∈ F₁.comap (subgroupNormalizer J).subtype :=
        (F₁.comap (subgroupNormalizer J).subtype).mul_mem hyF₁ hmem_F₁
      have heq_el : y * (y⁻¹ * (γ⁻¹ * xN * γ)) = γ⁻¹ * xN * γ := by group
      rw [heq_el] at hprod
      exact hprod
    · intro hxF₁
      have hxN : γ⁻¹ * x * γ ∈ subgroupNormalizer J := hD₁.1 hxF₁
      have hx_in_N : x ∈ subgroupNormalizer J := by
        have h1 := (subgroupNormalizer J).mul_mem ((subgroupNormalizer J).mul_mem γ.2 hxN)
          ((subgroupNormalizer J).inv_mem γ.2)
        have h2 : γ.1 * (γ⁻¹.1 * x * γ.1) * γ.1⁻¹ = x := by
          simp only [Subgroup.coe_inv]; group
        rwa [h2] at h1
      let xN : subgroupNormalizer J := ⟨x, hx_in_N⟩
      have hconj_bar : (πJ γ)⁻¹ * πJ xN * πJ γ ∈ (F₁.comap (subgroupNormalizer J).subtype).map πJ :=
        ⟨γ⁻¹ * xN * γ, hxF₁, by simp [map_mul, map_inv]⟩
      have hxbar : πJ xN ∈ (F₂.comap (subgroupNormalizer J).subtype).map πJ := (hγbar (πJ xN)).mpr hconj_bar
      rcases hxbar with ⟨y, hyF₂, hy_eq⟩
      have hker_mem : y⁻¹ * xN ∈ πJ.ker := by
        show πJ (y⁻¹ * xN) = 1
        rw [map_mul, map_inv, hy_eq]
        exact inv_mul_cancel _
      have hmem_F₂ : y⁻¹ * xN ∈ F₂.comap (subgroupNormalizer J).subtype := hD₂.2.1 hker_mem
      have hprod : y * (y⁻¹ * xN) ∈ F₂.comap (subgroupNormalizer J).subtype :=
        (F₂.comap (subgroupNormalizer J).subtype).mul_mem hyF₂ hmem_F₂
      have heq_el : y * (y⁻¹ * xN) = xN := by group
      rw [heq_el] at hprod
      exact hprod
  -- Apply hIHW to ΔJ!
  rcases hIHW dJ hdim ΔJ hΔJ_cryst with ⟨hFinΔJ, hWΔJ⟩
  have hFinS : Finite S := Finite.of_injective Ψ hΨ_inj
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (MaxFiniteClasses ΔJ) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have hW_sum : W ΔJ = ∑ c : MaxFiniteClasses ΔJ, (2 : ℕ) ^ classDim c := by
    rw [W, finsum_eq_sum_of_fintype]
  have hsum_le : ∑ c : S, (2 : ℕ) ^ classDim c.1 ≤ ∑ c : MaxFiniteClasses ΔJ, (2 : ℕ) ^ classDim c := by
    calc ∑ c : S, (2 : ℕ) ^ classDim c.1
        = ∑ c : S, (2 : ℕ) ^ classDim (Ψ c) := by
          apply Finset.sum_congr rfl; intro c _; rw [hΨ_dim c]
      _ = ∑ d ∈ Finset.univ.image Ψ, (2 : ℕ) ^ classDim d :=
          (Finset.sum_image (f := fun d => (2 : ℕ) ^ classDim d) (fun a _ b _ h => hΨ_inj h)).symm
      _ ≤ ∑ d : MaxFiniteClasses ΔJ, (2 : ℕ) ^ classDim d :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  exact hsum_le.trans (hW_sum ▸ hWΔJ)

/-! ### 2. `H^1(R, L)` Finiteness & Surjection onto `ℒ_Γ(R)` -/


/-- Finiteness of `H^1(R, L)` for any subgroup `R ≤ G(Γ)` of a cocompact crystallographic group,
proved via `|R| • Z^1(R, L) ≤ B^1(R, L)` and finite generation of `Z^1(R, L) ≤ (R → L)`. -/
private theorem finite_firstCohomology {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ) (R : Subgroup (pointGroup Γ)) :
    Finite (firstCohomology Γ R) := by
  classical
  have : Finite (pointGroup Γ) := hΓ.2.2.to_subtype
  have hFinR : Finite R := inferInstance
  let _ : Fintype R := Fintype.ofFinite R
  let m : ℕ := Fintype.card R
  have hm_pos : 0 < m := Fintype.card_pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  have : DiscreteTopology (transLattice Γ).toIntSubmodule := discreteTopology_transLattice hΓ.1
  have : IsZLattice ℝ (transLattice Γ).toIntSubmodule := ⟨hΓ.2.1⟩
  have : Module.Finite ℤ (transLattice Γ).toIntSubmodule := ZLattice.module_finite ℝ _
  have : Module.Finite ℤ (R → (transLattice Γ).toIntSubmodule) := inferInstance
  let Z1 : Submodule ℤ (R → (transLattice Γ).toIntSubmodule) :=
    { carrier := {c | ∀ g h : R, (c (g * h) : Euc n) = (c g : Euc n) + g.1.1 (c h : Euc n)}
      zero_mem' := fun g h => by simp
      add_mem' := fun {a b} ha hb g h => by
        change (a (g * h) : Euc n) + (b (g * h) : Euc n) =
          ((a g : Euc n) + (b g : Euc n)) + g.1.1 ((a h : Euc n) + (b h : Euc n))
        rw [ha g h, hb g h, map_add]; abel
      smul_mem' := fun k {a} ha g h => by
        change (k • (a (g * h) : Euc n)) = k • (a g : Euc n) + g.1.1 (k • (a h : Euc n))
        rw [ha g h, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ,
          ← Int.cast_smul_eq_zsmul ℝ, map_smul, smul_add] }
  have : Module.Finite ℤ Z1 := inferInstance
  rcases (Module.Finite.fg_top (R := ℤ) (M := Z1)) with ⟨Sgen, hSgen⟩
  let k := Sgen.card
  let eGen : Fin k ≃ Sgen := (Fintype.equivFinOfCardEq (Fintype.card_coe Sgen)).symm
  let gen : Fin k → Z1 := fun i => (eGen i).1
  have hm_cob : ∀ (c : Z1), ∃ w : transLattice Γ, ∀ g : R,
      (m : ℤ) • (c.1 g : Euc n) = g.1.1 w.1 - w.1 := by
    intro c
    let wsum : transLattice Γ := ∑ h : R, (⟨(c.1 h : Euc n), (c.1 h).2⟩ : transLattice Γ)
    let w : transLattice Γ := -wsum
    refine ⟨w, fun g => ?_⟩
    have hsum_val : wsum.1 = ∑ h : R, (c.1 h : Euc n) := by
      dsimp only [wsum]
      rw [AddSubmonoidClass.coe_finsetSum]
    have hw_val : w.1 = -∑ h : R, (c.1 h : Euc n) := by
      dsimp only [w]
      rw [AddSubgroup.coe_neg, hsum_val]
    rw [hw_val, map_neg, map_sum]
    have hshift : ∑ h : R, g.1.1 (c.1 h : Euc n) = ∑ h : R, ((c.1 (g * h) : Euc n) - (c.1 g : Euc n)) := by
      apply Finset.sum_congr rfl
      intro h _
      have := c.2 g h; rw [this]; abel
    have hperm : ∑ h : R, (c.1 (g * h) : Euc n) = ∑ h : R, (c.1 h : Euc n) :=
      Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
    rw [hshift, Finset.sum_sub_distrib, hperm, Finset.sum_const, Finset.card_univ]
    change (m : ℤ) • (c.1 g : Euc n) = _
    rw [natCast_zsmul]
    abel
  let toH1 : (Fin k → ZMod m) → firstCohomology Γ R := fun a =>
    let z : Z1 := ∑ i : Fin k, ((a i).val : ℤ) • gen i
    Quotient.mk (h1Setoid Γ R) ⟨fun r => ⟨(z.1 r : Euc n), (z.1 r).2⟩, z.2⟩
  have htoH1_surj : Function.Surjective toH1 := by
    intro q
    induction q using Quotient.inductionOn' with
    | h c =>
      let zc : Z1 := ⟨fun r => ⟨(c.1 r : Euc n), (c.1 r).2⟩, c.2⟩
      have hmem : zc ∈ Submodule.span ℤ (Sgen : Set Z1) := by rw [hSgen]; exact Submodule.mem_top
      rw [Submodule.mem_span_finset] at hmem
      rcases hmem with ⟨coeff, _, hcoeff⟩
      let a : Fin k → ZMod m := fun i => (coeff (eGen i).1 : ZMod m)
      refine ⟨a, ?_⟩
      apply Quotient.sound
      have hdiv : ∀ i : Fin k, ∃ q_i : ℤ, coeff (eGen i).1 - ((a i).val : ℤ) = (m : ℤ) * q_i := fun i => by
        have hmod : ((coeff (eGen i).1 - ((a i).val : ℤ) : ℤ) : ZMod m) = 0 := by
          push_cast
          simp [a]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
      choose qi hqi using hdiv
      let dZ : Z1 := ∑ i : Fin k, qi i • gen i
      rcases hm_cob dZ with ⟨w, hw⟩
      refine ⟨w, fun g => ?_⟩
      have hdiff_eq : zc - ∑ i : Fin k, ((a i).val : ℤ) • gen i = (m : ℤ) • dZ := by
        have hsum_zc : zc = ∑ i : Fin k, coeff (eGen i).1 • gen i := by
          rw [← hcoeff, ← Finset.sum_coe_sort Sgen]
          exact (Fintype.sum_equiv eGen (fun i => coeff (eGen i).1 • gen i)
            (fun x : Sgen => coeff x.1 • x.1) (fun _ => rfl)).symm
        rw [hsum_zc, ← Finset.sum_sub_distrib, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← sub_smul, hqi i, mul_smul]
      have hval := congrArg (fun x : Z1 => (x.1 g : Euc n)) hdiff_eq
      change (c.1 g : Euc n) - ((∑ i : Fin k, ((a i).val : ℤ) • gen i : Z1).1 g : Euc n) =
        g.1.1 w.1 - w.1
      rw [← hw g]
      have hlhs : (c.1 g : Euc n) - ((∑ i : Fin k, ((a i).val : ℤ) • gen i : Z1).1 g : Euc n) =
          ((zc - ∑ i : Fin k, ((a i).val : ℤ) • gen i : Z1).1 g : Euc n) := rfl
      rw [hlhs, hval]; rfl
  exact Finite.of_surjective toH1 htoH1_surj

/-- Whenever `ℒ_Γ(R)` is nonempty, `firstCohomology Γ R` surjects onto `liftClasses Γ R`
and both are finite, yielding `|ℒ_Γ(R)| ≤ |H^1(R, L)|`. -/
theorem liftClasses_le_firstCohomology {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ) (R : Subgroup (pointGroup Γ))
    (hne : Nonempty (liftClasses Γ R)) :
    Finite (liftClasses Γ R) ∧
    Finite (firstCohomology Γ R) ∧
    Nat.card (liftClasses Γ R) ≤ Nat.card (firstCohomology Γ R) := by
  classical
  have : Finite (pointGroup Γ) := hΓ.2.2.to_subtype
  have hFinR : Finite R := inferInstance
  let _ : Fintype R := Fintype.ofFinite R
  have hFinH1 : Finite (firstCohomology Γ R) := finite_firstCohomology Γ hΓ R
  -- Step 2: Fix base lift J₀ and build surjection firstCohomology Γ R ↠ liftClasses Γ R!
  rcases hne with ⟨q₀⟩
  let J₀ : finiteLifts Γ R := Quotient.out q₀
  have hlift_sec : ∀ J : finiteLifts Γ R, ∃ s : R →* Γ,
      (∀ r : R, s r ∈ J.1) ∧ (∀ r : R, linearPart (s r).1 = r.1.1) ∧
      (∀ x : Γ, x ∈ J.1 → ∃ r : R, s r = x) := by
    intro J
    have hex : ∀ r : R, ∃ x : Γ, x ∈ J.1 ∧ linearPart x.1 = r.1.1 := fun r => by
      have hr : r.1.1 ∈ R.map (pointGroup Γ).subtype := ⟨r.1, r.2, rfl⟩
      rw [← J.2.2] at hr
      rcases hr with ⟨_, ⟨x, hxJ, rfl⟩, hxlin⟩
      exact ⟨x, hxJ, hxlin⟩
    choose s hsJ hslin using hex
    have hs_mul : ∀ g h : R, s (g * h) = s g * s h := fun g h => by
      apply linearPart_injective_on_finite J.2.1 _ (hsJ (g * h)) _ (J.1.mul_mem (hsJ g) (hsJ h))
      rw [hslin (g * h)]
      change (g.1 * h.1).1 = linearPart ((s g).1 * (s h).1)
      rw [Subgroup.coe_mul, map_mul, hslin g, hslin h]
    have hs_one : s 1 = 1 := by
      apply linearPart_injective_on_finite J.2.1 _ (hsJ 1) _ J.1.one_mem
      rw [hslin 1]; simp
    refine ⟨{ toFun := s, map_one' := hs_one, map_mul' := hs_mul }, hsJ, hslin, fun x hxJ => ?_⟩
    have hxlin : linearPart x.1 ∈ R.map (pointGroup Γ).subtype := by
      rw [← J.2.2]; exact ⟨x.1, ⟨x, hxJ, rfl⟩, rfl⟩
    rcases hxlin with ⟨g, hgR, hgeq⟩
    refine ⟨⟨g, hgR⟩, ?_⟩
    apply linearPart_injective_on_finite J.2.1 _ (hsJ ⟨g, hgR⟩) _ hxJ
    rw [hslin ⟨g, hgR⟩]; exact hgeq
  rcases hlift_sec J₀ with ⟨s₀, hs₀J, hs₀lin, _⟩
  -- Conjugating transIsom u by s₀ g gives transIsom (g u)
  have hconj_trans : ∀ (g : R) (u : Euc n),
      (s₀ g).1 * transIsom u = transIsom (g.1.1 u) * (s₀ g).1 := fun g u => by
    apply IsometryEquiv.ext; intro x
    simp only [IsometryEquiv.mul_apply, transIsom_apply]
    have h1 := isom_sub_eq_linearPart (s₀ g).1 (x + u) x
    have hsub : x + u - x = u := by abel
    rw [hsub, hs₀lin g] at h1
    have := congrArg (· + (s₀ g).1 x) h1
    simpa [sub_eq_add_neg, add_assoc, add_comm] using this
  -- Build lift from a cocycle c : oneCocycles Γ R
  let liftOfCocycle : oneCocycles Γ R → finiteLifts Γ R := fun c =>
    let sc : R →* Γ :=
      { toFun := fun r => ⟨transIsom (c.1 r).1 * (s₀ r).1, Γ.mul_mem (c.1 r).2 (s₀ r).2⟩
        map_one' := by
          apply Subtype.ext
          have hc1 : (c.1 1 : Euc n) = 0 := by
            have h := c.2 1 1
            simp only [mul_one, OneMemClass.coe_one] at h
            change (c.1 1 : Euc n) = (c.1 1 : Euc n) + (c.1 1 : Euc n) at h
            have h0 : (c.1 1 : Euc n) + (c.1 1 : Euc n) - (c.1 1 : Euc n) = 0 := sub_eq_zero.mpr h.symm
            simpa [add_sub_cancel_right] using h0
          change transIsom (c.1 1).1 * (s₀ 1).1 = 1
          rw [hc1, transIsom_zero, map_one, one_mul]; rfl
        map_mul' := fun g h => by
          apply Subtype.ext
          change transIsom (c.1 (g * h)).1 * (s₀ (g * h)).1 =
            (transIsom (c.1 g).1 * (s₀ g).1) * (transIsom (c.1 h).1 * (s₀ h).1)
          rw [c.2 g h, transIsom_add, map_mul]
          calc (transIsom (c.1 g).1 * transIsom (g.1.1 (c.1 h).1)) * ((s₀ g).1 * (s₀ h).1)
              = transIsom (c.1 g).1 * (transIsom (g.1.1 (c.1 h).1) * (s₀ g).1) * (s₀ h).1 := by group
            _ = transIsom (c.1 g).1 * ((s₀ g).1 * transIsom (c.1 h).1) * (s₀ h).1 := by
                rw [← hconj_trans g (c.1 h).1]
            _ = (transIsom (c.1 g).1 * (s₀ g).1) * (transIsom (c.1 h).1 * (s₀ h).1) := by group }
    ⟨sc.range, Set.finite_range sc, by
      ext g
      simp only [Subgroup.mem_map]
      constructor
      · rintro ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, rfl⟩
        refine ⟨r.1, r.2, ?_⟩
        change r.1.1 = linearPart (transIsom (c.1 r).1 * (s₀ r).1)
        rw [map_mul, linearPart_transIsom, one_mul, hs₀lin r]
      · rintro ⟨h, hhR, rfl⟩
        refine ⟨(sc ⟨h, hhR⟩).1, ⟨sc ⟨h, hhR⟩, ⟨⟨h, hhR⟩, rfl⟩, rfl⟩, ?_⟩
        change linearPart (transIsom (c.1 ⟨h, hhR⟩).1 * (s₀ ⟨h, hhR⟩).1) = h.1
        rw [map_mul, linearPart_transIsom, one_mul, hs₀lin ⟨h, hhR⟩]⟩
  let toLift : firstCohomology Γ R → liftClasses Γ R :=
    Quotient.lift (fun c => Quotient.mk (liftConjSetoid Γ R) (liftOfCocycle c)) (fun c₁ c₂ hrel => by
      apply Quotient.sound
      rcases hrel with ⟨v, hv⟩
      let γv : Γ := ⟨transIsom (-v.1), (transLattice Γ).neg_mem v.2⟩
      refine ⟨γv, fun r => by
        have hlin : linearPart γv.1 = 1 := linearPart_transIsom (-v.1)
        simp [hlin], fun x => ?_⟩
      -- Check γv⁻¹ * sc₂ r * γv = sc₁ r!
      have hconj_el : ∀ r : R,
          γv⁻¹ * ⟨transIsom (c₂.1 r).1 * (s₀ r).1, Γ.mul_mem (c₂.1 r).2 (s₀ r).2⟩ * γv =
          ⟨transIsom (c₁.1 r).1 * (s₀ r).1, Γ.mul_mem (c₁.1 r).2 (s₀ r).2⟩ := fun r => by
        apply Subtype.ext
        change (transIsom (-v.1))⁻¹ * (transIsom (c₂.1 r).1 * (s₀ r).1) * transIsom (-v.1) =
          transIsom (c₁.1 r).1 * (s₀ r).1
        rw [← transIsom_neg, neg_neg]
        calc transIsom v.1 * (transIsom (c₂.1 r).1 * (s₀ r).1) * transIsom (-v.1)
            = transIsom v.1 * transIsom (c₂.1 r).1 * ((s₀ r).1 * transIsom (-v.1)) := by group
          _ = transIsom v.1 * transIsom (c₂.1 r).1 * (transIsom (r.1.1 (-v.1)) * (s₀ r).1) := by
              rw [hconj_trans r (-v.1)]
          _ = transIsom (v.1 + (c₂.1 r).1 + r.1.1 (-v.1)) * (s₀ r).1 := by
              rw [transIsom_add, transIsom_add]; group
          _ = transIsom (c₁.1 r).1 * (s₀ r).1 := by
              congr 2
              have h1 := hv r
              rw [map_neg]
              have h2 : (c₂.1 r : Euc n) - (c₁.1 r : Euc n) = r.1.1 v.1 - v.1 := h1
              have h3 : (v.1 + (c₂.1 r : Euc n) + -(r.1.1 v.1)) - (c₁.1 r : Euc n) = 0 := by
                calc (v.1 + (c₂.1 r : Euc n) + -(r.1.1 v.1)) - (c₁.1 r : Euc n)
                    = ((c₂.1 r : Euc n) - (c₁.1 r : Euc n)) - (r.1.1 v.1 - v.1) := by abel
                  _ = 0 := sub_eq_zero.mpr h2
              exact sub_eq_zero.mp h3
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨r, (hconj_el r).symm⟩
      · rintro ⟨r, hr⟩
        refine ⟨r, ?_⟩
        have h1 := congrArg (fun z => γv * z * γv⁻¹) (hr.symm.trans (hconj_el r).symm)
        simpa [mul_assoc] using h1.symm)
  have htoLift_surj : Function.Surjective toLift := by
    intro q
    induction q using Quotient.inductionOn' with
    | h J =>
      rcases hlift_sec J with ⟨sJ, hsJJ, hsJlin, hsJsurj⟩
      have hdiff_eq : ∀ r : R, transIsom ((sJ r * (s₀ r)⁻¹).1 0) = (sJ r * (s₀ r)⁻¹).1 := fun r => by
        have hlin : linearPart (sJ r * (s₀ r)⁻¹).1 = 1 := by
          rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hsJlin r, hs₀lin r,
            mul_inv_cancel]
        apply IsometryEquiv.ext; intro x
        rw [transIsom_apply]
        conv_rhs => rw [isom_apply_eq, hlin]
        rfl
      have hdiff_lat : ∀ r : R, (sJ r * (s₀ r)⁻¹).1 0 ∈ transLattice Γ := fun r => by
        show transIsom ((sJ r * (s₀ r)⁻¹).1 0) ∈ Γ
        rw [hdiff_eq r]; exact (sJ r * (s₀ r)⁻¹).2
      let cJ : oneCocycles Γ R :=
        ⟨fun r => ⟨(sJ r * (s₀ r)⁻¹).1 0, hdiff_lat r⟩, fun g h => by
          have h1 : (sJ (g * h) * (s₀ (g * h))⁻¹).1 =
              transIsom ((sJ g * (s₀ g)⁻¹).1 0 + g.1.1 ((sJ h * (s₀ h)⁻¹).1 0)) := by
            have hdg := (hdiff_eq g).symm
            have hdh := (hdiff_eq h).symm
            rw [map_mul, map_mul, mul_inv_rev]
            calc ((sJ g * sJ h) * ((s₀ h)⁻¹ * (s₀ g)⁻¹)).1
                = (sJ g * (s₀ g)⁻¹).1 * ((s₀ g).1 * (sJ h * (s₀ h)⁻¹).1 * (s₀ g).1⁻¹) := by
                    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
              _ = transIsom ((sJ g * (s₀ g)⁻¹).1 0) * ((s₀ g).1 * transIsom ((sJ h * (s₀ h)⁻¹).1 0) * (s₀ g).1⁻¹) := by
                    conv_lhs => rw [hdg, hdh]
              _ = transIsom ((sJ g * (s₀ g)⁻¹).1 0) * (transIsom (g.1.1 ((sJ h * (s₀ h)⁻¹).1 0)) * (s₀ g).1 * (s₀ g).1⁻¹) := by
                    rw [hconj_trans g]
              _ = transIsom ((sJ g * (s₀ g)⁻¹).1 0 + g.1.1 ((sJ h * (s₀ h)⁻¹).1 0)) := by
                    rw [transIsom_add]; group
          have h2 := congrArg (fun f : EucIsom n => f 0) h1
          simpa [transIsom_apply] using h2⟩
      refine ⟨Quotient.mk (h1Setoid Γ R) cJ, ?_⟩
      apply Quotient.sound
      refine ⟨1, fun _ => by simp, fun x => ?_⟩
      simp only [inv_one, one_mul, mul_one]
      have hsc_eq : ∀ r : R,
          (⟨transIsom (cJ.1 r).1 * (s₀ r).1, Γ.mul_mem (cJ.1 r).2 (s₀ r).2⟩ : Γ) = sJ r := fun r => by
        apply Subtype.ext
        have hd := (hdiff_eq r).symm
        change transIsom ((sJ r * (s₀ r)⁻¹).1 0) * (s₀ r).1 = (sJ r).1
        rw [← hd]; simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
      constructor
      · intro hxJ
        rcases hsJsurj x hxJ with ⟨r, rfl⟩
        exact ⟨r, hsc_eq r⟩
      · rintro ⟨r, hreq⟩
        have hx_eq : x = sJ r := hreq.symm.trans (hsc_eq r)
        rw [hx_eq]; exact hsJJ r
  exact ⟨Finite.of_surjective toLift htoLift_surj, hFinH1, Nat.card_le_card_of_surjective toLift htoLift_surj⟩

/-! ### 3. Prime Cyclic Lift Bound via `C17` -/

/-- If `T : End ℚ V` satisfies `T^p = 1` (`p` prime) with `ker(T - 1) = ⊥`, then
`T.charpoly = Φ_p(X) ^ (dim V / (p - 1))`. -/
private theorem charpoly_eq_cyclotomic_prime_pow {V : Type} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (T : Module.End ℚ V) {p : ℕ} (hp : Nat.Prime p)
    (hTp : T ^ p = 1) (hfpf : ∀ v : V, T v = v → v = 0) :
    ∃ r : ℕ, T.charpoly = (Polynomial.cyclotomic p ℚ) ^ r ∧
      r * (p - 1) = Module.finrank ℚ V := by
  -- First show aeval T (Φ_p) = 0 since (T - 1) * Φ_p(T) = T^p - 1 = 0 and T - 1 is injective!
  have hPhi_eq : (Polynomial.X - 1 : Polynomial ℚ) * Polynomial.cyclotomic p ℚ =
      Polynomial.X ^ p - 1 := by
    have h1 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hp.pos ℚ
    rw [hp.divisors, Finset.prod_pair (Ne.symm hp.ne_one), Polynomial.cyclotomic_one] at h1
    exact h1
  have haeval_Phi : Polynomial.aeval T (Polynomial.cyclotomic p ℚ) = 0 := by
    apply LinearMap.ext; intro v
    have hmul0 : (T - LinearMap.id : Module.End ℚ V) (Polynomial.aeval T (Polynomial.cyclotomic p ℚ) v) = 0 := by
      have h1 := congrArg (fun q : Polynomial ℚ => Polynomial.aeval T q v) hPhi_eq
      simp only [map_mul, map_sub, Polynomial.aeval_X, map_one, map_pow, hTp, sub_self,
        LinearMap.zero_apply] at h1
      exact h1
    have hfix : T (Polynomial.aeval T (Polynomial.cyclotomic p ℚ) v) =
        Polynomial.aeval T (Polynomial.cyclotomic p ℚ) v := sub_eq_zero.mp hmul0
    exact hfpf _ hfix
  -- Strong induction on finrank ℚ V using the cyclic subspace + Maschke complement
  suffices hfac : ∀ k : ℕ, ∀ {W : Type} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
      (S : Module.End ℚ W), Module.finrank ℚ W ≤ k →
      S ^ p = 1 → Polynomial.aeval S (Polynomial.cyclotomic p ℚ) = 0 →
      ∃ r : ℕ, S.charpoly = (Polynomial.cyclotomic p ℚ) ^ r by
    rcases hfac (Module.finrank ℚ V) T le_rfl hTp haeval_Phi with ⟨r, hr⟩
    refine ⟨r, hr, ?_⟩
    have hdeg := congrArg Polynomial.natDegree hr
    rw [LinearMap.charpoly_natDegree, Polynomial.natDegree_pow, Polynomial.natDegree_cyclotomic,
      Nat.totient_prime hp] at hdeg
    exact hdeg.symm
  intro k
  induction k with
  | zero =>
    intro W _ _ _ S hW _ _
    have h0 : Module.finrank ℚ W = 0 := Nat.eq_zero_of_le_zero hW
    refine ⟨0, ?_⟩
    rw [pow_zero]
    exact Polynomial.eq_one_of_monic_natDegree_zero S.charpoly_monic (by rw [LinearMap.charpoly_natDegree, h0])
  | succ k ih =>
    intro W _ _ _ S hW hSp hSPhi
    by_cases hW0 : Module.finrank ℚ W = 0
    · exact ih S (by omega) hSp hSPhi
    · have hWpos : 0 < Module.finrank ℚ W := Nat.pos_of_ne_zero hW0
      have : Nontrivial W := Module.nontrivial_of_finrank_pos hWpos
      rcases exists_ne (0 : W) with ⟨v, hv0⟩
      let ev : Polynomial ℚ →ₗ[ℚ] W :=
        { toFun := fun q => Polynomial.aeval S q v
          map_add' := fun a b => by simp [map_add]
          map_smul' := fun c a => by simp [map_smul] }
      let C : Submodule ℚ W := LinearMap.range ev
      have hC_inv : ∀ w ∈ C, S w ∈ C := by
        rintro _ ⟨q, rfl⟩; exact ⟨Polynomial.X * q, by simp [ev, map_mul]⟩
      let I : Ideal (Polynomial ℚ) :=
        { carrier := LinearMap.ker ev
          add_mem' := fun ha hb => Submodule.add_mem _ ha hb
          zero_mem' := Submodule.zero_mem _
          smul_mem' := fun a b hb => by
            change Polynomial.aeval S (a * b) v = 0
            rw [map_mul]
            change Polynomial.aeval S a (Polynomial.aeval S b v) = 0
            have hb0 : Polynomial.aeval S b v = 0 := hb
            rw [hb0, map_zero] }
      have hPhi_mem : Polynomial.cyclotomic p ℚ ∈ I := by
        change Polynomial.aeval S (Polynomial.cyclotomic p ℚ) v = 0
        rw [hSPhi]; rfl
      have h1_not : (1 : Polynomial ℚ) ∉ I := by
        intro h1; exact hv0 (by simpa [I, ev] using h1)
      have hirr : Irreducible (Polynomial.cyclotomic p ℚ) := Polynomial.cyclotomic.irreducible_rat hp.pos
      have hI_eq : I = Ideal.span {Polynomial.cyclotomic p ℚ} := by
        have hle : Ideal.span {Polynomial.cyclotomic p ℚ} ≤ I :=
          (Ideal.span_singleton_le_iff_mem I).mpr hPhi_mem
        have hmax : (Ideal.span {Polynomial.cyclotomic p ℚ}).IsMaximal :=
          PrincipalIdealRing.isMaximal_of_irreducible hirr
        rcases hmax.eq_of_le (by intro htop; exact h1_not (htop ▸ Submodule.mem_top)) hle with hEq
        exact hEq.symm
      -- finrank ℚ C = p - 1 and charpoly (S|_C) = Φ_p
      have hPhi_mon : (Polynomial.cyclotomic p ℚ).Monic := Polynomial.cyclotomic.monic p ℚ
      have hPhi_deg : (Polynomial.cyclotomic p ℚ).natDegree = p - 1 := by
        rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
      have hp1_pos : 0 < p - 1 := by have := hp.two_le; omega
      have hC_dim : Module.finrank ℚ C = p - 1 := by
        let bFun : Fin (p - 1) → C := fun i => ⟨(S ^ i.1) v, ⟨Polynomial.X ^ i.1, by simp [ev]⟩⟩
        have hbLI : LinearIndependent ℚ bFun := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          let q : Polynomial ℚ := ∑ i : Fin (p - 1), Polynomial.C (c i) * Polynomial.X ^ i.1
          have hqI : q ∈ I := by
            change Polynomial.aeval S q v = 0
            simp only [q, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
              LinearMap.sum_apply]
            have hval := congrArg Subtype.val hc
            simpa [bFun, Submodule.coe_sum, Algebra.smul_def] using hval
          have hdvd : Polynomial.cyclotomic p ℚ ∣ q := by rwa [hI_eq, Ideal.mem_span_singleton] at hqI
          have hq0 : q = 0 := by
            by_contra hqne
            have hqdeg : q.natDegree < p - 1 := by
              have hle : q.natDegree ≤ p - 1 - 1 := by
                refine (Polynomial.natDegree_sum_le _ _).trans ?_
                rw [Finset.fold_max_le]
                refine ⟨Nat.zero_le _, fun i _ => ?_⟩
                refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
                rw [Polynomial.natDegree_X_pow]; omega
              omega
            have hge := Polynomial.natDegree_le_of_dvd hdvd hqne
            omega
          intro i
          have hcoeff : q.coeff i.1 = c i := by
            simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              mul_ite, mul_one, mul_zero]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; have : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm); simp [this]
            · intro h; exact (h (Finset.mem_univ i)).elim
          rw [hq0, Polynomial.coeff_zero] at hcoeff
          exact hcoeff.symm
        have hbSpan : Submodule.span ℚ (Set.range bFun) = ⊤ := by
          rw [eq_top_iff]
          rintro ⟨_, ⟨q, rfl⟩⟩ _
          let r_poly := q %ₘ Polynomial.cyclotomic p ℚ
          have hr_eq : ev q = ev r_poly := by
            have hdiv := Polynomial.modByMonic_add_div q (Polynomial.cyclotomic p ℚ)
            have hmem : Polynomial.cyclotomic p ℚ * (q /ₘ Polynomial.cyclotomic p ℚ) ∈ I := by
              rw [hI_eq, Ideal.mem_span_singleton]; exact dvd_mul_right _ _
            have h0 : ev (Polynomial.cyclotomic p ℚ * (q /ₘ Polynomial.cyclotomic p ℚ)) = 0 := hmem
            calc ev q = ev (r_poly + Polynomial.cyclotomic p ℚ * (q /ₘ Polynomial.cyclotomic p ℚ)) := by rw [hdiv]
              _ = ev r_poly + ev (Polynomial.cyclotomic p ℚ * (q /ₘ Polynomial.cyclotomic p ℚ)) := map_add ev _ _
              _ = ev r_poly := by rw [h0, add_zero]
          have hmem_span : (⟨ev r_poly, ⟨r_poly, rfl⟩⟩ : C) ∈ Submodule.span ℚ (Set.range bFun) := by
            by_cases h0 : r_poly = 0
            · rw [h0]
              have hz : (⟨ev 0, ⟨0, rfl⟩⟩ : C) = 0 := Subtype.ext (map_zero ev)
              rw [hz]; exact Submodule.zero_mem _
            · have hlt : r_poly.natDegree < p - 1 := by
                rw [← hPhi_deg]
                exact Polynomial.natDegree_modByMonic_lt q hPhi_mon (by
                  intro h1; rw [h1, Polynomial.natDegree_one] at hPhi_deg; omega)
              have hr_sum : r_poly = ∑ i : Fin (p - 1),
                  Polynomial.C (r_poly.coeff i.1) * Polynomial.X ^ i.1 := by
                ext j
                simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                  mul_ite, mul_one, mul_zero]
                by_cases hj : j < p - 1
                · rw [Finset.sum_eq_single ⟨j, hj⟩]
                  · simp
                  · intro i _ hij
                    have hne : j ≠ i.1 := fun h => hij (Fin.ext h.symm)
                    simp [hne]
                  · intro h; exact (h (Finset.mem_univ _)).elim
                · have hs0 : ∑ i : Fin (p - 1), (if j = i.1 then r_poly.coeff i.1 else 0) = 0 :=
                    Finset.sum_eq_zero (fun i _ => by
                      have hne : j ≠ i.1 := by omega
                      simp [hne])
                  rw [hs0]
                  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              have hceq : (⟨ev r_poly, ⟨r_poly, rfl⟩⟩ : C) =
                  ∑ i : Fin (p - 1), r_poly.coeff i.1 • bFun i := by
                apply Subtype.ext; conv_lhs => rw [hr_sum]
                simp [ev, bFun, map_sum]
              rw [hceq]
              exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
          have heq_sub : (⟨ev q, ⟨q, rfl⟩⟩ : C) = ⟨ev r_poly, ⟨r_poly, rfl⟩⟩ := Subtype.ext hr_eq
          rwa [heq_sub]
        let bC : Module.Basis (Fin (p - 1)) ℚ C := Module.Basis.mk hbLI hbSpan.ge
        rw [Module.finrank_eq_card_basis bC, Fintype.card_fin]
      let SC : Module.End ℚ C := S.restrict hC_inv
      have hSC_char : SC.charpoly = Polynomial.cyclotomic p ℚ := by
        have hmin_dvd : minpoly ℚ SC ∣ SC.charpoly := LinearMap.minpoly_dvd_charpoly SC
        have hPhi_dvd : Polynomial.cyclotomic p ℚ ∣ minpoly ℚ SC := by
          rw [← Ideal.mem_span_singleton, ← hI_eq]
          change Polynomial.aeval S (minpoly ℚ SC) v = 0
          have hvC : v ∈ C := ⟨1, by simp [ev]⟩
          have h0 : Polynomial.aeval SC (minpoly ℚ SC) ⟨v, hvC⟩ = 0 := by rw [minpoly.aeval]; rfl
          have haeval_sub : ∀ q : Polynomial ℚ,
              (Polynomial.aeval SC q ⟨v, hvC⟩ : W) = Polynomial.aeval S q v := fun q => by
            induction q using Polynomial.induction_on' with
            | add a b ha hb => simp [map_add, ha, hb]
            | monomial t a =>
              have hpow : ∀ j : ℕ, ((SC ^ j) ⟨v, hvC⟩ : W) = (S ^ j) v := fun j => by
                induction j with
                | zero => rfl
                | succ j ihj => rw [pow_succ', pow_succ']; change S ((SC ^ j) ⟨v, hvC⟩ : W) = S ((S ^ j) v); rw [ihj]
              simp [hpow]
          rw [← haeval_sub]; exact congrArg Subtype.val h0
        rcases hPhi_dvd.trans hmin_dvd with ⟨q, hq⟩
        have hq_mon : q.Monic := hPhi_mon.of_mul_monic_left (hq ▸ SC.charpoly_monic)
        have hq_deg : q.natDegree = 0 := by
          have h := congrArg Polynomial.natDegree hq
          rw [LinearMap.charpoly_natDegree, hC_dim, Polynomial.natDegree_mul hPhi_mon.ne_zero hq_mon.ne_zero,
            hPhi_deg] at h
          omega
        rw [hq, Polynomial.eq_one_of_monic_natDegree_zero hq_mon hq_deg, mul_one]
      -- Maschke S-invariant complement C' of C
      rcases Submodule.exists_isCompl C with ⟨U, hCU⟩
      let π : W →ₗ[ℚ] W := C.subtype.comp (C.projectionOnto U hCU)
      let P : W →ₗ[ℚ] W := ((p : ℚ)⁻¹) • ∑ j : Fin p, (S ^ (p - j.1)).comp (π.comp (S ^ j.1))
      have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hpow_inv : ∀ t : ℕ, ∀ u ∈ C, (S ^ t) u ∈ C := fun t => by
        induction t with
        | zero => intro u hu; exact hu
        | succ t iht => intro u hu; rw [pow_succ']; exact hC_inv _ (iht u hu)
      have hP_range : ∀ w : W, P w ∈ C := fun w => by
        dsimp only [P]; rw [LinearMap.smul_apply, LinearMap.sum_apply]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun j _ =>
          hpow_inv (p - j.1) _ (C.projectionOnto U hCU ((S ^ j.1) w)).2))
      have hP_fix : ∀ w ∈ C, P w = w := fun w hw => by
        dsimp only [P]; rw [LinearMap.smul_apply, LinearMap.sum_apply]
        have hterm : ∀ j : Fin p, (S ^ (p - j.1)) (π ((S ^ j.1) w)) = w := fun j => by
          have hSj := hpow_inv j.1 w hw
          have hπ : π ((S ^ j.1) w) = (S ^ j.1) w :=
            congrArg Subtype.val (C.projectionOnto_apply_left hCU ⟨(S ^ j.1) w, hSj⟩)
          rw [hπ]
          change ((S ^ (p - j.1)) * (S ^ j.1)) w = w
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt j.2), hSp]; rfl
        simp_rw [LinearMap.comp_apply, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hp_ne, one_smul]
      have hP_comm : ∀ w : W, P (S w) = S (P w) := fun w => by
        dsimp only [P]
        rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.sum_apply,
          LinearMap.sum_apply, map_sum]
        congr 1
        let σ : Equiv.Perm (Fin p) :=
          { toFun := fun j => ⟨(j.1 + 1) % p, Nat.mod_lt _ hp.pos⟩
            invFun := fun j => ⟨(j.1 + (p - 1)) % p, Nat.mod_lt _ hp.pos⟩
            left_inv := fun j => Fin.ext (by
              dsimp only; have hj := j.2
              by_cases h : j.1 + 1 < p
              · rw [Nat.mod_eq_of_lt h]
                have : j.1 + 1 + (p - 1) = j.1 + p := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
              · have hjeq : j.1 = p - 1 := by omega
                have h1 : j.1 + 1 = p := by omega
                rw [h1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega), hjeq])
            right_inv := fun j => Fin.ext (by
              dsimp only; have hj := j.2
              by_cases h : j.1 = 0
              · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
                have : p - 1 + 1 = p := by omega
                rw [this, Nat.mod_self]
              · have : j.1 + (p - 1) = (j.1 - 1) + p := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.1 - 1 < p)]
                have h1 : j.1 - 1 + 1 = j.1 := by omega
                rw [h1, Nat.mod_eq_of_lt hj]) }
        refine Fintype.sum_equiv σ _ _ (fun j => ?_)
        have hSmod : ∀ a : ℕ, S ^ a = S ^ (a % p) := fun a => by
          conv_lhs => rw [← Nat.div_add_mod a p]
          rw [pow_add, pow_mul, hSp, one_pow, one_mul]
        have h1 : (S ^ j.1) (S w) = (S ^ (σ j).1) w := by
          change (S ^ j.1 * S) w = (S ^ (σ j).1) w
          rw [← pow_succ, hSmod (j.1 + 1)]; rfl
        have h2 : S ^ (p - j.1) = S * S ^ (p - (σ j).1) := by
          rw [← pow_succ']
          have heq_mod : (p - j.1) % p = (p - (σ j).1 + 1) % p := by
            change (p - j.1) % p = (p - (j.1 + 1) % p + 1) % p
            by_cases hlast : j.1 + 1 < p
            · rw [Nat.mod_eq_of_lt hlast]
              have : p - (j.1 + 1) + 1 = p - j.1 := by omega
              rw [this]
            · have hj : j.1 + 1 = p := by omega
              rw [hj, Nat.mod_self, Nat.sub_zero]
              have h1 : p - j.1 = 1 := by omega
              rw [h1, Nat.add_mod_left]
          rw [hSmod (p - j.1), hSmod (p - (σ j).1 + 1), heq_mod]
        simp only [LinearMap.comp_apply]
        rw [h1, h2]; rfl
      let C' : Submodule ℚ W := LinearMap.ker P
      have hC'_inv : ∀ w ∈ C', S w ∈ C' := fun w hw => by
        change P (S w) = 0; rw [hP_comm w]; have hw0 : P w = 0 := hw; rw [hw0, map_zero]
      have hCompl : IsCompl C C' := by
        rw [isCompl_iff, disjoint_iff, codisjoint_iff]
        refine ⟨?_, ?_⟩
        · rw [eq_bot_iff]; rintro w ⟨hwC, hwC'⟩
          have h1 := hP_fix w hwC; have h2 : P w = 0 := hwC'
          rw [Submodule.mem_bot, ← h1, h2]
        · rw [eq_top_iff]; intro w _
          have hdecomp : w = P w + (w - P w) := by abel
          rw [hdecomp]
          refine Submodule.add_mem _ (Submodule.mem_sup_left (hP_range w)) (Submodule.mem_sup_right ?_)
          change P (w - P w) = 0; rw [map_sub, hP_fix (P w) (hP_range w), sub_self]
      let SC' : Module.End ℚ C' := S.restrict hC'_inv
      let eProd : (C × C') ≃ₗ[ℚ] W := Submodule.prodEquivOfIsCompl C C' hCompl
      have hconj : eProd.symm.conj S = LinearMap.prodMap SC SC' := by
        apply LinearMap.ext; rintro ⟨a, b⟩; apply eProd.injective
        change eProd (eProd.symm (S (eProd (a, b)))) = eProd (SC a, SC' b)
        rw [eProd.apply_symm_apply]; exact map_add S a.1 b.1
      have hchar_split : S.charpoly = Polynomial.cyclotomic p ℚ * SC'.charpoly := by
        have h1 : S.charpoly = (eProd.symm.conj S).charpoly := (eProd.symm.charpoly_conj S).symm
        rw [h1, hconj, LinearMap.charpoly_prodMap, hSC_char]
      have hC'_dim : Module.finrank ℚ C' ≤ k := by
        have hsum := Submodule.finrank_add_eq_of_isCompl hCompl
        rw [hC_dim] at hsum; omega
      have hSC'p : SC' ^ p = 1 := by
        apply LinearMap.ext; intro w; apply Subtype.ext
        have hpow : ∀ t : ℕ, ((SC' ^ t) w : W) = (S ^ t) w.1 := fun t => by
          induction t with
          | zero => rfl
          | succ t iht => rw [pow_succ', pow_succ']; change S ((SC' ^ t) w : W) = S ((S ^ t) w.1); rw [iht]
        rw [hpow, hSp]; rfl
      have hSC'Phi : Polynomial.aeval SC' (Polynomial.cyclotomic p ℚ) = 0 := by
        apply LinearMap.ext; intro w; apply Subtype.ext
        have haeval_sub : ∀ q : Polynomial ℚ,
            (Polynomial.aeval SC' q w : W) = Polynomial.aeval S q w.1 := fun q => by
          induction q using Polynomial.induction_on' with
          | add a b ha hb => simp [map_add, ha, hb]
          | monomial t a =>
            have hpow : ∀ j : ℕ, ((SC' ^ j) w : W) = (S ^ j) w.1 := fun j => by
              induction j with
              | zero => rfl
              | succ j ihj => rw [pow_succ', pow_succ']; change S ((SC' ^ j) w : W) = S ((S ^ j) w.1); rw [ihj]
            simp [hpow]
        rw [haeval_sub, hSPhi]; rfl
      rcases ih SC' hC'_dim hSC'p hSC'Phi with ⟨r', hr'⟩
      exact ⟨r' + 1, by rw [hchar_split, hr', pow_succ']⟩

/-- Prime cyclic lift bound: for prime `p` and `g ∈ G(Γ)` of order `p`,
`|ℒ_Γ(⟨g⟩)| ≤ p^{(n - d_R) / (p - 1)}`. -/
theorem liftClasses_prime_cyclic_bound {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ) (p : ℕ) (hp : Nat.Prime p)
    (g : pointGroup Γ) (hord : orderOf g = p) :
    let R := Subgroup.closure ({g} : Set (pointGroup Γ))
    let dR := Module.finrank ℝ (pointFixSubspace R)
    Finite (liftClasses Γ R) ∧
    Nat.card (liftClasses Γ R) ≤ p ^ ((n - dR) / (p - 1)) := by
  classical
  intro R dR
  have hC17 := lem_2_8_cyclotomic_bound_proved Γ hΓ g
  have hFinComp : Finite (torusFixComponents Γ R) := hC17.1
  -- Step 1: Bound compCount Γ g ≤ p ^ ((n - dR) / (p - 1))
  have hcomp_le : compCount Γ g ≤ p ^ ((n - dR) / (p - 1)) := by
    rcases hC17.2.1 with ⟨ks, hks2, hks_prod, hcomp_ks, _⟩
    have hfinV := rationalSpace_finite_and_finrank hΓ
    have : Module.Finite ℚ (rationalSpace Γ) := hfinV.1
    have : Module.Finite ℚ (imSubspaceQ Γ g) := inferInstance
    have him_dim : Module.finrank ℚ (imSubspaceQ Γ g) = n - dR := by
      have hrk := LinearMap.finrank_range_add_finrank_ker (pointGroupQMap Γ g - LinearMap.id)
      rw [hfinV.2, finrank_ker_pointGroupQMap_sub_id hΓ g] at hrk
      change Module.finrank ℚ (imSubspaceQ Γ g) + dR = n at hrk
      omega
    have hgIm_pow : (gRestrictIm Γ g) ^ p = 1 := by
      apply LinearMap.ext; intro v; apply Subtype.ext; apply Subtype.ext
      have hpow : ∀ t : ℕ, (((gRestrictIm Γ g) ^ t) v : rationalSpace Γ).1 = (g.1 ^ t) v.1.1 := fun t => by
        induction t with
        | zero => rfl
        | succ t iht => rw [pow_succ', pow_succ']; change g.1 (((gRestrictIm Γ g) ^ t) v : rationalSpace Γ).1 = g.1 ((g.1 ^ t) v.1.1); rw [iht]
      have hgp : g.1 ^ p = 1 := by rw [← hord]; exact congrArg Subtype.val (pow_orderOf_eq_one g)
      rw [hpow p, hgp]; rfl
    have hgIm_fpf : ∀ v : imSubspaceQ Γ g, gRestrictIm Γ g v = v → v = 0 := by
      intro v hv
      have hgv : g.1 v.1.1 = v.1.1 := congrArg (fun z : imSubspaceQ Γ g => z.1.1) hv
      rcases v.2 with ⟨w, hw⟩
      have hvw : g.1 w.1 - w.1 = v.1.1 := congrArg Subtype.val hw
      have hinner : @inner ℝ (Euc n) _ v.1.1 (g.1 w.1 - w.1) = 0 := by
        rw [inner_sub_right]
        have h1 : @inner ℝ (Euc n) _ v.1.1 (g.1 w.1) = @inner ℝ (Euc n) _ v.1.1 w.1 := by
          calc @inner ℝ (Euc n) _ v.1.1 (g.1 w.1)
              = @inner ℝ (Euc n) _ (g.1 v.1.1) (g.1 w.1) := by rw [hgv]
            _ = @inner ℝ (Euc n) _ v.1.1 w.1 := g.1.inner_map_map v.1.1 w.1
        rw [h1, sub_self]
      rw [hvw] at hinner
      exact Subtype.ext (Subtype.ext (inner_self_eq_zero.mp hinner))
    rcases charpoly_eq_cyclotomic_prime_pow (gRestrictIm Γ g) hp hgIm_pow hgIm_fpf with ⟨r, hr_char, hr_dim⟩
    have hchar_eq : gImCharpoly Γ g = (gRestrictIm Γ g).charpoly := by
      unfold gImCharpoly
      exact dite_eq_left (inferInstance : Module.Finite ℚ (imSubspaceQ Γ g))
    rw [hchar_eq, hr_char] at hks_prod
    have hall_p : ∀ k ∈ ks, k = p := by
      intro k hk
      have hkdvd : Polynomial.cyclotomic k ℚ ∣ (Polynomial.cyclotomic p ℚ) ^ r := by
        rw [← hks_prod]
        exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ hk)
      have hirr_k := Polynomial.cyclotomic.irreducible_rat (by have := hks2 k hk; omega : 0 < k)
      have hirr_p := Polynomial.cyclotomic.irreducible_rat hp.pos
      have hpoly_eq := Polynomial.eq_of_monic_of_associated (Polynomial.cyclotomic.monic k ℚ)
        (Polynomial.cyclotomic.monic p ℚ) (hirr_k.associated_of_dvd hirr_p (hirr_k.prime.dvd_of_dvd_pow hkdvd))
      -- Compare cyclotomic polynomial indices via roots of unity or eval 1 & prime powers!
      -- Even simpler: Φ_k(X) ∣ X^k - 1 and Φ_p(X) = Φ_k(X) ⇒ X^k - 1 and X^p - 1 share Φ_p:
      -- Wait: Φ_p = Φ_k ⇒ eval 1 gives p = |Φ_k(1)|, so k is a prime power p^a, and totient(p^a) = p - 1 forces a = 1!
      have hZ_eq : Polynomial.cyclotomic k ℤ = Polynomial.cyclotomic p ℤ := by
        apply Polynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
        rw [Polynomial.map_cyclotomic, Polynomial.map_cyclotomic]
        exact hpoly_eq
      have heval1 := congrArg (Polynomial.eval 1) hZ_eq
      have : Fact p.Prime := ⟨hp⟩
      have hp_eval : (Polynomial.cyclotomic p ℤ).eval 1 = (p : ℤ) := by
        have h := Polynomial.eval_one_cyclotomic_prime_pow (R := ℤ) (p := p) 0
        simpa only [zero_add, pow_one] using h
      rw [hp_eval] at heval1
      have hkpp : IsPrimePow k := by
        by_contra hnpp
        have h1 : (Polynomial.cyclotomic k ℤ).eval 1 = 1 :=
          Polynomial.eval_one_cyclotomic_not_prime_pow (fun {q} hq a h => by
            rcases a.eq_zero_or_pos with rfl | ha
            · simp at h; have := hks2 k hk; omega
            · exact hnpp ((isPrimePow_nat_iff _).mpr ⟨q, a, hq, ha, h⟩))
        rw [h1] at heval1
        have hp2 := hp.two_le
        omega
      rcases (isPrimePow_nat_iff k).mp hkpp with ⟨q, a, hq, ha, rfl⟩
      rcases Nat.exists_eq_succ_of_ne_zero ha.ne' with ⟨b, rfl⟩
      have : Fact q.Prime := ⟨hq⟩
      have hq_eval : (Polynomial.cyclotomic (q ^ (b + 1)) ℤ).eval 1 = (q : ℤ) :=
        Polynomial.eval_one_cyclotomic_prime_pow b
      rw [hq_eval] at heval1
      have hqp : q = p := Int.ofNat.inj heval1
      rw [hqp] at hpoly_eq ⊢
      have hdeg := congrArg Polynomial.natDegree hpoly_eq
      rw [Polynomial.natDegree_cyclotomic, Polynomial.natDegree_cyclotomic,
        Nat.totient_prime_pow hp (Nat.succ_pos b), Nat.totient_prime hp] at hdeg
      have hp1 : 0 < p - 1 := by have := hp.two_le; omega
      have hpow1 : p ^ b = 1 := by
        have h1 : p ^ b * (p - 1) = 1 * (p - 1) := by simpa [mul_comm] using hdeg
        exact Nat.eq_of_mul_eq_mul_right hp1 h1
      have hb0 : b = 0 := by
        by_contra hbne
        have hge : p ≤ p ^ b := by
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ b := Nat.pow_le_pow_right hp.pos (by omega)
        have := hp.two_le; omega
      rw [hb0]; simp
    have hprod_p : (ks.map (fun k => ((Polynomial.cyclotomic k ℤ).eval 1).natAbs)).prod =
        p ^ Multiset.card ks := by
      have : Fact p.Prime := ⟨hp⟩
      have hmap : ks.map (fun k => ((Polynomial.cyclotomic k ℤ).eval 1).natAbs) =
          Multiset.replicate (Multiset.card ks) p := by
        refine Multiset.eq_replicate.mpr ⟨by simp, fun m hm => ?_⟩
        rcases Multiset.mem_map.mp hm with ⟨k, hk, rfl⟩
        rw [hall_p k hk]
        have h := Polynomial.eval_one_cyclotomic_prime_pow (R := ℤ) (p := p) 0
        simpa only [zero_add, pow_one, Int.natAbs_natCast] using congrArg Int.natAbs h
      rw [hmap, Multiset.prod_replicate]
    have hcard_ks : Multiset.card ks = r := by
      have hdeg := congrArg Polynomial.natDegree hks_prod
      have hmap : ks.map (fun k => Polynomial.cyclotomic k ℚ) =
          Multiset.replicate (Multiset.card ks) (Polynomial.cyclotomic p ℚ) := by
        refine Multiset.eq_replicate.mpr ⟨by simp, fun q hq => ?_⟩
        rcases Multiset.mem_map.mp hq with ⟨k, hk, rfl⟩
        rw [hall_p k hk]
      rw [hmap, Multiset.prod_replicate, Polynomial.natDegree_pow, Polynomial.natDegree_pow,
        Polynomial.natDegree_cyclotomic, Nat.totient_prime hp] at hdeg
      have hp1 : 0 < p - 1 := by have := hp.two_le; omega
      exact Nat.eq_of_mul_eq_mul_right hp1 hdeg
    have hr_eq : r = (n - dR) / (p - 1) := by
      rw [him_dim] at hr_dim
      have hp1 : 0 < p - 1 := by have := hp.two_le; omega
      rw [← hr_dim, Nat.mul_div_cancel _ hp1]
    rw [hprod_p, hcard_ks, hr_eq] at hcomp_ks
    exact hcomp_ks
  -- Step 2: Surjection torusFixComponents Γ R ↠ liftClasses Γ R!
  have hLift_to_comp : ∀ J : finiteLifts Γ R, ∃ c : torusFixComponents Γ R,
      ∃ (x : Euc n) (htx : (QuotientAddGroup.mk x : Torus Γ) ∈ torusFix Γ R),
        Quotient.mk (torusCompSetoid Γ R) ⟨QuotientAddGroup.mk x, htx⟩ = c ∧
        x ∈ fixSet J.1 := by
    intro J
    rcases exists_mem_fixSet_of_finite J.2.1 with ⟨x, hxJ⟩
    have htx : (QuotientAddGroup.mk x : Torus Γ) ∈ torusFix Γ R := by
      intro h hhR
      have hh' : h.1 ∈ Subgroup.map linearPart (J.1.map Γ.subtype) := by
        rw [J.2.2]; exact ⟨h, hhR, rfl⟩
      rcases hh' with ⟨_, ⟨γ, hγJ, rfl⟩, hγlin⟩
      exact (mem_torusStab_iff_exists_pointStab Γ x h).mpr ⟨γ, hxJ γ hγJ, hγlin⟩
    exact ⟨Quotient.mk (torusCompSetoid Γ R) ⟨QuotientAddGroup.mk x, htx⟩, x, htx, rfl, hxJ⟩
  -- Build well-defined map compToLift : torusFixComponents Γ R → liftClasses Γ R
  have hex_x : ∀ t : {t : Torus Γ // t ∈ torusFix Γ R},
      ∃ x : Euc n, (QuotientAddGroup.mk x : Torus Γ) = t.1 := fun t => by
    induction t.1 using Quotient.inductionOn' with | h x => exact ⟨x, rfl⟩
  have hex_γ : ∀ (x : Euc n), (QuotientAddGroup.mk x : Torus Γ) ∈ torusFix Γ R →
      ∃ γ : Γ, γ.1 x = x ∧ linearPart γ.1 = g.1 := fun x hx =>
    (mem_torusStab_iff_exists_pointStab Γ x g).mp (hx g (Subgroup.subset_closure rfl))
  let liftAt : ∀ (x : Euc n) (hx : (QuotientAddGroup.mk x : Torus Γ) ∈ torusFix Γ R),
      finiteLifts Γ R := fun x hx =>
    let γ := (hex_γ x hx).choose
    have hγfix : γ.1 x = x := (hex_γ x hx).choose_spec.1
    have hγlin : linearPart γ.1 = g.1 := (hex_γ x hx).choose_spec.2
    let J := Subgroup.closure ({γ} : Set Γ)
    have hJ_le : J ≤ pointStab Γ x := by
      rw [Subgroup.closure_le, Set.singleton_subset_iff]; exact hγfix
    have hJ_fin : (J : Set Γ).Finite := (pointStab_finite hΓ.1 x).subset hJ_le
    have hJ_map : Subgroup.map linearPart (J.map Γ.subtype) = R.map (pointGroup Γ).subtype := by
      have h1 : J.map Γ.subtype = Subgroup.closure ({γ.1} : Set (EucIsom n)) := by
        rw [MonoidHom.map_closure, Set.image_singleton]; rfl
      have h2 : Subgroup.map linearPart (J.map Γ.subtype) = Subgroup.closure ({g.1} : Set (Orth n)) := by
        rw [h1, MonoidHom.map_closure, Set.image_singleton, hγlin]
      have h3 : R.map (pointGroup Γ).subtype = Subgroup.closure ({g.1} : Set (Orth n)) := by
        rw [MonoidHom.map_closure, Set.image_singleton]; rfl
      rw [h2, h3]
    ⟨J, hJ_fin, hJ_map⟩
  let compToLift : torusFixComponents Γ R → liftClasses Γ R :=
    Quotient.lift
      (fun t =>
        let x := (hex_x t).choose
        have hx : (QuotientAddGroup.mk x : Torus Γ) ∈ torusFix Γ R := (hex_x t).choose_spec.symm ▸ t.2
        Quotient.mk (liftConjSetoid Γ R) (liftAt x hx))
      (fun t₁ t₂ hrel => by
        apply Quotient.sound
        set x₁ := (hex_x t₁).choose
        set x₂ := (hex_x t₂).choose
        have hx₁ : (QuotientAddGroup.mk x₁ : Torus Γ) ∈ torusFix Γ R := (hex_x t₁).choose_spec.symm ▸ t₁.2
        have hx₂ : (QuotientAddGroup.mk x₂ : Torus Γ) ∈ torusFix Γ R := (hex_x t₂).choose_spec.symm ▸ t₂.2
        rcases hrel with ⟨v, hv, ht₂⟩
        have hmk : (QuotientAddGroup.mk x₂ : Torus Γ) = QuotientAddGroup.mk (x₁ + v) := by
          rw [(hex_x t₂).choose_spec, ht₂, ← (hex_x t₁).choose_spec]; rfl
        have hℓ : -(x₁ + v) + x₂ ∈ transLattice Γ := QuotientAddGroup.eq.mp hmk.symm
        let ℓ := -(x₁ + v) + x₂
        let γℓ : Γ := ⟨transIsom ℓ, hℓ⟩
        refine ⟨γℓ, fun r => by simp [γℓ, linearPart_transIsom], fun z => ?_⟩
        -- Show γℓ⁻¹ * γ₂ * γℓ = γ₁ where γ₁, γ₂ are the generators of liftAt x₁, liftAt x₂!
        set γ₁ := (hex_γ x₁ hx₁).choose
        set γ₂ := (hex_γ x₂ hx₂).choose
        have hγ₁fix : γ₁.1 x₁ = x₁ := (hex_γ x₁ hx₁).choose_spec.1
        have hγ₁lin : linearPart γ₁.1 = g.1 := (hex_γ x₁ hx₁).choose_spec.2
        have hγ₂fix : γ₂.1 x₂ = x₂ := (hex_γ x₂ hx₂).choose_spec.1
        have hγ₂lin : linearPart γ₂.1 = g.1 := (hex_γ x₂ hx₂).choose_spec.2
        have hgv : g.1 v = v := hv g (Subgroup.subset_closure rfl)
        have hγ₁_xv : γ₁.1 (x₁ + v) = x₁ + v := by
          have h1 := isom_sub_eq_linearPart γ₁.1 (x₁ + v) x₁
          have hsub : x₁ + v - x₁ = v := by abel
          rw [hsub, hγ₁fix, hγ₁lin, hgv] at h1
          have := congrArg (· + x₁) h1
          simpa [sub_eq_add_neg, add_assoc, add_comm] using this
        have hconj_gen : γℓ⁻¹ * γ₂ * γℓ = γ₁ := by
          -- Both fix x₁ + v and have linearPart g.1, hence are equal!
          apply Subtype.ext
          have hfix_lhs : (γℓ⁻¹ * γ₂ * γℓ).1 (x₁ + v) = x₁ + v := by
            simp only [Subgroup.coe_mul, Subgroup.coe_inv, IsometryEquiv.mul_apply, γℓ, ← transIsom_neg,
              transIsom_apply]
            have hadd : x₁ + v + ℓ = x₂ := by simp only [ℓ]; abel
            rw [hadd, hγ₂fix]; simp only [ℓ]; abel
          have hlin_lhs : linearPart (γℓ⁻¹ * γ₂ * γℓ).1 = g.1 := by
            simp [γℓ, map_mul, map_inv, linearPart_transIsom, hγ₂lin]
          apply IsometryEquiv.ext; intro y
          have h1 := isom_sub_eq_linearPart (γℓ⁻¹ * γ₂ * γℓ).1 y (x₁ + v)
          have h2 := isom_sub_eq_linearPart γ₁.1 y (x₁ + v)
          rw [hfix_lhs, hlin_lhs] at h1
          rw [hγ₁_xv, hγ₁lin] at h2
          exact sub_left_inj.mp (h1.trans h2.symm)
        change z ∈ Subgroup.closure ({γ₂} : Set Γ) ↔ γℓ⁻¹ * z * γℓ ∈ Subgroup.closure ({γ₁} : Set Γ)
        rw [← hconj_gen]
        have hmap : (Subgroup.closure ({γ₂} : Set Γ)).map (MulAut.conj γℓ⁻¹).toMonoidHom =
            Subgroup.closure ({γℓ⁻¹ * γ₂ * γℓ} : Set Γ) := by
          rw [MonoidHom.map_closure, Set.image_singleton]; rfl
        constructor
        · intro hz
          rw [← hmap]
          exact ⟨z, hz, by simp⟩
        · intro hz
          rw [← hmap] at hz
          rcases hz with ⟨w, hw, hweq⟩
          have hzw : w = z := by
            have h1 : γℓ⁻¹ * w * γℓ = γℓ⁻¹ * z * γℓ := by simpa using hweq
            have h2 := congrArg (fun u => γℓ * u * γℓ⁻¹) h1
            simpa [mul_assoc] using h2
          rwa [← hzw])
  have hcompToLift_surj : Function.Surjective compToLift := by
    intro q
    induction q using Quotient.inductionOn' with
    | h J =>
      rcases hLift_to_comp J with ⟨c, x, htx, _, hxJ⟩
      refine ⟨Quotient.mk (torusCompSetoid Γ R) ⟨QuotientAddGroup.mk x, htx⟩, ?_⟩
      apply Quotient.sound
      set x' := (hex_x ⟨QuotientAddGroup.mk x, htx⟩).choose
      have hx' : (QuotientAddGroup.mk x' : Torus Γ) ∈ torusFix Γ R :=
        (hex_x ⟨QuotientAddGroup.mk x, htx⟩).choose_spec.symm ▸ htx
      have hmk : (QuotientAddGroup.mk x' : Torus Γ) = QuotientAddGroup.mk x :=
        (hex_x ⟨QuotientAddGroup.mk x, htx⟩).choose_spec
      have hℓ : -x' + x ∈ transLattice Γ := QuotientAddGroup.eq.mp hmk
      let ℓ := -x' + x
      let γℓ : Γ := ⟨transIsom ℓ, hℓ⟩
      refine ⟨γℓ, fun _ => by simp [γℓ, linearPart_transIsom], fun z => ?_⟩
      -- J has a unique generator γJ with linearPart g.1 (since J ≤ pointStab Γ x and ρ(J) = R = ⟨g⟩)!
      have hg_in : g.1 ∈ Subgroup.map linearPart (J.1.map Γ.subtype) := by
        rw [J.2.2]; exact ⟨g, Subgroup.subset_closure rfl, rfl⟩
      rcases hg_in with ⟨_, ⟨γJ, hγJJ, rfl⟩, hγJlin⟩
      change linearPart γJ.1 = g.1 at hγJlin
      set γ' := (hex_γ x' hx').choose
      have hγ'fix : γ'.1 x' = x' := (hex_γ x' hx').choose_spec.1
      have hγ'lin : linearPart γ'.1 = g.1 := (hex_γ x' hx').choose_spec.2
      have hconj_gen : γℓ⁻¹ * γJ * γℓ = γ' := by
        apply Subtype.ext
        have hfix_lhs : (γℓ⁻¹ * γJ * γℓ).1 x' = x' := by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, IsometryEquiv.mul_apply, γℓ, ← transIsom_neg,
            transIsom_apply]
          have hadd : x' + ℓ = x := by simp only [ℓ]; abel
          rw [hadd, hxJ γJ hγJJ]; simp only [ℓ]; abel
        have hlin_lhs : linearPart (γℓ⁻¹ * γJ * γℓ).1 = g.1 := by
          simp [γℓ, map_mul, map_inv, linearPart_transIsom, hγJlin]
        apply IsometryEquiv.ext; intro y
        have h1 := isom_sub_eq_linearPart (γℓ⁻¹ * γJ * γℓ).1 y x'
        have h2 := isom_sub_eq_linearPart γ'.1 y x'
        rw [hfix_lhs, hlin_lhs] at h1
        rw [hγ'fix, hγ'lin] at h2
        exact sub_left_inj.mp (h1.trans h2.symm)
      -- Also J.1 = Subgroup.closure {γJ} since linearPart is injective on J.1 and maps {γJ} to R!
      have hJ_eq : J.1 = Subgroup.closure ({γJ} : Set Γ) := by
        apply le_antisymm
        · intro w hwJ
          have hwlin : linearPart w.1 ∈ R.map (pointGroup Γ).subtype := by
            rw [← J.2.2]; exact ⟨w.1, ⟨w, hwJ, rfl⟩, rfl⟩
          rcases hwlin with ⟨h, hhR, hheq⟩
          have h_in_cl : h.1 ∈ Subgroup.closure ({g.1} : Set (Orth n)) := by
            have : R.map (pointGroup Γ).subtype = Subgroup.closure ({g.1} : Set (Orth n)) := by
              rw [MonoidHom.map_closure, Set.image_singleton]; rfl
            rw [← this]; exact ⟨h, hhR, rfl⟩
          have hex_cl : ∃ u ∈ Subgroup.closure ({γJ} : Set Γ), linearPart u.1 = h.1 := by
            refine Subgroup.closure_induction (p := fun y _ => ∃ u ∈ Subgroup.closure ({γJ} : Set Γ), linearPart u.1 = y)
              (fun y hy => ⟨γJ, Subgroup.subset_closure rfl, by rw [Set.mem_singleton_iff.mp hy, hγJlin]⟩)
              ⟨1, Subgroup.one_mem _, map_one _⟩
              (fun a b _ _ ⟨u₁, hu₁, he₁⟩ ⟨u₂, hu₂, he₂⟩ =>
                ⟨u₁ * u₂, Subgroup.mul_mem _ hu₁ hu₂, by rw [Subgroup.coe_mul, map_mul, he₁, he₂]⟩)
              (fun a _ ⟨u, hu, he⟩ =>
                ⟨u⁻¹, Subgroup.inv_mem _ hu, by rw [Subgroup.coe_inv, map_inv, he]⟩)
              h_in_cl
          rcases hex_cl with ⟨u, hucl, hulin⟩
          have huJ : u ∈ J.1 := ((Subgroup.closure_le (K := J.1)).mpr (Set.singleton_subset_iff.mpr hγJJ)) hucl
          have hw_eq : w = u := linearPart_injective_on_finite J.2.1 w hwJ u huJ (hheq.symm.trans hulin.symm)
          rwa [hw_eq]
        · rw [Subgroup.closure_le, Set.singleton_subset_iff]; exact hγJJ
      rw [hJ_eq]
      change z ∈ Subgroup.closure ({γJ} : Set Γ) ↔ γℓ⁻¹ * z * γℓ ∈ Subgroup.closure ({γ'} : Set Γ)
      rw [← hconj_gen]
      have hmap : (Subgroup.closure ({γJ} : Set Γ)).map (MulAut.conj γℓ⁻¹).toMonoidHom =
          Subgroup.closure ({γℓ⁻¹ * γJ * γℓ} : Set Γ) := by
        rw [MonoidHom.map_closure, Set.image_singleton]; rfl
      constructor
      · intro hz; rw [← hmap]; exact ⟨z, hz, by simp⟩
      · intro hz; rw [← hmap] at hz; rcases hz with ⟨w, hw, hweq⟩
        have hzw : w = z := by
          have h1 : γℓ⁻¹ * w * γℓ = γℓ⁻¹ * z * γℓ := by simpa using hweq
          have h2 := congrArg (fun u => γℓ * u * γℓ⁻¹) h1
          simpa [mul_assoc] using h2
        rwa [← hzw]
  exact ⟨Finite.of_surjective compToLift hcompToLift_surj,
    (Nat.card_le_card_of_surjective compToLift hcompToLift_surj).trans hcomp_le⟩

/-! ### 4. Main Theorem `prop_3_1_normalizer_descent_proved` (C27) -/

/-- **C27 (Proposition 3.1 — Weighted Normalizer-Descent Inequality):**
under `IHW n`, a covering family `ℛ` of subgroups of `G(Γ)` with `dim (ℝ^n)^R < n`
bounds `W(Γ)` by `negFixOrbitCount Γ + ∑ R ∈ ℛ, |ℒ_Γ(R)| * 2^{d_R}`, together with the
`H^1(R, L)` bound and the prime-cyclic bound `p^{(n - d_R) / (p - 1)}`. -/
theorem prop_3_1_normalizer_descent_proved {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ) (hIHW : IHW n)
    (_hNotTF : ¬ IsTorsionFree Γ)
    (ℛ : Finset (Subgroup (pointGroup Γ)))
    (hRdim : ∀ R ∈ ℛ, Module.finrank ℝ (pointFixSubspace R) < n)
    (hcover : ∀ F : Subgroup Γ, IsMaximalFinite Γ F →
      (negOrth n ∈ pointGroup Γ ∧ ∃ g ∈ F, linearPart g.1 = negOrth n) ∨
      ∃ (J : Subgroup Γ) (R : Subgroup (pointGroup Γ)),
        R ∈ ℛ ∧ J ≤ F ∧ (∀ f ∈ F, ∀ j ∈ J, f * j * f⁻¹ ∈ J) ∧
        ∃ g ∈ pointGroup Γ,
          Subgroup.map linearPart (J.map Γ.subtype) =
            (R.map (pointGroup Γ).subtype).map (MulAut.conj g).toMonoidHom) :
    Finite (MaxFiniteClasses Γ) ∧
    (∀ R ∈ ℛ, Finite (liftClasses Γ R)) ∧
    (W Γ ≤ negFixOrbitCount Γ +
       ∑ R ∈ ℛ, Nat.card (liftClasses Γ R) * 2 ^ Module.finrank ℝ (pointFixSubspace R)) ∧
    (∀ R : Subgroup (pointGroup Γ), Nonempty (liftClasses Γ R) →
      Finite (liftClasses Γ R) ∧
      Finite (firstCohomology Γ R) ∧
      Nat.card (liftClasses Γ R) ≤ Nat.card (firstCohomology Γ R)) ∧
    (∀ (p : ℕ), Nat.Prime p → ∀ g : pointGroup Γ, orderOf g = p →
      let R := Subgroup.closure ({g} : Set (pointGroup Γ))
      let dR := Module.finrank ℝ (pointFixSubspace R)
      Finite (liftClasses Γ R) ∧
      Nat.card (liftClasses Γ R) ≤ p ^ ((n - dR) / (p - 1))) := by
  classical
  have hFinM : Finite (MaxFiniteClasses Γ) := finite_maxFiniteClasses_of_cocompact hΓ
  let _ : Fintype (MaxFiniteClasses Γ) := Fintype.ofFinite _
  have hH1 : ∀ R : Subgroup (pointGroup Γ), Nonempty (liftClasses Γ R) →
      Finite (liftClasses Γ R) ∧ Finite (firstCohomology Γ R) ∧
      Nat.card (liftClasses Γ R) ≤ Nat.card (firstCohomology Γ R) :=
    fun R hne => liftClasses_le_firstCohomology Γ hΓ R hne
  have hFinL : ∀ R ∈ ℛ, Finite (liftClasses Γ R) := fun R _ => by
    by_cases hne : Nonempty (liftClasses Γ R)
    · exact (hH1 R hne).1
    · have : IsEmpty (liftClasses Γ R) := not_nonempty_iff.mp hne
      let _ : Fintype (liftClasses Γ R) := Fintype.ofIsEmpty
      exact Finite.of_fintype _
  -- Partition MaxFiniteClasses Γ into Sneg and buckets B(R, [J])!
  let Sneg : Finset (MaxFiniteClasses Γ) := Finset.univ.filter (fun c =>
    ∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F),
      Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = c ∧
      negOrth n ∈ pointGroup Γ ∧ ∃ g ∈ F, linearPart g.1 = negOrth n)
  have hSneg_le : ∑ c ∈ Sneg, (2 : ℕ) ^ classDim c ≤ negFixOrbitCount Γ := by
    by_cases hneg : negOrth n ∈ pointGroup Γ
    · have hdim0 : ∀ c ∈ Sneg, classDim c = 0 := by
        intro c hc
        rcases (Finset.mem_filter.mp hc).2 with ⟨F, hF, rfl, _, g, hgF, hglin⟩
        change fixDim F = 0
        have hbot : fixDir F = ⊥ := by
          rw [eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]
          have h1 := hv g hgF; rw [hglin] at h1
          have h2 : (-v : Euc n) = v := h1
          have h3 : (2 : ℝ) • v = 0 := by rw [two_smul]; exact add_eq_zero_iff_neg_eq.mpr h2
          exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
        rw [fixDim, hbot]; exact finrank_bot ℝ _
      have hsum_eq : ∑ c ∈ Sneg, (2 : ℕ) ^ classDim c = Sneg.card := by
        calc ∑ c ∈ Sneg, (2 : ℕ) ^ classDim c = ∑ _c ∈ Sneg, 1 := by
              apply Finset.sum_congr rfl; intro c hc; rw [hdim0 c hc]; rfl
          _ = Sneg.card := by simp
      rw [hsum_eq, negFixOrbitCount, dite_eq_left hneg]
      -- Injection Sneg → Quotient (negFixOrbitSetoid Γ hneg)
      let fNeg : Sneg → Quotient (negFixOrbitSetoid Γ hneg) := fun c =>
        let hc := (Finset.mem_filter.mp c.2).2
        let F := hc.choose
        let hF := hc.choose_spec.choose
        let xF := (exists_mem_fixSet_of_finite hF.1).choose
        have hxF : xF ∈ fixSet F := (exists_mem_fixSet_of_finite hF.1).choose_spec
        have htx : (QuotientAddGroup.mk xF : Torus Γ) ∈
            torusFix Γ (Subgroup.closure {⟨negOrth n, hneg⟩}) := by
          rcases hc.choose_spec.choose_spec.2.2 with ⟨g, hgF, hglin⟩
          intro h hh
          refine Subgroup.closure_induction (p := fun y _ => torusAct Γ y (QuotientAddGroup.mk xF) = QuotientAddGroup.mk xF)
            (fun y hy => by
              rw [Set.mem_singleton_iff.mp hy]
              exact (mem_torusStab_iff_exists_pointStab Γ xF ⟨negOrth n, hneg⟩).mpr ⟨g, hxF g hgF, hglin⟩)
            (torusAct_one Γ _)
            (fun a b _ _ ha hb => by rw [torusAct_mul, hb, ha])
            (fun a _ ha => by
              calc torusAct Γ a⁻¹ (QuotientAddGroup.mk xF)
                  = torusAct Γ a⁻¹ (torusAct Γ a (QuotientAddGroup.mk xF)) := by rw [ha]
                _ = QuotientAddGroup.mk xF := torusAct_inv_apply Γ a _)
            hh
        Quotient.mk (negFixOrbitSetoid Γ hneg) ⟨QuotientAddGroup.mk xF, htx⟩
      have hfNeg_inj : Function.Injective fNeg := by
        intro c₁ c₂ heq
        apply Subtype.ext
        have hc₁ := (Finset.mem_filter.mp c₁.2).2
        have hc₂ := (Finset.mem_filter.mp c₂.2).2
        set F₁ := hc₁.choose; set hF₁ := hc₁.choose_spec.choose
        set x₁ := (exists_mem_fixSet_of_finite hF₁.1).choose
        have hx₁ := (exists_mem_fixSet_of_finite hF₁.1).choose_spec
        set F₂ := hc₂.choose; set hF₂ := hc₂.choose_spec.choose
        set x₂ := (exists_mem_fixSet_of_finite hF₂.1).choose
        have hx₂ := (exists_mem_fixSet_of_finite hF₂.1).choose_spec
        rcases Quotient.exact heq with ⟨g, hg⟩
        rcases g.2 with ⟨γg, hγgΓ, hγgeq⟩
        have hact : torusAct Γ g (QuotientAddGroup.mk x₁) = QuotientAddGroup.mk (γg x₁) := by
          show QuotientAddGroup.mk (g.2.choose x₁) = QuotientAddGroup.mk (γg x₁)
          apply QuotientAddGroup.eq.mpr
          have hsub := sub_apply_mem_transLattice_of_linearPart_eq
            (γ₁ := ⟨γg, hγgΓ⟩) (γ₂ := ⟨g.2.choose, g.2.choose_spec.1⟩)
            (hγgeq.trans g.2.choose_spec.2.symm) x₁
          have : -(g.2.choose x₁) + γg x₁ = γg x₁ - g.2.choose x₁ := by abel
          rw [this]; exact hsub
        rw [hact] at hg
        have hℓ : -(γg x₁) + x₂ ∈ transLattice Γ := QuotientAddGroup.eq.mp hg.symm
        let γ : Γ := ⟨transIsom (-(γg x₁) + x₂) * γg, Γ.mul_mem hℓ hγgΓ⟩
        have hγx₁ : γ.1 x₁ = x₂ := by
          change γg x₁ + (-(γg x₁) + x₂) = x₂; abel
        have hF₁_eq : F₁ = pointStab Γ x₁ := isMaximalFinite_eq_pointStab hΓ.1 hF₁ hx₁
        have hF₂_eq : F₂ = pointStab Γ x₂ := isMaximalFinite_eq_pointStab hΓ.1 hF₂ hx₂
        rw [← hc₁.choose_spec.choose_spec.1, ← hc₂.choose_spec.choose_spec.1]
        apply Quotient.sound
        refine ⟨γ, fun z => ?_⟩
        change z ∈ F₂ ↔ γ⁻¹ * z * γ ∈ F₁
        rw [hF₁_eq, hF₂_eq, ← hγx₁]
        change z.1 (γ.1 x₁) = γ.1 x₁ ↔ (γ.1⁻¹ * z.1 * γ.1) x₁ = x₁
        constructor
        · intro h; simp only [IsometryEquiv.mul_apply, h, IsometryEquiv.inv_apply_self]
        · intro h; have := congrArg (fun u => γ.1 u) h; simpa [IsometryEquiv.mul_apply] using this
      -- Finiteness of Quotient (negFixOrbitSetoid Γ hneg) from C17 on -I!
      have hFinNeg : Finite (Quotient (negFixOrbitSetoid Γ hneg)) := by
        have hC17neg := lem_2_8_cyclotomic_bound_proved Γ hΓ ⟨negOrth n, hneg⟩
        have hFinComp : Finite (torusFixComponents Γ (Subgroup.closure {⟨negOrth n, hneg⟩})) := hC17neg.1
        -- Since fixDir (-I) = ⊥, torusFixComponents surjects onto Quotient (negFixOrbitSetoid Γ hneg)!
        let qNeg : torusFixComponents Γ (Subgroup.closure {⟨negOrth n, hneg⟩}) →
            Quotient (negFixOrbitSetoid Γ hneg) :=
          Quotient.lift (fun t => Quotient.mk (negFixOrbitSetoid Γ hneg) t) (fun t₁ t₂ ⟨v, hv, ht₂⟩ => by
            apply Quotient.sound
            have hv0 : v = 0 := by
              have h1 := hv ⟨negOrth n, hneg⟩ (Subgroup.subset_closure rfl)
              have h2 : (-v : Euc n) = v := h1
              have h3 : (2 : ℝ) • v = 0 := by rw [two_smul]; exact add_eq_zero_iff_neg_eq.mpr h2
              exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
            refine ⟨1, ?_⟩
            rw [ht₂, hv0, QuotientAddGroup.mk_zero, add_zero, torusAct_one])
        have hqSurj : Function.Surjective qNeg := fun y => by
          induction y using Quotient.inductionOn' with
          | h t => exact ⟨Quotient.mk _ t, rfl⟩
        exact Finite.of_surjective qNeg hqSurj
      have hcard := Nat.card_le_card_of_injective fNeg hfNeg_inj
      rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
    · have hSempty : Sneg = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc
        rcases (Finset.mem_filter.mp hc).2 with ⟨_, _, _, hneg', _⟩
        exact hneg hneg'
      rw [hSempty]; simp
  -- Every class c ∉ Sneg lands in some bucket B(R, [J]) for R ∈ ℛ and [J] ∈ liftClasses Γ R!
  let bucket (R : Subgroup (pointGroup Γ)) (q : liftClasses Γ R) : Finset (MaxFiniteClasses Γ) :=
    let J := Quotient.out q
    Finset.univ.filter (fun c => ∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F),
      Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = c ∧ J.1 ≤ F ∧ ∀ f ∈ F, ∀ j ∈ J.1, f * j * f⁻¹ ∈ J.1)
  have hbucket_le : ∀ (R : Subgroup (pointGroup Γ)) (hR : R ∈ ℛ) (q : liftClasses Γ R),
      ∑ c ∈ bucket R q, (2 : ℕ) ^ classDim c ≤ 2 ^ Module.finrank ℝ (pointFixSubspace R) := by
    intro R hR q
    let J := Quotient.out q
    have hdim_eq : fixDim J.1 = Module.finrank ℝ (pointFixSubspace R) := by
      have hdir : fixDir J.1 = pointFixSubspace R := by
        ext v
        change (∀ x ∈ J.1, linearPart x.1 v = v) ↔ (∀ g ∈ R, g.1 v = v)
        constructor
        · intro hv g hgR
          have hg' : g.1 ∈ Subgroup.map linearPart (J.1.map Γ.subtype) := by
            rw [J.2.2]; exact ⟨g, hgR, rfl⟩
          rcases hg' with ⟨_, ⟨x, hxJ, rfl⟩, hxlin⟩
          rw [← hxlin]; exact hv x hxJ
        · intro hv x hxJ
          have hx' : linearPart x.1 ∈ R.map (pointGroup Γ).subtype := by
            rw [← J.2.2]; exact ⟨x.1, ⟨x, hxJ, rfl⟩, rfl⟩
          rcases hx' with ⟨g, hgR, hgeq⟩
          rw [← hgeq]; exact hv g hgR
      rw [fixDim, hdir]
    have hbd := normalizer_weight_bound_of_IHW hΓ hIHW J.1 J.2.1 (hdim_eq ▸ hRdim R hR)
    rw [hdim_eq] at hbd
    let Sset : Set (MaxFiniteClasses Γ) :=
      {c | ∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F),
        Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = c ∧ J.1 ≤ F ∧ ∀ f ∈ F, ∀ j ∈ J.1, f * j * f⁻¹ ∈ J.1}
    have hsum_eq : ∑ c ∈ bucket R q, (2 : ℕ) ^ classDim c = ∑ᶠ c : Sset, (2 : ℕ) ^ classDim c.1 := by
      let _ : Fintype Sset := Fintype.ofFinite _
      rw [finsum_eq_sum_of_fintype]
      have hcoe : (bucket R q : Set (MaxFiniteClasses Γ)) = Sset := by
        ext c; dsimp only [bucket, Sset, J]; simp
      rw [← Finset.sum_coe_sort (bucket R q)]
      let e : ↥(bucket R q) ≃ ↥Sset :=
        { toFun := fun c => ⟨c.1, (Set.ext_iff.mp hcoe c.1).mp (Finset.mem_coe.mpr c.2)⟩
          invFun := fun c => ⟨c.1, Finset.mem_coe.mp ((Set.ext_iff.mp hcoe c.1).mpr c.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum_eq]
    exact hbd
  -- Coverage: every c ∈ univ \ Sneg belongs to some bucket R q!
  have hcov_all : ∀ c : MaxFiniteClasses Γ, c ∉ Sneg →
      ∃ R ∈ ℛ, ∃ q : liftClasses Γ R, c ∈ bucket R q := by
    intro c hcnot
    induction c using Quotient.inductionOn' with
    | h Fp =>
      rcases hcover Fp.1 Fp.2 with hneg | ⟨J, R, hR, hJle, hJnorm, g, ⟨γg, hγgΓ, hγgeq⟩, hJmap⟩
      · exfalso; apply hcnot
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fp.1, Fp.2, rfl, hneg⟩
      · -- Conjugate (F, J) by γg⁻¹ to land ρ(J') = R!
        let γ : Γ := ⟨γg, hγgΓ⟩
        let J' : Subgroup Γ := J.map (MulAut.conj γ⁻¹).toMonoidHom
        let F' : Subgroup Γ := Fp.1.map (MulAut.conj γ⁻¹).toMonoidHom
        have hJ'fin : (J' : Set Γ).Finite := (Fp.2.1.subset hJle).image _
        have hJ'map : Subgroup.map linearPart (J'.map Γ.subtype) = R.map (pointGroup Γ).subtype := by
          ext h
          simp only [J', Subgroup.mem_map, MulAut.conj_apply, MulEquiv.coe_toMonoidHom, inv_inv]
          constructor
          · rintro ⟨_, ⟨_, ⟨j, hjJ, rfl⟩, rfl⟩, rfl⟩
            have hj_in : linearPart j.1 ∈ (R.map (pointGroup Γ).subtype).map (MulAut.conj g).toMonoidHom := by
              rw [← hJmap]; exact ⟨j.1, ⟨j, hjJ, rfl⟩, rfl⟩
            rcases hj_in with ⟨r, hrR, hreq⟩
            change linearPart (γ⁻¹ * j * γ).1 ∈ R.map (pointGroup Γ).subtype
            have hlin : linearPart (γ⁻¹ * j * γ).1 = g⁻¹ * linearPart j.1 * g := by
              simp [γ, map_mul, map_inv, hγgeq]
            rw [hlin, ← hreq]
            have hsimp : g⁻¹ * ((MulEquiv.toMonoidHom (MulAut.conj g)) r) * g = r := by
              simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group
            rwa [hsimp]
          · intro hrR
            have hgr : g * h * g⁻¹ ∈ Subgroup.map linearPart (J.map Γ.subtype) := by
              rw [hJmap]; exact ⟨h, hrR, by simp [MulAut.conj_apply]⟩
            rcases hgr with ⟨_, ⟨j, hjJ, rfl⟩, hjlin⟩
            change linearPart j.1 = g * h * g⁻¹ at hjlin
            refine ⟨(γ⁻¹ * j * γ).1, ⟨γ⁻¹ * j * γ, ⟨j, hjJ, rfl⟩, rfl⟩, ?_⟩
            have hlin : linearPart (γ⁻¹ * j * γ).1 = g⁻¹ * linearPart j.1 * g := by
              simp [γ, map_mul, map_inv, hγgeq]
            rw [hlin, hjlin]; group
        let Jlift : finiteLifts Γ R := ⟨J', hJ'fin, hJ'map⟩
        let q : liftClasses Γ R := Quotient.mk (liftConjSetoid Γ R) Jlift
        -- Also Quotient.out q is conjugate to Jlift by some δ ∈ Γ!
        have hrel : liftConjSetoid Γ R Jlift (Quotient.out q) := Quotient.exact (Quotient.out_eq q).symm
        rcases hrel with ⟨δ, _, hδJ⟩
        let F'' : Subgroup Γ := F'.map (MulAut.conj δ).toMonoidHom
        have hF''conj : IsConjSubgroup Fp.1 F'' := by
          refine ⟨δ * γ⁻¹, fun x => ?_⟩
          simp only [F'', F', Subgroup.mem_map, MulAut.conj_apply, MulEquiv.coe_toMonoidHom, inv_inv]
          constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
            have heq : (δ * γ⁻¹)⁻¹ * (δ * (γ⁻¹ * y * γ) * δ⁻¹) * (δ * γ⁻¹) = y := by group
            rwa [heq]
          · intro hx
            refine ⟨γ⁻¹ * ((δ * γ⁻¹)⁻¹ * x * (δ * γ⁻¹)) * γ,
              ⟨(δ * γ⁻¹)⁻¹ * x * (δ * γ⁻¹), hx, rfl⟩, by group⟩
        have hF''max : IsMaximalFinite Γ F'' := by
          rcases hF''conj with ⟨u, hu⟩
          refine ⟨(Fp.2.1.image (fun y => u * y * u⁻¹)).subset (fun x hx => ⟨u⁻¹ * x * u, (hu x).mp hx, by group⟩),
            fun H hH hle => ?_⟩
          let H0 : Subgroup Γ := H.map (MulAut.conj u⁻¹).toMonoidHom
          have hF_le_H0 : Fp.1 ≤ H0 := fun x hx =>
            ⟨u * x * u⁻¹, hle ((hu (u * x * u⁻¹)).mpr (by simpa [mul_assoc] using hx)),
              by simp [mul_assoc]⟩
          have hH0_eq := Fp.2.2 H0 (hH.image _) hF_le_H0
          apply le_antisymm _ hle
          intro x hx
          have hmem : u⁻¹ * x * u ∈ Fp.1 := hH0_eq ▸ ⟨x, hx, by simp⟩
          exact (hu x).mpr hmem
        have hJout_le : (Quotient.out q).1 ≤ F'' := by
          intro x hx
          have hx' : δ⁻¹ * x * δ ∈ J' := (hδJ x).mp hx
          rcases hx' with ⟨j, hjJ, hjeq⟩
          refine ⟨δ⁻¹ * x * δ, ⟨j, hJle hjJ, hjeq⟩, by simp [mul_assoc]⟩
        have hJout_norm : ∀ f ∈ F'', ∀ j ∈ (Quotient.out q).1, f * j * f⁻¹ ∈ (Quotient.out q).1 := by
          intro f hf j hj
          rcases hf with ⟨_, ⟨f0, hf0, rfl⟩, rfl⟩
          have hj' : δ⁻¹ * j * δ ∈ J' := (hδJ j).mp hj
          rcases hj' with ⟨j0, hj0, hj0eq⟩
          rw [hδJ]
          have hmul : δ⁻¹ * ((MulAut.conj δ (MulAut.conj γ⁻¹ f0)) * j * (MulAut.conj δ (MulAut.conj γ⁻¹ f0))⁻¹) * δ =
              γ⁻¹ * (f0 * j0 * f0⁻¹) * γ := by
            simp only [MulAut.conj_apply, MulEquiv.coe_toMonoidHom, inv_inv] at hj0eq ⊢
            have hj_eq : j = δ * (γ⁻¹ * j0 * γ) * δ⁻¹ := by
              have := congrArg (fun z => δ * z * δ⁻¹) hj0eq
              simpa [mul_assoc] using this.symm
            rw [hj_eq]; group
          change δ⁻¹ * ((MulAut.conj δ (MulAut.conj γ⁻¹ f0)) * j *
            (MulAut.conj δ (MulAut.conj γ⁻¹ f0))⁻¹) * δ ∈ J'
          rw [hmul]
          exact ⟨f0 * j0 * f0⁻¹, hJnorm f0 hf0 j0 hj0, rfl⟩
        refine ⟨R, hR, q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, F'', hF''max,
          Quotient.sound (isConjSubgroup_symm hF''conj), hJout_le, hJout_norm⟩⟩
  -- Budget inequality assembly
  have hBudget : W Γ ≤ negFixOrbitCount Γ +
      ∑ R ∈ ℛ, Nat.card (liftClasses Γ R) * 2 ^ Module.finrank ℝ (pointFixSubspace R) := by
    rw [W, finsum_eq_sum_of_fintype]
    have hsplit : ∑ c : MaxFiniteClasses Γ, (2 : ℕ) ^ classDim c =
        (∑ c ∈ Sneg, (2 : ℕ) ^ classDim c) + (∑ c ∈ Finset.univ \ Sneg, (2 : ℕ) ^ classDim c) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1
      ext c; by_cases h : c ∈ Sneg <;> simp [h]
    rw [hsplit]
    apply Nat.add_le_add hSneg_le
    -- Cover univ \ Sneg by the union over R ∈ ℛ and q : liftClasses Γ R of bucket R q!
    have hrem_le : ∑ c ∈ Finset.univ \ Sneg, (2 : ℕ) ^ classDim c ≤
        ∑ R ∈ ℛ, (if hR : R ∈ ℛ then
          let _ : Fintype (liftClasses Γ R) := @Fintype.ofFinite (liftClasses Γ R) (hFinL R hR)
          ∑ q : liftClasses Γ R, ∑ c ∈ bucket R q, (2 : ℕ) ^ classDim c
        else 0) := by
      -- Each c ∈ univ \ Sneg appears in at least one bucket R q, so the sum over buckets is ≥ sum over univ \ Sneg!
      have hterm : ∀ c ∈ Finset.univ \ Sneg,
          (2 : ℕ) ^ classDim c ≤ ∑ R ∈ ℛ, (if hR : R ∈ ℛ then
            let _ : Fintype (liftClasses Γ R) := @Fintype.ofFinite (liftClasses Γ R) (hFinL R hR)
            ∑ q : liftClasses Γ R, (if c ∈ bucket R q then (2 : ℕ) ^ classDim c else 0)
          else 0) := by
        intro c hc
        rcases hcov_all c (Finset.mem_sdiff.mp hc).2 with ⟨R₀, hR₀, q₀, hcb⟩
        let _ : Fintype (liftClasses Γ R₀) := @Fintype.ofFinite (liftClasses Γ R₀) (hFinL R₀ hR₀)
        have h1 : (2 : ℕ) ^ classDim c ≤
            ∑ q : liftClasses Γ R₀, (if c ∈ bucket R₀ q then (2 : ℕ) ^ classDim c else 0) := by
          calc (2 : ℕ) ^ classDim c
              = (if c ∈ bucket R₀ q₀ then (2 : ℕ) ^ classDim c else 0) := by simp [hcb]
            _ ≤ _ := Finset.single_le_sum (f := fun q => if c ∈ bucket R₀ q then (2 : ℕ) ^ classDim c else 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ q₀)
        calc (2 : ℕ) ^ classDim c
            ≤ ∑ q : liftClasses Γ R₀, (if c ∈ bucket R₀ q then (2 : ℕ) ^ classDim c else 0) := h1
          _ = (if hR : R₀ ∈ ℛ then
                let _ : Fintype (liftClasses Γ R₀) := @Fintype.ofFinite (liftClasses Γ R₀) (hFinL R₀ hR)
                ∑ q : liftClasses Γ R₀, (if c ∈ bucket R₀ q then (2 : ℕ) ^ classDim c else 0)
              else 0) := by simp [hR₀]
          _ ≤ _ := Finset.single_le_sum (f := fun R => if hR : R ∈ ℛ then
                let _ : Fintype (liftClasses Γ R) := @Fintype.ofFinite (liftClasses Γ R) (hFinL R hR)
                ∑ q : liftClasses Γ R, (if c ∈ bucket R q then (2 : ℕ) ^ classDim c else 0)
              else 0) (fun _ _ => Nat.zero_le _) hR₀
      calc ∑ c ∈ Finset.univ \ Sneg, (2 : ℕ) ^ classDim c
          ≤ ∑ c ∈ Finset.univ \ Sneg, ∑ R ∈ ℛ, (if hR : R ∈ ℛ then
              let _ : Fintype (liftClasses Γ R) := @Fintype.ofFinite (liftClasses Γ R) (hFinL R hR)
              ∑ q : liftClasses Γ R, (if c ∈ bucket R q then (2 : ℕ) ^ classDim c else 0)
            else 0) := Finset.sum_le_sum hterm
        _ = ∑ R ∈ ℛ, ∑ c ∈ Finset.univ \ Sneg, (if hR : R ∈ ℛ then
              let _ : Fintype (liftClasses Γ R) := @Fintype.ofFinite (liftClasses Γ R) (hFinL R hR)
              ∑ q : liftClasses Γ R, (if c ∈ bucket R q then (2 : ℕ) ^ classDim c else 0)
            else 0) := Finset.sum_comm
        _ ≤ ∑ R ∈ ℛ, (if hR : R ∈ ℛ then
              let _ : Fintype (liftClasses Γ R) := @Fintype.ofFinite (liftClasses Γ R) (hFinL R hR)
              ∑ q : liftClasses Γ R, ∑ c ∈ bucket R q, (2 : ℕ) ^ classDim c
            else 0) := by
          apply Finset.sum_le_sum
          intro R hR
          simp only [hR, ↓reduceDIte]
          let _ : Fintype (liftClasses Γ R) := @Fintype.ofFinite (liftClasses Γ R) (hFinL R hR)
          rw [Finset.sum_comm]
          apply Finset.sum_le_sum
          intro q _
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => (Finset.mem_filter.mp hc).2)
            (fun _ _ _ => Nat.zero_le _)
    refine hrem_le.trans ?_
    apply Finset.sum_le_sum
    intro R hR
    simp only [hR, ↓reduceDIte]
    let _ : Fintype (liftClasses Γ R) := @Fintype.ofFinite (liftClasses Γ R) (hFinL R hR)
    calc ∑ q : liftClasses Γ R, ∑ c ∈ bucket R q, (2 : ℕ) ^ classDim c
        ≤ ∑ _q : liftClasses Γ R, 2 ^ Module.finrank ℝ (pointFixSubspace R) :=
          Finset.sum_le_sum (fun q _ => hbucket_le R hR q)
      _ = Fintype.card (liftClasses Γ R) * 2 ^ Module.finrank ℝ (pointFixSubspace R) := by simp
      _ = Nat.card (liftClasses Γ R) * 2 ^ Module.finrank ℝ (pointFixSubspace R) := by
          rw [Nat.card_eq_fintype_card]
  exact ⟨hFinM, hFinL, hBudget, hH1, fun p hp g hord => liftClasses_prime_cyclic_bound Γ hΓ p hp g hord⟩

end LebedevaOrbifolds.Proofs
