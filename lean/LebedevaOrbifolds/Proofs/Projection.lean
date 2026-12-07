module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Basic
public import LebedevaOrbifolds.Defs.TorusAndDescent
public import LebedevaOrbifolds.Proofs.LaneBHelpers
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# Proof of the Universal `d`-Dimensional Projection and Bieberbach Obstruction (Theorem 2.12, C26)

This module proves `C26` (`thm_2_12_projection_of`), hypothesis-parametrized on
the `(n - d)`-dimensional 0-dimensional bound `N Δ ≤ 2 ^ (n - d)` (from Lemma/Theorem 2.3).
-/

namespace LebedevaOrbifolds.Proofs

open LebedevaOrbifolds
open LebedevaOrbifolds.Proofs.LaneB

/-! ### 1. Rational Subspace Real-Span Dimension & Full-Rank Lattice Intersection -/

/-- If `Wℚ ≤ rationalSpace Γ` for a cocompact crystallographic group `Γ`, then
`dim_ℝ (span_ℝ Wℚ) = dim_ℚ Wℚ`, and `transLattice Γ ∩ span_ℝ Wℚ` contains an `ℝ`-basis
of `span_ℝ Wℚ`. -/
theorem finrank_and_lattice_basis_of_le_rationalSpace {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hΓ : IsCocompactCryst Γ) (Wℚ : Submodule ℚ (Euc n)) (hW : Wℚ ≤ rationalSpace Γ) :
    let W : Submodule ℝ (Euc n) := Submodule.span ℝ (Wℚ : Set (Euc n))
    let d := Module.finrank ℚ Wℚ
    Module.finrank ℝ W = d ∧
    ∃ bW : Module.Basis (Fin d) ℝ W, ∀ i : Fin d, (bW i : Euc n) ∈ transLattice Γ := by
  intro W d
  have hfinV := rationalSpace_finite_and_finrank hΓ
  have : Module.Finite ℚ (rationalSpace Γ) := hfinV.1
  -- Wℚ is finite-dimensional over ℚ since it embeds into rationalSpace Γ
  let Wsub : Submodule ℚ (rationalSpace Γ) := Wℚ.comap (rationalSpace Γ).subtype
  have : Module.Finite ℚ Wsub := inferInstance
  let eW : Wℚ ≃ₗ[ℚ] Wsub :=
    { toFun := fun v => ⟨⟨v.1, hW v.2⟩, v.2⟩
      invFun := fun v => ⟨v.1.1, v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Module.Finite ℚ Wℚ := Module.Finite.equiv eW.symm
  rcases exists_latticeBasis_of_cocompact hΓ with ⟨bL, hbL⟩
  have hrat_coord : ∀ x ∈ rationalSpace Γ, ∀ j : Fin n, ∃ q : ℚ, bL.repr x j = (q : ℝ) := by
    intro x hx
    refine Submodule.span_induction
      (p := fun w _ => ∀ j : Fin n, ∃ q : ℚ, bL.repr w j = (q : ℝ))
      (fun w hw j => by rcases (hbL w).mp hw j with ⟨k, hk⟩; exact ⟨(k : ℚ), by simpa using hk⟩)
      (fun j => ⟨0, by simp⟩)
      (fun a b _ _ ha hb j => by
        rcases ha j with ⟨q₁, hq₁⟩; rcases hb j with ⟨q₂, hq₂⟩
        exact ⟨q₁ + q₂, by simp [map_add, hq₁, hq₂]⟩)
      (fun c a _ ha j => by
        rcases ha j with ⟨q, hq⟩
        exact ⟨c * q, by
          rw [← Rat.cast_smul_eq_qsmul ℝ c a, map_smul, Finsupp.coe_smul, Pi.smul_apply,
            smul_eq_mul, hq]; push_cast; ring⟩)
      hx
  let bK := Module.finBasis ℚ Wℚ
  -- Clear denominators of each basis vector bK i to land inside transLattice Γ!
  have hscale : ∀ i : Fin d, ∃ M : ℕ, 0 < M ∧ (M : ℝ) • (bK i).1 ∈ transLattice Γ := fun i => by
    choose q hq using hrat_coord (bK i).1 (hW (bK i).2)
    let M : ℕ := ∏ j : Fin n, (q j).den
    refine ⟨M, Finset.prod_pos (fun j _ => (q j).pos), ?_⟩
    rw [hbL]
    intro j
    rcases Finset.dvd_prod_of_mem (fun k => (q k).den) (Finset.mem_univ j) with ⟨t, ht⟩
    refine ⟨(t : ℤ) * (q j).num, ?_⟩
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hq j]
    have hden_ne : ((q j).den : ℝ) ≠ 0 := by exact_mod_cast (q j).pos.ne'
    have hqeq : (q j : ℝ) = ((q j).num : ℝ) / ((q j).den : ℝ) := by
      exact_mod_cast (Rat.num_div_den (q j)).symm
    rw [hqeq]; dsimp only [M]; rw [ht]; push_cast; field_simp [hden_ne]
  choose M hMpos hMlat using hscale
  let v : Fin d → W := fun i =>
    ⟨(M i : ℝ) • (bK i).1, Submodule.smul_mem W (M i : ℝ) (Submodule.subset_span (bK i).2)⟩
  -- Linear independence over ℝ via rational coordinate matrix
  have hliQ : LinearIndependent ℚ (fun i : Fin d => (M i : ℚ) • bK i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ i : Fin d, (c i * (M i : ℚ)) • bK i = 0 := by
      simpa only [smul_smul] using hc
    have h0 := Fintype.linearIndependent_iff.mp bK.linearIndependent _ hc'
    intro i
    exact (mul_eq_zero.mp (h0 i)).resolve_right (by exact_mod_cast (hMpos i).ne')
  have hliR : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro r hr
    choose A hA using fun (i : Fin d) => hrat_coord (v i).1 (Submodule.subset_span (hMlat i))
    have hA_inj : Function.Injective (Matrix.mulVec (Matrix.of (fun j i => A i j))) := by
      intro c₁ c₂ hceq
      have hdiff : Matrix.mulVec (Matrix.of (fun j i => A i j)) (c₁ - c₂) = 0 := by
        rw [Matrix.mulVec_sub, hceq, sub_self]
      have hsum0 : ∑ i : Fin d, (c₁ i - c₂ i) • ((M i : ℚ) • bK i) = 0 := by
        apply Subtype.ext
        apply bL.repr.injective
        ext j
        have hj := congrArg (fun f : Fin n → ℚ => f j) hdiff
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.zero_apply] at hj
        have hval : (∑ i : Fin d, (c₁ i - c₂ i) • ((M i : ℚ) • bK i) : Wℚ).1 =
            ∑ i : Fin d, ((c₁ i - c₂ i : ℚ) : ℝ) • (v i).1 := by
          simp only [Submodule.coe_sum, Submodule.coe_smul, v]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Rat.cast_smul_eq_qsmul ℝ (c₁ i - c₂ i), ← Rat.cast_smul_eq_qsmul ℝ (M i : ℚ),
            Rat.cast_natCast]
        rw [hval, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, ZeroMemClass.coe_zero, map_zero, Finsupp.zero_apply]
        have hrepr : (∑ i : Fin d, bL.repr (((c₁ i - c₂ i : ℚ) : ℝ) • (v i).1) j) =
            ((∑ i : Fin d, A i j * (c₁ i - c₂ i) : ℚ) : ℝ) := by
          push_cast
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hA i j]; ring
        rw [hrepr, hj]; simp
      have h0 := Fintype.linearIndependent_iff.mp hliQ (fun i => c₁ i - c₂ i) hsum0
      ext i; exact sub_eq_zero.mp (h0 i)
    let Mℚ : (Fin d → ℚ) →ₗ[ℚ] (Fin n → ℚ) := Matrix.mulVecLin (Matrix.of (fun j i => A i j))
    rcases Mℚ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA_inj) with ⟨Lℚ, hLℚ⟩
    let B := LinearMap.toMatrix' Lℚ
    have hBA : B * Matrix.of (fun j i => A i j) = 1 := by
      have h1 : LinearMap.toMatrix' (Lℚ.comp Mℚ) = 1 := by rw [hLℚ]; simp
      rw [LinearMap.toMatrix'_comp] at h1
      have hM : LinearMap.toMatrix' Mℚ = Matrix.of (fun j i => A i j) := by
        ext j i
        simp [Mℚ, LinearMap.toMatrix'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hM] at h1; exact h1
    have hMℝ_r : Matrix.mulVec (Matrix.of (fun j i => (A i j : ℝ))) r = 0 := by
      ext j
      have hj := congrArg (fun w : W => bL.repr w.1 j) hr
      have hval : (∑ i : Fin d, r i • v i : W).1 = ∑ i : Fin d, r i • (v i).1 := by simp
      rw [hval, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, ZeroMemClass.coe_zero,
        map_zero, Finsupp.zero_apply] at hj
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      have hsum : (∑ i : Fin d, (A i j : ℝ) * r i) =
          ∑ i : Fin d, (bL.repr (r i • (v i).1)) j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hA i j, mul_comm]
      rw [hsum, hj]
    have hB_cast : (B.map (algebraMap ℚ ℝ)) * Matrix.of (fun j i => (A i j : ℝ)) = 1 := by
      have h := congrArg (Matrix.map · (algebraMap ℚ ℝ)) hBA
      rw [Matrix.map_mul, Matrix.map_one (algebraMap ℚ ℝ) (map_zero _) (map_one _)] at h
      have hA_map : (Matrix.of (fun j i => A i j)).map (algebraMap ℚ ℝ) =
          Matrix.of (fun j i => (A i j : ℝ)) := by ext j i; rfl
      rwa [hA_map] at h
    have hr0 : r = 0 := by
      calc r = Matrix.mulVec 1 r := (Matrix.one_mulVec r).symm
        _ = Matrix.mulVec ((B.map (algebraMap ℚ ℝ)) * Matrix.of (fun j i => (A i j : ℝ))) r := by rw [hB_cast]
        _ = Matrix.mulVec (B.map (algebraMap ℚ ℝ)) (Matrix.mulVec (Matrix.of (fun j i => (A i j : ℝ))) r) := by
            rw [Matrix.mulVec_mulVec]
        _ = Matrix.mulVec (B.map (algebraMap ℚ ℝ)) 0 := by rw [hMℝ_r]
        _ = 0 := Matrix.mulVec_zero _
    intro i; exact congrArg (fun f => f i) hr0
  have hspanR : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hgen : ∀ (y : Euc n) (hy : y ∈ Wℚ), (⟨y, Submodule.subset_span hy⟩ : W) ∈ Submodule.span ℝ (Set.range v) := by
      intro y hy
      let yQ : Wℚ := ⟨y, hy⟩
      have hy_eq : (⟨y, Submodule.subset_span hy⟩ : W) =
          ∑ i : Fin d, ((bK.repr yQ i : ℝ) * (M i : ℝ)⁻¹) • v i := by
        apply Subtype.ext
        have h1 := congrArg Subtype.val (bK.sum_repr yQ)
        change yQ.1 = (∑ i : Fin d, ((bK.repr yQ i : ℝ) * (M i : ℝ)⁻¹) • v i : W).1
        rw [← h1]
        simp only [Submodule.coe_sum, Submodule.coe_smul, v]
        apply Finset.sum_congr rfl
        intro i _
        have hMne : (M i : ℝ) ≠ 0 := by exact_mod_cast (hMpos i).ne'
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hMne, mul_one, ← Rat.cast_smul_eq_qsmul ℝ]
      rw [hy_eq]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    refine Submodule.span_induction
      (p := fun z hz => (⟨z, hz⟩ : W) ∈ Submodule.span ℝ (Set.range v))
      (fun z hz => hgen z hz)
      (by exact Submodule.zero_mem _)
      (fun a b ha hb ha' hb' => by
        have : (⟨a + b, Submodule.add_mem W ha hb⟩ : W) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
        rw [this]; exact Submodule.add_mem _ ha' hb')
      (fun c a ha ha' => by
        have : (⟨c • a, Submodule.smul_mem W c ha⟩ : W) = c • ⟨a, ha⟩ := rfl
        rw [this]; exact Submodule.smul_mem _ c ha')
      hx
  let bW : Module.Basis (Fin d) ℝ W := Module.Basis.mk hliR hspanR.ge
  refine ⟨by rw [Module.finrank_eq_card_basis bW, Fintype.card_fin], bW, fun i => ?_⟩
  simp only [bW, Module.Basis.mk_apply]
  exact hMlat i

/-! ### 2. Orthogonal Projection Helpers -/

private theorem orthogonalProjection_add_orthogonal {n : ℕ} (U : Submodule ℝ (Euc n)) (x : Euc n) :
    (U.orthogonalProjectionOnto x : Euc n) + (Uᗮ.orthogonalProjectionOnto x : Euc n) = x := by
  rw [U.orthogonalProjectionOnto_orthogonal x]
  change (U.orthogonalProjectionOnto x : Euc n) + (x - (U.orthogonalProjectionOnto x : Euc n)) = x
  abel

private theorem orth_preserves_perp {n : ℕ} {U : Submodule ℝ (Euc n)} {g : Orth n}
    (hg : ∀ v ∈ U, g v ∈ U) (w : Euc n) (hw : w ∈ Uᗮ) : g w ∈ Uᗮ := by
  rw [Submodule.mem_orthogonal] at hw ⊢
  intro u hu
  -- Since g maps U into U injectively, g⁻¹ maps U into U
  let e : U →ₗ[ℝ] U :=
    { toFun := fun v => ⟨g v.1, hg v.1 v.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add g _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul g _ _) }
  have hsurj : Function.Surjective e :=
    LinearMap.injective_iff_surjective.mp (fun x y h => Subtype.ext (g.injective (congrArg Subtype.val h)))
  rcases hsurj ⟨u, hu⟩ with ⟨u', hu'⟩
  have hu_eq : g u'.1 = u := congrArg Subtype.val hu'
  rw [← hu_eq, g.inner_map_map]
  exact hw u'.1 u'.2

private theorem orth_comm_perp_proj {n : ℕ} {U : Submodule ℝ (Euc n)} {g : Orth n}
    (hg : ∀ v ∈ U, g v ∈ U) (x : Euc n) :
    (Uᗮ.orthogonalProjectionOnto (g x) : Euc n) = g (Uᗮ.orthogonalProjectionOnto x : Euc n) := by
  have hdecomp := (orthogonalProjection_add_orthogonal U x).symm
  conv_lhs => rw [hdecomp, map_add, map_add]
  have hu0 : (Uᗮ.orthogonalProjectionOnto (g (U.orthogonalProjectionOnto x : Euc n)) : Euc n) = 0 := by
    have hmem : g (U.orthogonalProjectionOnto x : Euc n) ∈ U := hg _ (U.orthogonalProjectionOnto x).2
    have h0 : Uᗮ.orthogonalProjectionOnto (g (U.orthogonalProjectionOnto x : Euc n)) = 0 := by
      rw [Uᗮ.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact hmem
    rw [h0]; rfl
  have hw : (Uᗮ.orthogonalProjectionOnto (g (Uᗮ.orthogonalProjectionOnto x : Euc n)) : Euc n) =
      g (Uᗮ.orthogonalProjectionOnto x : Euc n) := by
    have hmem := orth_preserves_perp hg _ (Uᗮ.orthogonalProjectionOnto x).2
    exact congrArg Subtype.val (Uᗮ.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩)
  rw [Submodule.coe_add, hu0, zero_add, hw]

/-- Construction of the projected Euclidean isometry on `Euc (n - d)` for `γ ∈ ΓU`. -/
private noncomputable def projIsom {n d : ℕ} {U : Submodule ℝ (Euc n)}
    (ι : Uᗮ ≃ₗᵢ[ℝ] Euc (n - d)) (γ : EucIsom n)
    (hγU : ∀ v ∈ U, linearPart γ v ∈ U) : EucIsom (n - d) :=
  let gPerp : Uᗮ ≃ₗᵢ[ℝ] Uᗮ :=
    { toFun := fun w => ⟨linearPart γ w.1, orth_preserves_perp hγU w.1 w.2⟩
      invFun := fun w => ⟨(linearPart γ)⁻¹ w.1, orth_preserves_perp (fun v hv => by
        let e : U →ₗ[ℝ] U :=
          { toFun := fun u => ⟨linearPart γ u.1, hγU u.1 u.2⟩
            map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
        have hsurj : Function.Surjective e :=
          LinearMap.injective_iff_surjective.mp (fun x y h =>
            Subtype.ext ((linearPart γ).injective (congrArg Subtype.val h)))
        rcases hsurj ⟨v, hv⟩ with ⟨u, hu⟩
        have hueq : linearPart γ u.1 = v := congrArg Subtype.val hu
        have : (linearPart γ)⁻¹ v = u.1 := by rw [← hueq]; exact (linearPart γ).symm_apply_apply u.1
        rw [this]; exact u.2) w.1 w.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      left_inv := fun w => Subtype.ext ((linearPart γ).symm_apply_apply w.1)
      right_inv := fun w => Subtype.ext ((linearPart γ).apply_symm_apply w.1)
      norm_map' := fun w => (linearPart γ).norm_map w.1 }
  transIsom (ι (Uᗮ.orthogonalProjectionOnto (γ 0))) * (ι.symm.trans (gPerp.trans ι)).toIsometryEquiv

private theorem projIsom_equivariant {n d : ℕ} {U : Submodule ℝ (Euc n)}
    (ι : Uᗮ ≃ₗᵢ[ℝ] Euc (n - d)) (γ : EucIsom n)
    (hγU : ∀ v ∈ U, linearPart γ v ∈ U) (x : Euc n) :
    projIsom ι γ hγU (ι (Uᗮ.orthogonalProjectionOnto x)) =
      ι (Uᗮ.orthogonalProjectionOnto (γ x)) := by
  simp only [projIsom, IsometryEquiv.mul_apply, transIsom_apply,
    LinearIsometryEquiv.coe_toIsometryEquiv, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]
  rw [← map_add]
  congr 1
  apply Subtype.ext
  rw [isom_apply_eq γ x, map_add, Submodule.coe_add, Submodule.coe_add]
  congr 1
  exact (orth_comm_perp_proj hγU x).symm

private theorem linearPart_projIsom_apply {n d : ℕ} {U : Submodule ℝ (Euc n)}
    (ι : Uᗮ ≃ₗᵢ[ℝ] Euc (n - d)) (γ : EucIsom n)
    (hγU : ∀ v ∈ U, linearPart γ v ∈ U) (y : Euc (n - d)) :
    linearPart (projIsom ι γ hγU) y =
      ι ⟨linearPart γ (ι.symm y).1, orth_preserves_perp hγU _ (ι.symm y).2⟩ := by
  have h0 : projIsom ι γ hγU 0 = ι (Uᗮ.orthogonalProjectionOnto (γ 0)) := by
    have h := projIsom_equivariant ι γ hγU 0
    simpa using h
  have h1 := projIsom_equivariant ι γ hγU (ι.symm y).1
  have hproj : Uᗮ.orthogonalProjectionOnto (ι.symm y).1 = ι.symm y :=
    Uᗮ.orthogonalProjectionOnto_mem_subspace_eq_self (ι.symm y)
  rw [hproj, ι.apply_symm_apply] at h1
  have hlin := isom_apply_eq (projIsom ι γ hγU) y
  rw [h0] at hlin
  have hsub : linearPart (projIsom ι γ hγU) y = projIsom ι γ hγU y - ι (Uᗮ.orthogonalProjectionOnto (γ 0)) := by
    rw [hlin]; abel
  rw [hsub, h1, ← map_sub]
  congr 1
  apply Subtype.ext
  rw [Submodule.coe_sub, isom_apply_eq γ (ι.symm y).1, map_add, Submodule.coe_add,
    orth_comm_perp_proj hγU (ι.symm y).1, hproj]
  abel

/-! ### 3. Discreteness & Cocompactness of the Projected Group `ΓbarU` -/

private theorem projRaw_cocompact {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hΓ : IsCocompactCryst Γ) (Uℚ : Submodule ℚ (Euc n)) (hUle : Uℚ ≤ rationalSpace Γ)
    (ι : (Submodule.span ℝ (Uℚ : Set (Euc n)))ᗮ ≃ₗᵢ[ℝ] Euc (n - Module.finrank ℚ Uℚ))
    (projRaw : ↥(Γ ⊓ Subgroup.comap linearPart (stabSubgroupU Γ (Submodule.span ℝ (Uℚ : Set (Euc n))))) →*
      EucIsom (n - Module.finrank ℚ Uℚ))
    (hproj_eq : ∀ (γ : ↥(Γ ⊓ Subgroup.comap linearPart (stabSubgroupU Γ (Submodule.span ℝ (Uℚ : Set (Euc n))))))
      (x : Euc n),
      projRaw γ (ι ((Submodule.span ℝ (Uℚ : Set (Euc n)))ᗮ.orthogonalProjectionOnto x)) =
        ι ((Submodule.span ℝ (Uℚ : Set (Euc n)))ᗮ.orthogonalProjectionOnto (γ.1 x))) :
    IsCocompactCryst projRaw.range := by
  classical
  let d := Module.finrank ℚ Uℚ
  let U : Submodule ℝ (Euc n) := Submodule.span ℝ (Uℚ : Set (Euc n))
  let GU : Subgroup (Orth n) := stabSubgroupU Γ U
  let ΓU : Subgroup (EucIsom n) := Γ ⊓ Subgroup.comap linearPart GU
  rcases finrank_and_lattice_basis_of_le_rationalSpace hΓ Uℚ hUle with ⟨hdimU, bU, hbU_lat⟩
  -- 1. Discreteness via lattice parallelotope in U
  have hdisc : IsDiscreteIsomGroup projRaw.range := by
    intro R
    -- Bound norm of parallelotope in U for basis bU
    let C : ℝ := ∑ i : Fin d, ‖(bU i : Euc n)‖
    have hC_nonneg : 0 ≤ C := Finset.sum_nonneg (fun i _ => norm_nonneg _)
    let S : Set Γ := {γ : Γ | ‖γ.1 0‖ ≤ |R| + C}
    have hSfin : S.Finite := hΓ.1 (|R| + C)
    -- Map S into projRaw.range directly
    have hcov : ∀ δ : projRaw.range, ‖δ.1 0‖ ≤ R → ∃ γ ∈ S,
        ∃ h : γ.1 ∈ ΓU, projRaw ⟨γ.1, h⟩ = δ.1 := by
      intro δ hδR
      rcases δ.2 with ⟨γ, hγeq⟩
      let u₀ : U := U.orthogonalProjectionOnto (γ.1 0)
      let ℓ : Euc n := -∑ i : Fin d, (⌊bU.repr u₀ i⌋ : ℝ) • (bU i : Euc n)
      have hℓ_lat : ℓ ∈ transLattice Γ := by
        apply (transLattice Γ).neg_mem
        apply AddSubgroup.sum_mem
        intro i _
        rw [Int.cast_smul_eq_zsmul ℝ]
        exact (transLattice Γ).zsmul_mem (hbU_lat i) _
      have hℓ_U : ℓ ∈ U := by
        apply U.neg_mem
        exact U.sum_mem (fun i _ => U.smul_mem _ (bU i).2)
      let γ' : ΓU := ⟨transIsom ℓ * γ.1, Γ.mul_mem hℓ_lat γ.2.1, by
        change linearPart (transIsom ℓ * γ.1) ∈ GU
        rw [map_mul, linearPart_transIsom, one_mul]
        exact γ.2.2⟩
      have hproj_same : projRaw γ' = δ.1 := by
        rw [← hγeq]
        apply IsometryEquiv.ext
        intro y
        have hy : ι (Uᗮ.orthogonalProjectionOnto (ι.symm y).1) = y := by
          rw [Uᗮ.orthogonalProjectionOnto_mem_subspace_eq_self (ι.symm y), ι.apply_symm_apply]
        rw [← hy, hproj_eq γ', hproj_eq γ]
        congr 1
        change Uᗮ.orthogonalProjectionOnto (γ.1 (ι.symm y).1 + ℓ) = _
        rw [map_add]
        have hℓ0 : Uᗮ.orthogonalProjectionOnto ℓ = 0 := by
          rw [Uᗮ.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
          exact hℓ_U
        rw [hℓ0, add_zero]
      have hU_norm : ‖U.orthogonalProjectionOnto (γ'.1 0)‖ ≤ C := by
        have hU_eq : U.orthogonalProjectionOnto (γ'.1 0) =
            ∑ i : Fin d, (bU.repr u₀ i - (⌊bU.repr u₀ i⌋ : ℝ)) • bU i := by
          apply Subtype.ext
          change (U.orthogonalProjectionOnto (γ.1 0 + ℓ) : Euc n) = _
          rw [map_add, Submodule.coe_add]
          have hℓself : (U.orthogonalProjectionOnto ℓ : Euc n) = ℓ :=
            congrArg Subtype.val (U.orthogonalProjectionOnto_mem_subspace_eq_self ⟨ℓ, hℓ_U⟩)
          rw [hℓself]
          have hu₀_eq : (u₀ : Euc n) = ∑ i : Fin d, bU.repr u₀ i • (bU i : Euc n) := by
            have h1 := congrArg Subtype.val (bU.sum_repr u₀)
            rw [← h1, Submodule.coe_sum]
            apply Finset.sum_congr rfl
            intro i _; rfl
          have hrhs : (∑ i : Fin d, (bU.repr u₀ i - (⌊bU.repr u₀ i⌋ : ℝ)) • bU i : U).1 =
              (∑ i : Fin d, bU.repr u₀ i • (bU i : Euc n)) + ℓ := by
            rw [Submodule.coe_sum]
            have hterm : ∀ i : Fin d,
                (((bU.repr u₀ i - (⌊bU.repr u₀ i⌋ : ℝ)) • bU i : U) : Euc n) =
                  bU.repr u₀ i • (bU i : Euc n) - (⌊bU.repr u₀ i⌋ : ℝ) • (bU i : Euc n) := fun i => by
              change (bU.repr u₀ i - (⌊bU.repr u₀ i⌋ : ℝ)) • (bU i : Euc n) = _
              exact sub_smul _ _ _
            simp_rw [hterm, Finset.sum_sub_distrib, ℓ]
            abel
          change (u₀ : Euc n) + ℓ = _
          rw [hrhs, hu₀_eq]
        rw [hU_eq]
        calc ‖∑ i : Fin d, (bU.repr u₀ i - (⌊bU.repr u₀ i⌋ : ℝ)) • bU i‖
            ≤ ∑ i : Fin d, ‖(bU.repr u₀ i - (⌊bU.repr u₀ i⌋ : ℝ)) • bU i‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin d, ‖(bU i : Euc n)‖ := by
              apply Finset.sum_le_sum
              intro i _
              rw [norm_smul, Real.norm_eq_abs]
              have h1 : 0 ≤ bU.repr u₀ i - (⌊bU.repr u₀ i⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le _)
              have h2 : bU.repr u₀ i - (⌊bU.repr u₀ i⌋ : ℝ) ≤ 1 := by
                have := Int.lt_floor_add_one (bU.repr u₀ i); linarith
              have habs : |bU.repr u₀ i - (⌊bU.repr u₀ i⌋ : ℝ)| ≤ 1 := by
                rw [abs_of_nonneg h1]; exact h2
              calc |bU.repr u₀ i - (⌊bU.repr u₀ i⌋ : ℝ)| * ‖bU i‖
                  ≤ 1 * ‖bU i‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg _)
                _ = ‖(bU i : Euc n)‖ := by rw [one_mul]; rfl
      have hperp_norm : ‖Uᗮ.orthogonalProjectionOnto (γ'.1 0)‖ ≤ |R| := by
        have h0 : ι (Uᗮ.orthogonalProjectionOnto (γ'.1 0)) = δ.1 0 := by
          rw [← hproj_same]
          simpa using (hproj_eq γ' 0).symm
        have hn : ‖Uᗮ.orthogonalProjectionOnto (γ'.1 0)‖ = ‖δ.1 0‖ := by
          rw [← ι.norm_map, h0]
        rw [hn]
        exact hδR.trans (le_abs_self R)
      have hnorm_tot : ‖γ'.1 0‖ ≤ |R| + C := by
        rw [← orthogonalProjection_add_orthogonal U (γ'.1 0)]
        calc ‖(U.orthogonalProjectionOnto (γ'.1 0) : Euc n) + (Uᗮ.orthogonalProjectionOnto (γ'.1 0) : Euc n)‖
            ≤ ‖(U.orthogonalProjectionOnto (γ'.1 0) : Euc n)‖ + ‖(Uᗮ.orthogonalProjectionOnto (γ'.1 0) : Euc n)‖ :=
              norm_add_le _ _
          _ ≤ C + |R| := add_le_add hU_norm hperp_norm
          _ = |R| + C := add_comm _ _
      exact ⟨⟨γ'.1, γ'.2.1⟩, hnorm_tot, γ'.2, hproj_same⟩
    have hfin_img : (Set.range (fun γ : S => if h : γ.1.1 ∈ ΓU then some (⟨projRaw ⟨γ.1.1, h⟩, ⟨⟨γ.1.1, h⟩, rfl⟩⟩ : projRaw.range) else none)).Finite := by
      have : Finite S := hSfin.to_subtype
      exact Set.finite_range _
    refine Set.Finite.of_finite_image (f := some) ?_ (fun _ _ _ _ h => Option.some.inj h)
    refine hfin_img.subset ?_
    rintro _ ⟨δ, hδR, rfl⟩
    rcases hcov δ hδR with ⟨γ, hγS, hγU, hγeq⟩
    refine ⟨⟨γ, hγS⟩, ?_⟩
    simp only [hγU, ↓reduceDIte]
    congr 1
    exact Subtype.ext hγeq
  -- 2. Full-rank translation lattice
  have hspan : Submodule.span ℝ (transLattice projRaw.range : Set (Euc (n - d))) = ⊤ := by
    rw [eq_top_iff]
    rintro y _
    have hmem : (ι.symm y).1 ∈ Submodule.span ℝ (transLattice Γ : Set (Euc n)) := by
      rw [hΓ.2.1]; exact Submodule.mem_top
    let fProj : Euc n →ₗ[ℝ] Euc (n - d) := ι.toLinearMap.comp Uᗮ.orthogonalProjectionOnto.toLinearMap
    have hfProj_lat : ∀ v ∈ transLattice Γ, fProj v ∈ transLattice projRaw.range := by
      intro v hv
      have hvU : transIsom v ∈ ΓU := ⟨hv, by
        change linearPart (transIsom v) ∈ GU
        rw [linearPart_transIsom]; exact GU.one_mem⟩
      have hproj_trans : projRaw ⟨transIsom v, hvU⟩ = transIsom (fProj v) := by
        apply IsometryEquiv.ext
        intro z
        have hz : ι (Uᗮ.orthogonalProjectionOnto (ι.symm z).1) = z := by
          rw [Uᗮ.orthogonalProjectionOnto_mem_subspace_eq_self (ι.symm z), ι.apply_symm_apply]
        rw [← hz, hproj_eq ⟨transIsom v, hvU⟩]
        rw [transIsom_apply, transIsom_apply, map_add, map_add, hz]; rfl
      show transIsom (fProj v) ∈ projRaw.range
      rw [← hproj_trans]
      exact ⟨⟨transIsom v, hvU⟩, rfl⟩
    have hy_eq : fProj (ι.symm y).1 = y := by
      change ι (Uᗮ.orthogonalProjectionOnto (ι.symm y).1) = y
      rw [Uᗮ.orthogonalProjectionOnto_mem_subspace_eq_self, ι.apply_symm_apply]
    rw [← hy_eq]
    refine Submodule.span_induction
      (p := fun w _ => fProj w ∈ Submodule.span ℝ (transLattice projRaw.range : Set (Euc (n - d))))
      (fun w hw => Submodule.subset_span (hfProj_lat w hw))
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha)
      hmem
  -- 3. Finite point group
  have hfinG : (pointGroup projRaw.range : Set (Orth (n - d))).Finite := by
    have : Finite (pointGroup Γ) := hΓ.2.2.to_subtype
    -- Map each g ∈ GU (a subset of pointGroup Γ) to its induced Orth (n - d)
    let toBar : (pointGroup Γ) → Orth (n - d) := fun g =>
      if h : ∀ v ∈ U, g.1 v ∈ U then
        linearPart (projIsom ι g.1.toIsometryEquiv (by
          intro v hv
          have hlin : linearPart g.1.toIsometryEquiv = g.1 := by
            ext w; simp [linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply]
          rw [hlin]; exact h v hv))
      else 1
    refine (Set.finite_range toBar).subset ?_
    rintro hbar ⟨_, ⟨γ, rfl⟩, rfl⟩
    refine ⟨⟨linearPart γ.1, ⟨γ.1, γ.2.1, rfl⟩⟩, ?_⟩
    have hγU : ∀ v ∈ U, linearPart γ.1 v ∈ U := γ.2.2.2
    have htoBar_eq : toBar ⟨linearPart γ.1, ⟨γ.1, γ.2.1, rfl⟩⟩ =
        linearPart (projIsom ι (linearPart γ.1).toIsometryEquiv (by
          intro v hv
          have hlin : linearPart (linearPart γ.1).toIsometryEquiv = linearPart γ.1 := by
            ext w; simp [linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply]
          rw [hlin]; exact hγU v hv)) := dite_eq_left hγU
    rw [htoBar_eq]
    apply LinearIsometryEquiv.ext
    intro y
    have hlin_id : linearPart (linearPart γ.1).toIsometryEquiv = linearPart γ.1 := by
      ext w; simp [linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply]
    rw [linearPart_projIsom_apply]
    have h0 := hproj_eq γ 0
    have h1 := hproj_eq γ (ι.symm y).1
    have hproj_y : Uᗮ.orthogonalProjectionOnto (ι.symm y).1 = ι.symm y :=
      Uᗮ.orthogonalProjectionOnto_mem_subspace_eq_self (ι.symm y)
    rw [hproj_y, ι.apply_symm_apply] at h1
    have h0' : projRaw γ 0 = ι (Uᗮ.orthogonalProjectionOnto (γ.1 0)) := by simpa using h0
    have hlin_raw : linearPart (projRaw γ) y = projRaw γ y - projRaw γ 0 := by
      rw [isom_apply_eq (projRaw γ) y]; abel
    rw [hlin_raw, h1, h0']
    rw [← map_sub ι]
    congr 1
    apply Subtype.ext
    have hstep1 : (linearPart (linearPart γ.1).toIsometryEquiv) (ι.symm y).1 = linearPart γ.1 (ι.symm y).1 :=
      congrArg (fun f : Orth n => f (ι.symm y).1) hlin_id
    change (linearPart (linearPart γ.1).toIsometryEquiv) (ι.symm y).1 =
      (Uᗮ.orthogonalProjectionOnto (γ.1 (ι.symm y).1) - Uᗮ.orthogonalProjectionOnto (γ.1 0) : Uᗮ).1
    rw [hstep1, Submodule.coe_sub, isom_apply_eq γ.1 (ι.symm y).1, map_add, Submodule.coe_add,
      orth_comm_perp_proj hγU (ι.symm y).1, hproj_y]
    abel
  exact ⟨hdisc, hspan, hfinG⟩



/-- Torsion-freeness helper for the Bieberbach quotient `ΔF` in Theorem 2.12(2):
if `ψ : C →* ΔF` is surjective with `F ≤ C` maximal finite in `Γ` and `ker ψ = F`,
then `ΔF` is torsion-free. -/
private theorem bieberbach_isTorsionFree {n d : ℕ} {Γ : Subgroup (EucIsom n)}
    {C : Subgroup Γ} {F : Subgroup Γ} (hF : IsMaximalFinite Γ F) (hF_le_C : F ≤ C)
    {ΔF : Subgroup (EucIsom d)} (ψ : C →* ΔF) (hsurj : Function.Surjective ψ)
    (hker : ∀ γ : C, γ ∈ ψ.ker ↔ γ.1 ∈ F) :
    IsTorsionFree ΔF := by
  intro δ hord
  rcases hsurj δ with ⟨γ, rfl⟩
  rcases isOfFinOrder_iff_pow_eq_one.mp hord with ⟨m, hmpos, hm1⟩
  have hγm : γ ^ m ∈ ψ.ker := by
    show ψ (γ ^ m) = 1
    rw [map_pow, hm1]
  have hγm_F : γ.1 ^ m ∈ F := by
    have h1 := (hker (γ ^ m)).mp hγm
    simpa using h1
  let Kset : Set Γ := {x | ∃ (r : Fin m) (f : Γ), f ∈ F ∧ x = γ.1 ^ r.1 * f}
  have hK_fin : Kset.Finite := by
    have : Finite F := hF.1.to_subtype
    have hfin : (Set.range (fun p : Fin m × F => γ.1 ^ p.1.1 * p.2.1)).Finite :=
      Set.finite_range _
    refine hfin.subset ?_
    rintro x ⟨r, f, hf, rfl⟩
    exact ⟨⟨r, ⟨f, hf⟩⟩, rfl⟩
  have hnormF : ∀ f ∈ F, γ.1⁻¹ * f * γ.1 ∈ F := by
    intro f hf
    let fC : C := ⟨f, hF_le_C hf⟩
    have hfk : fC ∈ ψ.ker := (hker fC).mpr hf
    have hconj_k : γ⁻¹ * fC * γ ∈ ψ.ker := by
      show ψ (γ⁻¹ * fC * γ) = 1
      rw [map_mul, map_mul, map_inv, hfk, mul_one, inv_mul_cancel]
    exact (hker (γ⁻¹ * fC * γ)).mp hconj_k
  let K : Subgroup Γ := Subgroup.closure ((F : Set Γ) ∪ {γ.1})
  have hpow_conj : ∀ (t : ℕ) (f : Γ), f ∈ F →
      ∃ f' ∈ F, f * γ.1 ^ t = γ.1 ^ t * f' := fun t => by
    induction t with
    | zero => intro f hf; exact ⟨f, hf, by simp⟩
    | succ t iht =>
      intro f hf
      rcases iht f hf with ⟨f₁, hf₁, h1⟩
      refine ⟨γ.1⁻¹ * f₁ * γ.1, hnormF f₁ hf₁, ?_⟩
      rw [pow_succ, ← mul_assoc, h1]; group
  have hmul_Kset : ∀ a ∈ Kset, ∀ b ∈ Kset, a * b ∈ Kset := by
    rintro _ ⟨r₁, f₁, hf₁, rfl⟩ _ ⟨r₂, f₂, hf₂, rfl⟩
    rcases hpow_conj r₂.1 f₁ hf₁ with ⟨f₁', hf₁', hcomm⟩
    have hsum : γ.1 ^ r₁.1 * f₁ * (γ.1 ^ r₂.1 * f₂) =
        γ.1 ^ (r₁.1 + r₂.1) * (f₁' * f₂) := by
      rw [pow_add, mul_assoc, ← mul_assoc f₁, hcomm]; group
    rw [hsum]
    let q := (r₁.1 + r₂.1) / m
    let rem := (r₁.1 + r₂.1) % m
    have hdiv : r₁.1 + r₂.1 = rem + m * q := by
      dsimp only [q, rem]; have := Nat.div_add_mod (r₁.1 + r₂.1) m; omega
    rw [hdiv, pow_add, pow_mul, mul_assoc]
    exact ⟨⟨rem, Nat.mod_lt _ hmpos⟩, (γ.1 ^ m) ^ q * (f₁' * f₂),
      F.mul_mem (F.pow_mem hγm_F q) (F.mul_mem hf₁' hf₂), rfl⟩
  have hinv_Kset : ∀ a ∈ Kset, a⁻¹ ∈ Kset := by
    rintro _ ⟨r, f, hf, rfl⟩
    have hinv_pow : (γ.1 ^ r.1)⁻¹ = γ.1 ^ (m - r.1) * (γ.1 ^ m)⁻¹ := by
      have hadd : γ.1 ^ (m - r.1) * γ.1 ^ r.1 = γ.1 ^ m := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt r.2)]
      rw [← hadd]; group
    rw [mul_inv_rev, hinv_pow]
    rcases hpow_conj (m - r.1) f⁻¹ (F.inv_mem hf) with ⟨f', hf', hcomm⟩
    have h1 : f⁻¹ * (γ.1 ^ (m - r.1) * (γ.1 ^ m)⁻¹) =
        γ.1 ^ (m - r.1) * (f' * (γ.1 ^ m)⁻¹) := by
      rw [← mul_assoc, hcomm, mul_assoc]
    rw [h1]
    by_cases hr0 : r.1 = 0
    · rw [hr0, Nat.sub_zero]
      exact ⟨⟨0, hmpos⟩, γ.1 ^ m * (f' * (γ.1 ^ m)⁻¹),
        F.mul_mem hγm_F (F.mul_mem hf' (F.inv_mem hγm_F)), by simp⟩
    · have hrlt : m - r.1 < m := by have := r.2; omega
      exact ⟨⟨m - r.1, hrlt⟩, f' * (γ.1 ^ m)⁻¹,
        F.mul_mem hf' (F.inv_mem hγm_F), rfl⟩
  have hK_le : (K : Set Γ) ⊆ Kset := by
    intro x hx
    refine Subgroup.closure_induction
      (p := fun z _ => z ∈ Kset)
      (fun z hz => by
        rcases hz with hzF | rfl
        · exact ⟨⟨0, hmpos⟩, z, hzF, by simp⟩
        · by_cases hm1' : m = 1
          · subst hm1'
            exact ⟨⟨0, by omega⟩, γ.1, by simpa using hγm_F, by simp⟩
          · exact ⟨⟨1, by omega⟩, 1, F.one_mem, by simp⟩)
      ⟨⟨0, hmpos⟩, 1, F.one_mem, by simp⟩
      (fun a b _ _ ha hb => hmul_Kset a ha b hb)
      (fun a _ ha => hinv_Kset a ha)
      hx
  have hK_finite : (K : Set Γ).Finite := hK_fin.subset hK_le
  have hF_le_K : F ≤ K := fun f hf => Subgroup.subset_closure (Or.inl hf)
  have hK_eq_F : K = F := hF.2 K hK_finite hF_le_K
  have hγ_mem_F : γ.1 ∈ F := hK_eq_F ▸ Subgroup.subset_closure (Or.inr rfl)
  exact (hker γ).mpr hγ_mem_F


/-- Cocompactness helper for `ΔF` in Theorem 2.12(2). -/
private theorem bieberbach_isCocompactCryst {n d : ℕ} {Γ : Subgroup (EucIsom n)}
    (hΓ : IsCocompactCryst Γ) {U : Submodule ℝ (Euc n)}
    (bU : Module.Basis (Fin d) ℝ U) (hbU_lat : ∀ i : Fin d, (bU i : Euc n) ∈ transLattice Γ)
    {m : ℕ} (ι : Uᗮ ≃ₗᵢ[ℝ] Euc m) (ιU : U ≃ₗᵢ[ℝ] Euc d)
    {ΓbarU : Subgroup (EucIsom m)}
    (projHom : ↥(Γ ⊓ Subgroup.comap linearPart (stabSubgroupU Γ U)) →* ΓbarU)
    (hproj_eq : ∀ (γ : ↥(Γ ⊓ Subgroup.comap linearPart (stabSubgroupU Γ U))) (x : Euc n),
      (projHom γ).1 (ι (Uᗮ.orthogonalProjectionOnto x)) = ι (Uᗮ.orthogonalProjectionOnto (γ.1 x)))
    (x₀ : Euc n)
    (Hbar : Subgroup ΓbarU)
    (hHbar_eq : Hbar = pointStab ΓbarU (ι (Uᗮ.orthogonalProjectionOnto x₀)))
    (resU : Subgroup.comap projHom Hbar →* EucIsom d)
    (hpresU : ∀ γ : Subgroup.comap projHom Hbar, γ.1.1 x₀ - x₀ ∈ U)
    (hres_apply : ∀ (γ : Subgroup.comap projHom Hbar) (u : U),
      resU γ (ιU u) = ιU ⟨γ.1.1 (x₀ + u.1) - x₀, by
        have h1 := isom_sub_eq_linearPart γ.1.1 (x₀ + u.1) x₀
        have hsub : x₀ + u.1 - x₀ = u.1 := by abel
        rw [hsub] at h1
        have h2 : γ.1.1 (x₀ + u.1) - x₀ = linearPart γ.1.1 u.1 + (γ.1.1 x₀ - x₀) := by
          rw [← h1]; abel
        rw [h2]; exact U.add_mem (γ.1.2.2.2 u.1 u.2) (hpresU γ)⟩) :
    IsCocompactCryst resU.range := by
  classical
  let GU := stabSubgroupU Γ U
  let ΓU := Γ ⊓ Subgroup.comap linearPart GU
  let ΔF := resU.range
  refine ⟨?_, ?_, ?_⟩
  · intro R
    let S : Set Γ := {γ : Γ | ‖γ.1 0‖ ≤ R + 2 * ‖x₀‖}
    have hSfin : S.Finite := hΓ.1 (R + 2 * ‖x₀‖)
    have hcov : ∀ δ : ΔF, ‖δ.1 0‖ ≤ R → ∃ γ ∈ S,
        ∃ (hU : γ.1 ∈ ΓU) (hH : projHom ⟨γ.1, hU⟩ ∈ Hbar),
          resU ⟨⟨γ.1, hU⟩, hH⟩ = δ.1 := by
      intro δ hδR
      rcases δ.2 with ⟨γ, hγeq⟩
      have h0 : resU γ 0 = ιU ⟨γ.1.1 x₀ - x₀, hpresU γ⟩ := by
        have h := hres_apply γ 0
        simpa using h
      have hnorm_x0 : ‖γ.1.1 x₀ - x₀‖ ≤ R := by
        have hn : ‖γ.1.1 x₀ - x₀‖ = ‖δ.1 0‖ := by
          rw [← hγeq, h0, ιU.norm_map]; rfl
        rw [hn]; exact hδR
      have hnorm_0 : ‖γ.1.1 0‖ ≤ R + 2 * ‖x₀‖ := by
        have hdist : ‖γ.1.1 0 - γ.1.1 x₀‖ = ‖x₀‖ := by
          rw [← dist_eq_norm, γ.1.1.dist_eq, dist_eq_norm, zero_sub, norm_neg]
        have htri1 := norm_add_le (γ.1.1 0 - γ.1.1 x₀ + (γ.1.1 x₀ - x₀)) x₀
        have htri2 := norm_add_le (γ.1.1 0 - γ.1.1 x₀) (γ.1.1 x₀ - x₀)
        have hsum : γ.1.1 0 = (γ.1.1 0 - γ.1.1 x₀ + (γ.1.1 x₀ - x₀)) + x₀ := by abel
        rw [hsum]
        linarith
      exact ⟨⟨γ.1.1, γ.1.2.1⟩, hnorm_0, γ.1.2, γ.2, hγeq⟩
    have hfin_img : (Set.range (fun γ : S =>
        if h : ∃ (hU : γ.1.1 ∈ ΓU), projHom ⟨γ.1.1, hU⟩ ∈ Hbar then
          some (⟨resU ⟨⟨γ.1.1, h.choose⟩, h.choose_spec⟩, ⟨_, rfl⟩⟩ : ΔF)
        else none)).Finite := by
      have : Finite S := hSfin.to_subtype
      exact Set.finite_range _
    refine Set.Finite.of_finite_image (f := some) ?_ (fun _ _ _ _ h => Option.some.inj h)
    refine hfin_img.subset ?_
    rintro _ ⟨δ, hδR, rfl⟩
    rcases hcov δ hδR with ⟨γ, hγS, hU, hH, hγeq⟩
    refine ⟨⟨γ, hγS⟩, ?_⟩
    have hex : ∃ (hU' : γ.1 ∈ ΓU), projHom ⟨γ.1, hU'⟩ ∈ Hbar := ⟨hU, hH⟩
    simp only [hex, ↓reduceDIte]
    congr 1; exact Subtype.ext hγeq
  · rw [eq_top_iff]
    rintro y _
    have hlat_mem : ∀ i : Fin d, ιU (bU i) ∈ transLattice ΔF := fun i => by
      have hbi_U : transIsom (bU i : Euc n) ∈ ΓU := ⟨hbU_lat i, by
        change linearPart (transIsom (bU i : Euc n)) ∈ GU
        rw [linearPart_transIsom]; exact GU.one_mem⟩
      have hbi_H : projHom ⟨transIsom (bU i : Euc n), hbi_U⟩ ∈ Hbar := by
        rw [hHbar_eq]
        change (projHom ⟨transIsom (bU i : Euc n), hbi_U⟩).1 (ι (Uᗮ.orthogonalProjectionOnto x₀)) =
          ι (Uᗮ.orthogonalProjectionOnto x₀)
        rw [hproj_eq]
        congr 1
        change Uᗮ.orthogonalProjectionOnto (x₀ + (bU i : Euc n)) = Uᗮ.orthogonalProjectionOnto x₀
        rw [map_add]
        have h0 : Uᗮ.orthogonalProjectionOnto (bU i : Euc n) = 0 := by
          rw [Uᗮ.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
          exact (bU i).2
        rw [h0, add_zero]
      have hres_t : resU ⟨⟨transIsom (bU i : Euc n), hbi_U⟩, hbi_H⟩ = transIsom (ιU (bU i)) := by
        apply IsometryEquiv.ext; intro z
        rw [← ιU.apply_symm_apply z, hres_apply]
        simp only [transIsom_apply, ← map_add]
        congr 1; apply Subtype.ext
        change x₀ + (ιU.symm z).1 + (bU i).1 - x₀ = (ιU.symm z).1 + (bU i).1
        abel
      show transIsom (ιU (bU i)) ∈ ΔF
      rw [← hres_t]
      exact ⟨_, rfl⟩
    have hy_eq : y = ∑ i : Fin d, bU.repr (ιU.symm y) i • ιU (bU i) := by
      have h1 := congrArg ιU (bU.sum_repr (ιU.symm y))
      rw [ιU.apply_symm_apply, map_sum] at h1
      simpa [map_smul] using h1.symm
    rw [hy_eq]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hlat_mem i)))
  · have : Finite (pointGroup Γ) := hΓ.2.2.to_subtype
    let toOrth : pointGroup Γ → Orth d := fun g =>
      if h : ∀ v ∈ U, g.1 v ∈ U then
        let gU : U ≃ₗᵢ[ℝ] U :=
          { toFun := fun u => ⟨g.1 u.1, h u.1 u.2⟩
            invFun := fun u => ⟨g.1⁻¹ u.1, (GU.inv_mem ⟨g.2, h⟩).2 u.1 u.2⟩
            map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
            left_inv := fun u => Subtype.ext (g.1.symm_apply_apply u.1)
            right_inv := fun u => Subtype.ext (g.1.apply_symm_apply u.1)
            norm_map' := fun u => g.1.norm_map u.1 }
        ιU.symm.trans (gU.trans ιU)
      else 1
    refine (Set.finite_range toOrth).subset ?_
    rintro hU ⟨_, ⟨γ, rfl⟩, rfl⟩
    refine ⟨⟨linearPart γ.1.1, ⟨γ.1.1, γ.1.2.1, rfl⟩⟩, ?_⟩
    have hγU : ∀ v ∈ U, linearPart γ.1.1 v ∈ U := γ.1.2.2.2
    have hto : toOrth ⟨linearPart γ.1.1, ⟨γ.1.1, γ.1.2.1, rfl⟩⟩ =
        ιU.symm.trans (({ toFun := fun u => ⟨linearPart γ.1.1 u.1, hγU u.1 u.2⟩
                          invFun := fun u => ⟨(linearPart γ.1.1)⁻¹ u.1,
                            (GU.inv_mem ⟨⟨γ.1.1, γ.1.2.1, rfl⟩, hγU⟩).2 u.1 u.2⟩
                          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
                          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
                          left_inv := fun u => Subtype.ext ((linearPart γ.1.1).symm_apply_apply u.1)
                          right_inv := fun u => Subtype.ext ((linearPart γ.1.1).apply_symm_apply u.1)
                          norm_map' := fun u => (linearPart γ.1.1).norm_map u.1 } : U ≃ₗᵢ[ℝ] U).trans ιU) :=
      dite_eq_left hγU
    rw [hto]
    apply LinearIsometryEquiv.ext; intro y
    have hlin : linearPart (resU γ) y = resU γ y - resU γ 0 := by
      rw [isom_apply_eq (resU γ) y]; abel
    rw [hlin]
    conv_rhs => rw [← ιU.apply_symm_apply y, show (0 : Euc d) = ιU 0 from (map_zero ιU).symm]
    rw [hres_apply, hres_apply, ← map_sub]
    change ιU ⟨linearPart γ.1.1 (ιU.symm y).1, hγU _ (ιU.symm y).2⟩ = _
    congr 1; apply Subtype.ext
    have h1 := isom_sub_eq_linearPart γ.1.1 (x₀ + (ιU.symm y).1) x₀
    have hsub : x₀ + (ιU.symm y).1 - x₀ = (ιU.symm y).1 := by abel
    rw [hsub] at h1
    change linearPart γ.1.1 (ιU.symm y).1 =
      (γ.1.1 (x₀ + (ιU.symm y).1) - x₀) - (γ.1.1 (x₀ + 0) - x₀)
    rw [add_zero, ← h1]; abel

/-- Part (2) of Theorem 2.12: for a maximal finite `F ≤ Γ` with `fixDir F = U`,
the quotient `Π⁻¹(Hbar) / F` is a `d`-dimensional torsion-free cocompact crystallographic
(Bieberbach) group acting on the affine fixed flat `x₀ + U ≃ E^d`. -/
private theorem projection_bieberbach_quotient {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ)
    (Uℚ : Submodule ℚ (Euc n))
    (bU : Module.Basis (Fin (Module.finrank ℚ Uℚ)) ℝ (Submodule.span ℝ (Uℚ : Set (Euc n))))
    (hbU_lat : ∀ i : Fin (Module.finrank ℚ Uℚ), (bU i : Euc n) ∈ transLattice Γ)
    (ι : (Submodule.span ℝ (Uℚ : Set (Euc n)))ᗮ ≃ₗᵢ[ℝ] Euc (n - Module.finrank ℚ Uℚ))
    (ιU : (Submodule.span ℝ (Uℚ : Set (Euc n))) ≃ₗᵢ[ℝ] Euc (Module.finrank ℚ Uℚ))
    (ΓbarU : Subgroup (EucIsom (n - Module.finrank ℚ Uℚ)))
    (projHom : ↥(Γ ⊓ Subgroup.comap linearPart (stabSubgroupU Γ (Submodule.span ℝ (Uℚ : Set (Euc n))))) →* ΓbarU)
    (hproj_eq : ∀ (γ : ↥(Γ ⊓ Subgroup.comap linearPart (stabSubgroupU Γ (Submodule.span ℝ (Uℚ : Set (Euc n))))))
      (x : Euc n),
      (projHom γ).1 (ι ((Submodule.span ℝ (Uℚ : Set (Euc n)))ᗮ.orthogonalProjectionOnto x)) =
        ι ((Submodule.span ℝ (Uℚ : Set (Euc n)))ᗮ.orthogonalProjectionOnto (γ.1 x)))
    (F : Subgroup Γ) (hF : IsMaximalFinite Γ F)
    (hFdir : fixDir F = Submodule.span ℝ (Uℚ : Set (Euc n)))
    (x₀ : Euc n) (hx₀ : x₀ ∈ fixSet F)
    (hHbar_bot : fixDir (pointStab ΓbarU (ι ((Submodule.span ℝ (Uℚ : Set (Euc n)))ᗮ.orthogonalProjectionOnto x₀))) = ⊥)
    (_hHbar_max : IsMaximalFinite ΓbarU (pointStab ΓbarU (ι ((Submodule.span ℝ (Uℚ : Set (Euc n)))ᗮ.orthogonalProjectionOnto x₀))))
    (hfix_all : ∀ x₁ ∈ fixSet F, ∀ h ∈ pointStab ΓbarU (ι ((Submodule.span ℝ (Uℚ : Set (Euc n)))ᗮ.orthogonalProjectionOnto x₀)),
      h.1 (ι ((Submodule.span ℝ (Uℚ : Set (Euc n)))ᗮ.orthogonalProjectionOnto x₁)) =
        ι ((Submodule.span ℝ (Uℚ : Set (Euc n)))ᗮ.orthogonalProjectionOnto x₁))
    (hF_to_Hbar : ∀ f : ↥(Γ ⊓ Subgroup.comap linearPart (stabSubgroupU Γ (Submodule.span ℝ (Uℚ : Set (Euc n))))),
      f.1 ∈ F.map Γ.subtype →
        projHom f ∈ pointStab ΓbarU (ι ((Submodule.span ℝ (Uℚ : Set (Euc n)))ᗮ.orthogonalProjectionOnto x₀))) :
    let d := Module.finrank ℚ Uℚ
    let U := Submodule.span ℝ (Uℚ : Set (Euc n))
    let Hbar := pointStab ΓbarU (ι (Uᗮ.orthogonalProjectionOnto x₀))
    ∃ (ΔF : Subgroup (EucIsom d))
      (ψ : Subgroup.comap projHom Hbar →* ΔF),
      fixDim Hbar = 0 ∧
      (∀ x₁ ∈ fixSet F, ∀ h ∈ Hbar,
        h.1 (ι (Uᗮ.orthogonalProjectionOnto x₁)) = ι (Uᗮ.orthogonalProjectionOnto x₁)) ∧
      (∀ f : ↥(Γ ⊓ Subgroup.comap linearPart (stabSubgroupU Γ U)), f.1 ∈ F.map Γ.subtype → projHom f ∈ Hbar) ∧
      IsCocompactCryst ΔF ∧
      IsTorsionFree ΔF ∧
      Function.Surjective ψ ∧
      ∀ γ : Subgroup.comap projHom Hbar,
        γ ∈ ψ.ker ↔ (γ.1.1 : EucIsom n) ∈ F.map Γ.subtype := by
  classical
  intro d U Hbar
  let GU := stabSubgroupU Γ U
  let ΓU := Γ ⊓ Subgroup.comap linearPart GU
  let a := ι (Uᗮ.orthogonalProjectionOnto x₀)
  have hpresU : ∀ γ : Subgroup.comap projHom Hbar, γ.1.1 x₀ - x₀ ∈ U := fun γ => by
    have hp : Uᗮ.orthogonalProjectionOnto (γ.1.1 x₀) = Uᗮ.orthogonalProjectionOnto x₀ := by
      apply ι.injective
      rw [← hproj_eq γ.1 x₀]
      exact γ.2
    have h0 : Uᗮ.orthogonalProjectionOnto (γ.1.1 x₀ - x₀) = 0 := by
      rw [map_sub, hp, sub_self]
    rwa [Uᗮ.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal] at h0
  let resIsom : Subgroup.comap projHom Hbar → EucIsom d := fun γ =>
    let gU : U ≃ₗᵢ[ℝ] U :=
      { toFun := fun u => ⟨linearPart γ.1.1 u.1, γ.1.2.2.2 u.1 u.2⟩
        invFun := fun u => ⟨(linearPart γ.1.1)⁻¹ u.1, (GU.inv_mem γ.1.2.2).2 u.1 u.2⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
        left_inv := fun u => Subtype.ext ((linearPart γ.1.1).symm_apply_apply u.1)
        right_inv := fun u => Subtype.ext ((linearPart γ.1.1).apply_symm_apply u.1)
        norm_map' := fun u => (linearPart γ.1.1).norm_map u.1 }
    transIsom (ιU ⟨γ.1.1 x₀ - x₀, hpresU γ⟩) * (ιU.symm.trans (gU.trans ιU)).toIsometryEquiv
  have hres_apply : ∀ (γ : Subgroup.comap projHom Hbar) (u : U),
      resIsom γ (ιU u) = ιU ⟨γ.1.1 (x₀ + u.1) - x₀, by
        have h1 := isom_sub_eq_linearPart γ.1.1 (x₀ + u.1) x₀
        have hsub : x₀ + u.1 - x₀ = u.1 := by abel
        rw [hsub] at h1
        have h2 : γ.1.1 (x₀ + u.1) - x₀ = linearPart γ.1.1 u.1 + (γ.1.1 x₀ - x₀) := by
          rw [← h1]; abel
        rw [h2]; exact U.add_mem (γ.1.2.2.2 u.1 u.2) (hpresU γ)⟩ := by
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
  let resU : Subgroup.comap projHom Hbar →* EucIsom d :=
    { toFun := resIsom
      map_one' := by
        apply IsometryEquiv.ext; intro y
        change resIsom 1 y = y
        conv_lhs => rw [← ιU.apply_symm_apply y]
        rw [hres_apply]
        conv_rhs => rw [← ιU.apply_symm_apply y]
        congr 1; apply Subtype.ext
        change (x₀ + (ιU.symm y).1) - x₀ = (ιU.symm y).1; abel
      map_mul' := fun γ₁ γ₂ => by
        apply IsometryEquiv.ext; intro y
        change resIsom (γ₁ * γ₂) y = resIsom γ₁ (resIsom γ₂ y)
        conv_lhs => rw [← ιU.apply_symm_apply y]
        conv_rhs => rw [← ιU.apply_symm_apply y]
        rw [hres_apply, hres_apply, hres_apply]
        congr 1; apply Subtype.ext
        change γ₁.1.1 (γ₂.1.1 (x₀ + (ιU.symm y).1)) - x₀ =
          γ₁.1.1 (x₀ + (γ₂.1.1 (x₀ + (ιU.symm y).1) - x₀)) - x₀
        have : x₀ + (γ₂.1.1 (x₀ + (ιU.symm y).1) - x₀) = γ₂.1.1 (x₀ + (ιU.symm y).1) := by abel
        rw [this] }
  let ΔF : Subgroup (EucIsom d) := resU.range
  let ψ : Subgroup.comap projHom Hbar →* ΔF := resU.rangeRestrict
  have hψ_ker : ∀ γ : Subgroup.comap projHom Hbar,
      γ ∈ ψ.ker ↔ (γ.1.1 : EucIsom n) ∈ F.map Γ.subtype := by
    intro γ
    constructor
    · intro hker
      have hres1 : resIsom γ = 1 := congrArg Subtype.val hker
      have h0 : resIsom γ (ιU 0) = ιU 0 := by rw [hres1]; rfl
      rw [hres_apply] at h0
      have hfix : γ.1.1 x₀ = x₀ := by
        have h1 := congrArg Subtype.val (ιU.injective h0)
        simpa using sub_eq_zero.mp h1
      have hF_eq : F = pointStab Γ x₀ := isMaximalFinite_eq_pointStab hΓ.1 hF hx₀
      refine ⟨⟨γ.1.1, γ.1.2.1⟩, ?_, rfl⟩
      rw [hF_eq]; exact hfix
    · rintro ⟨f, hf, hfeq⟩
      apply Subtype.ext
      apply IsometryEquiv.ext; intro y
      change resIsom γ y = y
      conv_lhs => rw [← ιU.apply_symm_apply y]
      rw [hres_apply]
      have hfx : f.1 (x₀ + (ιU.symm y).1) = x₀ + (ιU.symm y).1 := by
        have hmem : x₀ + (ιU.symm y).1 ∈ fixSet F := by
          rw [mem_fixSet_iff_sub_mem_fixDir hx₀, hFdir]
          have : x₀ + (ιU.symm y).1 - x₀ = (ιU.symm y).1 := by abel
          rw [this]; exact (ιU.symm y).2
        exact hmem f hf
      conv_rhs => rw [← ιU.apply_symm_apply y]
      congr 1; apply Subtype.ext
      change γ.1.1 (x₀ + (ιU.symm y).1) - x₀ = (ιU.symm y).1
      rw [← hfeq]
      change f.1 (x₀ + (ιU.symm y).1) - x₀ = (ιU.symm y).1
      rw [hfx]; abel
  have hTF : IsTorsionFree ΔF := by
    let C : Subgroup Γ :=
      { carrier := {x : Γ | ∃ hU : x.1 ∈ ΓU, projHom ⟨x.1, hU⟩ ∈ Hbar}
        one_mem' := ⟨ΓU.one_mem, by
          have h1 : (⟨1, ΓU.one_mem⟩ : ↥ΓU) = 1 := rfl
          change projHom ⟨1, ΓU.one_mem⟩ ∈ Hbar
          rw [h1, map_one]; exact Hbar.one_mem⟩
        mul_mem' := fun {a b} ⟨haU, haH⟩ ⟨hbU, hbH⟩ =>
          ⟨ΓU.mul_mem haU hbU, by
            have : (⟨(a * b).1, ΓU.mul_mem haU hbU⟩ : ΓU) = ⟨a.1, haU⟩ * ⟨b.1, hbU⟩ := rfl
            rw [this, map_mul]; exact Hbar.mul_mem haH hbH⟩
        inv_mem' := fun {a} ⟨haU, haH⟩ =>
          ⟨ΓU.inv_mem haU, by
            have : (⟨a⁻¹.1, ΓU.inv_mem haU⟩ : ΓU) = (⟨a.1, haU⟩ : ΓU)⁻¹ := rfl
            rw [this, map_inv]; exact Hbar.inv_mem haH⟩ }
    let eC : C ≃* Subgroup.comap projHom Hbar :=
      { toFun := fun x => ⟨⟨x.1.1, x.2.choose⟩, x.2.choose_spec⟩
        invFun := fun y => ⟨⟨y.1.1, y.1.2.1⟩, ⟨y.1.2, y.2⟩⟩
        left_inv := fun x => Subtype.ext (Subtype.ext rfl)
        right_inv := fun y => Subtype.ext (Subtype.ext rfl)
        map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
    have hF_le_C : F ≤ C := fun f hf => by
      have hfU : f.1 ∈ ΓU := ⟨f.2, ⟨f.1, f.2, rfl⟩, fun v hv => by
        have hvF : v ∈ fixDir F := (Set.ext_iff.mp (congrArg SetLike.coe hFdir) v).mpr hv
        rw [hvF f hf]; exact hv⟩
      exact ⟨hfU, hF_to_Hbar ⟨f.1, hfU⟩ ⟨f, hf, rfl⟩⟩
    exact bieberbach_isTorsionFree hF hF_le_C (ψ.comp eC.toMonoidHom)
      (resU.rangeRestrict_surjective.comp eC.surjective) (fun x => by
        change eC x ∈ ψ.ker ↔ x.1 ∈ F
        rw [hψ_ker (eC x)]
        constructor
        · rintro ⟨f, hf, hfeq⟩
          have : f = x.1 := Subtype.ext hfeq
          rwa [← this]
        · intro hx; exact ⟨x.1, hx, rfl⟩)
  have hΔF_cryst : IsCocompactCryst ΔF :=
    bieberbach_isCocompactCryst hΓ bU hbU_lat ι ιU projHom hproj_eq x₀ Hbar rfl resU hpresU hres_apply
  exact ⟨ΔF, ψ, by rw [fixDim, hHbar_bot]; exact finrank_bot ℝ _,
    hfix_all, hF_to_Hbar, hΔF_cryst, hTF, resU.rangeRestrict_surjective, hψ_ker⟩

/-! ### 4. Main Theorem `thm_2_12_projection_of` (C26) -/

/-- **C26 (Theorem 2.12 — Universal `d`-Dimensional Projection and Bieberbach Obstruction):**
hypothesis-parametrized on the `(n - d)`-dimensional 0-dimensional bound `hNle`. -/
theorem thm_2_12_projection_of {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ)
    (Uℚ : Submodule ℚ (Euc n))
    (hUle : Uℚ ≤ rationalSpace Γ)
    (hd1 : 1 ≤ Module.finrank ℚ Uℚ)
    (hd2 : Module.finrank ℚ Uℚ + 1 ≤ n)
    (hNle : ∀ Δ : Subgroup (EucIsom (n - Module.finrank ℚ Uℚ)),
      IsCocompactCryst Δ → N Δ ≤ 2 ^ (n - Module.finrank ℚ Uℚ)) :
    let d := Module.finrank ℚ Uℚ
    let U : Submodule ℝ (Euc n) := Submodule.span ℝ (Uℚ : Set (Euc n))
    let GU : Subgroup (Orth n) := stabSubgroupU Γ U
    let ΓU : Subgroup (EucIsom n) := Γ ⊓ Subgroup.comap linearPart GU
    let MdU : Set (MaxFiniteClasses Γ) :=
      {c | ∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F) (g : Orth n),
        g ∈ pointGroup Γ ∧
        Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = c ∧
        fixDir F = U.map g.toLinearMap}
    ∃ (ι : Uᗮ ≃ₗᵢ[ℝ] Euc (n - d))
      (ΓbarU : Subgroup (EucIsom (n - d)))
      (projHom : ΓU →* ΓbarU),
      IsCocompactCryst ΓbarU ∧
      Finite (MaxFiniteClasses ΓbarU) ∧
      Function.Surjective projHom ∧
      (∀ (γ : ΓU) (x : Euc n),
        (projHom γ).1 (ι (Uᗮ.orthogonalProjectionOnto x)) =
          ι (Uᗮ.orthogonalProjectionOnto (γ.1 x))) ∧
      let fpfLift : Set {c : MaxFiniteClasses ΓbarU // classDim c = 0} :=
        {c | ∃ (Hbar : Subgroup ΓbarU) (hH : IsMaximalFinite ΓbarU Hbar),
          Quotient.mk (conjSetoid ΓbarU) ⟨Hbar, hH⟩ = c.1 ∧
          ∃ (γ : ΓU), projHom γ ∈ Hbar ∧ ∀ v ∈ U, linearPart γ.1 v = v → v = 0}
      -- (1) Injection into 0-dim classes avoiding FPF lifts and cardinality bound
      (MdU.Finite ∧
        Nat.card MdU + Nat.card fpfLift ≤ N ΓbarU ∧
        N ΓbarU ≤ 2 ^ (n - d)) ∧
      -- (2) Bieberbach quotient: for each F with fixDir F = U, Π⁻¹(Hbar)/F is torsion-free cocompact on E^d
      (∀ (F : Subgroup Γ) (_ : IsMaximalFinite Γ F), fixDir F = U →
        ∃ (Hbar : Subgroup ΓbarU) (_ : IsMaximalFinite ΓbarU Hbar)
          (ΔF : Subgroup (EucIsom d))
          (ψ : Subgroup.comap projHom Hbar →* ΔF),
          fixDim Hbar = 0 ∧
          (∀ x₀ ∈ fixSet F, ∀ h ∈ Hbar,
            h.1 (ι (Uᗮ.orthogonalProjectionOnto x₀)) = ι (Uᗮ.orthogonalProjectionOnto x₀)) ∧
          (∀ f : ΓU, f.1 ∈ F.map Γ.subtype → projHom f ∈ Hbar) ∧
          IsCocompactCryst ΔF ∧
          IsTorsionFree ΔF ∧
          Function.Surjective ψ ∧
          ∀ γ : Subgroup.comap projHom Hbar,
            γ ∈ ψ.ker ↔ (γ.1.1 : EucIsom n) ∈ F.map Γ.subtype) ∧
      -- (3) Central inversion -I_n ∈ G forces ≥ 1 FPF-lift class;
      -- if ker(G_U → O(U^⊥)) = {1}, then M_d(Γ; [U]) ≤ N(ΓbarU) - N_{-I}(ΓbarU)
      (negOrth n ∈ pointGroup Γ → 1 ≤ Nat.card fpfLift) ∧
      (negOrth n ∈ pointGroup Γ →
        (∀ g ∈ GU, (∀ v ∈ Uᗮ, g v = v) → g = 1) →
        let negLift : Set {c : MaxFiniteClasses ΓbarU // classDim c = 0} :=
          {c | ∃ (Hbar : Subgroup ΓbarU) (hH : IsMaximalFinite ΓbarU Hbar),
            Quotient.mk (conjSetoid ΓbarU) ⟨Hbar, hH⟩ = c.1 ∧
            ∃ h ∈ Hbar, linearPart h.1 = negOrth (n - d)}
        Nat.card MdU + Nat.card negLift ≤ N ΓbarU) := by
  intro d U GU ΓU MdU
  rcases finrank_and_lattice_basis_of_le_rationalSpace hΓ Uℚ hUle with ⟨hdimU, bU, hbU_lat⟩
  have hdim_perp : Module.finrank ℝ Uᗮ = n - d := by
    have hsum := U.finrank_add_finrank_orthogonal
    rw [hdimU, finrank_euclideanSpace_fin] at hsum
    omega
  let ι : Uᗮ ≃ₗᵢ[ℝ] Euc (n - d) := ((stdOrthonormalBasis ℝ Uᗮ).reindex (finCongr hdim_perp)).repr
  let ιU : U ≃ₗᵢ[ℝ] Euc d := ((stdOrthonormalBasis ℝ U).reindex (finCongr hdimU)).repr
  -- Build projRaw : ΓU →* EucIsom (n - d)
  let projRaw : ΓU →* EucIsom (n - d) :=
    { toFun := fun γ => projIsom ι γ.1 γ.2.2.2
      map_one' := by
        apply IsometryEquiv.ext; intro y
        have hy : ι (Uᗮ.orthogonalProjectionOnto (ι.symm y).1) = y := by
          rw [Uᗮ.orthogonalProjectionOnto_mem_subspace_eq_self (ι.symm y), ι.apply_symm_apply]
        rw [← hy, projIsom_equivariant]; rfl
      map_mul' := fun γ₁ γ₂ => by
        apply IsometryEquiv.ext; intro y
        have hy : ι (Uᗮ.orthogonalProjectionOnto (ι.symm y).1) = y := by
          rw [Uᗮ.orthogonalProjectionOnto_mem_subspace_eq_self (ι.symm y), ι.apply_symm_apply]
        rw [← hy, projIsom_equivariant, IsometryEquiv.mul_apply, projIsom_equivariant,
          projIsom_equivariant]; rfl }
  let ΓbarU : Subgroup (EucIsom (n - d)) := projRaw.range
  let projHom : ΓU →* ΓbarU := projRaw.rangeRestrict
  have hproj_surj : Function.Surjective projHom := projRaw.rangeRestrict_surjective
  have hproj_eq : ∀ (γ : ΓU) (x : Euc n),
      (projHom γ).1 (ι (Uᗮ.orthogonalProjectionOnto x)) = ι (Uᗮ.orthogonalProjectionOnto (γ.1 x)) :=
    fun γ x => projIsom_equivariant ι γ.1 γ.2.2.2 x
  have hCrystBar : IsCocompactCryst ΓbarU := projRaw_cocompact hΓ Uℚ hUle ι projRaw hproj_eq
  have hFinBar : Finite (MaxFiniteClasses ΓbarU) := finite_maxFiniteClasses_of_cocompact hCrystBar
  have hFinZero : Finite {c : MaxFiniteClasses ΓbarU // classDim c = 0} := inferInstance
  -- Helper: given maximal finite F ≤ Γ with fixDir F = U and x₀ ∈ fixSet F,
  -- Hbar := pointStab ΓbarU (ι (pU x₀)) is 0-dim maximal finite, avoids fpfLift, and gives Bieberbach quotient!
  have hHbar_props : ∀ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F) (hFdir : fixDir F = U)
      (x₀ : Euc n) (hx₀ : x₀ ∈ fixSet F),
      let a := ι (Uᗮ.orthogonalProjectionOnto x₀)
      let Hbar := pointStab ΓbarU a
      fixDir Hbar = ⊥ ∧ IsMaximalFinite ΓbarU Hbar ∧
      (∀ x₁ ∈ fixSet F, ∀ h ∈ Hbar, h.1 (ι (Uᗮ.orthogonalProjectionOnto x₁)) = ι (Uᗮ.orthogonalProjectionOnto x₁)) ∧
      (∀ f : ΓU, f.1 ∈ F.map Γ.subtype → projHom f ∈ Hbar) ∧
      (∀ γ : ΓU, projHom γ ∈ Hbar → ¬ (∀ v ∈ U, linearPart γ.1 v = v → v = 0)) := by
    intro F hF hFdir x₀ hx₀ a Hbar
    have hF_le_ΓU : ∀ f ∈ F, f.1 ∈ ΓU := fun f hf => ⟨f.2, ⟨f.1, f.2, rfl⟩, fun v hv => by
      rw [← hFdir] at hv
      have := hv f hf
      rw [this]; rw [← hFdir]; exact hv⟩
    have hF_to_Hbar : ∀ f : ΓU, f.1 ∈ F.map Γ.subtype → projHom f ∈ Hbar := by
      rintro f ⟨g, hgF, hgeq⟩
      change (projHom f).1 a = a
      rw [hproj_eq f x₀]
      have hfx : f.1 x₀ = x₀ := by
        have : f.1 = g.1 := hgeq.symm
        rw [this]; exact hx₀ g hgF
      rw [hfx]
    have hHbar_bot : fixDir Hbar = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      rw [Submodule.mem_bot]
      have hw_fix : ∀ f ∈ F, linearPart f.1 (ι.symm y).1 = (ι.symm y).1 := by
        intro f hf
        let fU : ΓU := ⟨f.1, hF_le_ΓU f hf⟩
        have hfH : projHom fU ∈ Hbar := hF_to_Hbar fU ⟨f, hf, rfl⟩
        have hyf : linearPart (projHom fU).1 y = y := hy (projHom fU) hfH
        have hlin := linearPart_projIsom_apply ι f.1 fU.2.2.2 y
        have heq : ι ⟨linearPart f.1 (ι.symm y).1, orth_preserves_perp fU.2.2.2 _ (ι.symm y).2⟩ = y := by
          rw [← hlin]; exact hyf
        have heq' := ι.injective (heq.trans (ι.apply_symm_apply y).symm)
        exact congrArg Subtype.val heq'
      have hwU : (ι.symm y).1 ∈ U := (Set.ext_iff.mp (congrArg SetLike.coe hFdir) (ι.symm y).1).mp hw_fix
      have hwPerp : (ι.symm y).1 ∈ Uᗮ := (ι.symm y).2
      have h0 : (ι.symm y).1 = 0 := by
        have hin : @inner ℝ (Euc n) _ (ι.symm y).1 (ι.symm y).1 = 0 :=
          (Submodule.mem_orthogonal U _).mp hwPerp _ hwU
        exact inner_self_eq_zero.mp hin
      have h0' : ι.symm y = 0 := Subtype.ext h0
      calc y = ι (ι.symm y) := (ι.apply_symm_apply y).symm
        _ = ι 0 := by rw [h0']
        _ = 0 := map_zero ι
    have hHbar_max : IsMaximalFinite ΓbarU Hbar :=
      isMaximalFinite_pointStab_of_fixDir_bot hCrystBar.1 a hHbar_bot
    have hfix_same : ∀ x₁ ∈ fixSet F, Uᗮ.orthogonalProjectionOnto x₁ = Uᗮ.orthogonalProjectionOnto x₀ := by
      intro x₁ hx₁
      have hsubU : x₁ - x₀ ∈ U := by
        rw [← hFdir]; exact (mem_fixSet_iff_sub_mem_fixDir hx₀ x₁).mp hx₁
      have h0 : Uᗮ.orthogonalProjectionOnto (x₁ - x₀) = 0 := by
        rw [Uᗮ.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
        exact hsubU
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    have hno_fpf : ∀ γ : ΓU, projHom γ ∈ Hbar → ¬ (∀ v ∈ U, linearPart γ.1 v = v → v = 0) := by
      intro γ hγH hfpf
      -- γ preserves the affine flat x₀ + U!
      have hγx0_sub : γ.1 x₀ - x₀ ∈ U := by
        have hp : Uᗮ.orthogonalProjectionOnto (γ.1 x₀) = Uᗮ.orthogonalProjectionOnto x₀ := by
          apply ι.injective
          rw [← hproj_eq γ x₀]
          exact hγH
        have h0 : Uᗮ.orthogonalProjectionOnto (γ.1 x₀ - x₀) = 0 := by
          rw [map_sub, hp, sub_self]
        rw [Uᗮ.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal] at h0
        exact h0
      -- Linear map (linearPart γ|_U - id) : U →ₗ[ℝ] U is injective, hence surjective!
      let D : U →ₗ[ℝ] U :=
        { toFun := fun u => ⟨linearPart γ.1 u.1 - u.1, U.sub_mem (γ.2.2.2 u.1 u.2) u.2⟩
          map_add' := fun a b => Subtype.ext (by simp [map_add]; abel)
          map_smul' := fun c a => Subtype.ext (by simp [map_smul, smul_sub]) }
      have hD_inj : Function.Injective D := (injective_iff_map_eq_zero D).mpr (fun u hu => by
        have h1 : linearPart γ.1 u.1 = u.1 := sub_eq_zero.mp (congrArg Subtype.val hu)
        exact Subtype.ext (hfpf u.1 u.2 h1))
      have hD_surj : Function.Surjective D := LinearMap.injective_iff_surjective.mp hD_inj
      rcases hD_surj ⟨-(γ.1 x₀ - x₀), U.neg_mem hγx0_sub⟩ with ⟨u, hu⟩
      have hu_eq : linearPart γ.1 u.1 - u.1 = -(γ.1 x₀ - x₀) := congrArg Subtype.val hu
      let p : Euc n := x₀ + u.1
      have hpF : p ∈ fixSet F := by
        rw [mem_fixSet_iff_sub_mem_fixDir hx₀, hFdir]
        have : p - x₀ = u.1 := by simp [p]
        rw [this]; exact u.2
      have hpγ : γ.1 p = p := by
        have h1 := isom_sub_eq_linearPart γ.1 p x₀
        have hpx : p - x₀ = u.1 := by simp [p]
        rw [hpx] at h1
        have h2 : γ.1 p - p = (γ.1 p - γ.1 x₀ - u.1) + (γ.1 x₀ - x₀) := by simp [p]; abel
        rw [h1, hu_eq] at h2
        have h3 : γ.1 p - p = 0 := by rw [h2]; abel
        exact sub_eq_zero.mp h3
      have hF_eq : F = pointStab Γ p := isMaximalFinite_eq_pointStab hΓ.1 hF hpF
      have hγF : ⟨γ.1, γ.2.1⟩ ∈ F := by rw [hF_eq]; exact hpγ
      -- Since d ≥ 1, U has a nonzero vector, which F fixes!
      have hU_nontriv : ∃ v ∈ U, v ≠ 0 := by
        have hpos : 0 < Module.finrank ℝ U := by rw [hdimU]; omega
        have : Nontrivial U := Module.nontrivial_of_finrank_pos hpos
        rcases exists_ne (0 : U) with ⟨v, hv⟩
        exact ⟨v.1, v.2, fun h0 => hv (Subtype.ext h0)⟩
      rcases hU_nontriv with ⟨v, hvU, hvne⟩
      have hgv : linearPart γ.1 v = v := by
        rw [← hFdir] at hvU
        exact hvU ⟨γ.1, γ.2.1⟩ hγF
      exact hvne (hfpf v hvU hgv)
    refine ⟨hHbar_bot, hHbar_max, fun x₁ hx₁ h hh => ?_, hF_to_Hbar, hno_fpf⟩
    rw [hfix_same x₁ hx₁]; exact hh
  let fpfLift : Set {c : MaxFiniteClasses ΓbarU // classDim c = 0} :=
    {c | ∃ (Hbar : Subgroup ΓbarU) (hH : IsMaximalFinite ΓbarU Hbar),
      Quotient.mk (conjSetoid ΓbarU) ⟨Hbar, hH⟩ = c.1 ∧
      ∃ (γ : ΓU), projHom γ ∈ Hbar ∧ ∀ v ∈ U, linearPart γ.1 v = v → v = 0}
  have hPart1 : MdU.Finite ∧ Nat.card MdU + Nat.card fpfLift ≤ N ΓbarU ∧ N ΓbarU ≤ 2 ^ (n - d) := by
    -- For every c ∈ MdU, there is a maximal finite F ≤ Γ with [F] = c and fixDir F = U!
    have hex_rep : ∀ c ∈ MdU, ∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F),
        Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = c ∧ fixDir F = U := by
      rintro c ⟨F, hF, g, ⟨γg, hγgΓ, hγgeq⟩, rfl, hFdir⟩
      let γ : Γ := ⟨γg, hγgΓ⟩
      let F' : Subgroup Γ := F.map (MulAut.conj γ⁻¹).toMonoidHom
      have hconj : IsConjSubgroup F F' := ⟨γ⁻¹, fun x => by
        simp only [F', Subgroup.mem_map, MulAut.conj_apply, MulEquiv.coe_toMonoidHom, inv_inv]
        constructor
        · rintro ⟨y, hy, rfl⟩; simpa [mul_assoc] using hy
        · intro h; exact ⟨γ * x * γ⁻¹, h, by group⟩⟩
      have hF'max : IsMaximalFinite Γ F' := by
        refine ⟨hF.1.image _, fun H hH hle => ?_⟩
        let H0 : Subgroup Γ := H.map (MulAut.conj γ).toMonoidHom
        have hF_le_H0 : F ≤ H0 := fun x hx => ⟨γ⁻¹ * x * γ, hle ⟨x, hx, rfl⟩, by simp [mul_assoc]⟩
        have hH0_eq : H0 = F := hF.2 H0 (hH.image _) hF_le_H0
        apply le_antisymm _ hle
        intro x hx
        have hmem : γ * x * γ⁻¹ ∈ F := hH0_eq ▸ ⟨x, hx, rfl⟩
        exact ⟨γ * x * γ⁻¹, hmem, by simp [mul_assoc]⟩
      have hF'dir : fixDir F' = U := by
        ext v
        change (∀ x ∈ F', linearPart x.1 v = v) ↔ v ∈ U
        constructor
        · intro hv
          have hgv : g v ∈ fixDir F := by
            intro f hf
            have hf' : γ⁻¹ * f * γ ∈ F' := ⟨f, hf, rfl⟩
            have h1 := hv (γ⁻¹ * f * γ) hf'
            have hmul : linearPart (γ⁻¹ * f * γ).1 = g⁻¹ * linearPart f.1 * g := by
              simp [γ, map_mul, map_inv, hγgeq]
            rw [hmul] at h1
            have h2 := congrArg (fun w => g w) h1
            simpa using h2
          rw [hFdir] at hgv
          rcases hgv with ⟨u, hu, hug⟩
          have : v = u := g.injective (hug.symm)
          rwa [this]
        · intro hv x hx
          rcases hx with ⟨f, hf, rfl⟩
          have hgv : g v ∈ fixDir F := by rw [hFdir]; exact ⟨v, hv, rfl⟩
          have h1 := hgv f hf
          change linearPart (γ⁻¹ * f * γ).1 v = v
          have hmul : linearPart (γ⁻¹ * f * γ).1 = g⁻¹ * linearPart f.1 * g := by
            simp [γ, map_mul, map_inv, hγgeq]
          rw [hmul]
          change g⁻¹ (linearPart f.1 (g v)) = v
          rw [h1]; exact g.symm_apply_apply v
      exact ⟨F', hF'max, Quotient.sound (isConjSubgroup_symm hconj), hF'dir⟩
    -- Define Φ : MdU → {c : MaxFiniteClasses ΓbarU // classDim c = 0}
    let Φ : MdU → {c : MaxFiniteClasses ΓbarU // classDim c = 0} := fun c =>
      let F := (hex_rep c.1 c.2).choose
      let hF := (hex_rep c.1 c.2).choose_spec.choose
      let hFdir := (hex_rep c.1 c.2).choose_spec.choose_spec.2
      let x₀ := (exists_mem_fixSet_of_finite hF.1).choose
      let hx₀ := (exists_mem_fixSet_of_finite hF.1).choose_spec
      let hP := hHbar_props F hF hFdir x₀ hx₀
      ⟨Quotient.mk (conjSetoid ΓbarU) ⟨pointStab ΓbarU (ι (Uᗮ.orthogonalProjectionOnto x₀)), hP.2.1⟩,
        by change fixDim _ = 0; rw [fixDim, hP.1]; exact finrank_bot ℝ (Euc (n - d))⟩
    have hΦ_inj : Function.Injective Φ := by
      intro c₁ c₂ heq
      apply Subtype.ext
      set F₁ := (hex_rep c₁.1 c₁.2).choose
      set hF₁ := (hex_rep c₁.1 c₁.2).choose_spec.choose
      set hc₁ := (hex_rep c₁.1 c₁.2).choose_spec.choose_spec.1
      set hF₁dir := (hex_rep c₁.1 c₁.2).choose_spec.choose_spec.2
      set x₁ := (exists_mem_fixSet_of_finite hF₁.1).choose
      set hx₁ := (exists_mem_fixSet_of_finite hF₁.1).choose_spec
      set F₂ := (hex_rep c₂.1 c₂.2).choose
      set hF₂ := (hex_rep c₂.1 c₂.2).choose_spec.choose
      set hc₂ := (hex_rep c₂.1 c₂.2).choose_spec.choose_spec.1
      set hF₂dir := (hex_rep c₂.1 c₂.2).choose_spec.choose_spec.2
      set x₂ := (exists_mem_fixSet_of_finite hF₂.1).choose
      set hx₂ := (exists_mem_fixSet_of_finite hF₂.1).choose_spec
      have hP₁ := hHbar_props F₁ hF₁ hF₁dir x₁ hx₁
      have hP₂ := hHbar_props F₂ hF₂ hF₂dir x₂ hx₂
      have hq : IsConjSubgroup (pointStab ΓbarU (ι (Uᗮ.orthogonalProjectionOnto x₁)))
          (pointStab ΓbarU (ι (Uᗮ.orthogonalProjectionOnto x₂))) :=
        Quotient.exact (congrArg Subtype.val heq)
      rcases hq with ⟨γbar, hγbar⟩
      rcases hproj_surj γbar with ⟨γ, rfl⟩
      -- Show projHom γ maps a₁ to a₂!
      set a₁ := ι (Uᗮ.orthogonalProjectionOnto x₁)
      set a₂ := ι (Uᗮ.orthogonalProjectionOnto x₂)
      have ha_eq : (projHom γ).1 a₁ = a₂ := by
        have hfix : (projHom γ).1 a₁ ∈ fixSet (pointStab ΓbarU a₂) := by
          intro h hh
          have hh' : (projHom γ)⁻¹ * h * projHom γ ∈ pointStab ΓbarU a₁ := (hγbar h).mp hh
          have h1 : ((projHom γ)⁻¹ * h * projHom γ).1 a₁ = a₁ := hh'
          have h2 := congrArg (fun z => (projHom γ).1 z) h1
          simpa [IsometryEquiv.mul_apply] using h2
        have hsing := fixSet_eq_singleton_of_fixDir_bot (F := pointStab ΓbarU a₂)
          (x₀ := a₂) (fun h hh => hh) hP₂.1
        rw [hsing, Set.mem_singleton_iff] at hfix
        exact hfix
      -- Hence γ.1 x₁ ∈ fixSet F₂!
      have hγx₁_sub : γ.1 x₁ - x₂ ∈ U := by
        have hp : Uᗮ.orthogonalProjectionOnto (γ.1 x₁) = Uᗮ.orthogonalProjectionOnto x₂ := by
          apply ι.injective
          rw [← hproj_eq γ x₁]
          exact ha_eq
        have h0 : Uᗮ.orthogonalProjectionOnto (γ.1 x₁ - x₂) = 0 := by
          rw [map_sub, hp, sub_self]
        rwa [Uᗮ.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal] at h0
      have hγx₁_fix : γ.1 x₁ ∈ fixSet F₂ := by
        rw [mem_fixSet_iff_sub_mem_fixDir hx₂, hF₂dir]; exact hγx₁_sub
      have hF₁_eq : F₁ = pointStab Γ x₁ := isMaximalFinite_eq_pointStab hΓ.1 hF₁ hx₁
      have hF₂_eq : F₂ = pointStab Γ (γ.1 x₁) := isMaximalFinite_eq_pointStab hΓ.1 hF₂ hγx₁_fix
      have hconj : IsConjSubgroup F₁ F₂ := by
        refine ⟨⟨γ.1, γ.2.1⟩, fun g => ?_⟩
        rw [hF₁_eq, hF₂_eq]
        change g.1 (γ.1 x₁) = γ.1 x₁ ↔ (γ.1⁻¹ * g.1 * γ.1) x₁ = x₁
        constructor
        · intro h; simp only [IsometryEquiv.mul_apply, h, IsometryEquiv.inv_apply_self]
        · intro h; have := congrArg (fun z => γ.1 z) h
          simpa [IsometryEquiv.mul_apply] using this
      rw [← hc₁, ← hc₂]
      exact Quotient.sound hconj
    have hΦ_disj : ∀ c : MdU, Φ c ∉ fpfLift := by
      rintro c ⟨Hbar', hH', heq', γ, hγH', hfpf⟩
      set F := (hex_rep c.1 c.2).choose
      set hF := (hex_rep c.1 c.2).choose_spec.choose
      set hFdir := (hex_rep c.1 c.2).choose_spec.choose_spec.2
      set x₀ := (exists_mem_fixSet_of_finite hF.1).choose
      set hx₀ := (exists_mem_fixSet_of_finite hF.1).choose_spec
      have hP := hHbar_props F hF hFdir x₀ hx₀
      have hconj : IsConjSubgroup Hbar' (pointStab ΓbarU (ι (Uᗮ.orthogonalProjectionOnto x₀))) :=
        Quotient.exact heq'
      rcases hconj with ⟨δbar, hδbar⟩
      rcases hproj_surj δbar with ⟨δ, rfl⟩
      have hconj_γ : projHom (δ * γ * δ⁻¹) ∈ pointStab ΓbarU (ι (Uᗮ.orthogonalProjectionOnto x₀)) := by
        rw [hδbar]
        simpa [map_mul, map_inv, mul_assoc] using hγH'
      apply hP.2.2.2.2 (δ * γ * δ⁻¹) hconj_γ
      intro v hvU hvfix
      have hδinv : (linearPart δ.1)⁻¹ v ∈ U := by
        have hinv_mem : (linearPart δ.1)⁻¹ ∈ GU := GU.inv_mem δ.2.2
        exact hinv_mem.2 v hvU
      have hγfix : linearPart γ.1 ((linearPart δ.1)⁻¹ v) = (linearPart δ.1)⁻¹ v := by
        have hmul : linearPart (δ * γ * δ⁻¹).1 = linearPart δ.1 * linearPart γ.1 * (linearPart δ.1)⁻¹ := by
          simp [map_mul, map_inv]
        rw [hmul] at hvfix
        have := congrArg (fun w => (linearPart δ.1)⁻¹ w) hvfix
        simpa using this
      have h0 := hfpf _ hδinv hγfix
      have := congrArg (fun w => linearPart δ.1 w) h0
      simpa using this
    have hMdU_fin : MdU.Finite := by
      have : Finite MdU := Finite.of_injective Φ hΦ_inj
      exact Set.toFinite MdU
    have hcard_le : Nat.card MdU + Nat.card fpfLift ≤ N ΓbarU := by
      classical
      have : Finite MdU := hMdU_fin.to_subtype
      let _ : Fintype {c : MaxFiniteClasses ΓbarU // classDim c = 0} := Fintype.ofFinite _
      let _ : Fintype MdU := Fintype.ofFinite _
      let _ : Fintype fpfLift := Fintype.ofFinite _
      let imgSet : Finset {c : MaxFiniteClasses ΓbarU // classDim c = 0} := Finset.univ.image Φ
      let fpfSet : Finset {c : MaxFiniteClasses ΓbarU // classDim c = 0} := Set.toFinset fpfLift
      have hdisj : Disjoint imgSet fpfSet := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.mp hy1 with ⟨c, _, rfl⟩
        exact hΦ_disj c (Set.mem_toFinset.mp hy2)
      have hcard_img : imgSet.card = Fintype.card MdU := Finset.card_image_of_injective _ hΦ_inj
      have hcard_fpf : fpfSet.card = Fintype.card fpfLift := by
        rw [← Set.toFinset_card]
      have hsum_le : imgSet.card + fpfSet.card ≤ Fintype.card {c : MaxFiniteClasses ΓbarU // classDim c = 0} := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_univ _
      rw [N, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        ← hcard_img, ← hcard_fpf]
      exact hsum_le
    exact ⟨hMdU_fin, hcard_le, hNle ΓbarU hCrystBar⟩
  refine ⟨ι, ΓbarU, projHom, hCrystBar, hFinBar, hproj_surj, hproj_eq, hPart1, ?_, ?_, ?_⟩
  · -- Part (2): Bieberbach quotient for each F with fixDir F = U
    intro F hF hFdir
    rcases exists_mem_fixSet_of_finite hF.1 with ⟨x₀, hx₀⟩
    have hP := hHbar_props F hF hFdir x₀ hx₀
    rcases projection_bieberbach_quotient Γ hΓ Uℚ bU hbU_lat ι ιU ΓbarU projHom hproj_eq
        F hF hFdir x₀ hx₀ hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 with
      ⟨ΔF, ψ, hdim0, hfix_all, hF_to_H, hΔF, hTF, hsurj, hker⟩
    exact ⟨pointStab ΓbarU (ι (Uᗮ.orthogonalProjectionOnto x₀)), hP.2.1, ΔF, ψ,
      hdim0, hfix_all, hF_to_H, hΔF, hTF, hsurj, hker⟩
  · -- Part (3a): negOrth n ∈ pointGroup Γ → 1 ≤ Nat.card fpfLift
    intro hneg
    rcases hneg with ⟨γ₀, hγ₀Γ, hγ₀lin⟩
    have hγ₀U : γ₀ ∈ ΓU := ⟨hγ₀Γ, ⟨γ₀, hγ₀Γ, rfl⟩, fun v hv => by
      rw [hγ₀lin]; change -v ∈ U; exact U.neg_mem hv⟩
    let γU₀ : ΓU := ⟨γ₀, hγ₀U⟩
    let h₀ := projHom γU₀
    have hh₀_lin : linearPart h₀.1 = negOrth (n - d) := by
      apply LinearIsometryEquiv.ext; intro y
      change linearPart (projIsom ι γ₀ hγ₀U.2.2) y = negOrth (n - d) y
      rw [linearPart_projIsom_apply]
      have : (⟨linearPart γ₀ (ι.symm y).1, orth_preserves_perp hγ₀U.2.2 _ (ι.symm y).2⟩ : Uᗮ) = -(ι.symm y) := by
        apply Subtype.ext; change linearPart γ₀ (ι.symm y).1 = -(ι.symm y).1; rw [hγ₀lin]; rfl
      rw [this, map_neg, ι.apply_symm_apply]; rfl
    let a₀ : Euc (n - d) := ((2 : ℝ)⁻¹) • h₀.1 0
    have ha₀_fix : h₀.1 a₀ = a₀ := by
      rw [isom_apply_eq h₀.1 a₀, hh₀_lin]
      change -(((2 : ℝ)⁻¹) • h₀.1 0) + h₀.1 0 = ((2 : ℝ)⁻¹) • h₀.1 0
      rw [← neg_smul]
      have h1 : (-(2 : ℝ)⁻¹ + 1) • h₀.1 0 = ((2 : ℝ)⁻¹) • h₀.1 0 := by
        congr 1; norm_num
      rw [add_smul, one_smul] at h1
      exact h1
    let Hbar₀ := pointStab ΓbarU a₀
    have hHbar₀_bot : fixDir Hbar₀ = ⊥ := by
      rw [eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]
      have h1 := hv h₀ ha₀_fix
      rw [hh₀_lin] at h1
      have h2 : (-v : Euc (n - d)) = v := h1
      have h3 : (2 : ℝ) • v = 0 := by
        rw [two_smul]; exact add_eq_zero_iff_neg_eq.mpr h2
      exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
    have hHbar₀_max : IsMaximalFinite ΓbarU Hbar₀ :=
      isMaximalFinite_pointStab_of_fixDir_bot hCrystBar.1 a₀ hHbar₀_bot
    let c₀ : {c : MaxFiniteClasses ΓbarU // classDim c = 0} :=
      ⟨Quotient.mk (conjSetoid ΓbarU) ⟨Hbar₀, hHbar₀_max⟩,
        by change fixDim Hbar₀ = 0; rw [fixDim, hHbar₀_bot]; exact finrank_bot ℝ _⟩
    have hc₀_mem : c₀ ∈ {c : {c : MaxFiniteClasses ΓbarU // classDim c = 0} |
        ∃ (Hbar : Subgroup ΓbarU) (hH : IsMaximalFinite ΓbarU Hbar),
          Quotient.mk (conjSetoid ΓbarU) ⟨Hbar, hH⟩ = c.1 ∧
          ∃ (γ : ΓU), projHom γ ∈ Hbar ∧ ∀ v ∈ U, linearPart γ.1 v = v → v = 0} := by
      refine ⟨Hbar₀, hHbar₀_max, rfl, γU₀, ha₀_fix, fun v _ hv => ?_⟩
      rw [hγ₀lin] at hv
      have h2 : (-v : Euc n) = v := hv
      have h3 : (2 : ℝ) • v = 0 := by
        rw [two_smul]; exact add_eq_zero_iff_neg_eq.mpr h2
      exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
    have hne : Nonempty ({c : {c : MaxFiniteClasses ΓbarU // classDim c = 0} |
        ∃ (Hbar : Subgroup ΓbarU) (hH : IsMaximalFinite ΓbarU Hbar),
          Quotient.mk (conjSetoid ΓbarU) ⟨Hbar, hH⟩ = c.1 ∧
          ∃ (γ : ΓU), projHom γ ∈ Hbar ∧ ∀ v ∈ U, linearPart γ.1 v = v → v = 0} : Set _) :=
      ⟨⟨c₀, hc₀_mem⟩⟩
    exact Nat.card_pos
  · -- Part (3b): trivial kernel ⇒ negLift ⊆ fpfLift ⇒ card MdU + card negLift ≤ N ΓbarU
    classical
    intro hneg htriv
    let negLift : Set {c : MaxFiniteClasses ΓbarU // classDim c = 0} :=
      {c | ∃ (Hbar : Subgroup ΓbarU) (hH : IsMaximalFinite ΓbarU Hbar),
        Quotient.mk (conjSetoid ΓbarU) ⟨Hbar, hH⟩ = c.1 ∧
        ∃ h ∈ Hbar, linearPart h.1 = negOrth (n - d)}
    rcases hneg with ⟨γ₀, hγ₀Γ, hγ₀lin⟩
    have hγ₀U : γ₀ ∈ ΓU := ⟨hγ₀Γ, ⟨γ₀, hγ₀Γ, rfl⟩, fun v hv => by
      rw [hγ₀lin]; change -v ∈ U; exact U.neg_mem hv⟩
    have hsub : negLift ⊆ fpfLift := by
      rintro c ⟨Hbar, hH, hceq, h, hhH, hhlin⟩
      rcases hproj_surj h with ⟨γ, rfl⟩
      refine ⟨Hbar, hH, hceq, γ, hhH, fun v _ hv => ?_⟩
      -- Show linearPart (γ₀⁻¹ * γ.1) acts trivially on Uᗮ, hence = 1, so linearPart γ.1 = -I!
      have hdiff_mem : (linearPart γ₀)⁻¹ * linearPart γ.1 ∈ GU :=
        GU.mul_mem (GU.inv_mem hγ₀U.2) γ.2.2
      have hdiff_id : (linearPart γ₀)⁻¹ * linearPart γ.1 = 1 := by
        apply htriv _ hdiff_mem
        intro w hw
        have hy := linearPart_projIsom_apply ι γ.1 γ.2.2.2 (ι ⟨w, hw⟩)
        change linearPart (projHom γ).1 (ι ⟨w, hw⟩) = _ at hy
        rw [hhlin, ι.symm_apply_apply] at hy
        have hw_neg : linearPart γ.1 w = -w := by
          have h1 : ι ⟨linearPart γ.1 w, orth_preserves_perp γ.2.2.2 w hw⟩ = ι (-⟨w, hw⟩) := by
            rw [map_neg, ← hy]; rfl
          exact congrArg Subtype.val (ι.injective h1)
        change (linearPart γ₀)⁻¹ (linearPart γ.1 w) = w
        rw [hw_neg, hγ₀lin]
        have hneg_inv : (negOrth n)⁻¹ = negOrth n := by
          apply LinearIsometryEquiv.ext; intro z
          apply (negOrth n).injective
          change (negOrth n) ((negOrth n).symm z) = -(-z)
          rw [LinearIsometryEquiv.apply_symm_apply, neg_neg]
        rw [hneg_inv]; change -(-w) = w; simp
      have hγ_neg : linearPart γ.1 = negOrth n := by
        calc linearPart γ.1 = linearPart γ₀ * ((linearPart γ₀)⁻¹ * linearPart γ.1) := by group
          _ = linearPart γ₀ * 1 := by rw [hdiff_id]
          _ = negOrth n := by rw [mul_one, hγ₀lin]
      rw [hγ_neg] at hv
      have h2 : (-v : Euc n) = v := hv
      have h3 : (2 : ℝ) • v = 0 := by
        rw [two_smul]; exact add_eq_zero_iff_neg_eq.mpr h2
      exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
    have hle_fpf : Nat.card negLift ≤ Nat.card fpfLift := by
      let _ : Fintype {c : MaxFiniteClasses ΓbarU // classDim c = 0} := Fintype.ofFinite _
      exact Nat.card_le_card_of_injective (fun x : negLift => (⟨x.1, hsub x.2⟩ : fpfLift))
        (fun x y h => Subtype.ext (congrArg (Subtype.val : fpfLift → _) h))
    have hcard_fpf := hPart1.2.1
    change Nat.card MdU + Nat.card negLift ≤ N ΓbarU
    omega

end LebedevaOrbifolds.Proofs
