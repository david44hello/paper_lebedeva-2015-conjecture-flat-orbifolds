module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Basic
public import LebedevaOrbifolds.Defs.ExternalHyps
public import LebedevaOrbifolds.Proofs.LaneBHelpers
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

/-!
# Unconditional Proof of the 3D Cubic Point-Group Classification

This module proves `CubicPointGroupClassProp Γ` unconditionally from Lean's
standard foundations: every `ℚ`-irreducible 3-dimensional cocompact
crystallographic group `Γ ≤ Isom(E^3)` has point group conjugate in `O(3)` to
a subgroup between `cubicA4` and `cubicOh`.

The proof proceeds in five self-contained stages:
1. 3D orthonormal frames, cross products, and `Orth 3` frame constructors.
2. Determinant, trace, and the `SO(3)` rotation structure (every `g ∈ SO(3)`
   fixes a unit axis, acts as a 2D rotation `(a, c)` on its orthogonal plane,
   has trace `1 + 2a`, and has cyclic point stabilizers via `ℂ`).
3. Crystallographic restriction (`orderOf g ∈ {1, 2, 3, 4, 6}` for `g ∈ G⁺`)
   and non-existence of any invariant 1D real line for `G` and `G⁺`.
4. Klein--Burnside pole-counting equation on the unit sphere `S^2`, forcing
   `|G⁺| = 12` (orbit stabilizer types `(2, 3, 3)`) or `|G⁺| = 24` (`(2, 3, 4)`).
5. Extraction of the canonical orthogonal 3-axis frame `U : Orth 3` satisfying
   `cubicA4 ≤ U * G * U⁻¹ ≤ cubicOh` in both cases.
-/

namespace LebedevaOrbifolds.Proofs

open LebedevaOrbifolds
open LebedevaOrbifolds.Proofs.LaneB

/-! ### 1. 3D Orthonormal Frames and Cross Product Helpers -/

theorem pow_three_eq {M : Type*} [Monoid M] (x : M) : x ^ 3 = x * (x * x) := by
  rw [pow_succ', pow_two]

theorem pow_four_eq {M : Type*} [Monoid M] (x : M) : x ^ 4 = (x * x) * (x * x) := by
  rw [pow_succ', pow_succ', pow_two, mul_assoc]

theorem pow_six_eq {M : Type*} [Monoid M] (x : M) : x ^ 6 = x ^ 3 * x ^ 3 := by
  rw [← pow_add]

/-- Explicit 3D cross product on `Euc 3`. -/
noncomputable def cross3 (x y : Euc 3) : Euc 3 :=
  WithLp.toLp 2 ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

theorem inner_euc3 (x y : Euc 3) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp
  ring

theorem norm_sq_euc3 (x : Euc 3) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euc3]
  ring

theorem inner_cross3_left (x y : Euc 3) : inner ℝ (cross3 x y) x = 0 := by
  rw [inner_euc3]
  simp [cross3]
  ring

theorem inner_cross3_right (x y : Euc 3) : inner ℝ (cross3 x y) y = 0 := by
  rw [inner_euc3]
  simp [cross3]
  ring

theorem norm_sq_cross3 (x y : Euc 3) :
    ‖cross3 x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - (inner ℝ x y) ^ 2 := by
  rw [norm_sq_euc3, norm_sq_euc3, norm_sq_euc3, inner_euc3]
  simp [cross3]
  ring

theorem unit_ne_zero {u : Euc 3} (hu : ‖u‖ = 1) : u ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at hu
  norm_num at hu

theorem unit_ne_neg {u : Euc 3} (hu : ‖u‖ = 1) : u ≠ -u := by
  intro h0
  have h2 : (2 : ℝ) • u = 0 := by
    calc (2 : ℝ) • u = u + u := by module
      _ = u + (-u) := by nth_rw 2 [h0]
      _ = 0 := add_neg_cancel u
  exact unit_ne_zero hu ((smul_eq_zero.mp h2).resolve_left (by norm_num))

/-- An orthonormal triple `(u, v, w)` in `Euc 3`. -/
def IsOrthonormalTriple (u v w : Euc 3) : Prop :=
  ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
  inner ℝ u v = 0 ∧ inner ℝ u w = 0 ∧ inner ℝ v w = 0

/-- Every unit vector `u ∈ Euc 3` extends to an orthonormal triple `(u, v, w)`. -/
theorem exists_orthonormalTriple (u : Euc 3) (hu : ‖u‖ = 1) :
    ∃ v w : Euc 3, IsOrthonormalTriple u v w := by
  let e0 : Euc 3 := WithLp.toLp 2 ![1, 0, 0]
  let e1 : Euc 3 := WithLp.toLp 2 ![0, 1, 0]
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have := norm_sq_euc3 u
    rw [hu, one_pow] at this
    linarith
  have hsum : ‖cross3 u e0‖ ^ 2 + ‖cross3 u e1‖ ^ 2 ≥ 1 := by
    rw [norm_sq_euc3, norm_sq_euc3]
    simp [cross3, e0, e1]
    nlinarith
  have hex : ∃ v0 : Euc 3, v0 ≠ 0 ∧ inner ℝ u v0 = 0 := by
    by_cases h0 : cross3 u e0 = 0
    · refine ⟨cross3 u e1, ?_, ?_⟩
      · intro h1
        rw [h0, h1, norm_zero] at hsum
        norm_num at hsum
      · rw [real_inner_comm]
        exact inner_cross3_left u e1
    · refine ⟨cross3 u e0, h0, ?_⟩
      rw [real_inner_comm]
      exact inner_cross3_left u e0
  rcases hex with ⟨v0, hv0_ne, huv0⟩
  let v : Euc 3 := ‖v0‖⁻¹ • v0
  have hv_norm : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v0)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0_ne)]
  have huv : inner ℝ u v = 0 := by
    dsimp [v]
    rw [inner_smul_right, huv0, mul_zero]
  let w : Euc 3 := cross3 u v
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by
      dsimp [w]
      rw [norm_sq_cross3, hu, hv_norm, huv]
      ring
    nlinarith [norm_nonneg w]
  have huw : inner ℝ u w = 0 := by
    rw [real_inner_comm]
    exact inner_cross3_left u v
  have hvw : inner ℝ v w = 0 := by
    rw [real_inner_comm]
    exact inner_cross3_right u v
  exact ⟨v, w, hu, hv_norm, hw_norm, huv, huw, hvw⟩

/-- Orthogonal linear map sending the standard basis to an orthonormal triple `(u, v, w)`. -/
noncomputable def orthOfTriple {u v w : Euc 3} (h : IsOrthonormalTriple u v w) : Orth 3 :=
  let toF : Euc 3 →ₗ[ℝ] Euc 3 :=
    { toFun := fun x => x 0 • u + x 1 • v + x 2 • w
      map_add' := fun x y => by
        simp only [PiLp.add_apply, add_smul]
        abel
      map_smul' := fun c x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  let invF : Euc 3 →ₗ[ℝ] Euc 3 :=
    { toFun := fun x => WithLp.toLp 2 ![inner ℝ x u, inner ℝ x v, inner ℝ x w]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [inner_add_left]
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [inner_smul_left] }
  have hnorm : ∀ x : Euc 3, ‖toF x‖ = ‖x‖ := fun x => by
    have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, h.1, one_pow]
    have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, h.2.1, one_pow]
    have hww : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, h.2.2.1, one_pow]
    have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact h.2.2.2.1
    have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact h.2.2.2.2.1
    have hwv : inner ℝ w v = 0 := by rw [real_inner_comm]; exact h.2.2.2.2.2
    have hsq : ‖toF x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, norm_sq_euc3]
      dsimp [toF]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, huu, hvv, hww, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, hvu, hwu, hwv]
      ring
    nlinarith [norm_nonneg (toF x), norm_nonneg x]
  have hleft : Function.LeftInverse invF toF := fun x => by
    have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact h.2.2.2.1
    have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact h.2.2.2.2.1
    have hwv : inner ℝ w v = 0 := by rw [real_inner_comm]; exact h.2.2.2.2.2
    ext i
    fin_cases i <;>
      simp [invF, toF, inner_add_left, inner_smul_left, h.1, h.2.1, h.2.2.1,
        h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, hvu, hwu, hwv]
  have hsurj : Function.Surjective toF := by
    have hinj : Function.Injective toF := hleft.injective
    exact LinearMap.injective_iff_surjective.mp hinj
  have hright : Function.RightInverse invF toF := fun y => by
    rcases hsurj y with ⟨x, rfl⟩
    rw [hleft x]
  { toLinearEquiv := LinearEquiv.ofLinearMap toF invF (LinearMap.ext hright) (LinearMap.ext hleft)
    norm_map' := hnorm }

theorem orthOfTriple_apply {u v w : Euc 3} (h : IsOrthonormalTriple u v w) (x : Euc 3) :
    orthOfTriple h x = x 0 • u + x 1 • v + x 2 • w :=
  rfl

theorem orthOfTriple_symm_apply {u v w : Euc 3} (h : IsOrthonormalTriple u v w) (x : Euc 3) :
    (orthOfTriple h).symm x = WithLp.toLp 2 ![inner ℝ x u, inner ℝ x v, inner ℝ x w] :=
  rfl

theorem orthOfTriple_inv_apply {u v w : Euc 3} (h : IsOrthonormalTriple u v w) (x : Euc 3) :
    (orthOfTriple h)⁻¹ x = WithLp.toLp 2 ![inner ℝ x u, inner ℝ x v, inner ℝ x w] :=
  rfl

theorem euc3_expand_triple {u v w : Euc 3} (h : IsOrthonormalTriple u v w) (x : Euc 3) :
    x = inner ℝ x u • u + inner ℝ x v • v + inner ℝ x w • w := by
  have h1 : orthOfTriple h ((orthOfTriple h).symm x) = x := (orthOfTriple h).apply_symm_apply x
  rw [orthOfTriple_apply, orthOfTriple_symm_apply] at h1
  simpa using h1.symm

/-- Standard orthonormal basis of `Euc 3` as a `Module.Basis`. -/
noncomputable def stdBasis3 : Module.Basis (Fin 3) ℝ (Euc 3) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

theorem stdBasis3_apply (i j : Fin 3) :
    stdBasis3 i j = if j = i then (1 : ℝ) else 0 := by
  simp [stdBasis3, EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- Basis of `Euc 3` built from an orthonormal triple `(u, v, w)`. -/
noncomputable def basisOfTriple {u v w : Euc 3} (h : IsOrthonormalTriple u v w) :
    Module.Basis (Fin 3) ℝ (Euc 3) :=
  stdBasis3.map (orthOfTriple h).toLinearEquiv

theorem basisOfTriple_zero {u v w : Euc 3} (h : IsOrthonormalTriple u v w) :
    basisOfTriple h 0 = u := by
  simp [basisOfTriple, orthOfTriple_apply, stdBasis3_apply]

theorem basisOfTriple_one {u v w : Euc 3} (h : IsOrthonormalTriple u v w) :
    basisOfTriple h 1 = v := by
  simp [basisOfTriple, orthOfTriple_apply, stdBasis3_apply]

theorem basisOfTriple_two {u v w : Euc 3} (h : IsOrthonormalTriple u v w) :
    basisOfTriple h 2 = w := by
  simp [basisOfTriple, orthOfTriple_apply, stdBasis3_apply]

theorem basisOfTriple_repr_zero {u v w : Euc 3} (h : IsOrthonormalTriple u v w) (x : Euc 3) :
    (basisOfTriple h).repr x 0 = inner ℝ x u := by
  simp [basisOfTriple, stdBasis3, EuclideanSpace.basisFun_repr, orthOfTriple_symm_apply]

theorem basisOfTriple_repr_one {u v w : Euc 3} (h : IsOrthonormalTriple u v w) (x : Euc 3) :
    (basisOfTriple h).repr x 1 = inner ℝ x v := by
  simp [basisOfTriple, stdBasis3, EuclideanSpace.basisFun_repr, orthOfTriple_symm_apply]

theorem basisOfTriple_repr_two {u v w : Euc 3} (h : IsOrthonormalTriple u v w) (x : Euc 3) :
    (basisOfTriple h).repr x 2 = inner ℝ x w := by
  simp [basisOfTriple, stdBasis3, EuclideanSpace.basisFun_repr, orthOfTriple_symm_apply]

/-! ### 2. Determinant, Trace, and `SO(3)` Rotation Structure -/

/-- Determinant of an orthogonal transformation in `O(3)`. -/
noncomputable def detOrth (g : Orth 3) : ℝ :=
  LinearMap.det g.toLinearMap

/-- Trace of an orthogonal transformation in `O(3)`. -/
noncomputable def traceOrth (g : Orth 3) : ℝ :=
  LinearMap.trace ℝ (Euc 3) g.toLinearMap

theorem detOrth_one : detOrth 1 = 1 := by
  change LinearMap.det (LinearMap.id : Euc 3 →ₗ[ℝ] Euc 3) = 1
  exact LinearMap.det_id

theorem detOrth_mul (g h : Orth 3) : detOrth (g * h) = detOrth g * detOrth h := by
  change LinearMap.det (g.toLinearMap.comp h.toLinearMap) = _
  rw [LinearMap.det_comp]
  rfl

theorem detOrth_inv (g : Orth 3) : detOrth g⁻¹ = (detOrth g)⁻¹ := by
  have h1 : detOrth g * detOrth g⁻¹ = 1 := by
    rw [← detOrth_mul, mul_inv_cancel, detOrth_one]
  exact eq_inv_of_mul_eq_one_right h1

theorem toMatrix_stdBasis3_transpose_mul_self (g : Orth 3) :
    (LinearMap.toMatrix stdBasis3 stdBasis3 g.toLinearMap).transpose *
      LinearMap.toMatrix stdBasis3 stdBasis3 g.toLinearMap = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
  simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  have hrepr : ∀ (k : Fin 3) (x : Euc 3), stdBasis3.repr x k = x k := fun k x => by
    simp [stdBasis3, EuclideanSpace.basisFun_repr]
  simp only [hrepr]
  have hinner : inner ℝ (g (stdBasis3 i)) (g (stdBasis3 j)) =
      inner ℝ (stdBasis3 i) (stdBasis3 j) := g.inner_map_map _ _
  rw [inner_euc3, inner_euc3] at hinner
  change g (stdBasis3 i) 0 * g (stdBasis3 j) 0 +
      g (stdBasis3 i) 1 * g (stdBasis3 j) 1 +
      g (stdBasis3 i) 2 * g (stdBasis3 j) 2 = if i = j then 1 else 0
  rw [hinner]
  fin_cases i <;> fin_cases j <;> simp [stdBasis3_apply]

theorem toMatrix_stdBasis3_mul_transpose_self (g : Orth 3) :
    LinearMap.toMatrix stdBasis3 stdBasis3 g.toLinearMap *
      (LinearMap.toMatrix stdBasis3 stdBasis3 g.toLinearMap).transpose = 1 := by
  let A := LinearMap.toMatrix stdBasis3 stdBasis3 g.toLinearMap
  let B := LinearMap.toMatrix stdBasis3 stdBasis3 g⁻¹.toLinearMap
  have hAB : A * B = 1 := by
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id (v₁ := stdBasis3)]
    congr 1
    apply LinearMap.ext
    intro x
    exact g.apply_symm_apply x
  have hAtA : A.transpose * A = 1 := toMatrix_stdBasis3_transpose_mul_self g
  have hB_eq : B = A.transpose := by
    calc B = 1 * B := (one_mul B).symm
      _ = (A.transpose * A) * B := by rw [hAtA]
      _ = A.transpose * (A * B) := Matrix.mul_assoc _ _ _
      _ = A.transpose * 1 := by rw [hAB]
      _ = A.transpose := mul_one _
  rw [← hB_eq]
  exact hAB

theorem detOrth_sq_eq_one (g : Orth 3) : detOrth g ^ 2 = 1 := by
  let A := LinearMap.toMatrix stdBasis3 stdBasis3 g.toLinearMap
  have hdet : detOrth g = A.det := (LinearMap.det_toMatrix stdBasis3 g.toLinearMap).symm
  have h1 : (A.transpose * A).det = 1 := by
    rw [toMatrix_stdBasis3_transpose_mul_self g, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_transpose] at h1
  rw [hdet, sq]
  exact h1

theorem detOrth_eq_one_or_neg_one (g : Orth 3) : detOrth g = 1 ∨ detOrth g = -1 := by
  have h := detOrth_sq_eq_one g
  rcases sq_eq_one_iff.mp h with h1 | h2
  · exact Or.inl h1
  · exact Or.inr h2

/-- Every proper rotation `g ∈ SO(3)` fixes a unit vector `u ∈ Euc 3`. -/
theorem exists_unit_fixed_of_det_eq_one {g : Orth 3} (hg : detOrth g = 1) :
    ∃ u : Euc 3, ‖u‖ = 1 ∧ g u = u := by
  let A := LinearMap.toMatrix stdBasis3 stdBasis3 g.toLinearMap
  have hAAt : A * A.transpose = 1 := toMatrix_stdBasis3_mul_transpose_self g
  have hdetA : A.det = 1 := by
    rw [LinearMap.det_toMatrix stdBasis3 g.toLinearMap]
    exact hg
  have hdet_sub : (A - 1).det = 0 := by
    have hmul : A - 1 = A * (1 - A.transpose) := by
      rw [mul_sub, mul_one, hAAt]
    have h1 : (A - 1).det = (1 - A).det := by
      conv_lhs => rw [hmul]
      rw [Matrix.det_mul, hdetA, one_mul, ← Matrix.det_transpose, Matrix.transpose_sub,
        Matrix.transpose_one, Matrix.transpose_transpose]
    have h2 : (1 - A).det = -(A - 1).det := by
      have : (1 - A : Matrix (Fin 3) (Fin 3) ℝ) = (-1 : ℝ) • (A - 1) := by
        ext i j; simp
      rw [this, Matrix.det_smul, Fintype.card_fin]
      norm_num
    linarith
  let f : Euc 3 →ₗ[ℝ] Euc 3 := g.toLinearMap - LinearMap.id
  have hdet_lm : LinearMap.det f = 0 := by
    rw [← LinearMap.det_toMatrix stdBasis3, map_sub, LinearMap.toMatrix_id]
    exact hdet_sub
  have hker : LinearMap.ker f ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hbot
    have hbij : Function.Bijective f := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e : Euc 3 ≃ₗ[ℝ] Euc 3 := LinearEquiv.ofBijective f hbij
    have h1 : LinearMap.det e.symm.toLinearMap * LinearMap.det f = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp : e.symm.toLinearMap.comp f = LinearMap.id :=
        LinearMap.ext fun x => e.symm_apply_apply x
      rw [hcomp, LinearMap.det_id]
    rw [hdet_lm, mul_zero] at h1
    norm_num at h1
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hgx : g x = x := sub_eq_zero.mp hx_mem
  refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]
  · rw [map_smul, hgx]

/-- Matrix structure of `g ∈ SO(3)` in any orthonormal triple `(u, v, w)` with `g u = u`. -/
theorem so3_action_on_frame {g : Orth 3} (hg : detOrth g = 1)
    {u v w : Euc 3} (hT : IsOrthonormalTriple u v w) (hgu : g u = u) :
    let a := inner ℝ (g v) v
    let c := inner ℝ (g v) w
    g v = a • v + c • w ∧
    g w = (-c) • v + a • w ∧
    a ^ 2 + c ^ 2 = 1 ∧
    traceOrth g = 1 + 2 * a := by
  intro a c
  have hgv_u : inner ℝ (g v) u = 0 := by
    rw [← hgu, g.inner_map_map, real_inner_comm]
    exact hT.2.2.2.1
  have hgw_u : inner ℝ (g w) u = 0 := by
    rw [← hgu, g.inner_map_map, real_inner_comm]
    exact hT.2.2.2.2.1
  let b := inner ℝ (g w) v
  let d := inner ℝ (g w) w
  have hgv : g v = a • v + c • w := by
    have := euc3_expand_triple hT (g v)
    rw [hgv_u, zero_smul, zero_add] at this
    exact this
  have hgw : g w = b • v + d • w := by
    have := euc3_expand_triple hT (g w)
    rw [hgw_u, zero_smul, zero_add] at this
    exact this
  have hac : a ^ 2 + c ^ 2 = 1 := by
    have hnorm : ‖g v‖ ^ 2 = 1 := by rw [g.norm_map, hT.2.1, one_pow]
    have h1 : inner ℝ (g v) (g v) = 1 := by rw [real_inner_self_eq_norm_sq, hnorm]
    have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hT.2.1, one_pow]
    have hww : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hT.2.2.1, one_pow]
    have hwv : inner ℝ w v = 0 := by rw [real_inner_comm]; exact hT.2.2.2.2.2
    rw [hgv, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right] at h1
    simp only [conj_trivial, hvv, hww, hT.2.2.2.2.2, hwv] at h1
    nlinarith
  have hbd : b ^ 2 + d ^ 2 = 1 := by
    have hnorm : ‖g w‖ ^ 2 = 1 := by rw [g.norm_map, hT.2.2.1, one_pow]
    have h1 : inner ℝ (g w) (g w) = 1 := by rw [real_inner_self_eq_norm_sq, hnorm]
    have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hT.2.1, one_pow]
    have hww : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hT.2.2.1, one_pow]
    have hwv : inner ℝ w v = 0 := by rw [real_inner_comm]; exact hT.2.2.2.2.2
    rw [hgw, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right] at h1
    simp only [conj_trivial, hvv, hww, hT.2.2.2.2.2, hwv] at h1
    nlinarith
  let B := basisOfTriple hT
  let M := LinearMap.toMatrix B B g.toLinearMap
  have hM00 : M 0 0 = 1 := by
    simp [M, B, LinearMap.toMatrix_apply, basisOfTriple_zero, basisOfTriple_repr_zero, hgu, hT.1]
  have hM10 : M 1 0 = 0 := by
    simp [M, B, LinearMap.toMatrix_apply, basisOfTriple_zero, basisOfTriple_repr_one, hgu,
      hT.2.2.2.1]
  have hM20 : M 2 0 = 0 := by
    simp [M, B, LinearMap.toMatrix_apply, basisOfTriple_zero, basisOfTriple_repr_two, hgu,
      hT.2.2.2.2.1]
  have hM01 : M 0 1 = 0 := by
    simp [M, B, LinearMap.toMatrix_apply, basisOfTriple_one, basisOfTriple_repr_zero, hgv_u]
  have hM11 : M 1 1 = a := by
    simp [M, B, LinearMap.toMatrix_apply, basisOfTriple_one, basisOfTriple_repr_one, a]
  have hM21 : M 2 1 = c := by
    simp [M, B, LinearMap.toMatrix_apply, basisOfTriple_one, basisOfTriple_repr_two, c]
  have hM02 : M 0 2 = 0 := by
    simp [M, B, LinearMap.toMatrix_apply, basisOfTriple_two, basisOfTriple_repr_zero, hgw_u]
  have hM12 : M 1 2 = b := by
    simp [M, B, LinearMap.toMatrix_apply, basisOfTriple_two, basisOfTriple_repr_one, b]
  have hM22 : M 2 2 = d := by
    simp [M, B, LinearMap.toMatrix_apply, basisOfTriple_two, basisOfTriple_repr_two, d]
  have hdetM : M.det = 1 := by
    rw [LinearMap.det_toMatrix B g.toLinearMap]
    exact hg
  have had_bc : a * d - b * c = 1 := by
    rw [Matrix.det_fin_three] at hdetM
    rw [hM00, hM10, hM20, hM01, hM11, hM21, hM02, hM12, hM22] at hdetM
    linarith
  have hda : d = a := by
    nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
  have hbc : b = -c := by
    nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
  have htr : traceOrth g = 1 + 2 * a := by
    rw [traceOrth, LinearMap.trace_eq_matrix_trace ℝ B g.toLinearMap, Matrix.trace,
      Fin.sum_univ_three]
    change M 0 0 + M 1 1 + M 2 2 = 1 + 2 * a
    rw [hM00, hM11, hM22, hda]
    ring
  refine ⟨hgv, ?_, hac, htr⟩
  rw [hgw, hbc, hda]

/-- Two `Orth 3` maps agreeing on an orthonormal triple are equal. -/
theorem orth_eq_of_triple {u v w : Euc 3} (hT : IsOrthonormalTriple u v w)
    {f₁ f₂ : Orth 3} (h1 : f₁ u = f₂ u) (h2 : f₁ v = f₂ v) (h3 : f₁ w = f₂ w) : f₁ = f₂ := by
  apply LinearIsometryEquiv.ext
  intro x
  have hx := euc3_expand_triple hT x
  rw [hx]
  simp only [map_add, map_smul, h1, h2, h3]

/-- A non-identity `g ∈ SO(3)` fixing a unit vector `u` fixes ONLY `u` and `-u` on `S^2`. -/
theorem fixed_unit_eq_pm {g : Orth 3} (hg : detOrth g = 1) (hne : g ≠ 1)
    {u : Euc 3} (hu : ‖u‖ = 1) (hgu : g u = u) {p : Euc 3} (hp : ‖p‖ = 1) (hgp : g p = p) :
    p = u ∨ p = -u := by
  rcases exists_orthonormalTriple u hu with ⟨v, w, hT⟩
  have hact := so3_action_on_frame hg hT hgu
  set a := inner ℝ (g v) v
  set c := inner ℝ (g v) w
  rcases hact with ⟨hgv, hgw, hac, _⟩
  have ha_ne : a ≠ 1 := by
    intro ha1
    have hc0 : c = 0 := by nlinarith
    apply hne
    exact orth_eq_of_triple hT hgu (by rw [hgv, ha1, hc0]; simp) (by rw [hgw, ha1, hc0]; simp)
  set α := inner ℝ p u
  set β := inner ℝ p v
  set γ := inner ℝ p w
  have hp_exp : p = α • u + β • v + γ • w := euc3_expand_triple hT p
  have hgp_exp : g p = α • u + (a * β - c * γ) • v + (c * β + a * γ) • w := by
    conv_lhs => rw [hp_exp]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hgu, hgv, hgw]
    module
  have hβ : β = a * β - c * γ := by
    have h1 := congrArg (fun x => inner ℝ x v) hgp
    have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hT.2.1, one_pow]
    have hwu : inner ℝ w v = 0 := by rw [real_inner_comm]; exact hT.2.2.2.2.2
    rw [hgp_exp] at h1
    conv_rhs at h1 => rw [hp_exp]
    simp only [inner_add_left, inner_smul_left, conj_trivial, hT.2.2.2.1, hvv, hwu] at h1
    linarith
  have hγ : γ = c * β + a * γ := by
    have h1 := congrArg (fun x => inner ℝ x w) hgp
    have hww : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hT.2.2.1, one_pow]
    rw [hgp_exp] at h1
    conv_rhs at h1 => rw [hp_exp]
    simp only [inner_add_left, inner_smul_left, conj_trivial, hT.2.2.2.2.1, hT.2.2.2.2.2,
      hww] at h1
    linarith
  have hβγ : (1 - a) * (β ^ 2 + γ ^ 2) = 0 := by
    have e1 : (1 - a) * β + c * γ = 0 := by linarith
    have e2 : -c * β + (1 - a) * γ = 0 := by linarith
    have hsq1 : ((1 - a) * β + c * γ) ^ 2 + (-c * β + (1 - a) * γ) ^ 2 = 0 := by
      rw [e1, e2]; ring
    have hsq2 : ((1 - a) ^ 2 + c ^ 2) * (β ^ 2 + γ ^ 2) = 0 := by linarith
    have hcoeff : (1 - a) ^ 2 + c ^ 2 = 2 * (1 - a) := by nlinarith
    rw [hcoeff] at hsq2
    linarith
  have ha_le : a ≤ 1 := by nlinarith [sq_nonneg c]
  have ha_lt : 1 - a > 0 := sub_pos.mpr (lt_of_le_of_ne ha_le ha_ne)
  have hsum0 : β ^ 2 + γ ^ 2 = 0 := (mul_eq_zero.mp hβγ).resolve_left (ne_of_gt ha_lt)
  have hβ0 : β = 0 := by nlinarith [sq_nonneg β, sq_nonneg γ]
  have hγ0 : γ = 0 := by nlinarith [sq_nonneg β, sq_nonneg γ]
  have hp_eq : p = α • u := by
    rw [hp_exp, hβ0, hγ0]
    simp
  have hα_sq : α ^ 2 = 1 := by
    have := congrArg (fun x => ‖x‖ ^ 2) hp_eq
    rw [hp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hu] at this
    linarith
  rcases sq_eq_one_iff.mp hα_sq with hα1 | hαm1
  · left; rw [hp_eq, hα1, one_smul]
  · right; rw [hp_eq, hαm1, neg_one_smul]

/-- For an involution `g ∈ SO(3)` (`g ≠ 1, g^2 = 1`) with unit axis `u`,
`g x = -x` holds iff `x` is orthogonal to `u`. -/
theorem order2_neg_iff_orth {g : Orth 3} (hg : detOrth g = 1) (hne : g ≠ 1) (hsq : g * g = 1)
    {u : Euc 3} (hu : ‖u‖ = 1) (hgu : g u = u) (x : Euc 3) :
    g x = -x ↔ inner ℝ x u = 0 := by
  rcases exists_orthonormalTriple u hu with ⟨v, w, hT⟩
  have hact := so3_action_on_frame hg hT hgu
  set a := inner ℝ (g v) v
  set c := inner ℝ (g v) w
  rcases hact with ⟨hgv, hgw, hac, _⟩
  have hg2v : g (g v) = v := by
    have := congrArg (fun f : Orth 3 => f v) hsq
    simpa using this
  have h2a : (a ^ 2 - c ^ 2) • v + (2 * a * c) • w = v := by
    have : g (g v) = (a ^ 2 - c ^ 2) • v + (2 * a * c) • w := by
      rw [hgv, map_add, map_smul, map_smul, hgv, hgw]
      module
    rw [← this, hg2v]
  have h2a_v : a ^ 2 - c ^ 2 = 1 := by
    have h1 := congrArg (fun y => inner ℝ y v) h2a
    have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hT.2.1, one_pow]
    have hwv : inner ℝ w v = 0 := by rw [real_inner_comm]; exact hT.2.2.2.2.2
    simp only [inner_add_left, inner_smul_left, conj_trivial, hvv, hwv] at h1
    linarith
  have hc0 : c = 0 := by nlinarith
  have ha_ne1 : a ≠ 1 := by
    intro ha1
    apply hne
    exact orth_eq_of_triple hT hgu (by rw [hgv, ha1, hc0]; simp) (by rw [hgw, ha1, hc0]; simp)
  have ham1 : a = -1 := by
    have : a ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp this with h1 | hm1
    · exact absurd h1 ha_ne1
    · exact hm1
  have hgv' : g v = -v := by rw [hgv, ham1, hc0]; simp
  have hgw' : g w = -w := by rw [hgw, ham1, hc0]; simp
  have hx := euc3_expand_triple hT x
  have hgx : g x = inner ℝ x u • u - inner ℝ x v • v - inner ℝ x w • w := by
    conv_lhs => rw [hx]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hgu, hgv', hgw']
    module
  constructor
  · intro hneg
    have h1 : inner ℝ (g x) (g u) = inner ℝ (-x) u := by rw [hneg, hgu]
    rw [g.inner_map_map, inner_neg_left] at h1
    linarith
  · intro horth
    rw [hgx, horth]
    conv_rhs => rw [hx, horth]
    module

/-- Helper: applying a 2D rotation `(a, c)` on `span{v, w}` to `p • v + q • w`. -/
theorem rot2_apply {g : Orth 3} {v w : Euc 3} {a c : ℝ}
    (hgv : g v = a • v + c • w) (hgw : g w = (-c) • v + a • w) (p q : ℝ) :
    g (p • v + q • w) = (a * p - c * q) • v + (c * p + a * q) • w := by
  rw [map_add, map_smul, map_smul, hgv, hgw]
  module

/-- Crystallographic restriction in `SO(3)`: if `g ∈ SO(3)` has integer trace,
then `orderOf g ∈ {1, 2, 3, 4, 6}`. -/
theorem orderOf_mem_cryst_of_int_trace {g : Orth 3} (hg : detOrth g = 1)
    (htr : ∃ m : ℤ, traceOrth g = (m : ℝ)) :
    orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 4 ∨ orderOf g = 6 := by
  rcases exists_unit_fixed_of_det_eq_one hg with ⟨u, hu, hgu⟩
  rcases exists_orthonormalTriple u hu with ⟨v, w, hT⟩
  have hact := so3_action_on_frame hg hT hgu
  generalize ha_eq : inner ℝ (g v) v = a at hact
  generalize hc_eq : inner ℝ (g v) w = c at hact
  rcases hact with ⟨hgv, hgw, hac, htr_eq⟩
  rcases htr with ⟨m, hm⟩
  have hm_eq : (m : ℝ) = 1 + 2 * a := by linarith
  have ha_ge : -1 ≤ a := by nlinarith [sq_nonneg c]
  have ha_le : a ≤ 1 := by nlinarith [sq_nonneg c]
  have hm_ge : (-1 : ℤ) ≤ m := by
    have : (-1 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hm_le : m ≤ (3 : ℤ) := by
    have : (m : ℝ) ≤ (3 : ℝ) := by linarith
    exact_mod_cast this
  have hcases : m = 3 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 := by omega
  have hv_ne_neg : v ≠ -v := unit_ne_neg hT.2.1
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · -- m = 3: a = 1, c = 0, g = 1
    have ha1 : a = 1 := by norm_num at hm_eq; linarith
    have hc0 : c = 0 := by nlinarith
    have hg1 : g = 1 :=
      orth_eq_of_triple hT hgu (by rw [hgv, ha1, hc0]; simp) (by rw [hgw, ha1, hc0]; simp)
    left; rw [hg1, orderOf_one]
  · -- m = -1: a = -1, c = 0, order 2
    have ham1 : a = -1 := by norm_num at hm_eq; linarith
    have hc0 : c = 0 := by nlinarith
    have hgv' : g v = -v := by rw [hgv, ham1, hc0]; simp
    have hgw' : g w = -w := by rw [hgw, ham1, hc0]; simp
    have hg2 : g ^ 2 = 1 := by
      rw [sq]
      exact orth_eq_of_triple hT (by simp [hgu]) (by simp [hgv']) (by simp [hgw'])
    have hg_ne1 : g ≠ 1 := by
      intro h1
      have : g v = v := by rw [h1]; rfl
      rw [hgv'] at this
      exact hv_ne_neg this.symm
    right; left
    have hdvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hg2
    have hne1 : orderOf g ≠ 1 := by rwa [ne_eq, orderOf_eq_one_iff]
    have hpos : 0 < orderOf g := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
    have hle : orderOf g ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  · -- m = 0: a = -1/2, c^2 = 3/4, order 3
    have ha : a = -1 / 2 := by norm_num at hm_eq; linarith
    have hcc : c * c = 3 / 4 := by rw [← sq]; rw [ha] at hac; linarith
    have hgv2 : g (g v) = (-1 / 2 : ℝ) • v + (-c) • w := by
      rw [hgv, rot2_apply hgv hgw]
      have h1 : a * a - c * c = -1 / 2 := by rw [ha, hcc]; norm_num
      have h2 : c * a + a * c = -c := by rw [ha]; ring
      rw [h1, h2]
    have hgw2 : g (g w) = c • v + (-1 / 2 : ℝ) • w := by
      rw [hgw, rot2_apply hgv hgw]
      have h1 : a * (-c) - c * a = c := by rw [ha]; ring
      have h2 : c * (-c) + a * a = -1 / 2 := by rw [ha]; linarith [hcc]
      rw [h1, h2]
    have hg3 : g ^ 3 = 1 := by
      rw [pow_three_eq]
      refine orth_eq_of_triple hT (by simp [hgu]) ?_ ?_
      · change g (g (g v)) = v
        rw [hgv2, rot2_apply hgv hgw]
        have h1 : a * (-1 / 2) - c * (-c) = 1 := by rw [ha]; linarith [hcc]
        have h2 : c * (-1 / 2) + a * (-c) = 0 := by rw [ha]; ring
        rw [h1, h2]; simp
      · change g (g (g w)) = w
        rw [hgw2, rot2_apply hgv hgw]
        have h1 : a * c - c * (-1 / 2) = 0 := by rw [ha]; ring
        have h2 : c * c + a * (-1 / 2) = 1 := by rw [ha, hcc]; norm_num
        rw [h1, h2]; simp
    have hg_ne1 : g ≠ 1 := by
      intro h1
      have : inner ℝ (g v) v = 1 := by
        rw [h1]; change inner ℝ v v = 1; rw [real_inner_self_eq_norm_sq, hT.2.1, one_pow]
      rw [ha_eq] at this
      linarith
    right; right; left
    have hdvd : orderOf g ∣ 3 := orderOf_dvd_of_pow_eq_one hg3
    have hne1 : orderOf g ≠ 1 := by rwa [ne_eq, orderOf_eq_one_iff]
    have hpos : 0 < orderOf g := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
    have hle : orderOf g ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    have : orderOf g ≠ 2 := by intro h2; rw [h2] at hdvd; norm_num at hdvd
    omega
  · -- m = 1: a = 0, c^2 = 1, order 4
    have ha : a = 0 := by norm_num at hm_eq; linarith
    have hcc : c * c = 1 := by rw [← sq]; rw [ha] at hac; linarith
    have hgv2 : g (g v) = -v := by
      rw [hgv, rot2_apply hgv hgw]
      have h1 : a * a - c * c = -1 := by rw [ha, hcc]; norm_num
      have h2 : c * a + a * c = 0 := by rw [ha]; ring
      rw [h1, h2]; simp
    have hgw2 : g (g w) = -w := by
      rw [hgw, rot2_apply hgv hgw]
      have h1 : a * (-c) - c * a = 0 := by rw [ha]; ring
      have h2 : c * (-c) + a * a = -1 := by rw [ha]; linarith [hcc]
      rw [h1, h2]; simp
    have hg4 : g ^ 4 = 1 := by
      rw [pow_four_eq]
      refine orth_eq_of_triple hT (by simp [hgu]) ?_ ?_
      · change g (g (g (g v))) = v
        rw [hgv2, map_neg, map_neg, hgv2, neg_neg]
      · change g (g (g (g w))) = w
        rw [hgw2, map_neg, map_neg, hgw2, neg_neg]
    have hg2_ne1 : g ^ 2 ≠ 1 := by
      intro h2
      have : g (g v) = v := by
        have := congrArg (fun f : Orth 3 => f v) h2
        simpa [sq] using this
      rw [hgv2] at this
      exact hv_ne_neg this.symm
    right; right; right; left
    have hdvd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one hg4
    have hpos : 0 < orderOf g := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
    have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    have hne1 : orderOf g ≠ 1 := by
      intro h1; rw [orderOf_eq_one_iff] at h1; exact hg2_ne1 (by simp [h1])
    have hne2 : orderOf g ≠ 2 := by
      intro h2; exact hg2_ne1 (by rw [← h2]; exact pow_orderOf_eq_one g)
    have hne3 : orderOf g ≠ 3 := by intro h3; rw [h3] at hdvd; norm_num at hdvd
    omega
  · -- m = 2: a = 1/2, c^2 = 3/4, order 6
    have ha : a = 1 / 2 := by norm_num at hm_eq; linarith
    have hcc : c * c = 3 / 4 := by rw [← sq]; rw [ha] at hac; linarith
    have hgv2 : g (g v) = (-1 / 2 : ℝ) • v + c • w := by
      rw [hgv, rot2_apply hgv hgw]
      have h1 : a * a - c * c = -1 / 2 := by rw [ha, hcc]; norm_num
      have h2 : c * a + a * c = c := by rw [ha]; ring
      rw [h1, h2]
    have hgw2 : g (g w) = (-c) • v + (-1 / 2 : ℝ) • w := by
      rw [hgw, rot2_apply hgv hgw]
      have h1 : a * (-c) - c * a = -c := by rw [ha]; ring
      have h2 : c * (-c) + a * a = -1 / 2 := by rw [ha]; linarith [hcc]
      rw [h1, h2]
    have hgv3 : g (g (g v)) = -v := by
      rw [hgv2, rot2_apply hgv hgw]
      have h1 : a * (-1 / 2) - c * c = -1 := by rw [ha, hcc]; norm_num
      have h2 : c * (-1 / 2) + a * c = 0 := by rw [ha]; ring
      rw [h1, h2]; simp
    have hgw3 : g (g (g w)) = -w := by
      rw [hgw2, rot2_apply hgv hgw]
      have h1 : a * (-c) - c * (-1 / 2) = 0 := by rw [ha]; ring
      have h2 : c * (-c) + a * (-1 / 2) = -1 := by rw [ha]; linarith [hcc]
      rw [h1, h2]; simp
    have hg6 : g ^ 6 = 1 := by
      rw [pow_six_eq, pow_three_eq]
      refine orth_eq_of_triple hT (by simp [hgu]) ?_ ?_
      · change g (g (g (g (g (g v))))) = v
        rw [hgv3, map_neg, map_neg, map_neg, hgv3, neg_neg]
      · change g (g (g (g (g (g w))))) = w
        rw [hgw3, map_neg, map_neg, map_neg, hgw3, neg_neg]
    have hg2_ne1 : g ^ 2 ≠ 1 := by
      intro h2
      have h1 : inner ℝ (g (g v)) v = 1 := by
        have hvv : g (g v) = v := by
          have := congrArg (fun f : Orth 3 => f v) h2
          simpa [sq] using this
        rw [hvv, real_inner_self_eq_norm_sq, hT.2.1, one_pow]
      rw [hgv2, inner_add_left, inner_smul_left, inner_smul_left] at h1
      have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hT.2.1, one_pow]
      have hwv : inner ℝ w v = 0 := by rw [real_inner_comm]; exact hT.2.2.2.2.2
      simp only [conj_trivial, hvv, hwv] at h1
      linarith
    have hg3_ne1 : g ^ 3 ≠ 1 := by
      intro h3
      have : g (g (g v)) = v := by
        have := congrArg (fun f : Orth 3 => f v) ((pow_three_eq g).symm.trans h3)
        simpa using this
      rw [hgv3] at this
      exact hv_ne_neg this.symm
    right; right; right; right
    have hdvd : orderOf g ∣ 6 := orderOf_dvd_of_pow_eq_one hg6
    have hpos : 0 < orderOf g := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
    have hle : orderOf g ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
    have hne1 : orderOf g ≠ 1 := by
      intro h1; rw [orderOf_eq_one_iff] at h1; exact hg2_ne1 (by simp [h1])
    have hne2 : orderOf g ≠ 2 := by
      intro h2; exact hg2_ne1 (by rw [← h2]; exact pow_orderOf_eq_one g)
    have hne3 : orderOf g ≠ 3 := by
      intro h3; apply hg3_ne1; have hp := pow_orderOf_eq_one g; rwa [h3] at hp
    have hne4 : orderOf g ≠ 4 := by intro h4; rw [h4] at hdvd; norm_num at hdvd
    have hne5 : orderOf g ≠ 5 := by intro h5; rw [h5] at hdvd; norm_num at hdvd
    omega

/-- Any finite subgroup of `SO(3)` fixing a unit vector `u` is cyclic. -/
theorem isCyclic_of_so3_fixing_unit {H : Subgroup (Orth 3)} [Finite H]
    (hSO : ∀ h ∈ H, detOrth h = 1) {u : Euc 3} (hu : ‖u‖ = 1)
    (hfix : ∀ h ∈ H, h u = u) : IsCyclic H := by
  rcases exists_orthonormalTriple u hu with ⟨v, w, hT⟩
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hT.2.1, one_pow]
  have hww : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hT.2.2.1, one_pow]
  have hwv : inner ℝ w v = 0 := by rw [real_inner_comm]; exact hT.2.2.2.2.2
  let φ : H →* ℂ :=
    { toFun := fun h => ⟨inner ℝ (h.1 v) v, inner ℝ (h.1 v) w⟩
      map_one' := by
        apply Complex.ext
        · change inner ℝ v v = 1; exact hvv
        · change inner ℝ v w = 0; exact hT.2.2.2.2.2
      map_mul' := fun h₁ h₂ => by
        have ha₁ := so3_action_on_frame (hSO h₁.1 h₁.2) hT (hfix h₁.1 h₁.2)
        have ha₂ := so3_action_on_frame (hSO h₂.1 h₂.2) hT (hfix h₂.1 h₂.2)
        set a₁ := inner ℝ (h₁.1 v) v
        set c₁ := inner ℝ (h₁.1 v) w
        set a₂ := inner ℝ (h₂.1 v) v
        set c₂ := inner ℝ (h₂.1 v) w
        have hmul_v : (h₁ * h₂).1 v = (a₁ * a₂ - c₁ * c₂) • v + (a₁ * c₂ + c₁ * a₂) • w := by
          change h₁.1 (h₂.1 v) = _
          rw [ha₂.1, rot2_apply ha₁.1 ha₁.2.1]
          have him : c₁ * a₂ + a₁ * c₂ = a₁ * c₂ + c₁ * a₂ := by ring
          rw [him]
        apply Complex.ext
        · simp only [Complex.mul_re]
          change inner ℝ ((h₁ * h₂).1 v) v = a₁ * a₂ - c₁ * c₂
          rw [hmul_v, inner_add_left, inner_smul_left, inner_smul_left]
          simp only [conj_trivial, hvv, hwv]
          ring
        · simp only [Complex.mul_im]
          change inner ℝ ((h₁ * h₂).1 v) w = a₁ * c₂ + c₁ * a₂
          rw [hmul_v, inner_add_left, inner_smul_left, inner_smul_left]
          simp only [conj_trivial, hT.2.2.2.2.2, hww]
          ring }
  have hinj : Function.Injective φ := by
    intro h₁ h₂ hEq
    have ha : inner ℝ (h₁.1 v) v = inner ℝ (h₂.1 v) v := congrArg Complex.re hEq
    have hc : inner ℝ (h₁.1 v) w = inner ℝ (h₂.1 v) w := congrArg Complex.im hEq
    have hact₁ := so3_action_on_frame (hSO h₁.1 h₁.2) hT (hfix h₁.1 h₁.2)
    have hact₂ := so3_action_on_frame (hSO h₂.1 h₂.2) hT (hfix h₂.1 h₂.2)
    apply Subtype.ext
    refine orth_eq_of_triple hT ?_ ?_ ?_
    · rw [hfix h₁.1 h₁.2, hfix h₂.1 h₂.2]
    · rw [hact₁.1, hact₂.1, ha, hc]
    · rw [hact₁.2.1, hact₂.2.1, ha, hc]
  exact isCyclic_of_injective_ringHom φ hinj

/-! ### 3. Crystallographic Restriction and Non-Existence of Invariant 1D Lines -/

/-- Every element of `pointGroup Γ` preserves `transLattice Γ`. -/
theorem pointGroup_maps_transLattice {n : ℕ} {Γ : Subgroup (EucIsom n)}
    {g : Orth n} (hg : g ∈ pointGroup Γ) {v : Euc n} (hv : v ∈ transLattice Γ) :
    g v ∈ transLattice Γ := by
  rcases hg with ⟨γ, hγ, rfl⟩
  show transIsom (linearPart γ v) ∈ Γ
  have hconj : γ * transIsom v * γ⁻¹ = transIsom (linearPart γ v) := by
    apply IsometryEquiv.ext
    intro x
    simp only [IsometryEquiv.mul_apply, transIsom_apply]
    have h1 := isom_apply_eq γ (γ⁻¹ x + v)
    have h2 := isom_apply_eq γ (γ⁻¹ x)
    rw [map_add (linearPart γ)] at h1
    have h3 : γ (γ⁻¹ x) = x := γ.apply_symm_apply x
    rw [h3] at h2
    calc γ (γ⁻¹ x + v) = (linearPart γ (γ⁻¹ x) + γ 0) + linearPart γ v := by rw [h1]; abel
      _ = x + linearPart γ v := by rw [← h2]
  rw [← hconj]
  exact Γ.mul_mem (Γ.mul_mem hγ hv) (Γ.inv_mem hγ)

/-- Every element of `pointGroup Γ` preserves `rationalSpace Γ`. -/
theorem pointGroup_maps_rationalSpace {n : ℕ} {Γ : Subgroup (EucIsom n)}
    {g : Orth n} (hg : g ∈ pointGroup Γ) {v : Euc n} (hv : v ∈ rationalSpace Γ) :
    g v ∈ rationalSpace Γ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · intro x hx
    exact Submodule.subset_span (pointGroup_maps_transLattice hg hx)
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro q x _ hx
    rw [← Rat.cast_smul_eq_qsmul ℝ q x, map_smul, Rat.cast_smul_eq_qsmul ℝ q (g x)]
    exact Submodule.smul_mem _ q hx

/-- Every element of `pointGroup Γ` for a 3D cocompact crystallographic group has integer trace. -/
theorem traceOrth_int_of_mem_pointGroup {Γ : Subgroup (EucIsom 3)} (hΓ : IsCocompactCryst Γ)
    {g : Orth 3} (hg : g ∈ pointGroup Γ) :
    ∃ m : ℤ, traceOrth g = (m : ℝ) := by
  rcases exists_latticeBasis_of_cocompact hΓ with ⟨b, hb⟩
  have hbi : ∀ i : Fin 3, b i ∈ transLattice Γ := fun i => by
    rw [hb]
    intro j
    by_cases hji : j = i
    · subst hji; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [hji]⟩
  have hdiag : ∀ i : Fin 3, ∃ k : ℤ, b.repr (g (b i)) i = (k : ℝ) := fun i => by
    have hmem : g (b i) ∈ transLattice Γ := pointGroup_maps_transLattice hg (hbi i)
    exact (hb (g (b i))).mp hmem i
  choose k hk using hdiag
  refine ⟨k 0 + k 1 + k 2, ?_⟩
  rw [traceOrth, LinearMap.trace_eq_matrix_trace ℝ b g.toLinearMap, Matrix.trace,
    Fin.sum_univ_three]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change b.repr (g (b 0)) 0 + b.repr (g (b 1)) 1 + b.repr (g (b 2)) 2 =
    ((k 0 + k 1 + k 2 : ℤ) : ℝ)
  rw [hk 0, hk 1, hk 2]
  push_cast
  rfl

/-- Rotational subgroup `G⁺ = pointGroup Γ ∩ SO(3)`. -/
noncomputable def rotGroup (Γ : Subgroup (EucIsom 3)) : Subgroup (Orth 3) where
  carrier := {g : Orth 3 | g ∈ pointGroup Γ ∧ detOrth g = 1}
  one_mem' := ⟨(pointGroup Γ).one_mem, detOrth_one⟩
  mul_mem' {a b} ha hb := ⟨(pointGroup Γ).mul_mem ha.1 hb.1, by rw [detOrth_mul, ha.2, hb.2, mul_one]⟩
  inv_mem' {a} ha := ⟨(pointGroup Γ).inv_mem ha.1, by rw [detOrth_inv, ha.2, inv_one]⟩

theorem rotGroup_le_pointGroup (Γ : Subgroup (EucIsom 3)) : rotGroup Γ ≤ pointGroup Γ :=
  fun _ hg => hg.1

theorem rotGroup_conj_mem {Γ : Subgroup (EucIsom 3)} {g h : Orth 3}
    (hg : g ∈ pointGroup Γ) (hh : h ∈ rotGroup Γ) :
    g * h * g⁻¹ ∈ rotGroup Γ := by
  refine ⟨(pointGroup Γ).mul_mem ((pointGroup Γ).mul_mem hg hh.1) ((pointGroup Γ).inv_mem hg), ?_⟩
  rw [detOrth_mul, detOrth_mul, detOrth_inv, hh.2, mul_one]
  rcases detOrth_eq_one_or_neg_one g with hd | hd <;> simp [hd]

/-- Every element of `rotGroup Γ` has order in `{1, 2, 3, 4, 6}`. -/
theorem orderOf_mem_of_mem_rotGroup {Γ : Subgroup (EucIsom 3)} (hΓ : IsCocompactCryst Γ)
    {h : Orth 3} (hh : h ∈ rotGroup Γ) :
    orderOf h = 1 ∨ orderOf h = 2 ∨ orderOf h = 3 ∨ orderOf h = 4 ∨ orderOf h = 6 :=
  orderOf_mem_cryst_of_int_trace hh.2 (traceOrth_int_of_mem_pointGroup hΓ hh.1)

/-- `ℚ`-irreducibility in dimension 3 rules out any `G`-invariant 1D real line. -/
theorem no_invariant_line_pointGroup {Γ : Subgroup (EucIsom 3)}
    (hΓ : IsCocompactCryst Γ) (hIrr : IsQIrreducible Γ)
    {v : Euc 3} (hv : ‖v‖ = 1) (hinv : ∀ g ∈ pointGroup Γ, g v = v ∨ g v = -v) : False := by
  classical
  have : Fintype (pointGroup Γ) := hΓ.2.2.fintype
  have hv_ne : v ≠ 0 := unit_ne_zero hv
  let ε : pointGroup Γ → ℚ := fun g => if g.1 v = v then 1 else -1
  have hε_spec : ∀ g : pointGroup Γ, g.1 v = (ε g : ℝ) • v := fun g => by
    dsimp [ε]
    split_ifs with h1
    · simpa using h1
    · rcases hinv g.1 g.2 with h1' | hm1
      · exact absurd h1' h1
      · simpa using hm1
  have hε_mul : ∀ g h : pointGroup Γ, ε (g * h) = ε g * ε h := fun g h => by
    have h1 : (g * h).1 v = (ε (g * h) : ℝ) • v := hε_spec (g * h)
    have h2 : (g * h).1 v = ((ε g * ε h : ℚ) : ℝ) • v := by
      change g.1 (h.1 v) = _
      rw [hε_spec h, map_smul, hε_spec g, smul_smul, Rat.cast_mul, mul_comm]
    rw [h2] at h1
    have hsub : (((ε g * ε h - ε (g * h) : ℚ) : ℝ)) • v = 0 := by
      rw [Rat.cast_sub, sub_smul, sub_eq_zero]
      exact h1
    have hzero : ((ε g * ε h - ε (g * h) : ℚ) : ℝ) = 0 := (smul_eq_zero.mp hsub).resolve_right hv_ne
    have hq : ε g * ε h - ε (g * h) = 0 := by exact_mod_cast hzero
    linarith
  have hε_sq : ∀ g : pointGroup Γ, ε g * ε g = 1 := fun g => by
    dsimp [ε]; split_ifs <;> norm_num
  let P : Euc 3 →ₗ[ℝ] Euc 3 :=
    { toFun := fun w => ∑ g : pointGroup Γ, (ε g : ℝ) • g.1 w
      map_add' := fun x y => by simp [map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, map_smul, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro g _
        rw [smul_comm] }
  have hPv : P v = (Fintype.card (pointGroup Γ) : ℝ) • v := by
    dsimp [P]
    have hterm : ∀ g : pointGroup Γ, (ε g : ℝ) • g.1 v = v := fun g => by
      rw [hε_spec g, smul_smul]
      have : (ε g : ℝ) * (ε g : ℝ) = 1 := by exact_mod_cast hε_sq g
      rw [this, one_smul]
    simp only [hterm, Finset.sum_const, Finset.card_univ]
    exact (Nat.cast_smul_eq_nsmul ℝ (Fintype.card (pointGroup Γ)) v).symm
  have hPv_ne : P v ≠ 0 := by
    rw [hPv]
    intro h0
    have hcard_pos : 0 < Fintype.card (pointGroup Γ) := Fintype.card_pos
    have hc : (Fintype.card (pointGroup Γ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    exact hv_ne ((smul_eq_zero.mp h0).resolve_left hc)
  have hex_w : ∃ w0 ∈ transLattice Γ, P w0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hv_mem : v ∈ Submodule.span ℝ (transLattice Γ : Set (Euc 3)) := by
      rw [hΓ.2.1]; trivial
    have hPv0 : P v = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv_mem
      · intro x hx; exact hall x hx
      · exact map_zero P
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro c x _ hx; rw [map_smul, hx, smul_zero]
    exact hPv_ne hPv0
  rcases hex_w with ⟨w0, hw0_lat, hPw0_ne⟩
  have hPw0_rat : P w0 ∈ rationalSpace Γ := by
    dsimp [P]
    refine Submodule.sum_mem _ (fun g _ => ?_)
    rw [Rat.cast_smul_eq_qsmul]
    exact Submodule.smul_mem _ (ε g) (Submodule.subset_span (pointGroup_maps_transLattice g.2 hw0_lat))
  have hP_equiv : ∀ (h : pointGroup Γ) (w : Euc 3), h.1 (P w) = (ε h : ℝ) • P w := fun h w => by
    dsimp [P]
    rw [map_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => ?_)
    have hmul : (ε g : ℝ) = (ε h : ℝ) * (ε (h * g) : ℝ) := by
      have : ε (h * g) = ε h * ε g := hε_mul h g
      have hsq : ε h * ε h = 1 := hε_sq h
      have : ε h * ε (h * g) = ε g := by rw [this, ← mul_assoc, hsq, one_mul]
      exact_mod_cast this.symm
    change h.1 ((ε g : ℝ) • g.1 w) = (ε h : ℝ) • ((ε (h * g) : ℝ) • (h * g).1 w)
    rw [map_smul, smul_smul, ← hmul]
    rfl
  let U : Submodule ℚ (Euc 3) :=
    { carrier := {w : Euc 3 | w ∈ rationalSpace Γ ∧ ∀ g : pointGroup Γ, g.1 w = (ε g : ℝ) • w}
      zero_mem' := ⟨Submodule.zero_mem _, fun g => by simp⟩
      add_mem' := fun {x y} hx hy =>
        ⟨Submodule.add_mem _ hx.1 hy.1, fun g => by rw [map_add, hx.2 g, hy.2 g, smul_add]⟩
      smul_mem' := fun q {x} hx =>
        ⟨Submodule.smul_mem _ q hx.1, fun g => by
          rw [← Rat.cast_smul_eq_qsmul ℝ q x, map_smul, hx.2 g, smul_comm]⟩ }
  have hU_inv : IsGInvariantQSubspace Γ U := by
    refine ⟨fun w hw => hw.1, fun g hg w hw => ?_⟩
    refine ⟨pointGroup_maps_rationalSpace hg hw.1, fun h => ?_⟩
    rw [hw.2 ⟨g, hg⟩, map_smul, hw.2 h, smul_comm]
  have hU_ne_bot : U ≠ ⊥ := by
    intro hbot
    have hmem : P w0 ∈ U := ⟨hPw0_rat, fun h => hP_equiv h w0⟩
    rw [hbot] at hmem
    exact hPw0_ne hmem
  have hU_eq_top : U = rationalSpace Γ := (hIrr.2 U hU_inv).resolve_left hU_ne_bot
  have hscalar : ∀ (g : pointGroup Γ) (w : Euc 3), w ∈ rationalSpace Γ →
      g.1 w = (ε g : ℝ) • w := fun g w hw => by
    rw [← hU_eq_top] at hw
    exact hw.2 g
  rcases exists_latticeBasis_of_cocompact hΓ with ⟨b, hb⟩
  have hb0_lat : b 0 ∈ transLattice Γ := by
    rw [hb]; intro j; by_cases hj : j = 0
    · subst hj; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [hj]⟩
  have hb0_rat : b 0 ∈ rationalSpace Γ := Submodule.subset_span hb0_lat
  have hb0_ne : b 0 ≠ 0 := b.ne_zero 0
  let L0 : Submodule ℚ (Euc 3) := Submodule.span ℚ {b 0}
  have hL0_inv : IsGInvariantQSubspace Γ L0 := by
    refine ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hb0_rat), fun g hg w hw => ?_⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨q, rfl⟩
    rw [← Rat.cast_smul_eq_qsmul ℝ q (b 0), map_smul, hscalar ⟨g, hg⟩ (b 0) hb0_rat, smul_smul]
    have : (q : ℝ) * (ε ⟨g, hg⟩ : ℝ) = ((q * ε ⟨g, hg⟩ : ℚ) : ℝ) := by push_cast; rfl
    rw [this, Rat.cast_smul_eq_qsmul]
    exact Submodule.mem_span_singleton.mpr ⟨q * ε ⟨g, hg⟩, rfl⟩
  have hL0_ne_bot : L0 ≠ ⊥ := by
    intro hbot
    have hmem : b 0 ∈ L0 := Submodule.subset_span (Set.mem_singleton (b 0))
    rw [hbot] at hmem
    exact hb0_ne hmem
  have hL0_eq : L0 = rationalSpace Γ := (hIrr.2 L0 hL0_inv).resolve_left hL0_ne_bot
  have hb1_lat : b 1 ∈ transLattice Γ := by
    rw [hb]; intro j; by_cases hj : j = 1
    · subst hj; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [hj]⟩
  have hb1_mem : b 1 ∈ L0 := by rw [hL0_eq]; exact Submodule.subset_span hb1_lat
  rcases Submodule.mem_span_singleton.mp hb1_mem with ⟨q, hq⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ q (b 0)] at hq
  have h0 : b.repr (b 1) 1 = (q : ℝ) * b.repr (b 0) 1 := by
    have := congrArg (fun x => b.repr x 1) hq
    simpa [map_smul] using this.symm
  rw [b.repr_self, b.repr_self, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide), mul_zero] at h0
  norm_num at h0

/-- The rotational subgroup `rotGroup Γ` also has NO invariant 1D real line. -/
theorem no_invariant_line_rotGroup {Γ : Subgroup (EucIsom 3)}
    (hΓ : IsCocompactCryst Γ) (hIrr : IsQIrreducible Γ)
    {u : Euc 3} (hu : ‖u‖ = 1) (hinv : ∀ h ∈ rotGroup Γ, h u = u ∨ h u = -u) : False := by
  classical
  have : Fintype (pointGroup Γ) := hΓ.2.2.fintype
  have : Fintype (rotGroup Γ) := (hΓ.2.2.subset (rotGroup_le_pointGroup Γ)).fintype
  have hno_central_rot : ∀ r ∈ rotGroup Γ, r ≠ 1 →
      (∀ g ∈ pointGroup Γ, g * r * g⁻¹ = r) → False := by
    intro r hr hne hcent
    rcases exists_unit_fixed_of_det_eq_one hr.2 with ⟨p, hp, hrp⟩
    refine no_invariant_line_pointGroup hΓ hIrr hp (fun g hg => ?_)
    have hr_gp : r (g p) = g p := by
      have h1 := hcent g hg
      have : (g * r * g⁻¹) (g p) = r (g p) := by rw [h1]
      simpa [hrp] using this.symm
    exact fixed_unit_eq_pm hr.2 hne hp hrp (by rw [g.norm_map, hp]) hr_gp
  by_cases huniq : ∀ w : Euc 3, ‖w‖ = 1 → (∀ h ∈ rotGroup Γ, h w = w ∨ h w = -w) →
      w = u ∨ w = -u
  · refine no_invariant_line_pointGroup hΓ hIrr hu (fun g hg => ?_)
    refine huniq (g u) (by rw [g.norm_map, hu]) (fun h hh => ?_)
    have hconj : g⁻¹ * h * g ∈ rotGroup Γ := by
      simpa using rotGroup_conj_mem ((pointGroup Γ).inv_mem hg) hh
    rcases hinv (g⁻¹ * h * g) hconj with h1 | hm1
    · left
      have := congrArg g h1
      simpa using this
    · right
      have := congrArg g hm1
      simpa [map_neg] using this
  · push Not at huniq
    rcases huniq with ⟨w, hw_norm, hw_inv, hw_ne_u, hw_ne_nu⟩
    let w' : Euc 3 := w - inner ℝ w u • u
    have hw'_orth : inner ℝ w' u = 0 := by
      dsimp [w']
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu]
      simp
    have hw'_ne0 : w' ≠ 0 := by
      intro h0
      have hw_eq : w = inner ℝ w u • u := sub_eq_zero.mp h0
      have hsq : (inner ℝ w u) ^ 2 = 1 := by
        have := congrArg (fun x => ‖x‖ ^ 2) hw_eq
        rw [hw_norm, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hu] at this
        linarith
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exact hw_ne_u (by rw [hw_eq, h1, one_smul])
      · exact hw_ne_nu (by rw [hw_eq, hm1, neg_one_smul])
    let e2 : Euc 3 := ‖w'‖⁻¹ • w'
    have he2_norm : ‖e2‖ = 1 := by
      dsimp [e2]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w')),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw'_ne0)]
    have he2_orth : inner ℝ u e2 = 0 := by
      rw [real_inner_comm]
      dsimp [e2]
      rw [inner_smul_left, hw'_orth, mul_zero]
    have he2_inv : ∀ h ∈ rotGroup Γ, h e2 = e2 ∨ h e2 = -e2 := fun h hh => by
      have hw'_inv : h w' = w' ∨ h w' = -w' := by
        rcases hw_inv h hh with hw1 | hwm1 <;> rcases hinv h hh with hu1 | hum1
        · left; dsimp [w']; rw [map_sub, map_smul, hw1, hu1]
        · have hwu0 : inner ℝ w u = 0 := by
            have := h.inner_map_map w u
            rw [hw1, hum1, inner_neg_right] at this
            linarith
          left; dsimp [w']; rw [hwu0, zero_smul, sub_zero, hw1]
        · have hwu0 : inner ℝ w u = 0 := by
            have := h.inner_map_map w u
            rw [hwm1, hu1, inner_neg_left] at this
            linarith
          right; dsimp [w']; rw [hwu0, zero_smul, sub_zero, hwm1]
        · right; dsimp [w']; rw [map_sub, map_smul, hwm1, hum1, smul_neg]; abel
      rcases hw'_inv with h1 | hm1
      · left; dsimp [e2]; rw [map_smul, h1]
      · right; dsimp [e2]; rw [map_smul, hm1, smul_neg]
    let e3 : Euc 3 := cross3 u e2
    have he3_norm : ‖e3‖ = 1 := by
      have hsq : ‖e3‖ ^ 2 = 1 := by
        dsimp [e3]; rw [norm_sq_cross3, hu, he2_norm, he2_orth]; ring
      nlinarith [norm_nonneg e3]
    have hT : IsOrthonormalTriple u e2 e3 := by
      refine ⟨hu, he2_norm, he3_norm, he2_orth, ?_, ?_⟩
      · rw [real_inner_comm]; exact inner_cross3_left u e2
      · rw [real_inner_comm]; exact inner_cross3_right u e2
    have hdiag : ∀ h ∈ rotGroup Γ,
        (h u = u ∧ h e2 = e2 ∧ h e3 = e3) ∨
        (h u = u ∧ h e2 = -e2 ∧ h e3 = -e3) ∨
        (h u = -u ∧ h e2 = e2 ∧ h e3 = -e3) ∨
        (h u = -u ∧ h e2 = -e2 ∧ h e3 = e3) := fun h hh => by
      have he3_inv : h e3 = e3 ∨ h e3 = -e3 := by
        have h1 : inner ℝ (h e3) u = 0 := by
          rcases hinv h hh with hu1 | hum1
          · rw [← hu1, h.inner_map_map, real_inner_comm]; exact hT.2.2.2.2.1
          · have : inner ℝ (h e3) (-u) = 0 := by
              rw [← hum1, h.inner_map_map, real_inner_comm]; exact hT.2.2.2.2.1
            rw [inner_neg_right] at this; linarith
        have h2 : inner ℝ (h e3) e2 = 0 := by
          rcases he2_inv h hh with he1 | hem1
          · rw [← he1, h.inner_map_map, real_inner_comm]; exact hT.2.2.2.2.2
          · have : inner ℝ (h e3) (-e2) = 0 := by
              rw [← hem1, h.inner_map_map, real_inner_comm]; exact hT.2.2.2.2.2
            rw [inner_neg_right] at this; linarith
        have hexp : h e3 = inner ℝ (h e3) e3 • e3 := by
          have := euc3_expand_triple hT (h e3)
          rw [h1, h2] at this; simpa using this
        have hsq : (inner ℝ (h e3) e3) ^ 2 = 1 := by
          have := congrArg (fun x => ‖x‖ ^ 2) hexp
          rw [h.norm_map, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, he3_norm] at this
          linarith
        rcases sq_eq_one_iff.mp hsq with h3 | hm3
        · left; rw [hexp, h3, one_smul]
        · right; rw [hexp, hm3, neg_one_smul]
      let B := basisOfTriple hT
      let M := LinearMap.toMatrix B B h.toLinearMap
      have hdetM : M.det = 1 := by
        rw [LinearMap.det_toMatrix B h.toLinearMap]; exact hh.2
      have hvu : inner ℝ e2 u = 0 := by rw [real_inner_comm]; exact hT.2.2.2.1
      have hwu : inner ℝ e3 u = 0 := by rw [real_inner_comm]; exact hT.2.2.2.2.1
      have hwv : inner ℝ e3 e2 = 0 := by rw [real_inner_comm]; exact hT.2.2.2.2.2
      rcases hinv h hh with hu1 | hum1 <;> rcases he2_inv h hh with he1 | hem1 <;>
        rcases he3_inv with h3 | hm3
      · exact Or.inl ⟨hu1, he1, h3⟩
      · exfalso; rw [Matrix.det_fin_three] at hdetM
        simp [M, B, LinearMap.toMatrix_apply, basisOfTriple_zero, basisOfTriple_one,
          basisOfTriple_two, basisOfTriple_repr_zero, basisOfTriple_repr_one,
          basisOfTriple_repr_two, hu1, he1, hm3, hu, he2_norm, he3_norm,
          hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2, hvu, hwu, hwv] at hdetM
        norm_num at hdetM
      · exfalso; rw [Matrix.det_fin_three] at hdetM
        simp [M, B, LinearMap.toMatrix_apply, basisOfTriple_zero, basisOfTriple_one,
          basisOfTriple_two, basisOfTriple_repr_zero, basisOfTriple_repr_one,
          basisOfTriple_repr_two, hu1, hem1, h3, hu, he2_norm, he3_norm,
          hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2, hvu, hwu, hwv] at hdetM
        norm_num at hdetM
      · exact Or.inr (Or.inl ⟨hu1, hem1, hm3⟩)
      · exfalso; rw [Matrix.det_fin_three] at hdetM
        simp [M, B, LinearMap.toMatrix_apply, basisOfTriple_zero, basisOfTriple_one,
          basisOfTriple_two, basisOfTriple_repr_zero, basisOfTriple_repr_one,
          basisOfTriple_repr_two, hum1, he1, h3, hu, he2_norm, he3_norm,
          hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2, hvu, hwu, hwv] at hdetM
        norm_num at hdetM
      · exact Or.inr (Or.inr (Or.inl ⟨hum1, he1, hm3⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hum1, hem1, h3⟩))
      · exfalso; rw [Matrix.det_fin_three] at hdetM
        simp [M, B, LinearMap.toMatrix_apply, basisOfTriple_zero, basisOfTriple_one,
          basisOfTriple_two, basisOfTriple_repr_zero, basisOfTriple_repr_one,
          basisOfTriple_repr_two, hum1, hem1, hm3, hu, he2_norm, he3_norm,
          hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2, hvu, hwu, hwv] at hdetM
        norm_num at hdetM
    have hu_ne : -u ≠ u := (unit_ne_neg hu).symm
    have he2_ne : -e2 ≠ e2 := (unit_ne_neg he2_norm).symm
    have hcard_le4 : Fintype.card (rotGroup Γ) ≤ 4 := by
      let f : rotGroup Γ → Bool × Bool := fun h =>
        (decide (h.1 u = u), decide (h.1 e2 = e2))
      have hinj : Function.Injective f := by
        intro h₁ h₂ hEq
        have hu_eq : h₁.1 u = h₂.1 u := by
          have h1 := congrArg Prod.fst hEq
          rcases hinv h₁.1 h₁.2 with a | a <;> rcases hinv h₂.1 h₂.2 with b | b
          · rw [a, b]
          · simp [f, a, b, hu_ne] at h1
          · simp [f, a, b, hu_ne] at h1
          · rw [a, b]
        have he2_eq : h₁.1 e2 = h₂.1 e2 := by
          have h2 := congrArg Prod.snd hEq
          rcases he2_inv h₁.1 h₁.2 with a | a <;> rcases he2_inv h₂.1 h₂.2 with b | b
          · rw [a, b]
          · simp [f, a, b, he2_ne] at h2
          · simp [f, a, b, he2_ne] at h2
          · rw [a, b]
        have he3_eq : h₁.1 e3 = h₂.1 e3 := by
          rcases hdiag h₁.1 h₁.2 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
          rcases hdiag h₂.1 h₂.2 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
          all_goals
            first
            | exact a3.trans b3.symm
            | exact absurd (b1.symm.trans (hu_eq.symm.trans a1)) hu_ne
            | exact absurd (a1.symm.trans (hu_eq.trans b1)) hu_ne
            | exact absurd (b2.symm.trans (he2_eq.symm.trans a2)) he2_ne
            | exact absurd (a2.symm.trans (he2_eq.trans b2)) he2_ne
        exact Subtype.ext (orth_eq_of_triple hT hu_eq he2_eq he3_eq)
      calc Fintype.card (rotGroup Γ) ≤ Fintype.card (Bool × Bool) := Fintype.card_le_of_injective f hinj
        _ = 4 := by decide
    have hsq_rot : ∀ h ∈ rotGroup Γ, h * h = 1 := fun h hh => by
      rcases hdiag h hh with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
        exact orth_eq_of_triple hT (by change h (h u) = u; simp [a1])
          (by change h (h e2) = e2; simp [a2]) (by change h (h e3) = e3; simp [a3])
    have hcard_G_le : Fintype.card (pointGroup Γ) ≤ 2 * Fintype.card (rotGroup Γ) := by
      let K : Subgroup (pointGroup Γ) := (rotGroup Γ).comap (pointGroup Γ).subtype
      let detHom : pointGroup Γ →* ℤˣ :=
        { toFun := fun g => if detOrth g.1 = 1 then 1 else -1
          map_one' := by simp [detOrth_one]
          map_mul' := fun a b => by
            rcases detOrth_eq_one_or_neg_one a.1 with ha | ha <;>
            rcases detOrth_eq_one_or_neg_one b.1 with hb | hb <;>
            · simp [detOrth_mul, ha, hb]
              try norm_num }
      have hker : detHom.ker = K := by
        ext g
        simp only [MonoidHom.mem_ker, Subgroup.mem_comap, Subgroup.coe_subtype, detHom,
          MonoidHom.coe_mk, OneHom.coe_mk, K, rotGroup, Subgroup.mem_mk]
        constructor
        · intro h
          refine ⟨g.2, ?_⟩
          by_contra hne
          rw [ite_eq_right_iff.mpr (fun h' => absurd h' hne)] at h
          exact absurd h (by decide)
        · intro h
          simp [h.2]
      have hcardK : Nat.card K = Fintype.card (rotGroup Γ) := by
        rw [← Nat.card_eq_fintype_card]
        refine Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hcard_q : Nat.card (pointGroup Γ ⧸ K) ≤ 2 := by
        rw [← hker]
        let e := QuotientGroup.quotientKerEquivRange detHom
        calc Nat.card (pointGroup Γ ⧸ detHom.ker)
            = Nat.card detHom.range := Nat.card_congr e.toEquiv
          _ ≤ Nat.card ℤˣ := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
          _ = 2 := by rw [Nat.card_eq_fintype_card]; decide
      have hlag : Nat.card (pointGroup Γ) = Nat.card (pointGroup Γ ⧸ K) * Nat.card K :=
        Subgroup.card_eq_card_quotient_mul_card_subgroup K
      rw [← Nat.card_eq_fintype_card, hlag, hcardK]
      exact Nat.mul_le_mul_right _ hcard_q
    have hcard_pos : 0 < Fintype.card (rotGroup Γ) := Fintype.card_pos
    have hne3 : Fintype.card (rotGroup Γ) ≠ 3 := by
      intro h3
      have hex : ∃ a : rotGroup Γ, a ≠ 1 := by
        have hlt : 1 < Fintype.card (rotGroup Γ) := by omega
        obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hlt
        by_cases ha : a = 1
        · exact ⟨b, fun hb => hab (ha.trans hb.symm)⟩
        · exact ⟨a, ha⟩
      rcases hex with ⟨a, ha⟩
      have ha2 : a ^ 2 = 1 := Subtype.ext (by rw [sq]; exact hsq_rot a.1 a.2)
      have hord : orderOf a = 2 := by
        have hdvd := orderOf_dvd_of_pow_eq_one ha2
        have hne1 : orderOf a ≠ 1 := by rwa [ne_eq, orderOf_eq_one_iff]
        have hpos : 0 < orderOf a := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
        have hle : orderOf a ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
        omega
      have h2dvd : 2 ∣ Fintype.card (rotGroup Γ) := by
        rw [← hord]; exact orderOf_dvd_card
      rw [h3] at h2dvd
      norm_num at h2dvd
    have hcases : Fintype.card (rotGroup Γ) = 1 ∨ Fintype.card (rotGroup Γ) = 2 ∨
        Fintype.card (rotGroup Γ) = 4 := by omega
    rcases hcases with h1 | h2 | h4
    · have hG_le2 : Fintype.card (pointGroup Γ) ≤ 2 := by omega
      have hG_sq : ∀ g ∈ pointGroup Γ, g * g = 1 := fun g hg => by
        have hmem : g * g ∈ rotGroup Γ :=
          ⟨(pointGroup Γ).mul_mem hg hg, by
            rw [detOrth_mul]; rcases detOrth_eq_one_or_neg_one g with h | h <;> simp [h]⟩
        have hsub : Subsingleton (rotGroup Γ) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact congrArg Subtype.val (Subsingleton.elim (⟨g * g, hmem⟩ : rotGroup Γ) 1)
      by_cases hG1 : ∀ g ∈ pointGroup Γ, g = 1
      · exact no_invariant_line_pointGroup hΓ hIrr hu (fun g hg => Or.inl (by rw [hG1 g hg]; rfl))
      · push Not at hG1
        rcases hG1 with ⟨g0, hg0, hg0_ne1⟩
        have hG_mem : ∀ g ∈ pointGroup Γ, g = 1 ∨ g = g0 := fun g hg => by
          by_contra hneither
          push Not at hneither
          let s : Finset (pointGroup Γ) := {1, ⟨g0, hg0⟩, ⟨g, hg⟩}
          have hcard3 : s.card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [Subtype.ext_iff, hneither.2.symm]
            · simp [Subtype.ext_iff, hg0_ne1.symm, hneither.1.symm]
          have hle : s.card ≤ Fintype.card (pointGroup Γ) := Finset.card_le_univ s
          omega
        have hex_eig : ∃ z : Euc 3, ‖z‖ = 1 ∧ (g0 z = z ∨ g0 z = -z) := by
          by_cases hgu : g0 u = -u
          · exact ⟨u, hu, Or.inr hgu⟩
          · have hne0 : u + g0 u ≠ 0 := by
              intro h0; exact hgu (eq_neg_of_add_eq_zero_right h0)
            refine ⟨‖u + g0 u‖⁻¹ • (u + g0 u), ?_, Or.inl ?_⟩
            · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne0)]
            · rw [map_smul, map_add]
              have hgg : g0 (g0 u) = u := by
                have := congrArg (fun f : Orth 3 => f u) (hG_sq g0 hg0)
                simpa using this
              rw [hgg, add_comm]
        rcases hex_eig with ⟨z, hz, hz_eig⟩
        refine no_invariant_line_pointGroup hΓ hIrr hz (fun g hg => ?_)
        rcases hG_mem g hg with rfl | rfl
        · exact Or.inl rfl
        · exact hz_eig
    · have hex : ∃ r : rotGroup Γ, r ≠ 1 := by
        obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (rotGroup Γ))
        by_cases ha : a = 1
        · exact ⟨b, fun hb => hab (ha.trans hb.symm)⟩
        · exact ⟨a, ha⟩
      rcases hex with ⟨r, hr_ne1⟩
      have huniq_r : ∀ x : rotGroup Γ, x ≠ 1 → x = r := fun x hx => by
        by_contra hxr
        let s : Finset (rotGroup Γ) := {1, r, x}
        have hcard3 : s.card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [Ne.symm hxr]
          · simp [hr_ne1.symm, hx.symm]
        have hle : s.card ≤ Fintype.card (rotGroup Γ) := Finset.card_le_univ s
        omega
      refine hno_central_rot r.1 r.2 (by intro h; exact hr_ne1 (Subtype.ext h)) (fun g hg => ?_)
      have hconj_mem : g * r.1 * g⁻¹ ∈ rotGroup Γ := rotGroup_conj_mem hg r.2
      have hconj_ne1 : (⟨g * r.1 * g⁻¹, hconj_mem⟩ : rotGroup Γ) ≠ 1 := by
        intro h1
        have hval : g * r.1 * g⁻¹ = 1 := congrArg Subtype.val h1
        have hr1 : r.1 = 1 := by
          calc r.1 = g⁻¹ * (g * r.1 * g⁻¹) * g := by group
            _ = g⁻¹ * 1 * g := by rw [hval]
            _ = 1 := by group
        exact hr_ne1 (Subtype.ext hr1)
      exact congrArg Subtype.val (huniq_r ⟨g * r.1 * g⁻¹, hconj_mem⟩ hconj_ne1)
    · have hrot_comm : ∀ a b : rotGroup Γ, a * b = b * a := fun a b => by
        have h1 : (a * b) * (a * b) = 1 := Subtype.ext (hsq_rot (a * b).1 (a * b).2)
        have ha : a * a = 1 := Subtype.ext (hsq_rot a.1 a.2)
        have hb : b * b = 1 := Subtype.ext (hsq_rot b.1 b.2)
        calc a * b = a * 1 * b := by simp
          _ = a * ((a * b) * (a * b)) * b := by rw [h1]
          _ = (a * a) * (b * a) * (b * b) := by group
          _ = b * a := by rw [ha, hb]; simp
      let S : Finset (rotGroup Γ) := Finset.univ.erase 1
      have hS_card : S.card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, h4]
      by_cases hall : ∀ g ∈ pointGroup Γ, g ∈ rotGroup Γ
      · have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
        rcases hS_ne with ⟨r, hrS⟩
        have hr_ne1 : r ≠ 1 := (Finset.mem_erase.mp hrS).1
        refine hno_central_rot r.1 r.2 (by intro h; exact hr_ne1 (Subtype.ext h)) (fun g hg => ?_)
        have hcomm := congrArg Subtype.val (hrot_comm ⟨g, hall g hg⟩ r)
        change g * r.1 = r.1 * g at hcomm
        calc g * r.1 * g⁻¹ = r.1 * g * g⁻¹ := by rw [hcomm]
          _ = r.1 := by group
      · push Not at hall
        rcases hall with ⟨g0, hg0_G, hg0_not_rot⟩
        have hdet_g0 : detOrth g0 = -1 := by
          rcases detOrth_eq_one_or_neg_one g0 with h | h
          · exact absurd ⟨hg0_G, h⟩ hg0_not_rot
          · exact h
        let σ : rotGroup Γ → rotGroup Γ := fun x => ⟨g0 * x.1 * g0⁻¹, rotGroup_conj_mem hg0_G x.2⟩
        have hσ_inv : ∀ x : rotGroup Γ, σ (σ x) = x := fun x => by
          apply Subtype.ext
          change g0 * (g0 * x.1 * g0⁻¹) * g0⁻¹ = x.1
          have hg02 : g0 * g0 ∈ rotGroup Γ :=
            ⟨(pointGroup Γ).mul_mem hg0_G hg0_G, by rw [detOrth_mul, hdet_g0]; norm_num⟩
          have hcomm := congrArg Subtype.val (hrot_comm ⟨g0 * g0, hg02⟩ x)
          change (g0 * g0) * x.1 = x.1 * (g0 * g0) at hcomm
          calc g0 * (g0 * x.1 * g0⁻¹) * g0⁻¹ = ((g0 * g0) * x.1) * (g0 * g0)⁻¹ := by group
            _ = (x.1 * (g0 * g0)) * (g0 * g0)⁻¹ := by rw [hcomm]
            _ = x.1 := by group
        have hσ_mem : ∀ x ∈ S, σ x ∈ S := fun x hx => by
          rw [Finset.mem_erase] at hx ⊢
          refine ⟨?_, Finset.mem_univ _⟩
          intro h1
          apply hx.1
          have hval : g0 * x.1 * g0⁻¹ = 1 := congrArg Subtype.val h1
          apply Subtype.ext
          calc x.1 = g0⁻¹ * (g0 * x.1 * g0⁻¹) * g0 := by group
            _ = g0⁻¹ * 1 * g0 := by rw [hval]
            _ = 1 := by group
        obtain ⟨r1, r2, r3, h12, h13, h23, hSeq⟩ := Finset.card_eq_three.mp hS_card
        have hex_fix : ∃ r ∈ S, σ r = r := by
          have hr1_mem : σ r1 ∈ S := hσ_mem r1 (by rw [hSeq]; simp)
          rw [hSeq] at hr1_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr1_mem
          rcases hr1_mem with h | h | h
          · exact ⟨r1, by rw [hSeq]; simp, h⟩
          · have hr2 : σ r2 = r1 := by rw [← h, hσ_inv]
            have hr3_mem : σ r3 ∈ S := hσ_mem r3 (by rw [hSeq]; simp)
            rw [hSeq] at hr3_mem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr3_mem
            rcases hr3_mem with h3 | h3 | h3
            · exfalso; have := congrArg σ h3; rw [hσ_inv, h] at this; exact h23 this.symm
            · exfalso; have := congrArg σ h3; rw [hσ_inv, hr2] at this; exact h13 this.symm
            · exact ⟨r3, by rw [hSeq]; simp, h3⟩
          · have hr3 : σ r3 = r1 := by rw [← h, hσ_inv]
            have hr2_mem : σ r2 ∈ S := hσ_mem r2 (by rw [hSeq]; simp)
            rw [hSeq] at hr2_mem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hr2_mem
            rcases hr2_mem with h2 | h2 | h2
            · exfalso; have := congrArg σ h2; rw [hσ_inv, h] at this; exact h23 this
            · exact ⟨r2, by rw [hSeq]; simp, h2⟩
            · exfalso; have := congrArg σ h2; rw [hσ_inv, hr3] at this; exact h12 this.symm
        rcases hex_fix with ⟨r, hrS, hσr⟩
        have hr_ne1 : r ≠ 1 := (Finset.mem_erase.mp hrS).1
        have hg0_r : g0 * r.1 * g0⁻¹ = r.1 := congrArg Subtype.val hσr
        refine hno_central_rot r.1 r.2 (by intro h; exact hr_ne1 (Subtype.ext h)) (fun g hg => ?_)
        rcases detOrth_eq_one_or_neg_one g with hdet1 | hdetm1
        · have hcomm := congrArg Subtype.val (hrot_comm ⟨g, ⟨hg, hdet1⟩⟩ r)
          change g * r.1 = r.1 * g at hcomm
          calc g * r.1 * g⁻¹ = r.1 * g * g⁻¹ := by rw [hcomm]
            _ = r.1 := by group
        · have hmem : g0⁻¹ * g ∈ rotGroup Γ :=
            ⟨(pointGroup Γ).mul_mem ((pointGroup Γ).inv_mem hg0_G) hg, by
              rw [detOrth_mul, detOrth_inv, hdet_g0, hdetm1]; norm_num⟩
          have hcomm := congrArg Subtype.val (hrot_comm ⟨g0⁻¹ * g, hmem⟩ r)
          change (g0⁻¹ * g) * r.1 = r.1 * (g0⁻¹ * g) at hcomm
          have hg_eq : g = g0 * (g0⁻¹ * g) := by group
          calc g * r.1 * g⁻¹ = g0 * ((g0⁻¹ * g) * r.1) * (g0⁻¹ * g)⁻¹ * g0⁻¹ := by
                conv_lhs => rw [hg_eq]
                group
            _ = g0 * (r.1 * (g0⁻¹ * g)) * (g0⁻¹ * g)⁻¹ * g0⁻¹ := by rw [hcomm]
            _ = g0 * r.1 * g0⁻¹ := by group
            _ = r.1 := hg0_r

/-! ### 4. Klein--Burnside Pole-Counting Classification on `S^2` -/

/-- Pure arithmetic solution of the Klein--Burnside equation for crystallographic stabilizers. -/
theorem burnside_triples_nat {N o1 o2 o3 e1 e2 e3 : ℕ}
    (ho1 : 3 ≤ o1) (ho2 : 3 ≤ o2) (ho3 : 3 ≤ o3)
    (hm1 : o1 * e1 = N) (hm2 : o2 * e2 = N) (hm3 : o3 * e3 = N)
    (hsum : o1 + o2 + o3 = N + 2)
    (he1 : e1 = 2 ∨ e1 = 3 ∨ e1 = 4 ∨ e1 = 6)
    (he2 : e2 = 2 ∨ e2 = 3 ∨ e2 = 4 ∨ e2 = 6)
    (he3 : e3 = 2 ∨ e3 = 3 ∨ e3 = 4 ∨ e3 = 6) :
    (N = 12 ∧ ((e1 = 2 ∧ e2 = 3 ∧ e3 = 3) ∨ (e2 = 2 ∧ e1 = 3 ∧ e3 = 3) ∨
      (e3 = 2 ∧ e1 = 3 ∧ e2 = 3))) ∨
    (N = 24 ∧ ((e1 = 4 ∧ e2 = 3 ∧ e3 = 2) ∨ (e1 = 4 ∧ e3 = 3 ∧ e2 = 2) ∨
      (e2 = 4 ∧ e1 = 3 ∧ e3 = 2) ∨ (e2 = 4 ∧ e3 = 3 ∧ e1 = 2) ∨
      (e3 = 4 ∧ e1 = 3 ∧ e2 = 2) ∨ (e3 = 4 ∧ e2 = 3 ∧ e1 = 2))) := by
  rcases he1 with rfl | rfl | rfl | rfl <;>
  rcases he2 with rfl | rfl | rfl | rfl <;>
  rcases he3 with rfl | rfl | rfl | rfl <;> omega

/-- Set of rotation poles of `rotGroup Γ` on the unit sphere `S^2`. -/
def rotPoles (Γ : Subgroup (EucIsom 3)) : Set (Euc 3) :=
  {p : Euc 3 | ‖p‖ = 1 ∧ ∃ h : rotGroup Γ, h ≠ 1 ∧ h.1 p = p}

/-- `rotGroup Γ` acts on `rotPoles Γ`. -/
noncomputable instance instMulActionRotPoles (Γ : Subgroup (EucIsom 3)) :
    MulAction (rotGroup Γ) (rotPoles Γ) where
  smul h p := ⟨h.1 p.1, by
    refine ⟨by rw [h.1.norm_map, p.2.1], ?_⟩
    rcases p.2.2 with ⟨k, hk_ne, hkp⟩
    refine ⟨h * k * h⁻¹, ?_, ?_⟩
    · intro h1
      apply hk_ne
      calc k = h⁻¹ * (h * k * h⁻¹) * h := by group
        _ = h⁻¹ * 1 * h := by rw [h1]
        _ = 1 := by group
    · change (h.1 * k.1 * h.1⁻¹) (h.1 p.1) = h.1 p.1
      simp [hkp]⟩
  one_smul p := Subtype.ext rfl
  mul_smul h₁ h₂ p := Subtype.ext rfl

theorem rotPoles_finite {Γ : Subgroup (EucIsom 3)} (hΓ : IsCocompactCryst Γ) :
    (rotPoles Γ).Finite := by
  classical
  have : Fintype (rotGroup Γ) := (hΓ.2.2.subset (rotGroup_le_pointGroup Γ)).fintype
  have hex : ∀ h : rotGroup Γ, ∃ u : Euc 3, ‖u‖ = 1 ∧ h.1 u = u := fun h =>
    exists_unit_fixed_of_det_eq_one h.2.2
  choose u hu_norm hu_fix using hex
  have hsub : rotPoles Γ ⊆ ⋃ h : rotGroup Γ, ({u h, -(u h)} : Set (Euc 3)) := by
    intro p hp
    rcases hp with ⟨hp_norm, h, hh_ne, hhp⟩
    refine Set.mem_iUnion.mpr ⟨h, ?_⟩
    have hne : h.1 ≠ 1 := fun h1 => hh_ne (Subtype.ext h1)
    rcases fixed_unit_eq_pm h.2.2 hne (hu_norm h) (hu_fix h) hp_norm hhp with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact (Set.finite_iUnion fun h => (Set.finite_singleton _).insert _).subset hsub

/-- Stabilizer subgroup of a unit vector `u` inside `rotGroup Γ` (as a subgroup of `Orth 3`). -/
noncomputable def rotStab (Γ : Subgroup (EucIsom 3)) (u : Euc 3) : Subgroup (Orth 3) where
  carrier := {h : Orth 3 | h ∈ rotGroup Γ ∧ h u = u}
  one_mem' := ⟨(rotGroup Γ).one_mem, rfl⟩
  mul_mem' {a b} ha hb := ⟨(rotGroup Γ).mul_mem ha.1 hb.1, by change a (b u) = u; rw [hb.2, ha.2]⟩
  inv_mem' {a} ha := ⟨(rotGroup Γ).inv_mem ha.1, by
    have h1 := congrArg (fun x => a⁻¹ x) ha.2
    have h2 : a⁻¹ (a u) = u := by change (a⁻¹ * a) u = u; simp
    rw [h2] at h1
    exact h1.symm⟩

theorem rotStab_finite {Γ : Subgroup (EucIsom 3)} (hΓ : IsCocompactCryst Γ) (u : Euc 3) :
    (rotStab Γ u : Set (Orth 3)).Finite :=
  hΓ.2.2.subset (fun _ hh => hh.1.1)

theorem rotStab_isCyclic {Γ : Subgroup (EucIsom 3)} (hΓ : IsCocompactCryst Γ)
    {u : Euc 3} (hu : ‖u‖ = 1) : IsCyclic (rotStab Γ u) := by
  have : Finite (rotStab Γ u) := (rotStab_finite hΓ u).to_subtype
  exact isCyclic_of_so3_fixing_unit (fun _ hh => hh.1.2) hu (fun _ hh => hh.2)

theorem rotStab_card_mem {Γ : Subgroup (EucIsom 3)} (hΓ : IsCocompactCryst Γ)
    {p : rotPoles Γ} :
    Nat.card (rotStab Γ p.1) = 2 ∨ Nat.card (rotStab Γ p.1) = 3 ∨
    Nat.card (rotStab Γ p.1) = 4 ∨ Nat.card (rotStab Γ p.1) = 6 := by
  have : Finite (rotStab Γ p.1) := (rotStab_finite hΓ p.1).to_subtype
  have : IsCyclic (rotStab Γ p.1) := rotStab_isCyclic hΓ p.2.1
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rotStab Γ p.1)
  have htop : Subgroup.zpowers g = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact hg x
  have hcard_eq : Nat.card (rotStab Γ p.1) = orderOf g.1 := by
    rw [Subgroup.orderOf_coe g, ← Nat.card_zpowers, htop, Nat.card_congr Subgroup.topEquiv.toEquiv]
  have hord := orderOf_mem_of_mem_rotGroup hΓ g.2.1
  rw [← hcard_eq] at hord
  rcases p.2.2 with ⟨k, hk_ne, hkp⟩
  have hcard_ne1 : Nat.card (rotStab Γ p.1) ≠ 1 := by
    intro h1
    have : Subsingleton (rotStab Γ p.1) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    have hk_eq : (⟨k.1, ⟨k.2, hkp⟩⟩ : rotStab Γ p.1) = 1 := Subsingleton.elim _ _
    have hk1 : k.1 = 1 := congrArg Subtype.val hk_eq
    exact hk_ne (Subtype.ext hk1)
  rcases hord with h1 | h2 | h3 | h4 | h6
  · exact absurd h1 hcard_ne1
  · exact Or.inl h2
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr (Or.inl h4))
  · exact Or.inr (Or.inr (Or.inr h6))

theorem rotStab_card_conj {Γ : Subgroup (EucIsom 3)}
    {g : Orth 3} (hg : g ∈ pointGroup Γ) (u : Euc 3) :
    Nat.card (rotStab Γ (g u)) = Nat.card (rotStab Γ u) := by
  refine Nat.card_congr
    { toFun := fun h => ⟨g⁻¹ * h.1 * g,
        ⟨by simpa using rotGroup_conj_mem ((pointGroup Γ).inv_mem hg) h.2.1, by
          change g⁻¹ (h.1 (g u)) = u
          rw [h.2.2]
          change (g⁻¹ * g) u = u; simp⟩⟩
      invFun := fun h => ⟨g * h.1 * g⁻¹,
        ⟨rotGroup_conj_mem hg h.2.1, by
          change g (h.1 (g⁻¹ (g u))) = g u
          have hg1 : g⁻¹ (g u) = u := by change (g⁻¹ * g) u = u; simp
          rw [hg1, h.2.2]⟩⟩
      left_inv := fun h => Subtype.ext (by group)
      right_inv := fun h => Subtype.ext (by group) }

theorem rotStab_card_neg {Γ : Subgroup (EucIsom 3)} (u : Euc 3) :
    Nat.card (rotStab Γ (-u)) = Nat.card (rotStab Γ u) := by
  refine Nat.card_congr
    { toFun := fun h => ⟨h.1, ⟨h.2.1, by
        have := congrArg Neg.neg h.2.2
        simpa [map_neg] using this⟩⟩
      invFun := fun h => ⟨h.1, ⟨h.2.1, by rw [map_neg, h.2.2]⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Klein--Burnside classification of `rotGroup Γ` for a `ℚ`-irreducible 3D crystallographic group:
either `|G⁺| = 12` (unique 6-pole set of stabilizer order 2, all other poles of order 3) or
`|G⁺| = 24` (unique 6-pole set of stabilizer order 4, plus poles of order 3). -/
theorem rotGroup_burnside_cases {Γ : Subgroup (EucIsom 3)}
    (hΓ : IsCocompactCryst Γ) (hIrr : IsQIrreducible Γ) :
    (Nat.card (rotGroup Γ) = 12 ∧
      (∃ (O : Finset (Euc 3)), O.card = 6 ∧
        (∀ p : Euc 3, p ∈ O ↔ p ∈ rotPoles Γ ∧ Nat.card (rotStab Γ p) = 2)) ∧
      (∀ p ∈ rotPoles Γ, Nat.card (rotStab Γ p) = 2 ∨ Nat.card (rotStab Γ p) = 3) ∧
      (∃ p ∈ rotPoles Γ, Nat.card (rotStab Γ p) = 3)) ∨
    (Nat.card (rotGroup Γ) = 24 ∧
      (∃ (O : Finset (Euc 3)), O.card = 6 ∧
        (∀ p : Euc 3, p ∈ O ↔ p ∈ rotPoles Γ ∧ Nat.card (rotStab Γ p) = 4)) ∧
      (∃ p ∈ rotPoles Γ, Nat.card (rotStab Γ p) = 3)) := by
  classical
  have : Fintype (rotGroup Γ) := (hΓ.2.2.subset (rotGroup_le_pointGroup Γ)).fintype
  have : Fintype (rotPoles Γ) := (rotPoles_finite hΓ).fintype
  let H := rotGroup Γ
  let P := rotPoles Γ
  let N := Fintype.card H
  have hN_eq : Nat.card H = N := Nat.card_eq_fintype_card
  let Q := MulAction.orbitRel.Quotient H P
  have : Fintype Q := Quotient.fintype (MulAction.orbitRel H P)
  let mkQ : P → Q := Quotient.mk (MulAction.orbitRel H P)
  have hstab_eq : ∀ p : P, Nat.card (MulAction.stabilizer H p) = Nat.card (rotStab Γ p.1) := by
    intro p
    refine Nat.card_congr
      { toFun := fun h => ⟨h.1.1, ⟨h.1.2, congrArg Subtype.val h.2⟩⟩
        invFun := fun h => ⟨⟨h.1, h.2.1⟩, Subtype.ext h.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let fiber (q : Q) : Finset P := Finset.univ.filter (fun p : P => mkQ p = q)
  let oSize (q : Q) : ℕ := (fiber q).card
  let eSize (q : Q) : ℕ := Nat.card (rotStab Γ (Quotient.out q).1)
  have hstab_const : ∀ (p : P) (q : Q), mkQ p = q → Nat.card (rotStab Γ p.1) = eSize q := by
    intro p q hpq
    have hrel : (MulAction.orbitRel H P).r p (Quotient.out q) :=
      Quotient.exact (hpq.trans (Quotient.out_eq q).symm)
    rcases hrel with ⟨h, hh⟩
    have hval : h.1 (Quotient.out q).1 = p.1 := congrArg Subtype.val hh
    rw [← hval]
    exact rotStab_card_conj h.2.1 (Quotient.out q).1
  have hfiber_eq_orbit : ∀ q : Q, oSize q = Nat.card (MulAction.orbit H (Quotient.out q)) := by
    intro q
    dsimp [oSize, fiber]
    have h1 : (Finset.univ.filter (fun p : P => mkQ p = q)).card =
        Nat.card (Finset.univ.filter (fun p : P => mkQ p = q)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [h1]
    refine Nat.card_congr
      { toFun := fun p => ⟨p.1, by
          have hpq : mkQ p.1 = q := (Finset.mem_filter.mp p.2).2
          exact Quotient.exact (hpq.trans (Quotient.out_eq q).symm)⟩
        invFun := fun p => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hrel : (MulAction.orbitRel H P).r p.1 (Quotient.out q) := p.2
          exact (Quotient.sound hrel).trans (Quotient.out_eq q)⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have horb_stab : ∀ q : Q, oSize q * eSize q = N := by
    intro q
    rw [hfiber_eq_orbit q]
    have heq : Nat.card (MulAction.orbit H (Quotient.out q)) =
        Nat.card (H ⧸ MulAction.stabilizer H (Quotient.out q)) :=
      Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H (Quotient.out q))
    change Nat.card (MulAction.orbit H (Quotient.out q)) * Nat.card (rotStab Γ (Quotient.out q).1) = N
    rw [heq, ← hstab_eq (Quotient.out q), ← hN_eq]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer H (Quotient.out q))).symm
  have he_mem : ∀ q : Q, eSize q = 2 ∨ eSize q = 3 ∨ eSize q = 4 ∨ eSize q = 6 := fun q =>
    rotStab_card_mem hΓ
  have ho_ge3 : ∀ q : Q, 3 ≤ oSize q := by
    intro q
    set p0 : P := Quotient.out q
    have hp0_mem : p0 ∈ fiber q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.out_eq q⟩
    have hpos : 0 < oSize q := Finset.card_pos.mpr ⟨p0, hp0_mem⟩
    have hne1 : oSize q ≠ 1 := by
      intro h1
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have hp0_eq : p0 = a := Finset.mem_singleton.mp (ha ▸ hp0_mem)
      subst hp0_eq
      refine no_invariant_line_rotGroup hΓ hIrr p0.2.1 (fun h hh => Or.inl ?_)
      have hrel : (MulAction.orbitRel H P).r ((⟨h, hh⟩ : H) • p0) p0 := ⟨⟨h, hh⟩, rfl⟩
      have hmem : (⟨h, hh⟩ : H) • p0 ∈ fiber q :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Quotient.sound hrel).trans (Quotient.out_eq q)⟩
      rw [ha, Finset.mem_singleton] at hmem
      exact congrArg Subtype.val hmem
    have hne2 : oSize q ≠ 2 := by
      intro h2
      obtain ⟨a, b, hab, hfib⟩ := Finset.card_eq_two.mp h2
      have ha_mem : a ∈ fiber q := by rw [hfib]; simp
      have hb_mem : b ∈ fiber q := by rw [hfib]; simp
      have ha_q : mkQ a = q := (Finset.mem_filter.mp ha_mem).2
      have hb_q : mkQ b = q := (Finset.mem_filter.mp hb_mem).2
      have hab_orb : ∀ h : H, h • a = a ∧ h • b = b ∨ h • a = b ∧ h • b = a := fun h => by
        have hrel_a : (MulAction.orbitRel H P).r (h • a) a := ⟨h, rfl⟩
        have hrel_b : (MulAction.orbitRel H P).r (h • b) b := ⟨h, rfl⟩
        have hha : h • a ∈ fiber q :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Quotient.sound hrel_a).trans ha_q⟩
        have hhb : h • b ∈ fiber q :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Quotient.sound hrel_b).trans hb_q⟩
        rw [hfib] at hha hhb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hha hhb
        have hne : h • a ≠ h • b := fun heq => hab ((MulAction.injective h) heq)
        rcases hha with ha1 | ha2 <;> rcases hhb with hb1 | hb2
        · exact absurd (ha1.trans hb1.symm) hne
        · exact Or.inl ⟨ha1, hb2⟩
        · exact Or.inr ⟨ha2, hb1⟩
        · exact absurd (ha2.trans hb2.symm) hne
      by_cases hneg : b.1 = -a.1
      · refine no_invariant_line_rotGroup hΓ hIrr a.2.1 (fun h hh => ?_)
        rcases hab_orb ⟨h, hh⟩ with ⟨ha1, _⟩ | ⟨ha2, _⟩
        · exact Or.inl (congrArg Subtype.val ha1)
        · exact Or.inr (by rw [← hneg]; exact congrArg Subtype.val ha2)
      · have hne0 : a.1 + b.1 ≠ 0 := fun h0 => hneg (eq_neg_of_add_eq_zero_right h0)
        let w : Euc 3 := ‖a.1 + b.1‖⁻¹ • (a.1 + b.1)
        have hw : ‖w‖ = 1 := by
          dsimp [w]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne0)]
        refine no_invariant_line_rotGroup hΓ hIrr hw (fun h hh => Or.inl ?_)
        dsimp [w]
        rw [map_smul, map_add]
        rcases hab_orb ⟨h, hh⟩ with ⟨ha1, hb1⟩ | ⟨ha2, hb2⟩
        · have ha' : h a.1 = a.1 := congrArg Subtype.val ha1
          have hb' : h b.1 = b.1 := congrArg Subtype.val hb1
          rw [ha', hb']
        · have ha' : h a.1 = b.1 := congrArg Subtype.val ha2
          have hb' : h b.1 = a.1 := congrArg Subtype.val hb2
          rw [ha', hb', add_comm]
    omega
  -- Double counting incidence set I = {(h, p) : H × P | h ≠ 1 ∧ h • p = p}
  let inc : Finset (H × P) := Finset.univ.filter (fun hp => hp.1 ≠ 1 ∧ hp.1 • hp.2 = hp.2)
  have hinc_lhs : inc.card = 2 * (N - 1) := by
    have hpart : inc.card = ∑ h : H, (Finset.univ.filter (fun p : P => h ≠ 1 ∧ h • p = p)).card := by
      dsimp [inc]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun x _ => ⟨x.1, x.2⟩) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [hx]
      · intro x₁ _ x₂ _ hEq
        cases x₁; cases x₂; simp at hEq; exact Prod.ext hEq.1 hEq.2
      · intro y hy
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hy
        exact ⟨(y.1, y.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
    rw [hpart]
    have hterm : ∀ h : H,
        (Finset.univ.filter (fun p : P => h ≠ 1 ∧ h • p = p)).card = if h = 1 then 0 else 2 := by
      intro h
      by_cases h1 : h = 1
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        rcases exists_unit_fixed_of_det_eq_one h.2.2 with ⟨u, hu, hhu⟩
        have hu_mem : u ∈ P := ⟨hu, ⟨h, h1, hhu⟩⟩
        have hnu_mem : -u ∈ P := ⟨by rw [norm_neg, hu], ⟨h, h1, by rw [map_neg, hhu]⟩⟩
        let pu : P := ⟨u, hu_mem⟩
        let pnu : P := ⟨-u, hnu_mem⟩
        have hne_p : pu ≠ pnu := fun heq => unit_ne_neg hu (congrArg Subtype.val heq)
        have hset : Finset.univ.filter (fun p : P => h ≠ 1 ∧ h • p = p) = {pu, pnu} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨_, hhp⟩
            have hne1 : h.1 ≠ 1 := fun heq => h1 (Subtype.ext heq)
            rcases fixed_unit_eq_pm h.2.2 hne1 hu hhu p.2.1 (congrArg Subtype.val hhp) with h' | h'
            · left; exact Subtype.ext h'
            · right; exact Subtype.ext h'
          · rintro (rfl | rfl)
            · exact ⟨h1, Subtype.ext hhu⟩
            · exact ⟨h1, Subtype.ext (by change h.1 (-u) = -u; rw [map_neg, hhu])⟩
        rw [hset, Finset.card_insert_of_notMem (by simp [hne_p]), Finset.card_singleton]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_comm]
    have hfilt : (Finset.univ.filter (fun h : H => ¬h = 1)).card = N - 1 := by
      have : Finset.univ.filter (fun h : H => ¬h = 1) = Finset.univ.erase (1 : H) := by
        ext h; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ]
    rw [hfilt]
  have hinc_rhs : inc.card = ∑ q : Q, (N - oSize q) := by
    have hpart : inc.card = ∑ p : P, (Finset.univ.filter (fun h : H => h ≠ 1 ∧ h • p = p)).card := by
      dsimp [inc]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [hx]
      · intro x₁ _ x₂ _ hEq
        cases x₁; cases x₂; simp at hEq; exact Prod.ext hEq.2 hEq.1
      · intro y hy
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hy
        exact ⟨(y.2, y.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
    rw [hpart]
    have hterm : ∀ p : P,
        (Finset.univ.filter (fun h : H => h ≠ 1 ∧ h • p = p)).card =
          Nat.card (rotStab Γ p.1) - 1 := by
      intro p
      rw [← hstab_eq p]
      have h1_mem : (1 : H) ∈ Finset.univ.filter (fun h : H => h • p = p) := by simp
      have hfilt : Finset.univ.filter (fun h : H => h ≠ 1 ∧ h • p = p) =
          (Finset.univ.filter (fun h : H => h • p = p)).erase 1 := by
        ext h; simp [and_comm]
      rw [hfilt, Finset.card_erase_of_mem h1_mem]
      congr 1
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun h => ⟨h.1, (Finset.mem_filter.mp h.2).2⟩
          invFun := fun h => ⟨h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (g := mkQ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    have hsum_q : ∑ p ∈ fiber q, (Nat.card (rotStab Γ p.1) - 1) =
        ∑ _p ∈ fiber q, (eSize q - 1) := by
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [hstab_const p q (Finset.mem_filter.mp hp).2]
    change ∑ p ∈ fiber q, (Nat.card (rotStab Γ p.1) - 1) = N - oSize q
    rw [hsum_q, Finset.sum_const, smul_eq_mul]
    have hmul : oSize q * (eSize q - 1) = oSize q * eSize q - oSize q := Nat.mul_sub_one _ _
    rw [hmul, horb_stab q]
  let k := Fintype.card Q
  have hN_ge2 : 2 ≤ N := by
    by_contra hlt
    have hN_le1 : N ≤ 1 := by omega
    have hsub : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp hN_le1
    let e0 : Euc 3 := WithLp.toLp 2 ![1, 0, 0]
    have he0 : ‖e0‖ = 1 := by
      have : ‖e0‖ ^ 2 = 1 := by rw [norm_sq_euc3]; simp [e0]
      nlinarith [norm_nonneg e0]
    refine no_invariant_line_rotGroup hΓ hIrr he0 (fun h hh => Or.inl ?_)
    have h1 : (⟨h, hh⟩ : H) = 1 := Subsingleton.elim _ _
    have hv : h = 1 := congrArg Subtype.val h1
    rw [hv]; rfl
  have ho_le_N : ∀ q : Q, oSize q ≤ N := fun q => by
    have h1 := horb_stab q
    have h2 : 2 ≤ eSize q := by rcases he_mem q with h | h | h | h <;> omega
    nlinarith
  have hburn : 2 * (N - 1) + ∑ q : Q, oSize q = k * N := by
    have hsum_add : (∑ q : Q, (N - oSize q)) + ∑ q : Q, oSize q = k * N := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ q : Q, N - oSize q + oSize q = N := fun q => Nat.sub_add_cancel (ho_le_N q)
      simp_rw [hterm]
      simp [k]
    rw [← hinc_lhs, hinc_rhs]
    exact hsum_add
  have h2sum_le : 2 * ∑ q : Q, oSize q ≤ k * N := by
    rw [Finset.mul_sum]
    have hle : ∀ q : Q, 2 * oSize q ≤ N := fun q => by
      have h1 := horb_stab q
      have h2 : 2 ≤ eSize q := by rcases he_mem q with h | h | h | h <;> omega
      nlinarith
    calc ∑ q : Q, 2 * oSize q ≤ ∑ _q : Q, N := Finset.sum_le_sum (fun q _ => hle q)
      _ = k * N := by simp [k]
  have hk_le3 : k ≤ 3 := by
    by_contra hge4
    have hk4 : 4 ≤ k := by omega
    have h1 : 4 * (N - 1) + 2 * ∑ q : Q, oSize q = 2 * (k * N) := by omega
    have h2 : 2 * (k * N) ≤ 4 * (N - 1) + k * N := by omega
    have h3 : k * N ≤ 4 * (N - 1) := by omega
    have h4 : 4 * N ≤ k * N := Nat.mul_le_mul_right N hk4
    omega
  have hk_pos : 1 ≤ k := by
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < N)
    have hex_h : ∃ h : H, h ≠ 1 := by
      by_cases ha : a = 1
      · exact ⟨b, fun hb => hab (ha.trans hb.symm)⟩
      · exact ⟨a, ha⟩
    rcases hex_h with ⟨h, hh_ne⟩
    rcases exists_unit_fixed_of_det_eq_one h.2.2 with ⟨u, hu, hhu⟩
    let p : P := ⟨u, ⟨hu, ⟨h, hh_ne, hhu⟩⟩⟩
    exact Fintype.card_pos_iff.mpr ⟨mkQ p⟩
  have hk_ne1 : k ≠ 1 := by
    intro h1
    obtain ⟨q1, hq1⟩ := Finset.card_eq_one.mp h1
    have hsum : ∑ q : Q, oSize q = oSize q1 := by
      rw [hq1, Finset.sum_singleton]
    rw [hsum, h1, one_mul] at hburn
    have := ho_ge3 q1
    omega
  have hk_ne2 : k ≠ 2 := by
    intro h2
    obtain ⟨q1, q2, h12, hq12⟩ := Finset.card_eq_two.mp h2
    have hsum : ∑ q : Q, oSize q = oSize q1 + oSize q2 := by
      rw [hq12, Finset.sum_pair h12]
    rw [hsum, h2] at hburn
    have := ho_ge3 q1
    have := ho_ge3 q2
    omega
  have hk3 : k = 3 := by omega
  obtain ⟨q1, q2, q3, h12, h13, h23, hQeq⟩ := Finset.card_eq_three.mp hk3
  have hsum3 : ∑ q : Q, oSize q = oSize q1 + oSize q2 + oSize q3 := by
    rw [hQeq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
    omega
  rw [hsum3, hk3] at hburn
  have hsumN : oSize q1 + oSize q2 + oSize q3 = N + 2 := by omega
  have mkA4 : ∀ qA qB qC : Q, (Finset.univ : Finset Q) = {qA, qB, qC} →
      N = 12 → eSize qA = 2 → eSize qB = 3 → eSize qC = 3 →
      (Nat.card H = 12 ∧
        (∃ O : Finset (Euc 3), O.card = 6 ∧
          (∀ p : Euc 3, p ∈ O ↔ p ∈ P ∧ Nat.card (rotStab Γ p) = 2)) ∧
        (∀ p ∈ P, Nat.card (rotStab Γ p) = 2 ∨ Nat.card (rotStab Γ p) = 3) ∧
        (∃ p ∈ P, Nat.card (rotStab Γ p) = 3)) := by
    intro qA qB qC hU hN12 heA heB heC
    have hoA : oSize qA = 6 := by have := horb_stab qA; rw [heA, hN12] at this; omega
    refine ⟨by rw [hN_eq, hN12], ?_, ?_, ?_⟩
    · refine ⟨(fiber qA).image Subtype.val, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hoA
      · intro p
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x.2, by rw [hstab_const x qA (Finset.mem_filter.mp hx).2, heA]⟩
        · rintro ⟨hpP, hst2⟩
          refine ⟨⟨p, hpP⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          have hmem : mkQ ⟨p, hpP⟩ ∈ (Finset.univ : Finset Q) := Finset.mem_univ _
          rw [hU] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with hq | hq | hq
          · exact hq
          · exfalso; have := hstab_const ⟨p, hpP⟩ qB hq; rw [hst2, heB] at this; omega
          · exfalso; have := hstab_const ⟨p, hpP⟩ qC hq; rw [hst2, heC] at this; omega
    · intro p hpP
      have hmem : mkQ ⟨p, hpP⟩ ∈ (Finset.univ : Finset Q) := Finset.mem_univ _
      rw [hU] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hq | hq | hq
      · left; rw [hstab_const ⟨p, hpP⟩ qA hq, heA]
      · right; rw [hstab_const ⟨p, hpP⟩ qB hq, heB]
      · right; rw [hstab_const ⟨p, hpP⟩ qC hq, heC]
    · exact ⟨(Quotient.out qB).1, (Quotient.out qB).2, heB⟩
  have mkS4 : ∀ qA qB qC : Q, (Finset.univ : Finset Q) = {qA, qB, qC} →
      N = 24 → eSize qA = 4 → eSize qB = 3 → eSize qC = 2 →
      (Nat.card H = 24 ∧
        (∃ O : Finset (Euc 3), O.card = 6 ∧
          (∀ p : Euc 3, p ∈ O ↔ p ∈ P ∧ Nat.card (rotStab Γ p) = 4)) ∧
        (∃ p ∈ P, Nat.card (rotStab Γ p) = 3)) := by
    intro qA qB qC hU hN24 heA heB heC
    have hoA : oSize qA = 6 := by have := horb_stab qA; rw [heA, hN24] at this; omega
    refine ⟨by rw [hN_eq, hN24], ?_, ⟨(Quotient.out qB).1, (Quotient.out qB).2, heB⟩⟩
    refine ⟨(fiber qA).image Subtype.val, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hoA
    · intro p
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, by rw [hstab_const x qA (Finset.mem_filter.mp hx).2, heA]⟩
      · rintro ⟨hpP, hst4⟩
        refine ⟨⟨p, hpP⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hmem : mkQ ⟨p, hpP⟩ ∈ (Finset.univ : Finset Q) := Finset.mem_univ _
        rw [hU] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hq | hq | hq
        · exact hq
        · exfalso; have := hstab_const ⟨p, hpP⟩ qB hq; rw [hst4, heB] at this; omega
        · exfalso; have := hstab_const ⟨p, hpP⟩ qC hq; rw [hst4, heC] at this; omega
  have hsol := burnside_triples_nat (ho_ge3 q1) (ho_ge3 q2) (ho_ge3 q3)
    (horb_stab q1) (horb_stab q2) (horb_stab q3) hsumN (he_mem q1) (he_mem q2) (he_mem q3)
  rcases hsol with ⟨hN12, ⟨e1, e2, e3⟩ | ⟨e2, e1, e3⟩ | ⟨e3, e1, e2⟩⟩ |
    ⟨hN24, ⟨e1, e2, e3⟩ | ⟨e1, e3, e2⟩ | ⟨e2, e1, e3⟩ | ⟨e2, e3, e1⟩ | ⟨e3, e1, e2⟩ | ⟨e3, e2, e1⟩⟩
  · left; exact mkA4 q1 q2 q3 hQeq hN12 e1 e2 e3
  · left; exact mkA4 q2 q1 q3 (by rw [hQeq]; ext x; simp; tauto) hN12 e2 e1 e3
  · left; exact mkA4 q3 q1 q2 (by rw [hQeq]; ext x; simp; tauto) hN12 e3 e1 e2
  · right; exact mkS4 q1 q2 q3 hQeq hN24 e1 e2 e3
  · right; exact mkS4 q1 q3 q2 (by rw [hQeq]; ext x; simp; tauto) hN24 e1 e3 e2
  · right; exact mkS4 q2 q1 q3 (by rw [hQeq]; ext x; simp; tauto) hN24 e2 e1 e3
  · right; exact mkS4 q2 q3 q1 (by rw [hQeq]; ext x; simp; tauto) hN24 e2 e3 e1
  · right; exact mkS4 q3 q1 q2 (by rw [hQeq]; ext x; simp; tauto) hN24 e3 e1 e2
  · right; exact mkS4 q3 q2 q1 (by rw [hQeq]; ext x; simp; tauto) hN24 e3 e2 e1

/-! ### 5. Orthonormal Frame Extraction and Main Theorem -/

/-- Decompose a 6-element antipodal-closed set of unit vectors into 3 antipodal pairs. -/
theorem antipodal_triple_of_six_poles {O : Finset (Euc 3)} (hcard : O.card = 6)
    (hunit : ∀ p ∈ O, ‖p‖ = 1) (hneg : ∀ p ∈ O, -p ∈ O) :
    ∃ u1 u2 u3 : Euc 3,
      u1 ∈ O ∧ u2 ∈ O ∧ u3 ∈ O ∧
      u2 ≠ u1 ∧ u2 ≠ -u1 ∧ u3 ≠ u1 ∧ u3 ≠ -u1 ∧ u3 ≠ u2 ∧ u3 ≠ -u2 ∧
      (∀ x : Euc 3, x ∈ O ↔ x = u1 ∨ x = -u1 ∨ x = u2 ∨ x = -u2 ∨ x = u3 ∨ x = -u3) := by
  classical
  obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < O.card)
  have hnu1 : -u1 ∈ O := hneg u1 hu1
  have hu1_ne : u1 ≠ -u1 := unit_ne_neg (hunit u1 hu1)
  let O1 : Finset (Euc 3) := (O.erase u1).erase (-u1)
  have hO1_card : O1.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu1_ne.symm, hnu1⟩),
      Finset.card_erase_of_mem hu1, hcard]
  obtain ⟨u2, hu2_O1⟩ := Finset.card_pos.mp (by omega : 0 < O1.card)
  have hu2_ne_nu1 : u2 ≠ -u1 := (Finset.mem_erase.mp hu2_O1).1
  have hu2_ne_u1 : u2 ≠ u1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu2_O1).2).1
  have hu2 : u2 ∈ O := (Finset.mem_erase.mp (Finset.mem_erase.mp hu2_O1).2).2
  have hnu2 : -u2 ∈ O := hneg u2 hu2
  have hu2_ne : u2 ≠ -u2 := unit_ne_neg (hunit u2 hu2)
  have hnu2_O1 : -u2 ∈ O1 := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hnu2⟩⟩
    · intro h; exact hu2_ne_u1 (by simpa using congrArg Neg.neg h)
    · intro h; exact hu2_ne_nu1 (by simpa using congrArg Neg.neg h)
  let O2 : Finset (Euc 3) := (O1.erase u2).erase (-u2)
  have hO2_card : O2.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu2_ne.symm, hnu2_O1⟩),
      Finset.card_erase_of_mem hu2_O1, hO1_card]
  obtain ⟨u3, hu3_O2⟩ := Finset.card_pos.mp (by omega : 0 < O2.card)
  have hu3_ne_nu2 : u3 ≠ -u2 := (Finset.mem_erase.mp hu3_O2).1
  have hu3_ne_u2 : u3 ≠ u2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3_O2).2).1
  have hu3_O1 : u3 ∈ O1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3_O2).2).2
  have hu3_ne_nu1 : u3 ≠ -u1 := (Finset.mem_erase.mp hu3_O1).1
  have hu3_ne_u1 : u3 ≠ u1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3_O1).2).1
  have hu3 : u3 ∈ O := (Finset.mem_erase.mp (Finset.mem_erase.mp hu3_O1).2).2
  have hnu3 : -u3 ∈ O := hneg u3 hu3
  have hu3_ne : u3 ≠ -u3 := unit_ne_neg (hunit u3 hu3)
  let S : Finset (Euc 3) := {u1, -u1, u2, -u2, u3, -u3}
  have hS_sub : S ⊆ O := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hS_card : S.card = 6 := by
    have hnu1_ne_u2 : -u1 ≠ u2 := hu2_ne_nu1.symm
    have hnu1_ne_nu2 : -u1 ≠ -u2 := fun h => hu2_ne_u1 (by simpa using congrArg Neg.neg h.symm)
    have hnu1_ne_u3 : -u1 ≠ u3 := hu3_ne_nu1.symm
    have hnu1_ne_nu3 : -u1 ≠ -u3 := fun h => hu3_ne_u1 (by simpa using congrArg Neg.neg h.symm)
    have hu1_ne_nu2 : u1 ≠ -u2 := fun h => hu2_ne_nu1 (by simpa using congrArg Neg.neg h.symm)
    have hu1_ne_nu3 : u1 ≠ -u3 := fun h => hu3_ne_nu1 (by simpa using congrArg Neg.neg h.symm)
    have hu2_ne_nu3 : u2 ≠ -u3 := fun h => hu3_ne_nu2 (by simpa using congrArg Neg.neg h.symm)
    have hnu2_ne_nu3 : -u2 ≠ -u3 := fun h => hu3_ne_u2 (by simpa using congrArg Neg.neg h.symm)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hu3_ne]
    · simp [hu3_ne_nu2.symm, hnu2_ne_nu3]
    · simp [hu2_ne, hu3_ne_u2.symm, hu2_ne_nu3]
    · simp [hnu1_ne_u2, hnu1_ne_nu2, hnu1_ne_u3, hnu1_ne_nu3]
    · simp [hu1_ne, hu2_ne_u1.symm, hu1_ne_nu2, hu3_ne_u1.symm, hu1_ne_nu3]
  have hSeq : S = O := Finset.eq_of_subset_of_card_le hS_sub (by omega)
  refine ⟨u1, u2, u3, hu1, hu2, hu3, hu2_ne_u1, hu2_ne_nu1, hu3_ne_u1, hu3_ne_nu1,
    hu3_ne_u2, hu3_ne_nu2, fun x => ?_⟩
  rw [← hSeq]
  simp [S]

/-- Shared cubic frame constructor: given an orthonormal triple `(u1, u2, u3)` preserved up to
sign/permutation by `pointGroup Γ`, with a 180° rotation `r1` about `u1` and a 3-cycle `s ∈ rotGroup Γ`,
construct `U : Orth 3` satisfying `cubicA4 ≤ U * pointGroup Γ * U⁻¹ ≤ cubicOh`. -/
theorem exists_orth_of_cubic_frame {Γ : Subgroup (EucIsom 3)}
    {u1 u2 u3 : Euc 3} (hT : IsOrthonormalTriple u1 u2 u3)
    {r1 : Orth 3} (hr1_G : r1 ∈ pointGroup Γ)
    (hr1_1 : r1 u1 = u1) (hr1_2 : r1 u2 = -u2) (hr1_3 : r1 u3 = -u3)
    {s : Orth 3} (hs_rot : s ∈ rotGroup Γ)
    {ε1 ε2 ε3 : ℝ} (hε1 : ε1 = 1 ∨ ε1 = -1) (hε2 : ε2 = 1 ∨ ε2 = -1) (hε3 : ε3 = 1 ∨ ε3 = -1)
    (hs1 : s u1 = ε1 • u2) (hs2 : s u2 = ε2 • u3) (hs3 : s u3 = ε3 • u1)
    (hG_perm : ∀ g ∈ pointGroup Γ, ∀ u ∈ ({u1, -u1, u2, -u2, u3, -u3} : Set (Euc 3)),
      g u ∈ ({u1, -u1, u2, -u2, u3, -u3} : Set (Euc 3))) :
    ∃ U : Orth 3,
      ∀ g : Orth 3,
        (g ∈ cubicA4 → U⁻¹ * g * U ∈ pointGroup Γ) ∧
        (g ∈ pointGroup Γ → U * g * U⁻¹ ∈ cubicOh) := by
  have hprod : ε1 * ε2 * ε3 = 1 := by
    let B := basisOfTriple hT
    let M := LinearMap.toMatrix B B s.toLinearMap
    have hdetM : M.det = 1 := by
      rw [LinearMap.det_toMatrix B s.toLinearMap]; exact hs_rot.2
    have hvu : inner ℝ u2 u1 = 0 := by rw [real_inner_comm]; exact hT.2.2.2.1
    have hwu : inner ℝ u3 u1 = 0 := by rw [real_inner_comm]; exact hT.2.2.2.2.1
    have hwv : inner ℝ u3 u2 = 0 := by rw [real_inner_comm]; exact hT.2.2.2.2.2
    rw [Matrix.det_fin_three] at hdetM
    simp [M, B, LinearMap.toMatrix_apply, basisOfTriple_zero, basisOfTriple_one,
      basisOfTriple_two, basisOfTriple_repr_zero, basisOfTriple_repr_one,
      basisOfTriple_repr_two, hs1, hs2, hs3, hT.1, hT.2.1, hT.2.2.1,
      hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2, hvu, hwu, hwv] at hdetM
    linarith
  let v1 : Euc 3 := u1
  let v2 : Euc 3 := ε1 • u2
  let v3 : Euc 3 := (ε1 * ε2) • u3
  have hε1_abs : |ε1| = 1 := by rcases hε1 with rfl | rfl <;> norm_num
  have hε12_abs : |ε1 * ε2| = 1 := by
    rcases hε1 with rfl | rfl <;> rcases hε2 with rfl | rfl <;> norm_num
  have hT' : IsOrthonormalTriple v1 v2 v3 := by
    refine ⟨hT.1, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [v2]; rw [norm_smul, Real.norm_eq_abs, hε1_abs, one_mul, hT.2.1]
    · dsimp [v3]; rw [norm_smul, Real.norm_eq_abs, hε12_abs, one_mul, hT.2.2.1]
    · dsimp [v1, v2]; rw [inner_smul_right, hT.2.2.2.1, mul_zero]
    · dsimp [v1, v3]; rw [inner_smul_right, hT.2.2.2.2.1, mul_zero]
    · dsimp [v2, v3]; rw [inner_smul_left, inner_smul_right, hT.2.2.2.2.2, mul_zero, mul_zero]
  have hs_v1 : s v1 = v2 := hs1
  have hs_v2 : s v2 = v3 := by dsimp [v2, v3]; rw [map_smul, hs2, smul_smul]
  have hs_v3 : s v3 = v1 := by
    dsimp [v3, v1]
    rw [map_smul, hs3, smul_smul, hprod, one_smul]
  have hr1_v1 : r1 v1 = v1 := hr1_1
  have hr1_v2 : r1 v2 = -v2 := by dsimp [v2]; rw [map_smul, hr1_2, smul_neg]
  have hr1_v3 : r1 v3 = -v3 := by dsimp [v3]; rw [map_smul, hr1_3, smul_neg]
  let U : Orth 3 := (orthOfTriple hT')⁻¹
  have hU_v1 : U v1 = WithLp.toLp 2 ![1, 0, 0] := by
    ext i
    fin_cases i <;> simp [U, orthOfTriple_inv_apply, hT'.1, hT'.2.2.2.1, hT'.2.2.2.2.1]
  have hU_v2 : U v2 = WithLp.toLp 2 ![0, 1, 0] := by
    ext i
    have hvu : inner ℝ v2 v1 = 0 := by rw [real_inner_comm]; exact hT'.2.2.2.1
    fin_cases i <;> simp [U, orthOfTriple_inv_apply, hT'.2.1, hvu, hT'.2.2.2.2.2]
  have hU_v3 : U v3 = WithLp.toLp 2 ![0, 0, 1] := by
    ext i
    have hwu : inner ℝ v3 v1 = 0 := by rw [real_inner_comm]; exact hT'.2.2.2.2.1
    have hwv : inner ℝ v3 v2 = 0 := by rw [real_inner_comm]; exact hT'.2.2.2.2.2
    fin_cases i <;> simp [U, orthOfTriple_inv_apply, hT'.2.2.1, hwu, hwv]
  have hUinv_0 : U⁻¹ (WithLp.toLp 2 ![1, 0, 0]) = v1 := by rw [← hU_v1]; exact U.symm_apply_apply v1
  have hUinv_1 : U⁻¹ (WithLp.toLp 2 ![0, 1, 0]) = v2 := by rw [← hU_v2]; exact U.symm_apply_apply v2
  have hUinv_2 : U⁻¹ (WithLp.toLp 2 ![0, 0, 1]) = v3 := by rw [← hU_v3]; exact U.symm_apply_apply v3
  have hRx_eq : U⁻¹ * cubicRx * U = r1 := by
    refine orth_eq_of_triple hT' ?_ ?_ ?_
    · change U⁻¹ (cubicRx (U v1)) = r1 v1
      rw [hU_v1, hr1_v1]
      have : cubicRx (WithLp.toLp 2 ![1, 0, 0]) = WithLp.toLp 2 ![1, 0, 0] := by
        ext i; fin_cases i <;> simp [cubicRx]
      rw [this, hUinv_0]
    · change U⁻¹ (cubicRx (U v2)) = r1 v2
      rw [hU_v2, hr1_v2]
      have : cubicRx (WithLp.toLp 2 ![0, 1, 0]) = -(WithLp.toLp 2 ![0, 1, 0]) := by
        ext i; fin_cases i <;> simp [cubicRx]
      rw [this, map_neg, hUinv_1]
    · change U⁻¹ (cubicRx (U v3)) = r1 v3
      rw [hU_v3, hr1_v3]
      have : cubicRx (WithLp.toLp 2 ![0, 0, 1]) = -(WithLp.toLp 2 ![0, 0, 1]) := by
        ext i; fin_cases i <;> simp [cubicRx]
      rw [this, map_neg, hUinv_2]
  have hS_eq : U⁻¹ * cubicS * U = s⁻¹ := by
    have hs_inv1 : s⁻¹ v1 = v3 := by rw [← hs_v3]; exact s.symm_apply_apply v3
    have hs_inv2 : s⁻¹ v2 = v1 := by rw [← hs_v1]; exact s.symm_apply_apply v1
    have hs_inv3 : s⁻¹ v3 = v2 := by rw [← hs_v2]; exact s.symm_apply_apply v2
    refine orth_eq_of_triple hT' ?_ ?_ ?_
    · change U⁻¹ (cubicS (U v1)) = s⁻¹ v1
      rw [hU_v1, hs_inv1]
      have : cubicS (WithLp.toLp 2 ![1, 0, 0]) = WithLp.toLp 2 ![0, 0, 1] := by
        ext i; fin_cases i <;> simp [cubicS]
      rw [this, hUinv_2]
    · change U⁻¹ (cubicS (U v2)) = s⁻¹ v2
      rw [hU_v2, hs_inv2]
      have : cubicS (WithLp.toLp 2 ![0, 1, 0]) = WithLp.toLp 2 ![1, 0, 0] := by
        ext i; fin_cases i <;> simp [cubicS]
      rw [this, hUinv_0]
    · change U⁻¹ (cubicS (U v3)) = s⁻¹ v3
      rw [hU_v3, hs_inv3]
      have : cubicS (WithLp.toLp 2 ![0, 0, 1]) = WithLp.toLp 2 ![0, 1, 0] := by
        ext i; fin_cases i <;> simp [cubicS]
      rw [this, hUinv_1]
  have hset_eq : ({v1, -v1, v2, -v2, v3, -v3} : Set (Euc 3)) =
      {u1, -u1, u2, -u2, u3, -u3} := by
    ext x
    dsimp [v1, v2, v3]
    rcases hε1 with rfl | rfl <;> rcases hε2 with rfl | rfl <;> simp <;> tauto
  let e : Fin 3 → Euc 3 := ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]]
  have he_U : ∀ j : Fin 3, U⁻¹ (e j) ∈ ({v1, -v1, v2, -v2, v3, -v3} : Set (Euc 3)) := fun j => by
    fin_cases j
    · simp [e, hUinv_0]
    · simp [e, hUinv_1]
    · simp [e, hUinv_2]
  have hU_set : ∀ w ∈ ({v1, -v1, v2, -v2, v3, -v3} : Set (Euc 3)),
      ∃ (k : Fin 3) (δ : ℤ), (δ = 1 ∨ δ = -1) ∧ U w = (δ : ℝ) • e k := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 1, Or.inl rfl, by simp only [Int.cast_one, one_smul]; exact hU_v1⟩
    · exact ⟨0, -1, Or.inr rfl, by simp only [Int.cast_neg, Int.cast_one, neg_one_smul, map_neg]; exact congrArg Neg.neg hU_v1⟩
    · exact ⟨1, 1, Or.inl rfl, by simp only [Int.cast_one, one_smul]; exact hU_v2⟩
    · exact ⟨1, -1, Or.inr rfl, by simp only [Int.cast_neg, Int.cast_one, neg_one_smul, map_neg]; exact congrArg Neg.neg hU_v2⟩
    · exact ⟨2, 1, Or.inl rfl, by simp only [Int.cast_one, one_smul]; exact hU_v3⟩
    · exact ⟨2, -1, Or.inr rfl, by simp only [Int.cast_neg, Int.cast_one, neg_one_smul, map_neg]; exact congrArg Neg.neg hU_v3⟩
  refine ⟨U, fun g => ⟨?_, ?_⟩⟩
  · intro hgA4
    let P : Subgroup (Orth 3) :=
      { carrier := {x : Orth 3 | U⁻¹ * x * U ∈ pointGroup Γ}
        one_mem' := by show U⁻¹ * 1 * U ∈ pointGroup Γ; simp [(pointGroup Γ).one_mem]
        mul_mem' := fun {a b} ha hb => by
          show U⁻¹ * (a * b) * U ∈ pointGroup Γ
          have : U⁻¹ * (a * b) * U = (U⁻¹ * a * U) * (U⁻¹ * b * U) := by group
          rw [this]
          exact (pointGroup Γ).mul_mem ha hb
        inv_mem' := fun {a} ha => by
          show U⁻¹ * a⁻¹ * U ∈ pointGroup Γ
          have : U⁻¹ * a⁻¹ * U = (U⁻¹ * a * U)⁻¹ := by group
          rw [this]
          exact (pointGroup Γ).inv_mem ha }
    have hle : cubicA4 ≤ P := by
      rw [cubicA4, Subgroup.closure_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · show U⁻¹ * cubicRx * U ∈ pointGroup Γ
        rw [hRx_eq]; exact hr1_G
      · show U⁻¹ * cubicS * U ∈ pointGroup Γ
        rw [hS_eq]; exact (pointGroup Γ).inv_mem hs_rot.1
    exact hle hgA4
  · intro hgG
    let g' : Orth 3 := U * g * U⁻¹
    have hmap_e : ∀ j : Fin 3, ∃ (k : Fin 3) (δ : ℤ), (δ = 1 ∨ δ = -1) ∧ g' (e j) = (δ : ℝ) • e k := by
      intro j
      have h1 : U⁻¹ (e j) ∈ ({u1, -u1, u2, -u2, u3, -u3} : Set (Euc 3)) := by
        rw [← hset_eq]; exact he_U j
      have h2 : g (U⁻¹ (e j)) ∈ ({v1, -v1, v2, -v2, v3, -v3} : Set (Euc 3)) := by
        rw [hset_eq]; exact hG_perm g hgG _ h1
      exact hU_set (g (U⁻¹ (e j))) h2
    choose τ δ hδ hτ using hmap_e
    have hτ_inj : Function.Injective τ := by
      intro j₁ j₂ hEq
      by_contra hne
      have hinner0 : inner ℝ (e j₁) (e j₂) = 0 := by
        fin_cases j₁ <;> fin_cases j₂ <;> simp [e, inner_euc3] at hne ⊢
      have h1 : inner ℝ (g' (e j₁)) (g' (e j₂)) = 0 := by
        rw [g'.inner_map_map, hinner0]
      rw [hτ j₁, hτ j₂, hEq, inner_smul_left, inner_smul_right] at h1
      have he_self : inner ℝ (e (τ j₂)) (e (τ j₂)) = 1 := by
        generalize τ j₂ = k
        rw [inner_euc3]
        fin_cases k <;> simp [e]
      rw [he_self] at h1
      rcases hδ j₁ with h1' | h1' <;> rcases hδ j₂ with h2' | h2' <;> simp [h1', h2'] at h1
    let eτ : Fin 3 ≃ Fin 3 := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
    let σ : Equiv.Perm (Fin 3) := eτ.symm
    refine ⟨σ, fun i => δ (σ i), fun i => hδ (σ i), fun x i => ?_⟩
    have hx : x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 := by
      ext m; fin_cases m <;> simp [e]
    have he_coord : ∀ (k m : Fin 3), e k m = if m = k then (1 : ℝ) else 0 := fun k m => by
      fin_cases k <;> fin_cases m <;> simp [e]
    have hgx : g' x = (x 0 * (δ 0 : ℝ)) • e (τ 0) + (x 1 * (δ 1 : ℝ)) • e (τ 1) +
        (x 2 * (δ 2 : ℝ)) • e (τ 2) := by
      conv_lhs => rw [hx]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hτ 0, hτ 1, hτ 2,
        smul_smul, smul_smul, smul_smul]
    have hsum_eq : g' x i = ∑ j : Fin 3, x j * (δ j : ℝ) * e (τ j) i := by
      rw [hgx, Fin.sum_univ_three]
      simp [PiLp.add_apply, PiLp.smul_apply, mul_assoc]
    rw [hsum_eq]
    have hσ_app : τ (σ i) = i := by
      change eτ (eτ.symm i) = i
      exact eτ.apply_symm_apply i
    rw [Finset.sum_eq_single (σ i)]
    · rw [hσ_app, he_coord i i]
      simp [mul_comm]
    · intro j _ hjne
      have hτne : i ≠ τ j := by
        intro heq
        apply hjne
        exact hτ_inj (heq.symm.trans hσ_app.symm)
      rw [he_coord (τ j) i]
      simp [hτne]
    · intro h; exact absurd (Finset.mem_univ (σ i)) h

/-- Shared helper: given an orthonormal triple `(u1, u2, u3)` preserved by `pointGroup Γ`,
an involution `r1` about `u1`, and an order-3 rotation `s ∈ rotGroup Γ` that fixes none of the
3 axes `{±u1}, {±u2}, {±u3}`, dispatch into `exists_orth_of_cubic_frame`. -/
theorem exists_orth_of_triple_and_order3 {Γ : Subgroup (EucIsom 3)}
    {u1 u2 u3 : Euc 3} (hT : IsOrthonormalTriple u1 u2 u3)
    (h21 : u2 ≠ u1) (h2n1 : u2 ≠ -u1) (h31 : u3 ≠ u1) (h3n1 : u3 ≠ -u1)
    {r1 : Orth 3} (hr1_G : r1 ∈ pointGroup Γ)
    (hr1_1 : r1 u1 = u1) (hr1_2 : r1 u2 = -u2) (hr1_3 : r1 u3 = -u3)
    {s : rotGroup Γ} (hs3 : s ^ 3 = 1)
    (hs_no1 : s.1 u1 ≠ u1 ∧ s.1 u1 ≠ -u1)
    (hs_no2 : s.1 u2 ≠ u2 ∧ s.1 u2 ≠ -u2)
    (hs_no3 : s.1 u3 ≠ u3 ∧ s.1 u3 ≠ -u3)
    (hG_perm : ∀ g ∈ pointGroup Γ, ∀ u ∈ ({u1, -u1, u2, -u2, u3, -u3} : Set (Euc 3)),
      g u ∈ ({u1, -u1, u2, -u2, u3, -u3} : Set (Euc 3))) :
    ∃ U : Orth 3,
      ∀ g : Orth 3,
        (g ∈ cubicA4 → U⁻¹ * g * U ∈ pointGroup Γ) ∧
        (g ∈ pointGroup Γ → U * g * U⁻¹ ∈ cubicOh) := by
  have hs_pow3 : ∀ x : Euc 3, s.1 (s.1 (s.1 x)) = x := fun x => by
    have := congrArg (fun f : rotGroup Γ => f.1 x) ((pow_three_eq s).symm.trans hs3)
    simpa using this
  have hsu1 : s.1 u1 = u1 ∨ s.1 u1 = -u1 ∨ s.1 u1 = u2 ∨ s.1 u1 = -u2 ∨ s.1 u1 = u3 ∨ s.1 u1 = -u3 := by
    have := hG_perm s.1 s.2.1 u1 (by simp); simpa using this
  have hsu2 : s.1 u2 = u1 ∨ s.1 u2 = -u1 ∨ s.1 u2 = u2 ∨ s.1 u2 = -u2 ∨ s.1 u2 = u3 ∨ s.1 u2 = -u3 := by
    have := hG_perm s.1 s.2.1 u2 (by simp); simpa using this
  have hsu3 : s.1 u3 = u1 ∨ s.1 u3 = -u1 ∨ s.1 u3 = u2 ∨ s.1 u3 = -u2 ∨ s.1 u3 = u3 ∨ s.1 u3 = -u3 := by
    have := hG_perm s.1 s.2.1 u3 (by simp); simpa using this
  have hsign_of : ∀ (x y : Euc 3), (x = y ∨ x = -y) → ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ x = ε • y := by
    rintro x y (rfl | rfl)
    · exact ⟨1, Or.inl rfl, by simp⟩
    · exact ⟨-1, Or.inr rfl, by simp⟩
  have hdisj : ∀ (x y : Euc 3), ‖y‖ = 1 → inner ℝ x y = 0 → s.1 x ≠ s.1 y ∧ s.1 x ≠ -s.1 y := by
    intro x y hy hxy
    refine ⟨fun heq => ?_, fun heq => ?_⟩
    · have h1 := s.1.inner_map_map x y
      rw [heq, hxy, real_inner_self_eq_norm_sq, s.1.norm_map, hy] at h1; norm_num at h1
    · have h1 := s.1.inner_map_map x y
      rw [heq, hxy, inner_neg_left, real_inner_self_eq_norm_sq, s.1.norm_map, hy] at h1; norm_num at h1
  have hT_sw : IsOrthonormalTriple u1 u3 u2 :=
    ⟨hT.1, hT.2.2.1, hT.2.1, hT.2.2.2.2.1, hT.2.2.2.1, by rw [real_inner_comm]; exact hT.2.2.2.2.2⟩
  have hG_perm_sw : ∀ g ∈ pointGroup Γ, ∀ u ∈ ({u1, -u1, u3, -u3, u2, -u2} : Set (Euc 3)),
      g u ∈ ({u1, -u1, u3, -u3, u2, -u2} : Set (Euc 3)) := by
    intro g hg u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    have hu' : u ∈ ({u1, -u1, u2, -u2, u3, -u3} : Set (Euc 3)) := by
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hgu' := hG_perm g hg u hu'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgu'
    rcases hgu' with h | h | h | h | h | h <;> simp [h]
  rcases hsu1 with h | h | h | h | h | h
  · exact absurd h hs_no1.1
  · exact absurd h hs_no1.2
  · have hs2_pm : s.1 u2 = u3 ∨ s.1 u2 = -u3 := by
      rcases hsu2 with h2 | h2 | h2 | h2 | h2 | h2
      · exfalso; have hp := hs_pow3 u1; rw [h, h2, h] at hp; exact h21 hp
      · exfalso; have hp := hs_pow3 u1; rw [h, h2, map_neg, h] at hp
        exact h2n1 (by simpa using congrArg Neg.neg hp)
      · exact absurd h2 hs_no2.1
      · exact absurd h2 hs_no2.2
      · exact Or.inl h2
      · exact Or.inr h2
    have hs3_pm : s.1 u3 = u1 ∨ s.1 u3 = -u1 := by
      have hd1 := hdisj u1 u3 hT.2.2.1 hT.2.2.2.2.1
      rcases hsu3 with h3 | h3 | h3 | h3 | h3 | h3
      · exact Or.inl h3
      · exact Or.inr h3
      · exact absurd (h.trans h3.symm) hd1.1
      · exact absurd (by rw [h, h3, neg_neg]) hd1.2
      · exact absurd h3 hs_no3.1
      · exact absurd h3 hs_no3.2
    rcases hsign_of _ _ hs2_pm with ⟨ε2, hε2, hs2_eq⟩
    rcases hsign_of _ _ hs3_pm with ⟨ε3, hε3, hs3_eq⟩
    exact exists_orth_of_cubic_frame hT hr1_G hr1_1 hr1_2 hr1_3 s.2
      (Or.inl rfl) hε2 hε3 (by simp [h]) hs2_eq hs3_eq hG_perm
  · have hs2_pm : s.1 u2 = u3 ∨ s.1 u2 = -u3 := by
      rcases hsu2 with h2 | h2 | h2 | h2 | h2 | h2
      · exfalso; have hp := hs_pow3 u1; rw [h, map_neg, h2, map_neg, h, neg_neg] at hp; exact h21 hp
      · exfalso; have hp := hs_pow3 u1; rw [h, map_neg, h2, neg_neg, h] at hp
        exact h2n1 (by simpa using congrArg Neg.neg hp)
      · exact absurd h2 hs_no2.1
      · exact absurd h2 hs_no2.2
      · exact Or.inl h2
      · exact Or.inr h2
    have hs3_pm : s.1 u3 = u1 ∨ s.1 u3 = -u1 := by
      have hd1 := hdisj u1 u3 hT.2.2.1 hT.2.2.2.2.1
      rcases hsu3 with h3 | h3 | h3 | h3 | h3 | h3
      · exact Or.inl h3
      · exact Or.inr h3
      · exact absurd (by rw [h, h3]) hd1.2
      · exact absurd (h.trans h3.symm) hd1.1
      · exact absurd h3 hs_no3.1
      · exact absurd h3 hs_no3.2
    rcases hsign_of _ _ hs2_pm with ⟨ε2, hε2, hs2_eq⟩
    rcases hsign_of _ _ hs3_pm with ⟨ε3, hε3, hs3_eq⟩
    exact exists_orth_of_cubic_frame hT hr1_G hr1_1 hr1_2 hr1_3 s.2
      (Or.inr rfl) hε2 hε3 (by simp [h]) hs2_eq hs3_eq hG_perm
  · have hs3_pm : s.1 u3 = u2 ∨ s.1 u3 = -u2 := by
      rcases hsu3 with h3 | h3 | h3 | h3 | h3 | h3
      · exfalso; have hp := hs_pow3 u1; rw [h, h3, h] at hp; exact h31 hp
      · exfalso; have hp := hs_pow3 u1; rw [h, h3, map_neg, h] at hp
        exact h3n1 (by simpa using congrArg Neg.neg hp)
      · exact Or.inl h3
      · exact Or.inr h3
      · exact absurd h3 hs_no3.1
      · exact absurd h3 hs_no3.2
    have hs2_pm : s.1 u2 = u1 ∨ s.1 u2 = -u1 := by
      have hd1 := hdisj u1 u2 hT.2.1 hT.2.2.2.1
      rcases hsu2 with h2 | h2 | h2 | h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr h2
      · exact absurd h2 hs_no2.1
      · exact absurd h2 hs_no2.2
      · exact absurd (h.trans h2.symm) hd1.1
      · exact absurd (by rw [h, h2, neg_neg]) hd1.2
    rcases hsign_of _ _ hs3_pm with ⟨ε2, hε2, hs3_eq⟩
    rcases hsign_of _ _ hs2_pm with ⟨ε3, hε3, hs2_eq⟩
    exact exists_orth_of_cubic_frame hT_sw hr1_G hr1_1 hr1_3 hr1_2 s.2
      (Or.inl rfl) hε2 hε3 (by simp [h]) hs3_eq hs2_eq hG_perm_sw
  · have hs3_pm : s.1 u3 = u2 ∨ s.1 u3 = -u2 := by
      rcases hsu3 with h3 | h3 | h3 | h3 | h3 | h3
      · exfalso; have hp := hs_pow3 u1; rw [h, map_neg, h3, map_neg, h, neg_neg] at hp; exact h31 hp
      · exfalso; have hp := hs_pow3 u1; rw [h, map_neg, h3, neg_neg, h] at hp
        exact h3n1 (by simpa using congrArg Neg.neg hp)
      · exact Or.inl h3
      · exact Or.inr h3
      · exact absurd h3 hs_no3.1
      · exact absurd h3 hs_no3.2
    have hs2_pm : s.1 u2 = u1 ∨ s.1 u2 = -u1 := by
      have hd1 := hdisj u1 u2 hT.2.1 hT.2.2.2.1
      rcases hsu2 with h2 | h2 | h2 | h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr h2
      · exact absurd h2 hs_no2.1
      · exact absurd h2 hs_no2.2
      · exact absurd (by rw [h, h2]) hd1.2
      · exact absurd (h.trans h2.symm) hd1.1
    rcases hsign_of _ _ hs3_pm with ⟨ε2, hε2, hs3_eq⟩
    rcases hsign_of _ _ hs2_pm with ⟨ε3, hε3, hs2_eq⟩
    exact exists_orth_of_cubic_frame hT_sw hr1_G hr1_1 hr1_3 hr1_2 s.2
      (Or.inr rfl) hε2 hε3 (by simp [h]) hs3_eq hs2_eq hG_perm_sw

/-- **Unconditional proof of `CubicPointGroupClassProp`**:
every `ℚ`-irreducible 3D cocompact crystallographic group has point group conjugate in `O(3)`
to a subgroup between `cubicA4` and `cubicOh`. -/
theorem cubicPointGroupClassProp_proved (Γ : Subgroup (EucIsom 3)) :
    CubicPointGroupClassProp Γ := by
  classical
  intro hΓ hIrr
  have : Fintype (rotGroup Γ) := (hΓ.2.2.subset (rotGroup_le_pointGroup Γ)).fintype
  -- Helper: given a pole p3 with |rotStab Γ p3| = 3, extract an order-3 element s ∈ rotGroup Γ
  have hex_ord3 : ∀ p3 : Euc 3, Nat.card (rotStab Γ p3) = 3 →
      ∃ s : rotGroup Γ, s ≠ 1 ∧ s ^ 3 = 1 := by
    intro p3 hp3_stab3
    have : Fintype (rotStab Γ p3) := (rotStab_finite hΓ p3).fintype
    have hcard3 : Fintype.card (rotStab Γ p3) = 3 := by
      rw [← Nat.card_eq_fintype_card]; exact hp3_stab3
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (rotStab Γ p3))
    have hex_a : ∃ x : rotStab Γ p3, x ≠ 1 := by
      by_cases ha : a = 1
      · exact ⟨b, fun hb => hab (ha.trans hb.symm)⟩
      · exact ⟨a, ha⟩
    rcases hex_a with ⟨x, hx_ne⟩
    have hx_pow : x ^ Fintype.card (rotStab Γ p3) = 1 := pow_card_eq_one
    have hx3 : x ^ 3 = 1 := by rwa [hcard3] at hx_pow
    have hx3_val : x.1 ^ 3 = 1 := by
      have := congrArg (fun z : rotStab Γ p3 => z.1) hx3
      simpa using this
    exact ⟨⟨x.1, x.2.1⟩, fun h => hx_ne (Subtype.ext (congrArg (fun z : rotGroup Γ => z.1) h)),
      Subtype.ext hx3_val⟩
  -- Helper: an order-3 element s ∈ rotGroup Γ cannot fix or negate u when 3 ∤ |rotStab Γ u|
  have hord3_no_axis : ∀ (s : rotGroup Γ), s ≠ 1 → s ^ 3 = 1 →
      ∀ (u : Euc 3), ‖u‖ = 1 → ¬(3 ∣ Nat.card (rotStab Γ u)) → s.1 u ≠ u ∧ s.1 u ≠ -u := by
    intro s hs_ne hs3 u hu hndvd
    have hs_u_ne : s.1 u ≠ u := by
      intro hsu
      have : Fintype (rotStab Γ u) := (rotStab_finite hΓ u).fintype
      let s' : rotStab Γ u := ⟨s.1, ⟨s.2, hsu⟩⟩
      have hord3 : orderOf s' = 3 := by
        have hs3_val : s.1 ^ 3 = 1 := by
          have := congrArg (fun z : rotGroup Γ => z.1) hs3
          simpa using this
        have h3' : s' ^ 3 = 1 := Subtype.ext hs3_val
        have hdvd := orderOf_dvd_of_pow_eq_one h3'
        have hne1 : orderOf s' ≠ 1 := by
          rw [ne_eq, orderOf_eq_one_iff]
          intro h0
          exact hs_ne (Subtype.ext (congrArg (fun z : rotStab Γ u => z.1) h0))
        have hpos := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
        have hle := Nat.le_of_dvd (by norm_num) hdvd
        have hne2 : orderOf s' ≠ 2 := by intro h2; rw [h2] at hdvd; norm_num at hdvd
        omega
      apply hndvd
      have hdvd_card : orderOf s' ∣ Fintype.card (rotStab Γ u) := orderOf_dvd_card
      rw [hord3, ← Nat.card_eq_fintype_card] at hdvd_card
      exact hdvd_card
    refine ⟨hs_u_ne, fun hm1 => ?_⟩
    have hpow3 : s.1 (s.1 (s.1 u)) = u := by
      have := congrArg (fun f : rotGroup Γ => f.1 u) ((pow_three_eq s).symm.trans hs3)
      simpa using this
    rw [hm1, map_neg, hm1, neg_neg, hm1] at hpow3
    exact unit_ne_neg hu hpow3.symm
  rcases rotGroup_burnside_cases hΓ hIrr with
    ⟨hN12, ⟨O, hO_card, hO_spec⟩, hord23, ⟨p3, _, hp3_stab3⟩⟩ |
    ⟨hN24, ⟨O, hO_card, hO_spec⟩, ⟨p3, _, hp3_stab3⟩⟩
  · -- CASE A4: |rotGroup Γ| = 12, unique 6-pole set O with |Stab| = 2
    have hO_unit : ∀ p ∈ O, ‖p‖ = 1 := fun p hp => ((hO_spec p).mp hp).1.1
    have hO_neg : ∀ p ∈ O, -p ∈ O := fun p hp => by
      rcases (hO_spec p).mp hp with ⟨⟨hp_norm, h, hh_ne, hhp⟩, hst2⟩
      rw [hO_spec]
      refine ⟨⟨by rw [norm_neg, hp_norm], ⟨h, hh_ne, by rw [map_neg, hhp]⟩⟩, ?_⟩
      rw [rotStab_card_neg, hst2]
    have hO_G : ∀ g ∈ pointGroup Γ, ∀ p ∈ O, g p ∈ O := fun g hg p hp => by
      rcases (hO_spec p).mp hp with ⟨⟨hp_norm, h, hh_ne, hhp⟩, hst2⟩
      rw [hO_spec]
      refine ⟨⟨by rw [g.norm_map, hp_norm], ?_⟩, by rw [rotStab_card_conj hg, hst2]⟩
      refine ⟨⟨g * h.1 * g⁻¹, rotGroup_conj_mem hg h.2⟩, ?_, ?_⟩
      · intro h1
        apply hh_ne
        have hval : g * h.1 * g⁻¹ = 1 := congrArg Subtype.val h1
        apply Subtype.ext
        calc h.1 = g⁻¹ * (g * h.1 * g⁻¹) * g := by group
          _ = g⁻¹ * 1 * g := by rw [hval]
          _ = 1 := by group
      · change (g * h.1 * g⁻¹) (g p) = g p
        simp [hhp]
    obtain ⟨u1, u2, u3, hu1, hu2, hu3, h21, h2n1, h31, h3n1, h32, h3n2, hO_eq⟩ :=
      antipodal_triple_of_six_poles hO_card hO_unit hO_neg
    have hex_inv : ∀ u ∈ O, ∃ r : rotGroup Γ, r ≠ 1 ∧ r.1 u = u ∧ r.1 * r.1 = 1 ∧
        ∀ x : rotGroup Γ, x ≠ 1 → x.1 u = u → x = r := by
      intro u hu
      rcases (hO_spec u).mp hu with ⟨⟨_, r, hr_ne, hru⟩, hst2⟩
      have : Fintype (rotStab Γ u) := (rotStab_finite hΓ u).fintype
      have hcard2 : Fintype.card (rotStab Γ u) = 2 := by rw [← Nat.card_eq_fintype_card]; exact hst2
      have huniq : ∀ x : rotGroup Γ, x ≠ 1 → x.1 u = u → x = r := fun x hx hxu => by
        by_contra hxr
        let s : Finset (rotStab Γ u) := {1, ⟨r.1, ⟨r.2, hru⟩⟩, ⟨x.1, ⟨x.2, hxu⟩⟩}
        have hr_ne' : (⟨r.1, ⟨r.2, hru⟩⟩ : rotStab Γ u) ≠ 1 :=
          fun h => hr_ne (Subtype.ext (congrArg (fun z : rotStab Γ u => z.1) h))
        have hx_ne' : (⟨x.1, ⟨x.2, hxu⟩⟩ : rotStab Γ u) ≠ 1 :=
          fun h => hx (Subtype.ext (congrArg (fun z : rotStab Γ u => z.1) h))
        have hrx_ne' : (⟨r.1, ⟨r.2, hru⟩⟩ : rotStab Γ u) ≠ ⟨x.1, ⟨x.2, hxu⟩⟩ :=
          fun h => hxr (Subtype.ext (congrArg (fun z : rotStab Γ u => z.1) h).symm)
        have hcard3 : s.card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hrx_ne']
          · simp [hr_ne'.symm, hx_ne'.symm]
        have hle : s.card ≤ Fintype.card (rotStab Γ u) := Finset.card_le_univ s
        omega
      have hr_sq : r.1 * r.1 = 1 := by
        have hmem : (r * r).1 u = u := by change r.1 (r.1 u) = u; rw [hru, hru]
        by_cases hrr : r * r = 1
        · exact congrArg Subtype.val hrr
        · have hEq := huniq (r * r) hrr hmem
          have hr1 : r = 1 := by
            have := congrArg (fun x => r⁻¹ * x) hEq
            simpa [mul_assoc] using this
          exact absurd hr1 hr_ne
      exact ⟨r, hr_ne, hru, hr_sq, huniq⟩
    obtain ⟨r1, hr1_ne, hr1_u1, hr1_sq, hr1_uniq⟩ := hex_inv u1 hu1
    obtain ⟨r2, hr2_ne, hr2_u2, hr2_sq, hr2_uniq⟩ := hex_inv u2 hu2
    obtain ⟨r3, hr3_ne, hr3_u3, hr3_sq, hr3_uniq⟩ := hex_inv u3 hu3
    have hr12 : r1 ≠ r2 := by
      intro heq
      have h1 : r1.1 u2 = u2 := by rw [heq]; exact hr2_u2
      rcases fixed_unit_eq_pm r1.2.2 (fun h => hr1_ne (Subtype.ext h)) (hO_unit u1 hu1) hr1_u1
        (hO_unit u2 hu2) h1 with h | h
      · exact h21 h
      · exact h2n1 h
    have hr13 : r1 ≠ r3 := by
      intro heq
      have h1 : r1.1 u3 = u3 := by rw [heq]; exact hr3_u3
      rcases fixed_unit_eq_pm r1.2.2 (fun h => hr1_ne (Subtype.ext h)) (hO_unit u1 hu1) hr1_u1
        (hO_unit u3 hu3) h1 with h | h
      · exact h31 h
      · exact h3n1 h
    have hr23 : r2 ≠ r3 := by
      intro heq
      have h1 : r2.1 u3 = u3 := by rw [heq]; exact hr3_u3
      rcases fixed_unit_eq_pm r2.2.2 (fun h => hr2_ne (Subtype.ext h)) (hO_unit u2 hu2) hr2_u2
        (hO_unit u3 hu3) h1 with h | h
      · exact h32 h
      · exact h3n2 h
    let T : Finset (rotGroup Γ) := {r1, r2, r3}
    have hT_card : T.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hr12, hr13]),
        Finset.card_insert_of_notMem (by simp [hr23]), Finset.card_singleton]
    have hmem_T_iff : ∀ h : rotGroup Γ, h ∈ T ↔ h ≠ 1 ∧ h * h = 1 := by
      intro h
      constructor
      · intro hh
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hh
        rcases hh with rfl | rfl | rfl
        · exact ⟨hr1_ne, Subtype.ext hr1_sq⟩
        · exact ⟨hr2_ne, Subtype.ext hr2_sq⟩
        · exact ⟨hr3_ne, Subtype.ext hr3_sq⟩
      · rintro ⟨hh_ne, hh_sq⟩
        rcases exists_unit_fixed_of_det_eq_one h.2.2 with ⟨u, hu, hhu⟩
        have hu_pole : u ∈ rotPoles Γ := ⟨hu, ⟨h, hh_ne, hhu⟩⟩
        have h2dvd : 2 ∣ Nat.card (rotStab Γ u) := by
          have : Fintype (rotStab Γ u) := (rotStab_finite hΓ u).fintype
          rw [Nat.card_eq_fintype_card]
          let h' : rotStab Γ u := ⟨h.1, ⟨h.2, hhu⟩⟩
          have hord2 : orderOf h' = 2 := by
            have hh_sq_val : h.1 * h.1 = 1 := congrArg (fun z : rotGroup Γ => z.1) hh_sq
            have hsq' : h' ^ 2 = 1 := Subtype.ext (by change h.1 ^ 2 = 1; rw [sq]; exact hh_sq_val)
            have hdvd := orderOf_dvd_of_pow_eq_one hsq'
            have hne1 : orderOf h' ≠ 1 := by
              rw [ne_eq, orderOf_eq_one_iff]
              intro h1; exact hh_ne (Subtype.ext (congrArg (fun z : rotStab Γ u => z.1) h1))
            have hpos := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
            have hle := Nat.le_of_dvd (by norm_num) hdvd
            omega
          rw [← hord2]
          exact orderOf_dvd_card
        have hu_O : u ∈ O := by
          rw [hO_spec]
          refine ⟨hu_pole, ?_⟩
          rcases hord23 u hu_pole with h2 | h3
          · exact h2
          · rw [h3] at h2dvd; norm_num at h2dvd
        rw [hO_eq] at hu_O
        have hneg_fix : ∀ v : Euc 3, h.1 (-v) = -v → h.1 v = v := fun v hv => by
          have := congrArg Neg.neg hv; simpa [map_neg] using this
        simp only [T, Finset.mem_insert, Finset.mem_singleton]
        rcases hu_O with rfl | rfl | rfl | rfl | rfl | rfl
        · left; exact hr1_uniq h hh_ne hhu
        · left; exact hr1_uniq h hh_ne (hneg_fix u1 hhu)
        · right; left; exact hr2_uniq h hh_ne hhu
        · right; left; exact hr2_uniq h hh_ne (hneg_fix u2 hhu)
        · right; right; exact hr3_uniq h hh_ne hhu
        · right; right; exact hr3_uniq h hh_ne (hneg_fix u3 hhu)
    have hord_H : ∀ h : rotGroup Γ, h ≠ 1 → h ∈ T ∨ h ^ 3 = 1 := by
      intro h hh_ne
      rcases exists_unit_fixed_of_det_eq_one h.2.2 with ⟨u, hu, hhu⟩
      have hu_pole : u ∈ rotPoles Γ := ⟨hu, ⟨h, hh_ne, hhu⟩⟩
      have : Fintype (rotStab Γ u) := (rotStab_finite hΓ u).fintype
      let h' : rotStab Γ u := ⟨h.1, ⟨h.2, hhu⟩⟩
      have hpow_card : h' ^ Nat.card (rotStab Γ u) = 1 := by
        rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
      rcases hord23 u hu_pole with h2 | h3
      · left
        rw [h2] at hpow_card
        have hsq_val : h.1 * h.1 = 1 := by
          have := congrArg (fun z : rotStab Γ u => z.1) hpow_card
          simpa [sq] using this
        have hsq : h * h = 1 := Subtype.ext hsq_val
        exact (hmem_T_iff h).mpr ⟨hh_ne, hsq⟩
      · right
        rw [h3] at hpow_card
        have h3_val : h.1 ^ 3 = 1 := by
          have := congrArg (fun z : rotStab Γ u => z.1) hpow_card
          simpa using this
        exact Subtype.ext h3_val
    have hconj_T : ∀ (h : rotGroup Γ) (r : T), h * r.1 * h⁻¹ ∈ T := fun h r => by
      rw [hmem_T_iff]
      rcases (hmem_T_iff r.1).mp r.2 with ⟨hr_ne, hr_sq⟩
      refine ⟨?_, ?_⟩
      · intro h1
        apply hr_ne
        calc r.1 = h⁻¹ * (h * r.1 * h⁻¹) * h := by group
          _ = h⁻¹ * 1 * h := by rw [h1]
          _ = 1 := by group
      · calc (h * r.1 * h⁻¹) * (h * r.1 * h⁻¹) = h * (r.1 * r.1) * h⁻¹ := by group
          _ = h * 1 * h⁻¹ := by rw [hr_sq]
          _ = 1 := by group
    let φ : rotGroup Γ →* Equiv.Perm T :=
      { toFun := fun h =>
          { toFun := fun r => ⟨h * r.1 * h⁻¹, hconj_T h r⟩
            invFun := fun r => ⟨h⁻¹ * r.1 * h, by simpa using hconj_T h⁻¹ r⟩
            left_inv := fun r => Subtype.ext (by group)
            right_inv := fun r => Subtype.ext (by group) }
        map_one' := by
          apply Equiv.ext; intro r; apply Subtype.ext; simp
        map_mul' := fun a b => by
          apply Equiv.ext; intro r; apply Subtype.ext
          change (a * b) * r.1 * (a * b)⁻¹ = a * (b * r.1 * b⁻¹) * a⁻¹
          group }
    have hker_ge2 : 2 ≤ Fintype.card φ.ker := by
      let e := QuotientGroup.quotientKerEquivRange φ
      have hq_le6 : Nat.card (rotGroup Γ ⧸ φ.ker) ≤ 6 := by
        calc Nat.card (rotGroup Γ ⧸ φ.ker)
            = Nat.card φ.range := Nat.card_congr e.toEquiv
          _ ≤ Nat.card (Equiv.Perm T) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
          _ = Nat.factorial (Fintype.card T) := by rw [Nat.card_eq_fintype_card, Fintype.card_perm]
          _ = Nat.factorial 3 := by rw [Fintype.card_coe, hT_card]
          _ = 6 := by decide
      have hlag : Nat.card (rotGroup Γ) = Nat.card (rotGroup Γ ⧸ φ.ker) * Nat.card φ.ker :=
        Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
      have hker_nat : Nat.card φ.ker = Fintype.card φ.ker := Nat.card_eq_fintype_card
      rw [hN12, hker_nat] at hlag
      nlinarith
    have hker_sub_T : ∀ h : rotGroup Γ, h ∈ φ.ker → h ≠ 1 → h ∈ T := by
      intro h hker hh_ne
      rcases hord_H h hh_ne with hT | h3
      · exact hT
      · exfalso
        have hcomm : h * r1 * h⁻¹ = r1 := by
          have := congrArg (fun σ : Equiv.Perm T => (σ ⟨r1, by simp [T]⟩).1) hker
          exact this
        have hfix : r1.1 (h.1 u1) = h.1 u1 := by
          have : (h * r1 * h⁻¹).1 (h.1 u1) = r1.1 (h.1 u1) := by rw [hcomm]
          simpa [hr1_u1] using this.symm
        have hpm := fixed_unit_eq_pm r1.2.2 (fun h0 => hr1_ne (Subtype.ext h0)) (hO_unit u1 hu1) hr1_u1
          (by rw [h.1.norm_map, hO_unit u1 hu1]) hfix
        have hna := hord3_no_axis h hh_ne h3 u1 (hO_unit u1 hu1)
          (by rw [((hO_spec u1).mp hu1).2]; norm_num)
        rcases hpm with h1 | hm1
        · exact hna.1 h1
        · exact hna.2 hm1
    have hex_r0 : ∃ r0 ∈ T, r0 ∈ φ.ker := by
      obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card φ.ker)
      by_cases ha : a = 1
      · have hb : b ≠ 1 := fun h => hab (ha.trans h.symm)
        have hb1 : b.1 ≠ 1 := fun h => hb (Subtype.ext h)
        exact ⟨b.1, hker_sub_T b.1 b.2 hb1, b.2⟩
      · have ha1 : a.1 ≠ 1 := fun h => ha (Subtype.ext h)
        exact ⟨a.1, hker_sub_T a.1 a.2 ha1, a.2⟩
    rcases hex_r0 with ⟨r0, hr0_T, hr0_ker⟩
    obtain ⟨s, hs_ne, hs3⟩ := hex_ord3 p3 hp3_stab3
    have hs_no_fix : ∀ r ∈ T, s * r * s⁻¹ ≠ r := by
      intro r hr hcomm
      have hex_u : ∃ u ∈ O, r.1 u = u := by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨u1, hu1, hr1_u1⟩
        · exact ⟨u2, hu2, hr2_u2⟩
        · exact ⟨u3, hu3, hr3_u3⟩
      rcases hex_u with ⟨u, huO, hru⟩
      have hr_ne : r.1 ≠ 1 := fun h0 => ((hmem_T_iff r).mp hr).1 (Subtype.ext h0)
      have hfix : r.1 (s.1 u) = s.1 u := by
        have : (s * r * s⁻¹).1 (s.1 u) = r.1 (s.1 u) := by rw [hcomm]
        simpa [hru] using this.symm
      have hpm := fixed_unit_eq_pm r.2.2 hr_ne (hO_unit u huO) hru
        (by rw [s.1.norm_map, hO_unit u huO]) hfix
      have hna := hord3_no_axis s hs_ne hs3 u (hO_unit u huO)
        (by rw [((hO_spec u).mp huO).2]; norm_num)
      rcases hpm with h1 | hm1
      · exact hna.1 h1
      · exact hna.2 hm1
    have hT_in_ker : ∀ r ∈ T, r ∈ φ.ker := by
      let c1 : rotGroup Γ := s * r0 * s⁻¹
      let c2 : rotGroup Γ := s * c1 * s⁻¹
      have hc1_T : c1 ∈ T := hconj_T s ⟨r0, hr0_T⟩
      have hc2_T : c2 ∈ T := hconj_T s ⟨c1, hc1_T⟩
      have hc1_ker : c1 ∈ φ.ker := Subgroup.Normal.conj_mem (inferInstance : φ.ker.Normal) r0 hr0_ker s
      have hc2_ker : c2 ∈ φ.ker := Subgroup.Normal.conj_mem (inferInstance : φ.ker.Normal) c1 hc1_ker s
      have h01 : r0 ≠ c1 := (hs_no_fix r0 hr0_T).symm
      have h12 : c1 ≠ c2 := (hs_no_fix c1 hc1_T).symm
      have h02 : r0 ≠ c2 := by
        intro heq
        have hc3 : s * c2 * s⁻¹ = r0 := by
          calc s * c2 * s⁻¹ = (s * (s * s)) * r0 * (s * (s * s))⁻¹ := by dsimp [c2, c1]; group
            _ = (s ^ 3) * r0 * (s ^ 3)⁻¹ := by rw [← pow_three_eq s]
            _ = 1 * r0 * 1⁻¹ := by rw [hs3]
            _ = r0 := by group
        rw [← heq] at hc3
        exact hs_no_fix r0 hr0_T hc3
      let S3 : Finset (rotGroup Γ) := {r0, c1, c2}
      have hS3_sub : S3 ⊆ T := by
        intro x hx; simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hS3_card : S3.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
      have hS3_eq : S3 = T := Finset.eq_of_subset_of_card_le hS3_sub (by omega)
      intro r hr
      rw [← hS3_eq] at hr
      simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact hr0_ker
      · exact hc1_ker
      · exact hc2_ker
    have hcomm_T : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a := fun a ha b hb => by
      have ha_ker : a ∈ φ.ker := hT_in_ker a ha
      have h1 : a * b * a⁻¹ = b := congrArg (fun σ : Equiv.Perm T => (σ ⟨b, hb⟩).1) ha_ker
      calc a * b = (a * b * a⁻¹) * a := by group
        _ = b * a := by rw [h1]
    have horth_pair : ∀ (ri rj : rotGroup Γ) (ui uj : Euc 3),
        ri ∈ T → rj ∈ T → ui ∈ O → uj ∈ O →
        ri.1 ui = ui → rj.1 uj = uj → uj ≠ ui → uj ≠ -ui →
        ri.1 uj = -uj ∧ inner ℝ ui uj = 0 := by
      intro ri rj ui uj hri hrj hui huj hri_ui hrj_uj hne1 hne2
      have hcomm : ri * rj = rj * ri := hcomm_T ri hri rj hrj
      have hfix : rj.1 (ri.1 uj) = ri.1 uj := by
        have := congrArg (fun f : rotGroup Γ => f.1 uj) hcomm
        change ri.1 (rj.1 uj) = rj.1 (ri.1 uj) at this
        rw [hrj_uj] at this; exact this.symm
      have hrj_ne : rj.1 ≠ 1 := fun h0 => ((hmem_T_iff rj).mp hrj).1 (Subtype.ext h0)
      have hpm := fixed_unit_eq_pm rj.2.2 hrj_ne (hO_unit uj huj) hrj_uj
        (by rw [ri.1.norm_map, hO_unit uj huj]) hfix
      have hri_ne : ri.1 ≠ 1 := fun h0 => ((hmem_T_iff ri).mp hri).1 (Subtype.ext h0)
      have hneg : ri.1 uj = -uj := by
        rcases hpm with h1 | hm1
        · exfalso
          rcases fixed_unit_eq_pm ri.2.2 hri_ne (hO_unit ui hui) hri_ui (hO_unit uj huj) h1 with h | h
          · exact hne1 h
          · exact hne2 h
        · exact hm1
      have hri_sq : ri.1 * ri.1 = 1 := congrArg Subtype.val ((hmem_T_iff ri).mp hri).2
      have horth : inner ℝ uj ui = 0 :=
        (order2_neg_iff_orth ri.2.2 hri_ne hri_sq (hO_unit ui hui) hri_ui uj).mp hneg
      rw [real_inner_comm] at horth
      exact ⟨hneg, horth⟩
    have ⟨hr1_u2, h12_orth⟩ := horth_pair r1 r2 u1 u2 (by simp [T]) (by simp [T]) hu1 hu2 hr1_u1 hr2_u2 h21 h2n1
    have ⟨hr1_u3, h13_orth⟩ := horth_pair r1 r3 u1 u3 (by simp [T]) (by simp [T]) hu1 hu3 hr1_u1 hr3_u3 h31 h3n1
    have ⟨_, h23_orth⟩ := horth_pair r2 r3 u2 u3 (by simp [T]) (by simp [T]) hu2 hu3 hr2_u2 hr3_u3 h32 h3n2
    have hT_orth : IsOrthonormalTriple u1 u2 u3 :=
      ⟨hO_unit u1 hu1, hO_unit u2 hu2, hO_unit u3 hu3, h12_orth, h13_orth, h23_orth⟩
    have hG_perm : ∀ g ∈ pointGroup Γ, ∀ u ∈ ({u1, -u1, u2, -u2, u3, -u3} : Set (Euc 3)),
        g u ∈ ({u1, -u1, u2, -u2, u3, -u3} : Set (Euc 3)) := by
      intro g hg u hu
      have huO : u ∈ O := by rw [hO_eq]; simpa using hu
      have hguO : g u ∈ O := hO_G g hg u huO
      rw [hO_eq] at hguO
      simpa using hguO
    exact exists_orth_of_triple_and_order3 hT_orth h21 h2n1 h31 h3n1 r1.2.1 hr1_u1 hr1_u2 hr1_u3 hs3
      (hord3_no_axis s hs_ne hs3 u1 (hO_unit u1 hu1) (by rw [((hO_spec u1).mp hu1).2]; norm_num))
      (hord3_no_axis s hs_ne hs3 u2 (hO_unit u2 hu2) (by rw [((hO_spec u2).mp hu2).2]; norm_num))
      (hord3_no_axis s hs_ne hs3 u3 (hO_unit u3 hu3) (by rw [((hO_spec u3).mp hu3).2]; norm_num))
      hG_perm
  · -- CASE S4: |rotGroup Γ| = 24, unique 6-pole set O with |Stab| = 4
    have hO_unit : ∀ p ∈ O, ‖p‖ = 1 := fun p hp => ((hO_spec p).mp hp).1.1
    have hO_neg : ∀ p ∈ O, -p ∈ O := fun p hp => by
      rcases (hO_spec p).mp hp with ⟨⟨hp_norm, h, hh_ne, hhp⟩, hst4⟩
      rw [hO_spec]
      refine ⟨⟨by rw [norm_neg, hp_norm], ⟨h, hh_ne, by rw [map_neg, hhp]⟩⟩, ?_⟩
      rw [rotStab_card_neg, hst4]
    have hO_G : ∀ g ∈ pointGroup Γ, ∀ p ∈ O, g p ∈ O := fun g hg p hp => by
      rcases (hO_spec p).mp hp with ⟨⟨hp_norm, h, hh_ne, hhp⟩, hst4⟩
      rw [hO_spec]
      refine ⟨⟨by rw [g.norm_map, hp_norm], ?_⟩, by rw [rotStab_card_conj hg, hst4]⟩
      refine ⟨⟨g * h.1 * g⁻¹, rotGroup_conj_mem hg h.2⟩, ?_, ?_⟩
      · intro h1
        apply hh_ne
        have hval : g * h.1 * g⁻¹ = 1 := congrArg Subtype.val h1
        apply Subtype.ext
        calc h.1 = g⁻¹ * (g * h.1 * g⁻¹) * g := by group
          _ = g⁻¹ * 1 * g := by rw [hval]
          _ = 1 := by group
      · change (g * h.1 * g⁻¹) (g p) = g p
        simp [hhp]
    obtain ⟨u1, u2, u3, hu1, hu2, hu3, h21, h2n1, h31, h3n1, h32, h3n2, hO_eq⟩ :=
      antipodal_triple_of_six_poles hO_card hO_unit hO_neg
    have hex_ord4 : ∀ u ∈ O, ∃ q : rotGroup Γ, q.1 u = u ∧ q * q ≠ 1 ∧ q ^ 4 = 1 := by
      intro u hu
      have hst4 : Nat.card (rotStab Γ u) = 4 := ((hO_spec u).mp hu).2
      have : Finite (rotStab Γ u) := (rotStab_finite hΓ u).to_subtype
      have : IsCyclic (rotStab Γ u) := rotStab_isCyclic hΓ (hO_unit u hu)
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rotStab Γ u)
      have htop : Subgroup.zpowers g = ⊤ := by
        rw [eq_top_iff]; intro x _; exact hg x
      have hord4 : orderOf g = 4 := by
        rw [← Nat.card_zpowers, htop, Nat.card_congr Subgroup.topEquiv.toEquiv, hst4]
      refine ⟨⟨g.1, g.2.1⟩, g.2.2, ?_, ?_⟩
      · intro hsq
        have hsq_val : g.1 * g.1 = 1 := congrArg (fun z : rotGroup Γ => z.1) hsq
        have h2 : g ^ 2 = 1 := Subtype.ext (by change g.1 ^ 2 = 1; rw [sq]; exact hsq_val)
        have hdvd := orderOf_dvd_of_pow_eq_one h2
        rw [hord4] at hdvd; norm_num at hdvd
      · have h4 : g ^ 4 = 1 := by rw [← hord4]; exact pow_orderOf_eq_one g
        have h4_val : g.1 ^ 4 = 1 := by
          have := congrArg (fun z : rotStab Γ u => z.1) h4
          simpa using this
        exact Subtype.ext h4_val
    obtain ⟨q1, hq1_u1, hq1_sq_ne, hq1_4⟩ := hex_ord4 u1 hu1
    obtain ⟨q2, hq2_u2, hq2_sq_ne, hq2_4⟩ := hex_ord4 u2 hu2
    let r1 : rotGroup Γ := q1 * q1
    let r2 : rotGroup Γ := q2 * q2
    have hr1_ne : r1.1 ≠ 1 := fun h => hq1_sq_ne (Subtype.ext h)
    have hr2_ne : r2.1 ≠ 1 := fun h => hq2_sq_ne (Subtype.ext h)
    have hr1_sq : r1.1 * r1.1 = 1 := congrArg Subtype.val ((pow_four_eq q1).symm.trans hq1_4)
    have hr2_sq : r2.1 * r2.1 = 1 := congrArg Subtype.val ((pow_four_eq q2).symm.trans hq2_4)
    have hr1_u1 : r1.1 u1 = u1 := by change q1.1 (q1.1 u1) = u1; rw [hq1_u1, hq1_u1]
    have hr2_u2 : r2.1 u2 = u2 := by change q2.1 (q2.1 u2) = u2; rw [hq2_u2, hq2_u2]
    have hq1_no_fix : ∀ v : Euc 3, v ∈ O → v ≠ u1 → v ≠ -u1 →
        q1.1 v ≠ u1 ∧ q1.1 v ≠ -u1 ∧ q1.1 v ≠ v ∧ q1.1 v ≠ -v := by
      intro v hv hv1 hvn1
      refine ⟨fun h => hv1 (q1.1.injective (h.trans hq1_u1.symm)),
              fun h => hvn1 (q1.1.injective (h.trans (by rw [map_neg, hq1_u1]))),
              fun h => ?_, fun h => ?_⟩
      · have hr1_v : r1.1 v = v := by change q1.1 (q1.1 v) = v; rw [h, h]
        rcases fixed_unit_eq_pm r1.2.2 hr1_ne (hO_unit u1 hu1) hr1_u1 (hO_unit v hv) hr1_v with h' | h'
        · exact hv1 h'
        · exact hvn1 h'
      · have hr1_v : r1.1 v = v := by change q1.1 (q1.1 v) = v; rw [h, map_neg, h, neg_neg]
        rcases fixed_unit_eq_pm r1.2.2 hr1_ne (hO_unit u1 hu1) hr1_u1 (hO_unit v hv) hr1_v with h' | h'
        · exact hv1 h'
        · exact hvn1 h'
    have hq1_u2_pm : q1.1 u2 = u3 ∨ q1.1 u2 = -u3 := by
      have hmem := hO_G q1.1 q1.2.1 u2 hu2; rw [hO_eq] at hmem
      have hnf := hq1_no_fix u2 hu2 h21 h2n1
      rcases hmem with h | h | h | h | h | h
      · exact absurd h hnf.1
      · exact absurd h hnf.2.1
      · exact absurd h hnf.2.2.1
      · exact absurd h hnf.2.2.2
      · exact Or.inl h
      · exact Or.inr h
    have hq1_u3_pm : q1.1 u3 = u2 ∨ q1.1 u3 = -u2 := by
      have hmem := hO_G q1.1 q1.2.1 u3 hu3; rw [hO_eq] at hmem
      have hnf := hq1_no_fix u3 hu3 h31 h3n1
      rcases hmem with h | h | h | h | h | h
      · exact absurd h hnf.1
      · exact absurd h hnf.2.1
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hnf.2.2.1
      · exact absurd h hnf.2.2.2
    have hr1_u2 : r1.1 u2 = -u2 := by
      have hpm : r1.1 u2 = u2 ∨ r1.1 u2 = -u2 := by
        change q1.1 (q1.1 u2) = u2 ∨ q1.1 (q1.1 u2) = -u2
        rcases hq1_u2_pm with h2 | h2 <;> rcases hq1_u3_pm with h3 | h3 <;>
          simp [h2, h3, map_neg]
      rcases hpm with h1 | hm1
      · exfalso
        rcases fixed_unit_eq_pm r1.2.2 hr1_ne (hO_unit u1 hu1) hr1_u1 (hO_unit u2 hu2) h1 with h | h
        · exact h21 h
        · exact h2n1 h
      · exact hm1
    have hr1_u3 : r1.1 u3 = -u3 := by
      have hpm : r1.1 u3 = u3 ∨ r1.1 u3 = -u3 := by
        change q1.1 (q1.1 u3) = u3 ∨ q1.1 (q1.1 u3) = -u3
        rcases hq1_u3_pm with h3 | h3 <;> rcases hq1_u2_pm with h2 | h2 <;>
          simp [h2, h3, map_neg]
      rcases hpm with h1 | hm1
      · exfalso
        rcases fixed_unit_eq_pm r1.2.2 hr1_ne (hO_unit u1 hu1) hr1_u1 (hO_unit u3 hu3) h1 with h | h
        · exact h31 h
        · exact h3n1 h
      · exact hm1
    have h12_orth : inner ℝ u1 u2 = 0 := by
      rw [real_inner_comm]
      exact (order2_neg_iff_orth r1.2.2 hr1_ne hr1_sq (hO_unit u1 hu1) hr1_u1 u2).mp hr1_u2
    have h13_orth : inner ℝ u1 u3 = 0 := by
      rw [real_inner_comm]
      exact (order2_neg_iff_orth r1.2.2 hr1_ne hr1_sq (hO_unit u1 hu1) hr1_u1 u3).mp hr1_u3
    have hq2_no_fix : ∀ v : Euc 3, v ∈ O → v ≠ u2 → v ≠ -u2 →
        q2.1 v ≠ u2 ∧ q2.1 v ≠ -u2 ∧ q2.1 v ≠ v ∧ q2.1 v ≠ -v := by
      intro v hv hv2 hvn2
      refine ⟨fun h => hv2 (q2.1.injective (h.trans hq2_u2.symm)),
              fun h => hvn2 (q2.1.injective (h.trans (by rw [map_neg, hq2_u2]))),
              fun h => ?_, fun h => ?_⟩
      · have hr2_v : r2.1 v = v := by change q2.1 (q2.1 v) = v; rw [h, h]
        rcases fixed_unit_eq_pm r2.2.2 hr2_ne (hO_unit u2 hu2) hr2_u2 (hO_unit v hv) hr2_v with h' | h'
        · exact hv2 h'
        · exact hvn2 h'
      · have hr2_v : r2.1 v = v := by change q2.1 (q2.1 v) = v; rw [h, map_neg, h, neg_neg]
        rcases fixed_unit_eq_pm r2.2.2 hr2_ne (hO_unit u2 hu2) hr2_u2 (hO_unit v hv) hr2_v with h' | h'
        · exact hv2 h'
        · exact hvn2 h'
    have h12' : u1 ≠ u2 := h21.symm
    have h1n2' : u1 ≠ -u2 := fun h => h2n1 (by simpa using congrArg Neg.neg h.symm)
    have hq2_u1_pm : q2.1 u1 = u3 ∨ q2.1 u1 = -u3 := by
      have hmem := hO_G q2.1 q2.2.1 u1 hu1; rw [hO_eq] at hmem
      have hnf := hq2_no_fix u1 hu1 h12' h1n2'
      rcases hmem with h | h | h | h | h | h
      · exact absurd h hnf.2.2.1
      · exact absurd h hnf.2.2.2
      · exact absurd h hnf.1
      · exact absurd h hnf.2.1
      · exact Or.inl h
      · exact Or.inr h
    have hq2_u3_pm : q2.1 u3 = u1 ∨ q2.1 u3 = -u1 := by
      have hmem := hO_G q2.1 q2.2.1 u3 hu3; rw [hO_eq] at hmem
      have hnf := hq2_no_fix u3 hu3 h32 h3n2
      rcases hmem with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hnf.1
      · exact absurd h hnf.2.1
      · exact absurd h hnf.2.2.1
      · exact absurd h hnf.2.2.2
    have hr2_u3 : r2.1 u3 = -u3 := by
      have hpm : r2.1 u3 = u3 ∨ r2.1 u3 = -u3 := by
        change q2.1 (q2.1 u3) = u3 ∨ q2.1 (q2.1 u3) = -u3
        rcases hq2_u3_pm with h3 | h3 <;> rcases hq2_u1_pm with h1 | h1 <;>
          simp [h1, h3, map_neg]
      rcases hpm with h1 | hm1
      · exfalso
        rcases fixed_unit_eq_pm r2.2.2 hr2_ne (hO_unit u2 hu2) hr2_u2 (hO_unit u3 hu3) h1 with h | h
        · exact h32 h
        · exact h3n2 h
      · exact hm1
    have h23_orth : inner ℝ u2 u3 = 0 := by
      rw [real_inner_comm]
      exact (order2_neg_iff_orth r2.2.2 hr2_ne hr2_sq (hO_unit u2 hu2) hr2_u2 u3).mp hr2_u3
    have hT_orth : IsOrthonormalTriple u1 u2 u3 :=
      ⟨hO_unit u1 hu1, hO_unit u2 hu2, hO_unit u3 hu3, h12_orth, h13_orth, h23_orth⟩
    obtain ⟨s, hs_ne, hs3⟩ := hex_ord3 p3 hp3_stab3
    have hG_perm : ∀ g ∈ pointGroup Γ, ∀ u ∈ ({u1, -u1, u2, -u2, u3, -u3} : Set (Euc 3)),
        g u ∈ ({u1, -u1, u2, -u2, u3, -u3} : Set (Euc 3)) := by
      intro g hg u hu
      have huO : u ∈ O := by rw [hO_eq]; simpa using hu
      have hguO : g u ∈ O := hO_G g hg u huO
      rw [hO_eq] at hguO
      simpa using hguO
    exact exists_orth_of_triple_and_order3 hT_orth h21 h2n1 h31 h3n1 r1.2.1 hr1_u1 hr1_u2 hr1_u3 hs3
      (hord3_no_axis s hs_ne hs3 u1 (hO_unit u1 hu1) (by rw [((hO_spec u1).mp hu1).2]; norm_num))
      (hord3_no_axis s hs_ne hs3 u2 (hO_unit u2 hu2) (by rw [((hO_spec u2).mp hu2).2]; norm_num))
      (hord3_no_axis s hs_ne hs3 u3 (hO_unit u3 hu3) (by rw [((hO_spec u3).mp hu3).2]; norm_num))
      hG_perm

end LebedevaOrbifolds.Proofs
