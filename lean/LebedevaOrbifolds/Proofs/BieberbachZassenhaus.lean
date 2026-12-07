module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Basic
public import LebedevaOrbifolds.Defs.ExternalHyps
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.Basic
public import Mathlib.GroupTheory.Index

@[expose] public section

/-!
# Unconditional Proof of the Bieberbach--Zassenhaus Theorem

This module proves `BieberbachZassenhausProp n Γ` unconditionally from Lean's
standard foundations: for any discrete subgroup `Γ ≤ Isom(E^n)`, there exists
a normal finite-index subgroup `Γ₀ ◁ Γ` whose linear-part closure `H⁰` in
`Euc n →L[ℝ] Euc n` is a connected, abelian, compact subgroup of `O(n)`.

The proof is completely self-contained and avoids Lie-group machinery:
1. Compactness of `O(n)` (`OrthSet n`), `adjoint` as continuous inversion on
   `O(n)`, and real-to-complex operator complexification `cplxMap`.
2. Zassenhaus commutator contraction on `Isom(E^n)` (operator norm and
   translation norm bounds), forcing iterated commutators of small-rotation
   elements in discrete `Γ` to have trivial linear part.
3. Orthogonal commutator descent via `Module.End.exists_eigenvalue` on `ℂⁿ`,
   proving all elements of `Γ` with `‖ρ(γ) - 1‖ ≤ 1/8` have commuting linear
   parts.
4. Normal finite-index subgroup `Γ_ε ◁ Γ` (via compactness of `O(n)`) with
   compact abelian closure `K`, and simultaneous unitary diagonalization of `K`
   embedding `K` continuously and injectively into `(S¹)ⁿ ⊆ ℂⁿ`.
5. Structure of closed additive subgroups of `ℝⁿ` (`Λ = exp⁻¹(L)` has maximal
   real subspace `V` with `Λ ∩ Vᗮ` discrete) and `Complex.continuousAt_arg` at
   `1`, yielding the open connected identity component `H⁰ = connectedComponentIn K 1`
   and finite-index normal `Γ₀ ◁ Γ`.
-/

namespace LebedevaOrbifolds.Proofs

open LebedevaOrbifolds

/-! ### 1. Orthogonal Operator Set, Adjoint Inversion, and Complexification -/

/-- The canonical coercion of `Orth n` into `Euc n →L[ℝ] Euc n`. -/
noncomputable abbrev orthCLM {n : ℕ} (A : Orth n) : Euc n →L[ℝ] Euc n :=
  (A : Euc n →L[ℝ] Euc n)

/-- The set of orthogonal continuous linear maps `O(n) ⊆ (Euc n →L[ℝ] Euc n)`. -/
def OrthSet (n : ℕ) : Set (Euc n →L[ℝ] Euc n) :=
  {A | ∀ x : Euc n, ‖A x‖ = ‖x‖}

theorem orth_apply_inv {n : ℕ} (A : Orth n) (x : Euc n) : A (A⁻¹ x) = x :=
  A.apply_symm_apply x

theorem orth_inv_apply {n : ℕ} (A : Orth n) (x : Euc n) : A⁻¹ (A x) = x :=
  A.symm_apply_apply x

theorem orthCLM_mem_orthSet {n : ℕ} (A : Orth n) : orthCLM A ∈ OrthSet n :=
  fun x => A.norm_map x

theorem orthCLM_one {n : ℕ} : orthCLM (1 : Orth n) = ContinuousLinearMap.id ℝ (Euc n) :=
  rfl

theorem orthCLM_mul {n : ℕ} (A B : Orth n) :
    orthCLM (A * B) = (orthCLM A).comp (orthCLM B) :=
  rfl

theorem orthCLM_injective {n : ℕ} : Function.Injective (@orthCLM n) := by
  intro A B h
  apply LinearIsometryEquiv.ext
  intro x
  exact congrArg (fun f : Euc n →L[ℝ] Euc n => f x) h

theorem opNorm_orthCLM_le_one {n : ℕ} (A : Orth n) : ‖orthCLM A‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    rw [one_mul]; exact (A.norm_map x).le)

theorem opNorm_comp_orthCLM_right {n : ℕ} (T : Euc n →L[ℝ] Euc n) (A : Orth n) :
    ‖T.comp (orthCLM A)‖ = ‖T‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) (fun x => ?_)
    change ‖T (A x)‖ ≤ ‖T‖ * ‖x‖
    calc ‖T (A x)‖ ≤ ‖T‖ * ‖A x‖ := T.le_opNorm (A x)
      _ = ‖T‖ * ‖x‖ := by rw [A.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => ?_)
    have h1 := (T.comp (orthCLM A)).le_opNorm (A⁻¹ x)
    change ‖T (A (A⁻¹ x))‖ ≤ ‖T.comp (orthCLM A)‖ * ‖A⁻¹ x‖ at h1
    rw [orth_apply_inv A x, A⁻¹.norm_map x] at h1
    exact h1

theorem opNorm_comp_orthCLM_left {n : ℕ} (A : Orth n) (T : Euc n →L[ℝ] Euc n) :
    ‖(orthCLM A).comp T‖ = ‖T‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) (fun x => ?_)
    change ‖A (T x)‖ ≤ ‖T‖ * ‖x‖
    rw [A.norm_map]
    exact T.le_opNorm x
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => ?_)
    have h1 := ((orthCLM A).comp T).le_opNorm x
    change ‖A (T x)‖ ≤ ‖(orthCLM A).comp T‖ * ‖x‖ at h1
    rwa [A.norm_map] at h1

theorem orthCLM_adjoint_eq_inv {n : ℕ} (A : Orth n) :
    ContinuousLinearMap.adjoint (orthCLM A) = orthCLM A⁻¹ := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  change inner ℝ x (A y) = inner ℝ (A⁻¹ x) y
  have h1 := A.inner_map_map (A⁻¹ x) y
  rw [orth_apply_inv A x] at h1
  exact h1

theorem isClosed_orthSet (n : ℕ) : IsClosed (OrthSet n) := by
  have heq : OrthSet n = ⋂ x : Euc n, {A : Euc n →L[ℝ] Euc n | ‖A x‖ = ‖x‖} := by
    ext A; simp [OrthSet]
  rw [heq]
  refine isClosed_iInter (fun x => ?_)
  exact isClosed_eq ((ContinuousLinearMap.apply ℝ (Euc n) x).continuous.norm) continuous_const

theorem isCompact_orthSet (n : ℕ) : IsCompact (OrthSet n) := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Euc n →L[ℝ] Euc n) 1)
    (isClosed_orthSet n) (fun A hA => ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    rw [one_mul]; exact (hA x).le)

theorem orthSet_inner_map_map {n : ℕ} {A : Euc n →L[ℝ] Euc n} (hA : A ∈ OrthSet n)
    (x y : Euc n) : inner ℝ (A x) (A y) = inner ℝ x y := by
  have h1 : ‖A (x + y)‖ ^ 2 = ‖x + y‖ ^ 2 := by rw [hA]
  have h2 : ‖A x‖ ^ 2 = ‖x‖ ^ 2 := by rw [hA]
  have h3 : ‖A y‖ ^ 2 = ‖y‖ ^ 2 := by rw [hA]
  rw [map_add, norm_add_sq_real, norm_add_sq_real] at h1
  linarith

theorem orthSet_comp_mem {n : ℕ} {A B : Euc n →L[ℝ] Euc n}
    (hA : A ∈ OrthSet n) (hB : B ∈ OrthSet n) : A.comp B ∈ OrthSet n :=
  fun x => by change ‖A (B x)‖ = ‖x‖; rw [hA, hB]

theorem orthSet_id_mem (n : ℕ) : ContinuousLinearMap.id ℝ (Euc n) ∈ OrthSet n :=
  fun _ => rfl

theorem orthSet_adjoint_comp_self {n : ℕ} {A : Euc n →L[ℝ] Euc n} (hA : A ∈ OrthSet n) :
    (ContinuousLinearMap.adjoint A).comp A = ContinuousLinearMap.id ℝ (Euc n) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  change inner ℝ (ContinuousLinearMap.adjoint A (A x)) y = inner ℝ x y
  rw [ContinuousLinearMap.adjoint_inner_left, orthSet_inner_map_map hA]

theorem orthSet_comp_adjoint_self {n : ℕ} {A : Euc n →L[ℝ] Euc n} (hA : A ∈ OrthSet n) :
    A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ (Euc n) := by
  have hinj : Function.Injective A := by
    intro x y hxy
    have h0 : ‖A (x - y)‖ = 0 := by rw [map_sub, hxy, sub_self, norm_zero]
    rw [hA] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hsurj : Function.Surjective A :=
    LinearMap.injective_iff_surjective.mp hinj
  apply ContinuousLinearMap.ext
  intro y
  rcases hsurj y with ⟨x, rfl⟩
  change A (ContinuousLinearMap.adjoint A (A x)) = A x
  have h1 := congrArg (fun f : Euc n →L[ℝ] Euc n => f x) (orthSet_adjoint_comp_self hA)
  change ContinuousLinearMap.adjoint A (A x) = x at h1
  rw [h1]

theorem orthSet_adjoint_mem {n : ℕ} {A : Euc n →L[ℝ] Euc n} (hA : A ∈ OrthSet n) :
    ContinuousLinearMap.adjoint A ∈ OrthSet n := fun x => by
  have h1 := orthSet_comp_adjoint_self hA
  have h2 : A (ContinuousLinearMap.adjoint A x) = x :=
    congrArg (fun f : Euc n →L[ℝ] Euc n => f x) h1
  calc ‖ContinuousLinearMap.adjoint A x‖ = ‖A (ContinuousLinearMap.adjoint A x)‖ := (hA _).symm
    _ = ‖x‖ := by rw [h2]

/-- Complex Euclidean space `ℂⁿ`. -/
abbrev EucC (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- Real part vector of `z ∈ ℂⁿ`. -/
noncomputable def reVec {n : ℕ} (z : EucC n) : Euc n :=
  WithLp.toLp 2 (fun i => (z i).re)

/-- Imaginary part vector of `z ∈ ℂⁿ`. -/
noncomputable def imVec {n : ℕ} (z : EucC n) : Euc n :=
  WithLp.toLp 2 (fun i => (z i).im)

/-- Combine real and imaginary vectors `x, y ∈ ℝⁿ` into `x + i y ∈ ℂⁿ`. -/
noncomputable def mkC {n : ℕ} (x y : Euc n) : EucC n :=
  WithLp.toLp 2 (fun i => ⟨x i, y i⟩)

theorem mkC_re_im {n : ℕ} (z : EucC n) : mkC (reVec z) (imVec z) = z := by
  ext i
  exact Complex.eta (z i)

theorem norm_sq_eucC_eq {n : ℕ} (z : EucC n) :
    ‖z‖ ^ 2 = ‖reVec z‖ ^ 2 + ‖imVec z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [reVec, imVec, Real.norm_eq_abs, sq_abs]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem inner_eucC_re_im {n : ℕ} (z w : EucC n) :
    inner ℂ z w =
      ⟨inner ℝ (reVec z) (reVec w) + inner ℝ (imVec z) (imVec w),
       inner ℝ (reVec z) (imVec w) - inner ℝ (imVec z) (reVec w)⟩ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Pi.star_apply, Complex.conj_re,
      Complex.conj_im, reVec, imVec, RCLike.star_def, conj_trivial, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  · simp only [Complex.im_sum, Complex.mul_im, Pi.star_apply, Complex.conj_re,
      Complex.conj_im, reVec, imVec, RCLike.star_def, conj_trivial, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring

/-- Complexification of a real linear map `T : Euc n →L[ℝ] Euc n` acting on `ℂⁿ`. -/
noncomputable def cplxMap {n : ℕ} (T : Euc n →L[ℝ] Euc n) : Module.End ℂ (EucC n) where
  toFun z := mkC (T (reVec z)) (T (imVec z))
  map_add' z w := by
    have hre : reVec (z + w) = reVec z + reVec w := by ext i; simp [reVec]
    have him : imVec (z + w) = imVec z + imVec w := by ext i; simp [imVec]
    rw [hre, him, map_add, map_add]
    apply PiLp.ext
    intro i
    apply Complex.ext <;> simp [mkC]
  map_smul' c z := by
    have hre : reVec (c • z) = c.re • reVec z - c.im • imVec z := by
      ext i; simp [reVec, imVec, Complex.mul_re]
    have him : imVec (c • z) = c.im • reVec z + c.re • imVec z := by
      ext i; simp [reVec, imVec, Complex.mul_im]; ring
    rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
    apply PiLp.ext
    intro i
    apply Complex.ext
    · simp [mkC, Complex.mul_re]
    · simp [mkC, Complex.mul_im]; ring

theorem cplxMap_id (n : ℕ) :
    cplxMap (ContinuousLinearMap.id ℝ (Euc n)) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  exact mkC_re_im z

theorem cplxMap_comp {n : ℕ} (T S : Euc n →L[ℝ] Euc n) :
    cplxMap (T.comp S) = (cplxMap T).comp (cplxMap S) := by
  apply LinearMap.ext
  intro z
  change mkC (T (S (reVec z))) (T (S (imVec z))) =
    mkC (T (reVec (mkC (S (reVec z)) (S (imVec z)))))
        (T (imVec (mkC (S (reVec z)) (S (imVec z)))))
  have h1 : reVec (mkC (S (reVec z)) (S (imVec z))) = S (reVec z) := by ext i; rfl
  have h2 : imVec (mkC (S (reVec z)) (S (imVec z))) = S (imVec z) := by ext i; rfl
  rw [h1, h2]

theorem cplxMap_sub {n : ℕ} (T S : Euc n →L[ℝ] Euc n) (z : EucC n) :
    cplxMap (T - S) z = cplxMap T z - cplxMap S z := by
  apply PiLp.ext
  intro i
  apply Complex.ext <;> simp [cplxMap, mkC]

theorem cplxMap_injective {n : ℕ} : Function.Injective (@cplxMap n) := by
  intro T S hEq
  apply ContinuousLinearMap.ext
  intro x
  have hz := congrArg (fun f : Module.End ℂ (EucC n) => reVec (f (mkC x 0))) hEq
  have hre : reVec (mkC x 0) = x := by ext i; rfl
  have him : imVec (mkC x 0) = 0 := by ext i; rfl
  have hre1 : reVec (mkC (T x) (T 0)) = T x := by ext i; rfl
  have hre2 : reVec (mkC (S x) (S 0)) = S x := by ext i; rfl
  change reVec (mkC (T (reVec (mkC x 0))) (T (imVec (mkC x 0)))) =
    reVec (mkC (S (reVec (mkC x 0))) (S (imVec (mkC x 0)))) at hz
  rw [hre, him, hre1, hre2] at hz
  exact hz

theorem cplxMap_norm_le {n : ℕ} (T : Euc n →L[ℝ] Euc n) (z : EucC n) :
    ‖cplxMap T z‖ ≤ ‖T‖ * ‖z‖ := by
  have hre : reVec (cplxMap T z) = T (reVec z) := by ext i; rfl
  have him : imVec (cplxMap T z) = T (imVec z) := by ext i; rfl
  have hsq : ‖cplxMap T z‖ ^ 2 ≤ (‖T‖ * ‖z‖) ^ 2 := by
    rw [norm_sq_eucC_eq, hre, him, mul_pow, norm_sq_eucC_eq z]
    have h1 : ‖T (reVec z)‖ ^ 2 ≤ (‖T‖ * ‖reVec z‖) ^ 2 := by
      have := T.le_opNorm (reVec z)
      nlinarith [norm_nonneg (T (reVec z)), norm_nonneg T, norm_nonneg (reVec z)]
    have h2 : ‖T (imVec z)‖ ^ 2 ≤ (‖T‖ * ‖imVec z‖) ^ 2 := by
      have := T.le_opNorm (imVec z)
      nlinarith [norm_nonneg (T (imVec z)), norm_nonneg T, norm_nonneg (imVec z)]
    nlinarith
  have hnn : 0 ≤ ‖T‖ * ‖z‖ := mul_nonneg (norm_nonneg T) (norm_nonneg z)
  nlinarith [norm_nonneg (cplxMap T z)]

theorem cplxMap_inner_map_map {n : ℕ} {A : Euc n →L[ℝ] Euc n} (hA : A ∈ OrthSet n)
    (z w : EucC n) : inner ℂ (cplxMap A z) (cplxMap A w) = inner ℂ z w := by
  rw [inner_eucC_re_im, inner_eucC_re_im]
  have hre : ∀ u : EucC n, reVec (cplxMap A u) = A (reVec u) := fun _ => by ext i; rfl
  have him : ∀ u : EucC n, imVec (cplxMap A u) = A (imVec u) := fun _ => by ext i; rfl
  rw [hre z, hre w, him z, him w,
    orthSet_inner_map_map hA, orthSet_inner_map_map hA,
    orthSet_inner_map_map hA, orthSet_inner_map_map hA]

theorem cplxMap_norm_map {n : ℕ} {A : Euc n →L[ℝ] Euc n} (hA : A ∈ OrthSet n)
    (z : EucC n) : ‖cplxMap A z‖ = ‖z‖ := by
  have h1 : (‖cplxMap A z‖ : ℂ) ^ 2 = (‖z‖ : ℂ) ^ 2 := by
    have := cplxMap_inner_map_map hA z z
    rwa [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
  have h2 : ‖cplxMap A z‖ ^ 2 = ‖z‖ ^ 2 := by exact_mod_cast h1
  nlinarith [norm_nonneg (cplxMap A z), norm_nonneg z]

theorem continuous_inner_cplxMap {n : ℕ} (v : EucC n) :
    Continuous (fun A : Euc n →L[ℝ] Euc n => inner ℂ v (cplxMap A v)) := by
  have heq : (fun A : Euc n →L[ℝ] Euc n => inner ℂ v (cplxMap A v)) =
      fun A =>
        ((inner ℝ (reVec v) (A (reVec v)) + inner ℝ (imVec v) (A (imVec v)) : ℝ) : ℂ) +
        ((inner ℝ (reVec v) (A (imVec v)) - inner ℝ (imVec v) (A (reVec v)) : ℝ) : ℂ) * Complex.I := by
    funext A
    rw [inner_eucC_re_im]
    have hre : reVec (cplxMap A v) = A (reVec v) := by ext i; rfl
    have him : imVec (cplxMap A v) = A (imVec v) := by ext i; rfl
    rw [hre, him]
    apply Complex.ext <;> simp
  rw [heq]
  have hcont : ∀ (u w : Euc n), Continuous (fun A : Euc n →L[ℝ] Euc n => inner ℝ u (A w)) := fun u w =>
    Continuous.inner continuous_const (ContinuousLinearMap.apply ℝ (Euc n) w).continuous
  fun_prop

/-! ### 2. Zassenhaus Commutator Contraction on `Isom(E^n)` -/

/-- Operator norm distance `‖A - 1‖` of an orthogonal transformation from the identity. -/
noncomputable def orthDist1 {n : ℕ} (A : Orth n) : ℝ :=
  ‖orthCLM A - ContinuousLinearMap.id ℝ (Euc n)‖

theorem orthDist1_nonneg {n : ℕ} (A : Orth n) : 0 ≤ orthDist1 A :=
  norm_nonneg _

theorem orthDist1_eq_zero_iff {n : ℕ} (A : Orth n) : orthDist1 A = 0 ↔ A = 1 := by
  rw [orthDist1, norm_eq_zero, sub_eq_zero, ← orthCLM_one]
  exact orthCLM_injective.eq_iff

theorem orthDist1_inv {n : ℕ} (A : Orth n) : orthDist1 A⁻¹ = orthDist1 A := by
  dsimp [orthDist1]
  have h1 : (orthCLM A⁻¹ - ContinuousLinearMap.id ℝ (Euc n)).comp (orthCLM A) =
      -(orthCLM A - ContinuousLinearMap.id ℝ (Euc n)) := by
    apply ContinuousLinearMap.ext
    intro x
    change A⁻¹ (A x) - A x = -(A x - x)
    rw [orth_inv_apply A x]
    abel
  rw [← opNorm_comp_orthCLM_right _ A, h1, norm_neg]

theorem orthDist1_conj {n : ℕ} (D A : Orth n) : orthDist1 (D * A * D⁻¹) = orthDist1 A := by
  dsimp [orthDist1]
  have h1 : orthCLM (D * A * D⁻¹) - ContinuousLinearMap.id ℝ (Euc n) =
      (orthCLM D).comp ((orthCLM A - ContinuousLinearMap.id ℝ (Euc n)).comp (orthCLM D⁻¹)) := by
    apply ContinuousLinearMap.ext
    intro x
    change D (A (D⁻¹ x)) - x = D (A (D⁻¹ x) - D⁻¹ x)
    rw [map_sub, orth_apply_inv D x]
  rw [h1, opNorm_comp_orthCLM_left, opNorm_comp_orthCLM_right]

/-- Operator-norm commutator contraction: `‖[A, B] - 1‖ ≤ 2 ‖A - 1‖ ‖B - 1‖`. -/
theorem orthDist1_comm_le {n : ℕ} (A B : Orth n) :
    orthDist1 (A * B * A⁻¹ * B⁻¹) ≤ 2 * orthDist1 A * orthDist1 B := by
  dsimp [orthDist1]
  set dA := orthCLM A - ContinuousLinearMap.id ℝ (Euc n)
  set dB := orthCLM B - ContinuousLinearMap.id ℝ (Euc n)
  have h1 : (orthCLM (A * B * A⁻¹ * B⁻¹) - ContinuousLinearMap.id ℝ (Euc n)).comp
      (orthCLM (B * A)) = dA.comp dB - dB.comp dA := by
    apply ContinuousLinearMap.ext
    intro x
    have hmul : (A * B * A⁻¹ * B⁻¹) ((B * A) x) = (A * B) x := by
      have : (A * B * A⁻¹ * B⁻¹) * (B * A) = A * B := by group
      exact congrArg (fun f : Orth n => f x) this
    change (A * B * A⁻¹ * B⁻¹) ((B * A) x) - (B * A) x =
      (A (B x - x) - (B x - x)) - (B (A x - x) - (A x - x))
    rw [hmul, map_sub, map_sub]
    change A (B x) - B (A x) = (A (B x) - A x - (B x - x)) - (B (A x) - B x - (A x - x))
    abel
  rw [← opNorm_comp_orthCLM_right _ (B * A), h1]
  calc ‖dA.comp dB - dB.comp dA‖
      ≤ ‖dA.comp dB‖ + ‖dB.comp dA‖ := norm_sub_le _ _
    _ ≤ ‖dA‖ * ‖dB‖ + ‖dB‖ * ‖dA‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ = 2 * ‖dA‖ * ‖dB‖ := by ring

/-- Translation-norm bound for the commutator `[f, g] = f * g * f⁻¹ * g⁻¹` in `Isom(E^n)`. -/
theorem comm_apply_zero_norm_le {n : ℕ} (f g : EucIsom n) :
    ‖(f * g * f⁻¹ * g⁻¹) 0‖ ≤
      (2 * orthDist1 (linearPart f) * orthDist1 (linearPart g)) * (‖f 0‖ + ‖g 0‖) +
      orthDist1 (linearPart f) * ‖g 0‖ + orthDist1 (linearPart g) * ‖f 0‖ := by
  set A := linearPart f
  set B := linearPart g
  set z := (g * f)⁻¹ 0
  have hgf_z : (g * f) z = 0 := (g * f).apply_symm_apply 0
  have hz_norm : ‖z‖ ≤ ‖f 0‖ + ‖g 0‖ := by
    have hdist : dist z 0 = dist ((g * f) z) ((g * f) 0) := ((g * f).isometry.dist_eq z 0).symm
    rw [dist_zero_right, hgf_z, dist_zero_left] at hdist
    have hgf0 : (g * f) 0 = B (f 0) + g 0 := by
      change g (f 0) = _
      exact isom_apply_eq g (f 0)
    rw [hdist, hgf0]
    calc ‖B (f 0) + g 0‖ ≤ ‖B (f 0)‖ + ‖g 0‖ := norm_add_le _ _
      _ = ‖f 0‖ + ‖g 0‖ := by rw [B.norm_map]
  have hcomm_eq : (f * g * f⁻¹ * g⁻¹) 0 = (f * g) z - (g * f) z := by
    have hmul : (f * g * f⁻¹ * g⁻¹) 0 = (f * g) z := by
      have : f * g * f⁻¹ * g⁻¹ = (f * g) * (g * f)⁻¹ := by group
      rw [this]
      rfl
    rw [hmul, hgf_z, sub_zero]
  have hexp : (f * g) z - (g * f) z =
      ((orthCLM (A * B) - orthCLM (B * A)) z) +
      ((orthCLM A - ContinuousLinearMap.id ℝ (Euc n)) (g 0)) -
      ((orthCLM B - ContinuousLinearMap.id ℝ (Euc n)) (f 0)) := by
    have hfg : (f * g) z = A (B z) + A (g 0) + f 0 := by
      change f (g z) = _
      rw [isom_apply_eq f (g z), isom_apply_eq g z, map_add]
    have hgf : (g * f) z = B (A z) + B (f 0) + g 0 := by
      change g (f z) = _
      rw [isom_apply_eq g (f z), isom_apply_eq f z, map_add]
    rw [hfg, hgf]
    change A (B z) + A (g 0) + f 0 - (B (A z) + B (f 0) + g 0) =
      (A (B z) - B (A z)) + (A (g 0) - g 0) - (B (f 0) - f 0)
    abel
  have hAB_BA : ‖orthCLM (A * B) - orthCLM (B * A)‖ ≤ 2 * orthDist1 A * orthDist1 B := by
    have hrel : orthCLM (A * B) - orthCLM (B * A) =
        (orthCLM (A * B * A⁻¹ * B⁻¹) - ContinuousLinearMap.id ℝ (Euc n)).comp (orthCLM (B * A)) := by
      apply ContinuousLinearMap.ext
      intro x
      have hmul : (A * B * A⁻¹ * B⁻¹) ((B * A) x) = (A * B) x := by
        have : (A * B * A⁻¹ * B⁻¹) * (B * A) = A * B := by group
        exact congrArg (fun h : Orth n => h x) this
      change (A * B) x - (B * A) x = (A * B * A⁻¹ * B⁻¹) ((B * A) x) - (B * A) x
      rw [hmul]
    rw [hrel, opNorm_comp_orthCLM_right]
    exact orthDist1_comm_le A B
  rw [hcomm_eq, hexp]
  have h1 : ‖(orthCLM (A * B) - orthCLM (B * A)) z‖ ≤
      (2 * orthDist1 A * orthDist1 B) * (‖f 0‖ + ‖g 0‖) := by
    calc ‖(orthCLM (A * B) - orthCLM (B * A)) z‖
        ≤ ‖orthCLM (A * B) - orthCLM (B * A)‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 * orthDist1 A * orthDist1 B) * (‖f 0‖ + ‖g 0‖) :=
          mul_le_mul hAB_BA hz_norm (norm_nonneg z)
            (mul_nonneg (mul_nonneg (by norm_num) (orthDist1_nonneg A)) (orthDist1_nonneg B))
  have h2 : ‖(orthCLM A - ContinuousLinearMap.id ℝ (Euc n)) (g 0)‖ ≤
      orthDist1 A * ‖g 0‖ := ContinuousLinearMap.le_opNorm _ _
  have h3 : ‖(orthCLM B - ContinuousLinearMap.id ℝ (Euc n)) (f 0)‖ ≤
      orthDist1 B * ‖f 0‖ := ContinuousLinearMap.le_opNorm _ _
  have htri : ‖(orthCLM (A * B) - orthCLM (B * A)) z +
      (orthCLM A - ContinuousLinearMap.id ℝ (Euc n)) (g 0) -
      (orthCLM B - ContinuousLinearMap.id ℝ (Euc n)) (f 0)‖ ≤
      ‖(orthCLM (A * B) - orthCLM (B * A)) z‖ +
      ‖(orthCLM A - ContinuousLinearMap.id ℝ (Euc n)) (g 0)‖ +
      ‖(orthCLM B - ContinuousLinearMap.id ℝ (Euc n)) (f 0)‖ := by
    have t1 := norm_sub_le ((orthCLM (A * B) - orthCLM (B * A)) z +
      (orthCLM A - ContinuousLinearMap.id ℝ (Euc n)) (g 0))
      ((orthCLM B - ContinuousLinearMap.id ℝ (Euc n)) (f 0))
    have t2 := norm_add_le ((orthCLM (A * B) - orthCLM (B * A)) z)
      ((orthCLM A - ContinuousLinearMap.id ℝ (Euc n)) (g 0))
    linarith
  linarith

/-- Iterated commutator sequence `u(0) = g`, `u(k+1) = [f, u(k)]`. -/
def iterComm {G : Type*} [Group G] (f g : G) : ℕ → G
  | 0 => g
  | k + 1 => f * iterComm f g k * f⁻¹ * (iterComm f g k)⁻¹

/-- In a discrete subgroup `Γ ≤ Isom(E^n)`, the iterated commutator sequence of two
small-rotation elements (`orthDist1 ≤ 1/8`) eventually hits trivial linear part. -/
theorem exists_iterComm_linearPart_eq_one {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hDisc : IsDiscreteIsomGroup Γ) {f g : Γ}
    (hf : orthDist1 (linearPart f.1) ≤ 1 / 8)
    (hg : orthDist1 (linearPart g.1) ≤ 1 / 8) :
    ∃ k : ℕ, linearPart (iterComm f g k).1 = 1 := by
  have hbound : ∀ k : ℕ,
      orthDist1 (linearPart (iterComm f g k).1) ≤ (1 / 4 : ℝ) ^ k * orthDist1 (linearPart g.1) ∧
      ‖(iterComm f g k).1 0‖ ≤ ‖g.1 0‖ + ‖f.1 0‖ := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [iterComm], ?_⟩
      simp [iterComm]
    | succ k ih =>
      rcases ih with ⟨ih_d, ih_v⟩
      have hpow_le1 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hd_le8 : orthDist1 (linearPart (iterComm f g k).1) ≤ 1 / 8 := by
        calc orthDist1 (linearPart (iterComm f g k).1)
            ≤ (1 / 4 : ℝ) ^ k * orthDist1 (linearPart g.1) := ih_d
          _ ≤ 1 * (1 / 8) := mul_le_mul hpow_le1 hg (orthDist1_nonneg _) zero_le_one
          _ = 1 / 8 := one_mul _
      have hlin : linearPart (iterComm f g (k + 1)).1 =
          linearPart f.1 * linearPart (iterComm f g k).1 *
          (linearPart f.1)⁻¹ * (linearPart (iterComm f g k).1)⁻¹ := by
        simp [iterComm, map_mul, map_inv]
      refine ⟨?_, ?_⟩
      · rw [hlin]
        calc orthDist1 _ ≤ 2 * orthDist1 (linearPart f.1) * orthDist1 (linearPart (iterComm f g k).1) :=
              orthDist1_comm_le _ _
          _ ≤ 2 * (1 / 8) * ((1 / 4 : ℝ) ^ k * orthDist1 (linearPart g.1)) := by
              have h1 : 2 * orthDist1 (linearPart f.1) ≤ 2 * (1 / 8) := by linarith
              exact mul_le_mul h1 ih_d (orthDist1_nonneg _) (by norm_num)
          _ = (1 / 4 : ℝ) ^ (k + 1) * orthDist1 (linearPart g.1) := by rw [pow_succ']; ring
      · have hcomm_v := comm_apply_zero_norm_le f.1 (iterComm f g k).1
        have hstep : (iterComm f g (k + 1)).1 =
            f.1 * (iterComm f g k).1 * f.1⁻¹ * (iterComm f g k).1⁻¹ := rfl
        rw [hstep]
        have hf_nn : 0 ≤ orthDist1 (linearPart f.1) := orthDist1_nonneg _
        have hk_nn : 0 ≤ orthDist1 (linearPart (iterComm f g k).1) := orthDist1_nonneg _
        have hprod : 2 * orthDist1 (linearPart f.1) * orthDist1 (linearPart (iterComm f g k).1) ≤ 1 / 32 := by
          nlinarith
        have hsum_nn : 0 ≤ ‖f.1 0‖ + ‖(iterComm f g k).1 0‖ :=
          add_nonneg (norm_nonneg _) (norm_nonneg _)
        have hterm1 : (2 * orthDist1 (linearPart f.1) * orthDist1 (linearPart (iterComm f g k).1)) *
            (‖f.1 0‖ + ‖(iterComm f g k).1 0‖) ≤ (1 / 32) * (‖f.1 0‖ + ‖(iterComm f g k).1 0‖) :=
          mul_le_mul_of_nonneg_right hprod hsum_nn
        have hterm2 : orthDist1 (linearPart f.1) * ‖(iterComm f g k).1 0‖ ≤
            (1 / 8) * ‖(iterComm f g k).1 0‖ :=
          mul_le_mul_of_nonneg_right hf (norm_nonneg _)
        have hterm3 : orthDist1 (linearPart (iterComm f g k).1) * ‖f.1 0‖ ≤
            (1 / 8) * ‖f.1 0‖ :=
          mul_le_mul_of_nonneg_right hd_le8 (norm_nonneg _)
        nlinarith [norm_nonneg (g.1 0), norm_nonneg (f.1 0)]
  let B : Set Γ := {γ : Γ | ‖γ.1 0‖ ≤ ‖g.1 0‖ + ‖f.1 0‖}
  have hB_fin : B.Finite := hDisc (‖g.1 0‖ + ‖f.1 0‖)
  have : Finite B := hB_fin.to_subtype
  let seq : ℕ → B := fun k => ⟨iterComm f g k, (hbound k).2⟩
  have hnot_inj : ¬Function.Injective seq := by
    intro hinj
    exact Infinite.not_finite (Finite.of_injective seq hinj)
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨i, j, hij_eq, hij_ne⟩
  wlog hlt : i < j generalizing i j
  · exact this j i hij_eq.symm hij_ne.symm (by omega)
  have hval : iterComm f g i = iterComm f g j := congrArg Subtype.val hij_eq
  have hshrink : ∀ m : ℕ,
      orthDist1 (linearPart (iterComm f g (i + m)).1) ≤
        (1 / 4 : ℝ) ^ m * orthDist1 (linearPart (iterComm f g i).1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      have hlin : linearPart (iterComm f g (i + (m + 1))).1 =
          linearPart f.1 * linearPart (iterComm f g (i + m)).1 *
          (linearPart f.1)⁻¹ * (linearPart (iterComm f g (i + m)).1)⁻¹ := by
        rw [← Nat.add_assoc]; simp [iterComm, map_mul, map_inv]
      rw [hlin]
      calc orthDist1 _ ≤ 2 * orthDist1 (linearPart f.1) * orthDist1 (linearPart (iterComm f g (i + m)).1) :=
            orthDist1_comm_le _ _
        _ ≤ 2 * (1 / 8) * ((1 / 4 : ℝ) ^ m * orthDist1 (linearPart (iterComm f g i).1)) := by
            exact mul_le_mul (by linarith) ihm (orthDist1_nonneg _) (by norm_num)
        _ = (1 / 4 : ℝ) ^ (m + 1) * orthDist1 (linearPart (iterComm f g i).1) := by
            rw [pow_succ']; ring
  have hm_pos : 1 ≤ j - i := by omega
  have hji : i + (j - i) = j := by omega
  have hle := hshrink (j - i)
  rw [hji, ← hval] at hle
  have hpow_le : (1 / 4 : ℝ) ^ (j - i) ≤ 1 / 4 := by
    calc (1 / 4 : ℝ) ^ (j - i) ≤ (1 / 4 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_pos
      _ = 1 / 4 := pow_one _
  have h0 : orthDist1 (linearPart (iterComm f g i).1) = 0 := by
    nlinarith [orthDist1_nonneg (linearPart (iterComm f g i).1)]
  exact ⟨i, (orthDist1_eq_zero_iff _).mp h0⟩

/-! ### 3. Orthogonal Commutator Descent (`A` commutes with `B A B⁻¹` ⟹ `A B = B A`) -/

/-- Orthogonal commutator descent: if `‖B - 1‖ ≤ 1/8` and `A` commutes with `B * A * B⁻¹`,
then `A` commutes with `B`. Proved via `Module.End.exists_eigenvalue` on `ℂⁿ`. -/
theorem orth_comm_of_comm_conj {n : ℕ} {A B : Orth n}
    (hB : orthDist1 B ≤ 1 / 8)
    (hcomm : A * (B * A * B⁻¹) = (B * A * B⁻¹) * A) :
    A * B = B * A := by
  let A' : Orth n := B * A * B⁻¹
  let fA : Module.End ℂ (EucC n) := cplxMap (orthCLM A)
  let fA' : Module.End ℂ (EucC n) := cplxMap (orthCLM A')
  let fBinv : Module.End ℂ (EucC n) := cplxMap (orthCLM B⁻¹)
  have hf_comm : fA.comp fA' = fA'.comp fA := by
    dsimp [fA, fA']
    rw [← cplxMap_comp, ← cplxMap_comp, ← orthCLM_mul, ← orthCLM_mul, hcomm]
  have hf_conj : ∀ z : EucC n, fA (fBinv z) = fBinv (fA' z) := fun z => by
    have hmul : A * B⁻¹ = B⁻¹ * A' := by dsimp [A']; group
    have h1 : (cplxMap (orthCLM (A * B⁻¹))) z = (cplxMap (orthCLM (B⁻¹ * A'))) z := by rw [hmul]
    rw [orthCLM_mul, orthCLM_mul, cplxMap_comp, cplxMap_comp] at h1
    exact h1
  let U : Submodule ℂ (EucC n) := LinearMap.ker (fA' - fA)
  have hU_mem : ∀ z : EucC n, z ∈ U ↔ fA' z = fA z := fun z => by
    simp [U, sub_eq_zero]
  have hU_fA : ∀ z ∈ U, fA z ∈ U := fun z hz => by
    rw [hU_mem] at hz ⊢
    have h1 : fA' (fA z) = fA (fA' z) :=
      congrArg (fun f : Module.End ℂ (EucC n) => f z) hf_comm.symm
    rw [h1, hz]
  have hU_fAinv : ∀ z ∈ U, cplxMap (orthCLM A⁻¹) z ∈ U := fun z hz => by
    rw [hU_mem] at hz ⊢
    have hAinv_A : (cplxMap (orthCLM A⁻¹)).comp fA = LinearMap.id := by
      rw [← cplxMap_comp, ← orthCLM_mul, inv_mul_cancel, orthCLM_one, cplxMap_id]
    have hA_Ainv : fA.comp (cplxMap (orthCLM A⁻¹)) = LinearMap.id := by
      rw [← cplxMap_comp, ← orthCLM_mul, mul_inv_cancel, orthCLM_one, cplxMap_id]
    have hcomm_inv : fA'.comp (cplxMap (orthCLM A⁻¹)) = (cplxMap (orthCLM A⁻¹)).comp fA' := by
      have : A' * A⁻¹ = A⁻¹ * A' := by
        calc A' * A⁻¹ = A⁻¹ * (A * A') * A⁻¹ := by group
          _ = A⁻¹ * (A' * A) * A⁻¹ := by rw [hcomm]
          _ = A⁻¹ * A' := by group
      rw [← cplxMap_comp, ← cplxMap_comp, ← orthCLM_mul, ← orthCLM_mul, this]
    have h1 := congrArg (fun f : Module.End ℂ (EucC n) => f z) hcomm_inv
    change fA' (cplxMap (orthCLM A⁻¹) z) = cplxMap (orthCLM A⁻¹) (fA' z) at h1
    rw [h1, hz]
    have h2 := congrArg (fun f : Module.End ℂ (EucC n) => f z) hAinv_A
    have h3 := congrArg (fun f : Module.End ℂ (EucC n) => f z) hA_Ainv
    change cplxMap (orthCLM A⁻¹) (fA z) = z at h2
    change fA (cplxMap (orthCLM A⁻¹) z) = z at h3
    rw [h2, h3]
  have hU_fA'inv : ∀ z ∈ U, cplxMap (orthCLM A'⁻¹) z ∈ U := fun z hz => by
    rw [hU_mem] at hz ⊢
    have hA'inv_A' : (cplxMap (orthCLM A'⁻¹)).comp fA' = LinearMap.id := by
      rw [← cplxMap_comp, ← orthCLM_mul, inv_mul_cancel, orthCLM_one, cplxMap_id]
    have hA'_A'inv : fA'.comp (cplxMap (orthCLM A'⁻¹)) = LinearMap.id := by
      rw [← cplxMap_comp, ← orthCLM_mul, mul_inv_cancel, orthCLM_one, cplxMap_id]
    have hcomm_inv : fA.comp (cplxMap (orthCLM A'⁻¹)) = (cplxMap (orthCLM A'⁻¹)).comp fA := by
      have : A * A'⁻¹ = A'⁻¹ * A := by
        calc A * A'⁻¹ = A'⁻¹ * (A' * A) * A'⁻¹ := by group
          _ = A'⁻¹ * (A * A') * A'⁻¹ := by rw [← hcomm]
          _ = A'⁻¹ * A := by group
      rw [← cplxMap_comp, ← cplxMap_comp, ← orthCLM_mul, ← orthCLM_mul, this]
    have h1 := congrArg (fun f : Module.End ℂ (EucC n) => f z) hcomm_inv
    change fA (cplxMap (orthCLM A'⁻¹) z) = cplxMap (orthCLM A'⁻¹) (fA z) at h1
    rw [h1, ← hz]
    have h2 := congrArg (fun f : Module.End ℂ (EucC n) => f z) hA'inv_A'
    have h3 := congrArg (fun f : Module.End ℂ (EucC n) => f z) hA'_A'inv
    change cplxMap (orthCLM A'⁻¹) (fA' z) = z at h2
    change fA' (cplxMap (orthCLM A'⁻¹) z) = z at h3
    rw [h2, h3]
  have hUorth_fA : ∀ z ∈ Uᗮ, fA z ∈ Uᗮ := fun z hz => by
    rw [Submodule.mem_orthogonal] at hz ⊢
    intro u hu
    have hu' := hU_fAinv u hu
    have h1 := hz (cplxMap (orthCLM A⁻¹) u) hu'
    have h2 := cplxMap_inner_map_map (orthCLM_mem_orthSet A) (cplxMap (orthCLM A⁻¹) u) z
    have hAAinv : fA (cplxMap (orthCLM A⁻¹) u) = u := by
      have hmul : (cplxMap (orthCLM A)).comp (cplxMap (orthCLM A⁻¹)) = LinearMap.id := by
        rw [← cplxMap_comp, ← orthCLM_mul, mul_inv_cancel, orthCLM_one, cplxMap_id]
      exact congrArg (fun f : Module.End ℂ (EucC n) => f u) hmul
    change inner ℂ (fA (cplxMap (orthCLM A⁻¹) u)) (fA z) = inner ℂ (cplxMap (orthCLM A⁻¹) u) z at h2
    rw [hAAinv] at h2
    rw [h2, h1]
  have hUorth_fA' : ∀ z ∈ Uᗮ, fA' z ∈ Uᗮ := fun z hz => by
    rw [Submodule.mem_orthogonal] at hz ⊢
    intro u hu
    have hu' := hU_fA'inv u hu
    have h1 := hz (cplxMap (orthCLM A'⁻¹) u) hu'
    have h2 := cplxMap_inner_map_map (orthCLM_mem_orthSet A') (cplxMap (orthCLM A'⁻¹) u) z
    have hAAinv : fA' (cplxMap (orthCLM A'⁻¹) u) = u := by
      have hmul : (cplxMap (orthCLM A')).comp (cplxMap (orthCLM A'⁻¹)) = LinearMap.id := by
        rw [← cplxMap_comp, ← orthCLM_mul, mul_inv_cancel, orthCLM_one, cplxMap_id]
      exact congrArg (fun f : Module.End ℂ (EucC n) => f u) hmul
    change inner ℂ (fA' (cplxMap (orthCLM A'⁻¹) u)) (fA' z) = inner ℂ (cplxMap (orthCLM A'⁻¹) u) z at h2
    rw [hAAinv] at h2
    rw [h2, h1]
  have hUorth_bot : Uᗮ = ⊥ := by
    by_contra hne
    have : Nontrivial Uᗮ := Submodule.nontrivial_iff_ne_bot.mpr hne
    let rA : Module.End ℂ Uᗮ := fA.restrict hUorth_fA
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue rA
    let E : Submodule ℂ (EucC n) := Uᗮ ⊓ LinearMap.ker (fA - lam • LinearMap.id)
    have hE_mem : ∀ z : EucC n, z ∈ E ↔ z ∈ Uᗮ ∧ fA z = lam • z := fun z => by
      simp [E, sub_eq_zero]
    have hE_ne : E ≠ ⊥ := by
      rcases Module.End.HasEigenvalue.exists_hasEigenvector hlam with ⟨v, hv⟩
      intro hbot
      have hv_mem : v.1 ∈ E := (hE_mem v.1).mpr ⟨v.2, congrArg Subtype.val hv.apply_eq_smul⟩
      rw [hbot] at hv_mem
      exact hv.2 (Subtype.ext hv_mem)
    have hE_fA' : ∀ z ∈ E, fA' z ∈ E := fun z hz => by
      rw [hE_mem] at hz ⊢
      refine ⟨hUorth_fA' z hz.1, ?_⟩
      have h1 : fA (fA' z) = fA' (fA z) :=
        congrArg (fun f : Module.End ℂ (EucC n) => f z) hf_comm
      rw [h1, hz.2, map_smul]
    have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE_ne
    let rA' : Module.End ℂ E := fA'.restrict hE_fA'
    obtain ⟨mu, hmu⟩ := Module.End.exists_eigenvalue rA'
    obtain ⟨v0, hv0⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hmu
    let v : EucC n := v0.1
    have hv_ne0 : v ≠ 0 := fun h0 => hv0.2 (Subtype.ext h0)
    have hv_Uorth : v ∈ Uᗮ := ((hE_mem v).mp v0.2).1
    have hv_A : fA v = lam • v := ((hE_mem v).mp v0.2).2
    have hv_A' : fA' v = mu • v := congrArg Subtype.val hv0.apply_eq_smul
    have hmu_ne_lam : mu ≠ lam := by
      intro heq
      have hv_U : v ∈ U := by rw [hU_mem, hv_A', hv_A, heq]
      have h0 : inner ℂ v v = 0 := (Submodule.mem_orthogonal _ _).mp hv_Uorth v hv_U
      exact hv_ne0 (inner_self_eq_zero.mp h0)
    have hw_A : fA (fBinv v) = mu • fBinv v := by
      rw [hf_conj v, hv_A', map_smul]
    have hlam_norm : ‖lam‖ = 1 := by
      have h1 : ‖fA v‖ = ‖v‖ := cplxMap_norm_map (orthCLM_mem_orthSet A) v
      rw [hv_A, norm_smul] at h1
      have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne0
      exact mul_right_cancel₀ hvn (by rwa [one_mul])
    have horth : inner ℂ v (fBinv v) = 0 := by
      have h1 := cplxMap_inner_map_map (orthCLM_mem_orthSet A) v (fBinv v)
      rw [hv_A, hw_A, inner_smul_left, inner_smul_right] at h1
      have hconj : starRingEnd ℂ lam * lam = 1 := by
        rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm, hlam_norm]; norm_num
      have hdiff : (mu - lam) * inner ℂ v (fBinv v) = 0 := by
        have h2 := congrArg (fun z : ℂ => lam * z) h1
        have h3 : lam * ((starRingEnd ℂ) lam * (mu * inner ℂ v (fBinv v))) =
            mu * inner ℂ v (fBinv v) := by
          calc lam * ((starRingEnd ℂ) lam * (mu * inner ℂ v (fBinv v)))
              = (starRingEnd ℂ lam * lam) * (mu * inner ℂ v (fBinv v)) := by ring
            _ = 1 * (mu * inner ℂ v (fBinv v)) := by rw [hconj]
            _ = mu * inner ℂ v (fBinv v) := one_mul _
        rw [h3] at h2
        linear_combination h2
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hmu_ne_lam)
    have hnorm_diff_sq : ‖fBinv v - v‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
      have h1 : ‖fBinv v - v‖ ^ 2 = ‖fBinv v‖ ^ 2 - 2 * RCLike.re (inner ℂ (fBinv v) v) + ‖v‖ ^ 2 :=
        norm_sub_sq (fBinv v) v
      have h2 : inner ℂ (fBinv v) v = 0 := by
        rw [← inner_conj_symm, horth, map_zero]
      have h3 : ‖fBinv v‖ = ‖v‖ := cplxMap_norm_map (orthCLM_mem_orthSet B⁻¹) v
      rw [h1, h2, h3, map_zero]
      ring
    have hnorm_le : ‖fBinv v - v‖ ≤ (1 / 8 : ℝ) * ‖v‖ := by
      have heq : fBinv v - v = cplxMap (orthCLM B⁻¹ - ContinuousLinearMap.id ℝ (Euc n)) v := by
        rw [cplxMap_sub, cplxMap_id]; rfl
      rw [heq]
      calc ‖cplxMap (orthCLM B⁻¹ - ContinuousLinearMap.id ℝ (Euc n)) v‖
          ≤ orthDist1 B⁻¹ * ‖v‖ := cplxMap_norm_le _ v
        _ = orthDist1 B * ‖v‖ := by rw [orthDist1_inv]
        _ ≤ (1 / 8) * ‖v‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg v)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne0
    nlinarith [norm_nonneg (fBinv v - v)]
  have hU_top : U = ⊤ := by
    have := Submodule.orthogonal_orthogonal U
    rw [hUorth_bot, Submodule.bot_orthogonal_eq_top] at this
    exact this.symm
  have hf_eq : fA' = fA := by
    apply LinearMap.ext
    intro z
    have hz : z ∈ U := by rw [hU_top]; trivial
    exact (hU_mem z).mp hz
  have hA'_eq : A' = A := orthCLM_injective (cplxMap_injective hf_eq)
  calc A * B = A' * B := by rw [hA'_eq]
    _ = (B * A * B⁻¹) * B := rfl
    _ = B * A := by group

/-- In a discrete subgroup `Γ ≤ Isom(E^n)`, any two elements with `orthDist1 (linearPart ·) ≤ 1/8`
have commuting linear parts. -/
theorem small_linearPart_comm_of_discrete {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hDisc : IsDiscreteIsomGroup Γ) {f g : Γ}
    (hf : orthDist1 (linearPart f.1) ≤ 1 / 8)
    (hg : orthDist1 (linearPart g.1) ≤ 1 / 8) :
    linearPart f.1 * linearPart g.1 = linearPart g.1 * linearPart f.1 := by
  obtain ⟨k, hk⟩ := exists_iterComm_linearPart_eq_one hDisc hf hg
  have hd_le : ∀ m : ℕ, orthDist1 (linearPart (iterComm f g m).1) ≤ 1 / 8 := by
    intro m
    induction m with
    | zero => exact hg
    | succ m ihm =>
      have hlin : linearPart (iterComm f g (m + 1)).1 =
          linearPart f.1 * linearPart (iterComm f g m).1 *
          (linearPart f.1)⁻¹ * (linearPart (iterComm f g m).1)⁻¹ := by
        simp [iterComm, map_mul, map_inv]
      rw [hlin]
      have := orthDist1_comm_le (linearPart f.1) (linearPart (iterComm f g m).1)
      nlinarith [orthDist1_nonneg (linearPart f.1), orthDist1_nonneg (linearPart (iterComm f g m).1)]
  have hdesc : ∀ m : ℕ, linearPart (iterComm f g m).1 = 1 →
      linearPart f.1 * linearPart g.1 = linearPart g.1 * linearPart f.1 := by
    intro m
    induction m with
    | zero =>
      intro h0
      simp only [iterComm] at h0
      rw [h0, mul_one, one_mul]
    | succ m ihm =>
      intro hm1
      cases m with
      | zero =>
        have hlin0 : linearPart f.1 * linearPart g.1 * (linearPart f.1)⁻¹ * (linearPart g.1)⁻¹ = 1 := by
          simpa [iterComm, map_mul, map_inv] using hm1
        calc linearPart f.1 * linearPart g.1
            = (linearPart f.1 * linearPart g.1 * (linearPart f.1)⁻¹ * (linearPart g.1)⁻¹) *
                (linearPart g.1 * linearPart f.1) := by group
          _ = 1 * (linearPart g.1 * linearPart f.1) := by rw [hlin0]
          _ = linearPart g.1 * linearPart f.1 := one_mul _
      | succ m' =>
        have hlin : linearPart f.1 * linearPart (iterComm f g (m' + 1)).1 *
            (linearPart f.1)⁻¹ * (linearPart (iterComm f g (m' + 1)).1)⁻¹ = 1 := by
          simpa [iterComm, map_mul, map_inv] using hm1
        set A := linearPart f.1
        set B := linearPart (iterComm f g m').1
        have hC : linearPart (iterComm f g (m' + 1)).1 = A * B * A⁻¹ * B⁻¹ := by
          simp [iterComm, map_mul, map_inv, A, B]
        rw [hC] at hlin
        have hA_comm_conj : A * (B * A * B⁻¹) = (B * A * B⁻¹) * A := by
          have h1 : A * (A * B * A⁻¹ * B⁻¹) = (A * B * A⁻¹ * B⁻¹) * A := by
            calc A * (A * B * A⁻¹ * B⁻¹)
                = (A * (A * B * A⁻¹ * B⁻¹) * A⁻¹ * (A * B * A⁻¹ * B⁻¹)⁻¹) *
                    ((A * B * A⁻¹ * B⁻¹) * A) := by group
              _ = 1 * ((A * B * A⁻¹ * B⁻¹) * A) := by rw [hlin]
              _ = (A * B * A⁻¹ * B⁻¹) * A := one_mul _
          have h2 : A * (B * A⁻¹ * B⁻¹) = (B * A⁻¹ * B⁻¹) * A := by
            have := congrArg (fun x => A⁻¹ * x) h1
            simpa [mul_assoc] using this
          have hstep : (B * A * B⁻¹) * ((B * A⁻¹ * B⁻¹) * A) * (B * A * B⁻¹) =
              (B * A * B⁻¹) * (A * (B * A⁻¹ * B⁻¹)) * (B * A * B⁻¹) := by
            rw [h2]
          calc A * (B * A * B⁻¹)
              = (B * A * B⁻¹) * ((B * A⁻¹ * B⁻¹) * A) * (B * A * B⁻¹) := by group
            _ = (B * A * B⁻¹) * (A * (B * A⁻¹ * B⁻¹)) * (B * A * B⁻¹) := hstep
            _ = (B * A * B⁻¹) * A := by group
        have hAB : A * B = B * A := orth_comm_of_comm_conj (hd_le m') hA_comm_conj
        have hm'1 : linearPart (iterComm f g (m' + 1)).1 = 1 := by
          rw [hC]
          calc A * B * A⁻¹ * B⁻¹ = (B * A) * A⁻¹ * B⁻¹ := by rw [hAB]
            _ = 1 := by group
        exact ihm hm'1
  exact hdesc k hk

/-! ### 4. Small-Rotation Subgroup `Γ_ε`, Compact Abelian Closure `K`, and Simultaneous Diagonalization -/

/-- Subgroup of `Γ` generated by elements with `orthDist1 (linearPart ·) ≤ 1/8`. -/
noncomputable def smallRotSubgroup {n : ℕ} (Γ : Subgroup (EucIsom n)) : Subgroup Γ :=
  Subgroup.closure {γ : Γ | orthDist1 (linearPart γ.1) ≤ 1 / 8}

theorem smallRotSubgroup_normal {n : ℕ} (Γ : Subgroup (EucIsom n)) :
    (smallRotSubgroup Γ).Normal := by
  constructor
  intro g hg δ
  refine Subgroup.closure_induction (p := fun x _ => δ * x * δ⁻¹ ∈ smallRotSubgroup Γ)
    ?_ ?_ ?_ ?_ hg
  · intro x hx
    apply Subgroup.subset_closure
    change orthDist1 (linearPart (δ * x * δ⁻¹).1) ≤ 1 / 8
    have hlin : linearPart (δ * x * δ⁻¹).1 =
        linearPart δ.1 * linearPart x.1 * (linearPart δ.1)⁻¹ := by
      simp [map_mul, map_inv]
    rw [hlin, orthDist1_conj]
    exact hx
  · simp
  · intro x y _ _ hx hy
    have heq : δ * (x * y) * δ⁻¹ = (δ * x * δ⁻¹) * (δ * y * δ⁻¹) := by group
    rw [heq]
    exact (smallRotSubgroup Γ).mul_mem hx hy
  · intro x _ hx
    have heq : δ * x⁻¹ * δ⁻¹ = (δ * x * δ⁻¹)⁻¹ := by group
    rw [heq]
    exact (smallRotSubgroup Γ).inv_mem hx

theorem smallRotSubgroup_linearPart_comm {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hDisc : IsDiscreteIsomGroup Γ) {g h : Γ}
    (hg : g ∈ smallRotSubgroup Γ) (hh : h ∈ smallRotSubgroup Γ) :
    linearPart g.1 * linearPart h.1 = linearPart h.1 * linearPart g.1 := by
  let centralizerLin (x : Γ) : Subgroup Γ :=
    { carrier := {z : Γ | linearPart x.1 * linearPart z.1 = linearPart z.1 * linearPart x.1}
      one_mem' := by show linearPart x.1 * linearPart (1 : Γ).1 = _; simp
      mul_mem' := fun {a b} ha hb => by
        show linearPart x.1 * linearPart (a * b).1 = linearPart (a * b).1 * linearPart x.1
        change linearPart x.1 * linearPart a.1 = linearPart a.1 * linearPart x.1 at ha
        change linearPart x.1 * linearPart b.1 = linearPart b.1 * linearPart x.1 at hb
        simp only [Subgroup.coe_mul, map_mul]
        calc linearPart x.1 * (linearPart a.1 * linearPart b.1)
            = (linearPart x.1 * linearPart a.1) * linearPart b.1 := (mul_assoc _ _ _).symm
          _ = (linearPart a.1 * linearPart x.1) * linearPart b.1 := by rw [ha]
          _ = linearPart a.1 * (linearPart x.1 * linearPart b.1) := mul_assoc _ _ _
          _ = linearPart a.1 * (linearPart b.1 * linearPart x.1) := by rw [hb]
          _ = (linearPart a.1 * linearPart b.1) * linearPart x.1 := (mul_assoc _ _ _).symm
      inv_mem' := fun {a} ha => by
        show linearPart x.1 * linearPart a⁻¹.1 = linearPart a⁻¹.1 * linearPart x.1
        change linearPart x.1 * linearPart a.1 = linearPart a.1 * linearPart x.1 at ha
        simp only [Subgroup.coe_inv, map_inv]
        calc linearPart x.1 * (linearPart a.1)⁻¹
            = (linearPart a.1)⁻¹ * (linearPart a.1 * linearPart x.1) * (linearPart a.1)⁻¹ := by group
          _ = (linearPart a.1)⁻¹ * (linearPart x.1 * linearPart a.1) * (linearPart a.1)⁻¹ := by rw [ha]
          _ = (linearPart a.1)⁻¹ * linearPart x.1 := by group }
  have hgen_right : ∀ x : Γ, orthDist1 (linearPart x.1) ≤ 1 / 8 →
      smallRotSubgroup Γ ≤ centralizerLin x := fun x hx =>
    (Subgroup.closure_le _).mpr (fun z hz => small_linearPart_comm_of_discrete hDisc hx hz)
  have hleft : smallRotSubgroup Γ ≤ centralizerLin h :=
    (Subgroup.closure_le _).mpr (fun x hx => (hgen_right x hx hh).symm)
  exact (hleft hg).symm

theorem smallRotSubgroup_finiteIndex {n : ℕ} (Γ : Subgroup (EucIsom n)) :
    (smallRotSubgroup Γ).FiniteIndex := by
  classical
  have hcov : OrthSet n ⊆ ⋃ A ∈ OrthSet n, Metric.ball A (1 / 16 : ℝ) := by
    intro A hA
    exact Set.mem_biUnion hA (Metric.mem_ball_self (by norm_num))
  obtain ⟨s, _, hs_fin, hs_cov⟩ := (isCompact_orthSet n).elim_finite_subcover_image
    (fun A _ => Metric.isOpen_ball) hcov
  have : Finite s := hs_fin.to_subtype
  have hpick : ∀ q : Γ ⧸ smallRotSubgroup Γ,
      ∃ A : s, orthCLM (linearPart (Quotient.out q).1) ∈ Metric.ball A.1 (1 / 16 : ℝ) := by
    intro q
    have hmem : orthCLM (linearPart (Quotient.out q).1) ∈ OrthSet n := orthCLM_mem_orthSet _
    have hmem2 := hs_cov hmem
    rw [Set.mem_iUnion₂] at hmem2
    rcases hmem2 with ⟨A, hAs, hball⟩
    exact ⟨⟨A, hAs⟩, hball⟩
  choose f hf using hpick
  have hinj : Function.Injective f := by
    intro q₁ q₂ hEq
    set g₁ : Γ := Quotient.out q₁
    set g₂ : Γ := Quotient.out q₂
    have h1 := hf q₁
    have h2 := hf q₂
    rw [hEq] at h1
    have hdist : dist (orthCLM (linearPart g₂.1)) (orthCLM (linearPart g₁.1)) < 1 / 8 := by
      have d1 : dist (orthCLM (linearPart g₁.1)) (f q₂).1 < 1 / 16 := Metric.mem_ball.mp h1
      have d2 : dist (orthCLM (linearPart g₂.1)) (f q₂).1 < 1 / 16 := Metric.mem_ball.mp h2
      have d1' : dist (f q₂).1 (orthCLM (linearPart g₁.1)) < 1 / 16 := by rwa [dist_comm]
      calc dist (orthCLM (linearPart g₂.1)) (orthCLM (linearPart g₁.1))
          ≤ dist (orthCLM (linearPart g₂.1)) (f q₂).1 +
            dist (f q₂).1 (orthCLM (linearPart g₁.1)) := dist_triangle _ _ _
        _ < 1 / 16 + 1 / 16 := add_lt_add d2 d1'
        _ = 1 / 8 := by norm_num
    have hmem_sub : g₁⁻¹ * g₂ ∈ smallRotSubgroup Γ := by
      apply Subgroup.subset_closure
      change orthDist1 (linearPart (g₁⁻¹ * g₂).1) ≤ 1 / 8
      have hlin : linearPart (g₁⁻¹ * g₂).1 = (linearPart g₁.1)⁻¹ * linearPart g₂.1 := by
        simp [map_mul, map_inv]
      rw [hlin, orthDist1]
      have hmul : (orthCLM (linearPart g₁.1)).comp
          (orthCLM ((linearPart g₁.1)⁻¹ * linearPart g₂.1) - ContinuousLinearMap.id ℝ (Euc n)) =
          orthCLM (linearPart g₂.1) - orthCLM (linearPart g₁.1) := by
        apply ContinuousLinearMap.ext
        intro x
        change linearPart g₁.1 ((linearPart g₁.1)⁻¹ (linearPart g₂.1 x) - x) =
          linearPart g₂.1 x - linearPart g₁.1 x
        rw [map_sub, orth_apply_inv]
      rw [← opNorm_comp_orthCLM_left (linearPart g₁.1), hmul, ← dist_eq_norm]
      exact hdist.le
    have hrel : QuotientGroup.mk (s := smallRotSubgroup Γ) g₁ =
        QuotientGroup.mk (s := smallRotSubgroup Γ) g₂ := by
      rw [QuotientGroup.eq]
      exact hmem_sub
    have ho1 : QuotientGroup.mk (s := smallRotSubgroup Γ) g₁ = q₁ := Quotient.out_eq q₁
    have ho2 : QuotientGroup.mk (s := smallRotSubgroup Γ) g₂ = q₂ := Quotient.out_eq q₂
    rw [← ho1, ← ho2, hrel]
  have : Finite (Γ ⧸ smallRotSubgroup Γ) := Finite.of_injective f hinj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Simultaneous unitary diagonalization of any commuting family `K ⊆ OrthSet n` on `ℂⁿ`. -/
theorem exists_simul_eigenbasis {n : ℕ} {K : Set (Euc n →L[ℝ] Euc n)}
    (hK_orth : K ⊆ OrthSet n)
    (hK_comm : ∀ A ∈ K, ∀ B ∈ K, A.comp B = B.comp A) :
    ∃ e : Fin n → EucC n,
      Orthonormal ℂ e ∧
      Submodule.span ℂ (Set.range e) = ⊤ ∧
      ∀ (i : Fin n) (A : Euc n →L[ℝ] Euc n), A ∈ K →
        cplxMap A (e i) = inner ℂ (e i) (cplxMap A (e i)) • e i ∧
        ‖inner ℂ (e i) (cplxMap A (e i))‖ = 1 := by
  classical
  -- Helper: any K-invariant nonzero subspace W ≤ ℂⁿ contains a unit joint eigenvector
  have hex_eig : ∀ W : Submodule ℂ (EucC n),
      (∀ A ∈ K, ∀ z ∈ W, cplxMap A z ∈ W) → W ≠ ⊥ →
      ∃ v ∈ W, ‖v‖ = 1 ∧ ∀ A ∈ K, ∃ lam : ℂ, cplxMap A v = lam • v := by
    intro W hW_inv hW_ne
    let P : ℕ → Prop := fun m =>
      0 < m ∧ ∃ U : Submodule ℂ (EucC n), U ≤ W ∧
        (∀ A ∈ K, ∀ z ∈ U, cplxMap A z ∈ U) ∧ Module.finrank ℂ U = m
    have hexP : ∃ m, P m := by
      refine ⟨Module.finrank ℂ W, ?_, W, le_rfl, hW_inv, rfl⟩
      have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_ne
      exact Module.finrank_pos
    let m0 := Nat.find hexP
    obtain ⟨hm0_pos, U, hUW, hU_inv, hU_rank⟩ := Nat.find_spec hexP
    have hU_ne : U ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hU_rank; omega
    obtain ⟨v0, hv0_U, hv0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
    let v : EucC n := ((‖v0‖⁻¹ : ℝ) : ℂ) • v0
    have hv_U : v ∈ U := U.smul_mem _ hv0_U
    have hv_norm : ‖v‖ = 1 := by
      dsimp [v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v0)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0_ne)]
    refine ⟨v, hUW hv_U, hv_norm, fun A hA => ?_⟩
    have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU_ne
    let rA : Module.End ℂ U := (cplxMap A).restrict (hU_inv A hA)
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue rA
    let E : Submodule ℂ (EucC n) := U ⊓ LinearMap.ker (cplxMap A - lam • LinearMap.id)
    have hE_le : E ≤ U := inf_le_left
    have hE_ne : E ≠ ⊥ := by
      rcases Module.End.HasEigenvalue.exists_hasEigenvector hlam with ⟨u, hu⟩
      intro hbot
      have huE : u.1 ∈ E :=
        ⟨u.2, LinearMap.mem_ker.mpr (sub_eq_zero.mpr (congrArg Subtype.val hu.apply_eq_smul))⟩
      rw [hbot] at huE
      exact hu.2 (Subtype.ext huE)
    have hE_inv : ∀ B ∈ K, ∀ z ∈ E, cplxMap B z ∈ E := fun B hB z hz => by
      refine ⟨hU_inv B hB z hz.1, ?_⟩
      have hAz : cplxMap A z = lam • z := sub_eq_zero.mp (LinearMap.mem_ker.mp hz.2)
      have hcomm : (cplxMap A).comp (cplxMap B) = (cplxMap B).comp (cplxMap A) := by
        rw [← cplxMap_comp, ← cplxMap_comp, hK_comm A hA B hB]
      have h1 : cplxMap A (cplxMap B z) = cplxMap B (cplxMap A z) :=
        congrArg (fun f : Module.End ℂ (EucC n) => f z) hcomm
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (by rw [h1, hAz, map_smul]; rfl))
    have hE_pos : 0 < Module.finrank ℂ E := by
      have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE_ne
      exact Module.finrank_pos
    have hE_ge : m0 ≤ Module.finrank ℂ E :=
      Nat.find_min' hexP ⟨hE_pos, E, hE_le.trans hUW, hE_inv, rfl⟩
    have hE_le_rank : Module.finrank ℂ E ≤ Module.finrank ℂ U := Submodule.finrank_mono hE_le
    have hEU : E = U := Submodule.eq_of_le_of_finrank_eq hE_le (by omega)
    have hvE : v ∈ E := by rw [hEU]; exact hv_U
    exact ⟨lam, sub_eq_zero.mp (LinearMap.mem_ker.mp hvE.2)⟩
  -- Strong induction on d = finrank ℂ W for K-invariant subspaces W
  have hind : ∀ (d : ℕ) (W : Submodule ℂ (EucC n)),
      (∀ A ∈ K, ∀ z ∈ W, cplxMap A z ∈ W) →
      (∀ A ∈ K, ∀ z ∈ W, cplxMap (ContinuousLinearMap.adjoint A) z ∈ W) →
      Module.finrank ℂ W = d →
      ∃ e : Fin d → EucC n, (∀ i, e i ∈ W) ∧ Orthonormal ℂ e ∧
        ∀ i A, A ∈ K → ∃ lam : ℂ, cplxMap A (e i) = lam • e i := by
    intro d
    induction d with
    | zero =>
      intro W _ _ _
      exact ⟨Fin.elim0, fun i => i.elim0, by rw [orthonormal_iff_ite]; intro i; exact i.elim0,
        fun i => i.elim0⟩
    | succ d ih =>
      intro W hW_inv hW_adj hW_rank
      have hW_ne : W ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hW_rank; omega
      obtain ⟨v, hv_W, hv_norm, hv_eig⟩ := hex_eig W hW_inv hW_ne
      let L : Submodule ℂ (EucC n) := Submodule.span ℂ {v}
      let W' : Submodule ℂ (EucC n) := W ⊓ Lᗮ
      have hW'_inv : ∀ A ∈ K, ∀ z ∈ W', cplxMap A z ∈ W' := fun A hA z hz => by
        refine ⟨hW_inv A hA z hz.1, ?_⟩
        change cplxMap A z ∈ Lᗮ
        rw [Submodule.mem_orthogonal]
        intro u hu
        rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
        rw [inner_smul_left]
        rcases hv_eig A hA with ⟨lam, hlam⟩
        have hlam_norm : ‖lam‖ = 1 := by
          have h1 := cplxMap_norm_map (hK_orth hA) v
          rw [hlam, norm_smul, hv_norm, mul_one] at h1
          exact h1
        have h1 := cplxMap_inner_map_map (hK_orth hA) v z
        rw [hlam, inner_smul_left] at h1
        have hz_orth : inner ℂ v z = 0 :=
          (Submodule.mem_orthogonal _ _).mp hz.2 v (Submodule.subset_span (Set.mem_singleton v))
        rw [hz_orth] at h1
        have hconj_ne : starRingEnd ℂ lam ≠ 0 := by
          intro h0
          have : lam = 0 := (map_eq_zero (starRingEnd ℂ)).mp h0
          rw [this, norm_zero] at hlam_norm; norm_num at hlam_norm
        have h2 : inner ℂ v (cplxMap A z) = 0 := (mul_eq_zero.mp h1).resolve_left hconj_ne
        rw [h2, mul_zero]
      have hW'_adj : ∀ A ∈ K, ∀ z ∈ W', cplxMap (ContinuousLinearMap.adjoint A) z ∈ W' := fun A hA z hz => by
        refine ⟨hW_adj A hA z hz.1, ?_⟩
        change cplxMap (ContinuousLinearMap.adjoint A) z ∈ Lᗮ
        rw [Submodule.mem_orthogonal]
        intro u hu
        rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
        rw [inner_smul_left]
        rcases hv_eig A hA with ⟨lam, hlam⟩
        have h1 := cplxMap_inner_map_map (hK_orth hA) v (cplxMap (ContinuousLinearMap.adjoint A) z)
        have hAA : (cplxMap A).comp (cplxMap (ContinuousLinearMap.adjoint A)) = LinearMap.id := by
          rw [← cplxMap_comp, orthSet_comp_adjoint_self (hK_orth hA), cplxMap_id]
        have hAAz : cplxMap A (cplxMap (ContinuousLinearMap.adjoint A) z) = z :=
          congrArg (fun f : Module.End ℂ (EucC n) => f z) hAA
        rw [hlam, hAAz, inner_smul_left] at h1
        have hz_orth : inner ℂ v z = 0 :=
          (Submodule.mem_orthogonal _ _).mp hz.2 v (Submodule.subset_span (Set.mem_singleton v))
        rw [hz_orth, mul_zero] at h1
        rw [← h1, mul_zero]
      have hL_le_W : L ≤ W := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_W)
      have hL_rank : Module.finrank ℂ L = 1 := finrank_span_singleton (by
        intro h0; rw [h0, norm_zero] at hv_norm; norm_num at hv_norm)
      have hW_sup : W' ⊔ L = W := by
        apply le_antisymm
        · exact sup_le inf_le_left hL_le_W
        · intro x hx
          have hsup_top : L ⊔ Lᗮ = ⊤ := L.isCompl_orthogonal.sup_eq_top
          obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hsup_top ▸ Submodule.mem_top : x ∈ L ⊔ Lᗮ)
          rw [← hyz, add_comm]
          refine Submodule.add_mem_sup ⟨?_, hz⟩ hy
          have hz_eq : z = x - y := by rw [← hyz]; abel
          rw [hz_eq]
          exact W.sub_mem hx (hL_le_W hy)
      have hW'_disj : Disjoint W' L := by
        rw [Submodule.disjoint_def]
        intro x hx1 hx2
        have h0 : inner ℂ x x = 0 := (Submodule.mem_orthogonal _ _).mp hx1.2 x hx2
        exact inner_self_eq_zero.mp h0
      have hW'_rank : Module.finrank ℂ W' = d := by
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq W' L
        rw [hW_sup, hW_rank, hL_rank, disjoint_iff.mp hW'_disj, finrank_bot, add_zero] at hadd
        omega
      obtain ⟨e', he'_W', he'_orth, he'_eig⟩ := ih W' hW'_inv hW'_adj hW'_rank
      let e : Fin (d + 1) → EucC n := Fin.cons v e'
      refine ⟨e, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases hv_W (fun j => (he'_W' j).1) i
      · rw [orthonormal_iff_ite]
        intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simp [e, inner_self_eq_norm_sq_to_K, hv_norm]
          · simp only [e, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
            exact (Submodule.mem_orthogonal _ _).mp (he'_W' j').2 v
              (Submodule.subset_span (Set.mem_singleton v))
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simp only [e, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
            rw [← inner_conj_symm]
            have h0 := (Submodule.mem_orthogonal _ _).mp (he'_W' i').2 v
              (Submodule.subset_span (Set.mem_singleton v))
            rw [h0, map_zero]
          · simp only [e, Fin.cons_succ, Fin.succ_inj]
            exact (orthonormal_iff_ite.mp he'_orth) i' j'
      · intro i A hA
        refine Fin.cases (hv_eig A hA) (fun j => he'_eig j A hA) i
  have htop_rank : Module.finrank ℂ (⊤ : Submodule ℂ (EucC n)) = n := by
    rw [finrank_top, finrank_euclideanSpace_fin]
  obtain ⟨e, _, he_orth, he_eig⟩ := hind n ⊤ (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) htop_rank
  have hspan : Submodule.span ℂ (Set.range e) = ⊤ := by
    have hli : LinearIndependent ℂ e := he_orth.linearIndependent
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
  refine ⟨e, he_orth, hspan, fun i A hA => ?_⟩
  rcases he_eig i A hA with ⟨lam, hlam⟩
  have hinner : inner ℂ (e i) (cplxMap A (e i)) = lam := by
    rw [hlam, inner_smul_right, (orthonormal_iff_ite.mp he_orth) i i]
    simp
  rw [hinner]
  refine ⟨hlam, ?_⟩
  have h1 := cplxMap_norm_map (hK_orth hA) (e i)
  rw [hlam, norm_smul, he_orth.1 i, mul_one] at h1
  exact h1

/-! ### 5. Closed Additive Subgroups of `ℝⁿ`, Torus Component, and Main Theorem -/

/-- Torus exponential map `x ↦ (e^{2πi x₀}, ..., e^{2πi x_{n-1}})`. -/
noncomputable def torusExp {n : ℕ} (x : Euc n) : Fin n → ℂ :=
  fun i => Complex.exp ((2 * Real.pi * x i : ℝ) * Complex.I)

theorem continuous_torusExp (n : ℕ) : Continuous (@torusExp n) := by
  refine continuous_pi (fun i => ?_)
  dsimp [torusExp]
  have hcoord : Continuous (fun x : Euc n => x i) := (EuclideanSpace.proj i).continuous
  fun_prop

theorem torusExp_zero (n : ℕ) : torusExp (0 : Euc n) = fun _ => (1 : ℂ) := by
  funext i; simp [torusExp]

theorem torusExp_add {n : ℕ} (x y : Euc n) :
    torusExp (x + y) = fun i => torusExp x i * torusExp y i := by
  funext i
  dsimp [torusExp]
  rw [← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_add]
  ring

theorem torusExp_neg {n : ℕ} (x : Euc n) :
    torusExp (-x) = fun i => (torusExp x i)⁻¹ := by
  funext i
  dsimp [torusExp]
  rw [← Complex.exp_neg]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_neg]
  ring

/-- For a closed subgroup `L` of the unit torus `(S¹)ⁿ ⊆ (Fin n → ℂ)`, the image `L₀ = torusExp '' V`
of the maximal real subspace `V ⊆ torusExp⁻¹(L)` is a connected, open, and closed subgroup of `L`. -/
theorem torus_closed_subgroup_open_connected {n : ℕ} {L : Set (Fin n → ℂ)}
    (hL_closed : IsClosed L)
    (hL_unit : ∀ z ∈ L, ∀ i : Fin n, ‖z i‖ = 1)
    (hL_one : (fun _ : Fin n => (1 : ℂ)) ∈ L)
    (hL_mul : ∀ z ∈ L, ∀ w ∈ L, (fun i => z i * w i) ∈ L)
    (hL_inv : ∀ z ∈ L, (fun i => (z i)⁻¹) ∈ L) :
    ∃ L0 : Set (Fin n → ℂ),
      L0 ⊆ L ∧
      (fun _ : Fin n => (1 : ℂ)) ∈ L0 ∧
      (∀ z ∈ L0, ∀ w ∈ L0, (fun i => z i * w i) ∈ L0) ∧
      (∀ z ∈ L0, (fun i => (z i)⁻¹) ∈ L0) ∧
      IsConnected L0 ∧
      (∃ U : Set (Fin n → ℂ), IsOpen U ∧ ∀ z ∈ L, z ∈ U ↔ z ∈ L0) ∧
      IsClosed L0 := by
  classical
  let Λ : Set (Euc n) := torusExp ⁻¹' L
  have hΛ_closed : IsClosed Λ := hL_closed.preimage (continuous_torusExp n)
  have hΛ_zero : (0 : Euc n) ∈ Λ := by change torusExp 0 ∈ L; rw [torusExp_zero]; exact hL_one
  have hΛ_add : ∀ x ∈ Λ, ∀ y ∈ Λ, x + y ∈ Λ := fun x hx y hy => by
    change torusExp (x + y) ∈ L; rw [torusExp_add]; exact hL_mul _ hx _ hy
  have hΛ_neg : ∀ x ∈ Λ, -x ∈ Λ := fun x hx => by
    change torusExp (-x) ∈ L; rw [torusExp_neg]; exact hL_inv _ hx
  have hΛ_zsmul : ∀ (k : ℤ) {x : Euc n}, x ∈ Λ → (k : ℝ) • x ∈ Λ := by
    intro k x hx
    have hnat : ∀ m : ℕ, (m : ℝ) • x ∈ Λ := by
      intro m
      induction m with
      | zero => simpa using hΛ_zero
      | succ m ih =>
        rw [Nat.cast_succ, add_smul, one_smul]
        exact hΛ_add _ ih _ hx
    cases k with
    | ofNat m => exact hnat m
    | negSucc m =>
      have : ((Int.negSucc m : ℤ) : ℝ) • x = -(((m + 1 : ℕ) : ℝ) • x) := by
        push_cast; rw [neg_smul]
      rw [this]
      exact hΛ_neg _ (hnat (m + 1))
  -- Maximal real subspace V = {v | ∀ r : ℝ, r • v ∈ Λ}
  let V : Submodule ℝ (Euc n) :=
    { carrier := {v : Euc n | ∀ r : ℝ, r • v ∈ Λ}
      zero_mem' := fun r => by rw [smul_zero]; exact hΛ_zero
      add_mem' := fun {x y} hx hy r => by rw [smul_add]; exact hΛ_add _ (hx r) _ (hy r)
      smul_mem' := fun c {x} hx r => by rw [smul_smul]; exact hx (r * c) }
  -- Λ ∩ Vᗮ is discrete at 0
  have hdisc_orth : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Λ, w ∈ Vᗮ → ‖w‖ < δ → w = 0 := by
    by_contra hno
    push Not at hno
    have hex : ∀ m : ℕ, ∃ w : Euc n, w ∈ Λ ∧ w ∈ Vᗮ ∧ ‖w‖ < 1 / (m + 1 : ℝ) ∧ w ≠ 0 :=
      fun m => hno (1 / (m + 1 : ℝ)) (by positivity)
    choose w hw_Λ hw_orth hw_lt hw_ne using hex
    let u : ℕ → Euc n := fun m => ‖w m‖⁻¹ • w m
    have hu_sphere : ∀ m : ℕ, u m ∈ Metric.sphere (0 : Euc n) 1 := fun m => by
      rw [Metric.mem_sphere, dist_zero_right]
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw_ne m))]
    obtain ⟨u0, hu0_sph, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_sphere (0 : Euc n) 1).tendsto_subseq hu_sphere
    have hu0_norm : ‖u0‖ = 1 := by rwa [Metric.mem_sphere, dist_zero_right] at hu0_sph
    have hu0_orth : u0 ∈ Vᗮ := by
      have hclosed : IsClosed (Vᗮ : Set (Euc n)) := Submodule.isClosed_orthogonal V
      exact hclosed.mem_of_tendsto hφ_lim (Filter.Eventually.of_forall fun j =>
        Vᗮ.smul_mem _ (hw_orth (φ j)))
    have hw_lim : Filter.Tendsto (fun j => ‖w (φ j)‖) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun j => norm_nonneg _)
        (fun j => (hw_lt (φ j)).le) ?_
      have h1 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1 : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact h1.comp hφ_mono.tendsto_atTop
    have hu0_V : u0 ∈ V := by
      intro r
      let k : ℕ → ℤ := fun j => ⌊r / ‖w (φ j)‖⌋
      have hk_mem : ∀ j : ℕ, (k j : ℝ) • w (φ j) ∈ Λ := fun j => hΛ_zsmul (k j) (hw_Λ (φ j))
      have hk_eq : ∀ j : ℕ, (k j : ℝ) • w (φ j) = ((k j : ℝ) * ‖w (φ j)‖) • u (φ j) := fun j => by
        dsimp [u]
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hw_ne (φ j))), mul_one]
      have hcoeff_lim : Filter.Tendsto (fun j => (k j : ℝ) * ‖w (φ j)‖) Filter.atTop (nhds r) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        rw [Metric.tendsto_atTop] at hw_lim
        obtain ⟨N, hN⟩ := hw_lim ε hε
        refine ⟨N, fun j hj => ?_⟩
        have hpos : 0 < ‖w (φ j)‖ := norm_pos_iff.mpr (hw_ne (φ j))
        have hlt_ε : ‖w (φ j)‖ < ε := by
          have := hN j hj
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
        have hfl1 : r / ‖w (φ j)‖ - 1 < (k j : ℝ) := Int.sub_one_lt_floor _
        have hfl2 : (k j : ℝ) ≤ r / ‖w (φ j)‖ := Int.floor_le _
        have hmul1 : r - ‖w (φ j)‖ < (k j : ℝ) * ‖w (φ j)‖ := by
          have := mul_lt_mul_of_pos_right hfl1 hpos
          rwa [sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at this
        have hmul2 : (k j : ℝ) * ‖w (φ j)‖ ≤ r := by
          have := mul_le_mul_of_nonneg_right hfl2 hpos.le
          rwa [div_mul_cancel₀ _ hpos.ne'] at this
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hseq_lim : Filter.Tendsto (fun j => (k j : ℝ) • w (φ j)) Filter.atTop (nhds (r • u0)) := by
        simp_rw [hk_eq]
        exact hcoeff_lim.smul hφ_lim
      exact hΛ_closed.mem_of_tendsto hseq_lim (Filter.Eventually.of_forall hk_mem)
    have h0 : inner ℝ u0 u0 = 0 := (Submodule.mem_orthogonal _ _).mp hu0_orth u0 hu0_V
    have h0' : u0 = 0 := inner_self_eq_zero.mp h0
    rw [h0', norm_zero] at hu0_norm
    norm_num at hu0_norm
  rcases hdisc_orth with ⟨δ, hδ_pos, hδ_spec⟩
  let L0 : Set (Fin n → ℂ) := torusExp '' (V : Set (Euc n))
  have hL0_sub : L0 ⊆ L := by
    rintro _ ⟨v, hv, rfl⟩
    have := hv 1
    rwa [one_smul] at this
  have hL0_one : (fun _ : Fin n => (1 : ℂ)) ∈ L0 :=
    ⟨0, V.zero_mem, torusExp_zero n⟩
  have hL0_mul : ∀ z ∈ L0, ∀ w ∈ L0, (fun i => z i * w i) ∈ L0 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x + y, V.add_mem hx hy, torusExp_add x y⟩
  have hL0_inv : ∀ z ∈ L0, (fun i => (z i)⁻¹) ∈ L0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, V.neg_mem hx, torusExp_neg x⟩
  have hL0_conn : IsConnected L0 :=
    (V.convex.isConnected ⟨0, V.zero_mem⟩).image torusExp (continuous_torusExp n).continuousOn
  -- Show there is an open neighborhood U0 of 1 in (Fin n → ℂ) with U0 ∩ L ⊆ L0
  have hU0_exists : ∃ U0 : Set (Fin n → ℂ), IsOpen U0 ∧ (fun _ : Fin n => (1 : ℂ)) ∈ U0 ∧
      ∀ z ∈ L, z ∈ U0 → z ∈ L0 := by
    let ε : ℝ := δ * Real.pi / ((n : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    have hcont_arg : ContinuousAt Complex.arg 1 :=
      Complex.continuousAt_arg (Or.inl zero_lt_one)
    rw [Metric.continuousAt_iff] at hcont_arg
    obtain ⟨ρ, hρ_pos, hρ_spec⟩ := hcont_arg ε hε_pos
    let U0 : Set (Fin n → ℂ) := ⋂ i : Fin n, {z : Fin n → ℂ | dist (z i) 1 < ρ}
    have hU0_open : IsOpen U0 :=
      isOpen_iInter_of_finite (fun i => isOpen_lt ((continuous_apply i).dist continuous_const) continuous_const)
    have hU0_one : (fun _ : Fin n => (1 : ℂ)) ∈ U0 := by
      simp [U0, hρ_pos]
    refine ⟨U0, hU0_open, hU0_one, fun z hzL hzU => ?_⟩
    let x : Euc n := WithLp.toLp 2 (fun i => Complex.arg (z i) / (2 * Real.pi))
    have hx_exp : torusExp x = z := by
      funext i
      dsimp [torusExp, x]
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      rw [mul_div_cancel₀ _ h2pi]
      have hnorm := hL_unit z hzL i
      have h1 := Complex.norm_mul_exp_arg_mul_I (z i)
      rw [hnorm, Complex.ofReal_one, one_mul] at h1
      exact h1
    have hx_Λ : x ∈ Λ := by change torusExp x ∈ L; rw [hx_exp]; exact hzL
    have hx_norm : ‖x‖ < δ := by
      have hcoord_lt : ∀ i : Fin n, |x i| < δ / (2 * ((n : ℝ) + 1)) := fun i => by
        have hzi : dist (z i) 1 < ρ := (Set.mem_iInter.mp hzU i)
        have harg_lt : |Complex.arg (z i)| < ε := by
          have := hρ_spec hzi
          rwa [Complex.arg_one, Real.dist_eq, sub_zero] at this
        dsimp [x]
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        have h1 : |Complex.arg (z i)| / (2 * Real.pi) < ε / (2 * Real.pi) :=
          div_lt_div_of_pos_right harg_lt (by positivity)
        have h2 : ε / (2 * Real.pi) = δ / (2 * ((n : ℝ) + 1)) := by
          dsimp [ε]; field_simp
        linarith
      have hsq : ‖x‖ ^ 2 < δ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ i : Fin n, ‖x i‖ ^ 2 ≤ (δ / (2 * ((n : ℝ) + 1))) ^ 2 := fun i => by
          rw [Real.norm_eq_abs]
          have := (hcoord_lt i).le
          nlinarith [abs_nonneg (x i)]
        calc ∑ i : Fin n, ‖x i‖ ^ 2
            ≤ ∑ _i : Fin n, (δ / (2 * ((n : ℝ) + 1))) ^ 2 := Finset.sum_le_sum (fun i _ => hterm i)
          _ = (n : ℝ) * (δ / (2 * ((n : ℝ) + 1))) ^ 2 := by simp
          _ < δ ^ 2 := by
              have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
              have hle : (n : ℝ) < 4 * ((n : ℝ) + 1) ^ 2 := by nlinarith
              rw [div_pow]
              have hden : (0 : ℝ) < (2 * ((n : ℝ) + 1)) ^ 2 := by positivity
              rw [mul_div_assoc', div_lt_iff₀ hden]
              have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
              nlinarith
      nlinarith [norm_nonneg x]
    have hsup_V : V ⊔ Vᗮ = ⊤ := V.isCompl_orthogonal.sup_eq_top
    obtain ⟨xV, hxV_mem, xO, hxO_orth, hx_sum⟩ :=
      Submodule.mem_sup.mp (hsup_V ▸ Submodule.mem_top : x ∈ V ⊔ Vᗮ)
    have hxV_Λ : xV ∈ Λ := by have := hxV_mem 1; rwa [one_smul] at this
    have hxO_Λ : xO ∈ Λ := by
      have : xO = x + (-xV) := by rw [← hx_sum]; abel
      rw [this]
      exact hΛ_add x hx_Λ (-xV) (hΛ_neg xV hxV_Λ)
    have hxO_norm : ‖xO‖ < δ := by
      have hpyth : ‖x‖ ^ 2 = ‖xV‖ ^ 2 + ‖xO‖ ^ 2 := by
        have horth : inner ℝ xV xO = 0 := (Submodule.mem_orthogonal _ _).mp hxO_orth xV hxV_mem
        rw [← hx_sum, norm_add_sq_real, horth]
        ring
      have hle : ‖xO‖ ≤ ‖x‖ := by nlinarith [norm_nonneg xO, norm_nonneg x, norm_nonneg xV]
      linarith
    have hxO_zero : xO = 0 := hδ_spec xO hxO_Λ hxO_orth hxO_norm
    have hx_eq : x = xV := by rw [← hx_sum, hxO_zero, add_zero]
    exact ⟨xV, hxV_mem, by rw [← hx_eq, hx_exp]⟩
  rcases hU0_exists with ⟨U0, hU0_open, hU0_one, hU0_sub⟩
  -- Translate U0 by every z0 ∈ L0 to get an open set U in (Fin n → ℂ) with U ∩ L = L0
  let transOpen (z0 : Fin n → ℂ) : Set (Fin n → ℂ) :=
    (fun z : Fin n → ℂ => fun i => (z0 i)⁻¹ * z i) ⁻¹' U0
  have htrans_open : ∀ z0 : Fin n → ℂ, IsOpen (transOpen z0) := fun z0 =>
    hU0_open.preimage (continuous_pi fun i => continuous_const.mul (continuous_apply i))
  let U : Set (Fin n → ℂ) := ⋃ z0 ∈ L0, transOpen z0
  have hU_open : IsOpen U := isOpen_biUnion (fun z0 _ => htrans_open z0)
  have hU_iff : ∀ z ∈ L, z ∈ U ↔ z ∈ L0 := by
    intro z hzL
    constructor
    · intro hzU
      rcases Set.mem_iUnion₂.mp hzU with ⟨z0, hz0_L0, hz_tr⟩
      have hz0_inv : (fun i => (z0 i)⁻¹) ∈ L := hL_inv z0 (hL0_sub hz0_L0)
      have hprod_L : (fun i => (z0 i)⁻¹ * z i) ∈ L := hL_mul _ hz0_inv z hzL
      have hprod_L0 : (fun i => (z0 i)⁻¹ * z i) ∈ L0 := hU0_sub _ hprod_L hz_tr
      have hz_eq : z = fun i => z0 i * ((z0 i)⁻¹ * z i) := by
        funext i
        have hne : z0 i ≠ 0 := by
          intro h0; have := hL_unit z0 (hL0_sub hz0_L0) i; rw [h0, norm_zero] at this; norm_num at this
        rw [mul_inv_cancel_left₀ hne]
      rw [hz_eq]
      exact hL0_mul z0 hz0_L0 _ hprod_L0
    · intro hzL0
      refine Set.mem_biUnion hzL0 ?_
      change (fun i => (z i)⁻¹ * z i) ∈ U0
      have h1 : (fun i => (z i)⁻¹ * z i) = fun _ => (1 : ℂ) := by
        funext i
        have hne : z i ≠ 0 := by
          intro h0; have := hL_unit z hzL i; rw [h0, norm_zero] at this; norm_num at this
        exact inv_mul_cancel₀ hne
      rw [h1]
      exact hU0_one
  -- Also L0 is closed in (Fin n → ℂ): its complement in L is the union of open cosets of elements of L \ L0
  have hL0_closed : IsClosed L0 := by
    let W : Set (Fin n → ℂ) := ⋃ z0 ∈ L \ L0, transOpen z0
    have hW_open : IsOpen W := isOpen_biUnion (fun z0 _ => htrans_open z0)
    have hL0_eq : L0 = L ∩ Wᶜ := by
      ext z
      constructor
      · intro hzL0
        refine ⟨hL0_sub hzL0, ?_⟩
        intro hzW
        rcases Set.mem_iUnion₂.mp hzW with ⟨z0, ⟨hz0L, hz0_not⟩, hz_tr⟩
        have hprod_L : (fun i => (z0 i)⁻¹ * z i) ∈ L := hL_mul _ (hL_inv z0 hz0L) z (hL0_sub hzL0)
        have hprod_L0 : (fun i => (z0 i)⁻¹ * z i) ∈ L0 := hU0_sub _ hprod_L hz_tr
        have hz0_eq : z0 = fun i => z i * ((z0 i)⁻¹ * z i)⁻¹ := by
          funext i
          have hne : z0 i ≠ 0 := by
            intro h0; have := hL_unit z0 hz0L i; rw [h0, norm_zero] at this; norm_num at this
          have hnez : z i ≠ 0 := by
            intro h0; have := hL_unit z (hL0_sub hzL0) i; rw [h0, norm_zero] at this; norm_num at this
          field_simp
        apply hz0_not
        rw [hz0_eq]
        exact hL0_mul z hzL0 _ (hL0_inv _ hprod_L0)
      · rintro ⟨hzL, hz_notW⟩
        by_contra hz_notL0
        apply hz_notW
        refine Set.mem_biUnion ⟨hzL, hz_notL0⟩ ?_
        change (fun i => (z i)⁻¹ * z i) ∈ U0
        have h1 : (fun i => (z i)⁻¹ * z i) = fun _ => (1 : ℂ) := by
          funext i
          have hne : z i ≠ 0 := by
            intro h0; have := hL_unit z hzL i; rw [h0, norm_zero] at this; norm_num at this
          exact inv_mul_cancel₀ hne
        rw [h1]
        exact hU0_one
    rw [hL0_eq]
    exact hL_closed.inter hW_open.isClosed_compl
  exact ⟨L0, hL0_sub, hL0_one, hL0_mul, hL0_inv, hL0_conn, ⟨U, hU_open, hU_iff⟩, hL0_closed⟩

/-- **Unconditional proof of the Bieberbach--Zassenhaus theorem (`BieberbachZassenhausProp`)**:
for any discrete subgroup `Γ ≤ Isom(E^n)`, there exists a normal finite-index
subgroup `Γ₀ ◁ Γ` whose linear-part closure `H⁰` in `End(ℝⁿ)` is connected and abelian. -/
theorem bieberbachZassenhausProp_proved (n : ℕ) (Γ : Subgroup (EucIsom n)) :
    BieberbachZassenhausProp n Γ := by
  classical
  intro hDisc
  let Γε : Subgroup Γ := smallRotSubgroup Γ
  have hΓε_norm : Γε.Normal := smallRotSubgroup_normal Γ
  have hΓε_fin : Γε.FiniteIndex := smallRotSubgroup_finiteIndex Γ
  let S : Set (Euc n →L[ℝ] Euc n) := (fun g : Γε => orthCLM (linearPart g.1.1)) '' Set.univ
  let K : Set (Euc n →L[ℝ] Euc n) := closure S
  have hS_orth : S ⊆ OrthSet n := by
    rintro _ ⟨g, _, rfl⟩; exact orthCLM_mem_orthSet _
  have hK_closed : IsClosed K := isClosed_closure
  have hK_orth : K ⊆ OrthSet n := closure_minimal hS_orth (isClosed_orthSet n)
  have hK_compact : IsCompact K := IsCompact.of_isClosed_subset (isCompact_orthSet n) hK_closed hK_orth
  have hK_id : ContinuousLinearMap.id ℝ (Euc n) ∈ K :=
    subset_closure ⟨1, Set.mem_univ _, by simp [orthCLM_one]⟩
  -- K is abelian
  have hS_comm : ∀ A ∈ S, ∀ B ∈ S, A.comp B = B.comp A := by
    rintro _ ⟨g, _, rfl⟩ _ ⟨h, _, rfl⟩
    rw [← orthCLM_mul, ← orthCLM_mul, smallRotSubgroup_linearPart_comm hDisc g.2 h.2]
  have hK_comm : ∀ A ∈ K, ∀ B ∈ K, A.comp B = B.comp A := by
    have hS_K : ∀ A ∈ S, ∀ B ∈ K, A.comp B = B.comp A := by
      intro A hA B hB
      have hcl : IsClosed {X : Euc n →L[ℝ] Euc n | A.comp X = X.comp A} :=
        isClosed_eq ((ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n) A).continuous)
          (((ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n)).flip A).continuous)
      exact closure_minimal (fun X hX => hS_comm A hA X hX) hcl hB
    intro A hA B hB
    have hcl : IsClosed {X : Euc n →L[ℝ] Euc n | X.comp B = B.comp X} :=
      isClosed_eq (((ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n)).flip B).continuous)
        ((ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n) B).continuous)
    exact closure_minimal (fun X hX => hS_K X hX B hB) hcl hA
  -- K is closed under comp and adjoint (= inverse on OrthSet n)
  have hK_comp : ∀ A ∈ K, ∀ B ∈ K, A.comp B ∈ K := by
    have hS_K : ∀ A ∈ S, ∀ B ∈ K, A.comp B ∈ K := by
      rintro _ ⟨g, _, rfl⟩ B hB
      have hcont : Continuous (fun X : Euc n →L[ℝ] Euc n => (orthCLM (linearPart g.1.1)).comp X) :=
        (ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n) _).continuous
      have hsub : S ⊆ (fun X : Euc n →L[ℝ] Euc n => (orthCLM (linearPart g.1.1)).comp X) ⁻¹' K := by
        rintro _ ⟨h, _, rfl⟩
        exact subset_closure ⟨g * h, Set.mem_univ _, by simp [orthCLM_mul, map_mul]⟩
      exact closure_minimal hsub (hK_closed.preimage hcont) hB
    intro A hA B hB
    have hcont : Continuous (fun X : Euc n →L[ℝ] Euc n => X.comp B) :=
      ((ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n)).flip B).continuous
    have hsub : S ⊆ (fun X : Euc n →L[ℝ] Euc n => X.comp B) ⁻¹' K :=
      fun X hX => hS_K X hX B hB
    exact closure_minimal hsub (hK_closed.preimage hcont) hA
  have hK_adj : ∀ A ∈ K, ContinuousLinearMap.adjoint A ∈ K := by
    have hcont : Continuous (ContinuousLinearMap.adjoint : (Euc n →L[ℝ] Euc n) → (Euc n →L[ℝ] Euc n)) :=
      ContinuousLinearMap.adjoint.continuous
    have hsub : S ⊆ (ContinuousLinearMap.adjoint) ⁻¹' K := by
      rintro _ ⟨g, _, rfl⟩
      show ContinuousLinearMap.adjoint (orthCLM (linearPart g.1.1)) ∈ K
      rw [orthCLM_adjoint_eq_inv]
      exact subset_closure ⟨g⁻¹, Set.mem_univ _, by simp [map_inv]⟩
    exact fun A hA => closure_minimal hsub (hK_closed.preimage hcont) hA
  -- K is invariant under conjugation by linearPart δ for every δ : Γ
  have hK_conj : ∀ (δ : Γ) (A : Euc n →L[ℝ] Euc n), A ∈ K →
      (orthCLM (linearPart δ.1)).comp (A.comp (orthCLM (linearPart δ.1)⁻¹)) ∈ K := by
    intro δ A hA
    let f : (Euc n →L[ℝ] Euc n) → (Euc n →L[ℝ] Euc n) :=
      fun X => (orthCLM (linearPart δ.1)).comp (X.comp (orthCLM (linearPart δ.1)⁻¹))
    have hcont : Continuous f :=
      (ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n) _).continuous.comp
        (((ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n)).flip _).continuous)
    have hsub : S ⊆ f ⁻¹' K := by
      rintro _ ⟨g, _, rfl⟩
      have hmem : δ * g.1 * δ⁻¹ ∈ Γε := hΓε_norm.conj_mem g.1 g.2 δ
      refine subset_closure ⟨⟨δ * g.1 * δ⁻¹, hmem⟩, Set.mem_univ _, ?_⟩
      apply ContinuousLinearMap.ext
      intro x
      change linearPart (δ.1 * g.1.1 * δ.1⁻¹) x =
        linearPart δ.1 (linearPart g.1.1 ((linearPart δ.1)⁻¹ x))
      rw [map_mul, map_mul, map_inv]
      rfl
    exact closure_minimal hsub (hK_closed.preimage hcont) hA
  -- Simultaneous unitary diagonalization of K embeds K into (S¹)ⁿ
  obtain ⟨e, he_orth, he_span, he_eig⟩ := exists_simul_eigenbasis hK_orth hK_comm
  let Φ : (Euc n →L[ℝ] Euc n) → (Fin n → ℂ) := fun A i => inner ℂ (e i) (cplxMap A (e i))
  have hΦ_cont : Continuous Φ := continuous_pi (fun i => continuous_inner_cplxMap (e i))
  have hΦ_id : Φ (ContinuousLinearMap.id ℝ (Euc n)) = fun _ => (1 : ℂ) := by
    funext i
    dsimp [Φ]
    rw [cplxMap_id, LinearMap.id_apply, (orthonormal_iff_ite.mp he_orth) i i]
    simp
  have hΦ_comp : ∀ A ∈ K, ∀ B ∈ K, Φ (A.comp B) = fun i => Φ A i * Φ B i := by
    intro A hA B hB
    funext i
    change inner ℂ (e i) (cplxMap (A.comp B) (e i)) =
      inner ℂ (e i) (cplxMap A (e i)) * inner ℂ (e i) (cplxMap B (e i))
    rw [cplxMap_comp, LinearMap.comp_apply]
    conv_lhs =>
      rw [(he_eig i B hB).1, map_smul, (he_eig i A hA).1, smul_smul, inner_smul_right,
        (orthonormal_iff_ite.mp he_orth) i i]
    simp [mul_comm]
  have hΦ_adj : ∀ A ∈ K, Φ (ContinuousLinearMap.adjoint A) = fun i => (Φ A i)⁻¹ := by
    intro A hA
    funext i
    have hmul := congrFun (hΦ_comp A hA _ (hK_adj A hA)) i
    rw [orthSet_comp_adjoint_self (hK_orth hA), hΦ_id] at hmul
    exact eq_inv_of_mul_eq_one_right hmul.symm
  have hΦ_inj : Set.InjOn Φ K := by
    intro A hA B hB hEq
    apply cplxMap_injective
    apply LinearMap.ext
    intro z
    have hz : z ∈ Submodule.span ℂ (Set.range e) := by rw [he_span]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i, rfl⟩
      rw [(he_eig i A hA).1, (he_eig i B hB).1]
      have hi := congrFun hEq i
      dsimp [Φ] at hi
      rw [hi]
    · simp
    · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
    · intro c x _ hx; rw [map_smul, map_smul, hx]
  -- L = Φ '' K is a compact (= closed) subgroup of (S¹)ⁿ
  let L : Set (Fin n → ℂ) := Φ '' K
  have hL_compact : IsCompact L := hK_compact.image hΦ_cont
  have hL_closed : IsClosed L := hL_compact.isClosed
  have hL_unit : ∀ z ∈ L, ∀ i : Fin n, ‖z i‖ = 1 := by
    rintro _ ⟨A, hA, rfl⟩ i; exact (he_eig i A hA).2
  have hL_one : (fun _ : Fin n => (1 : ℂ)) ∈ L := ⟨ContinuousLinearMap.id ℝ (Euc n), hK_id, hΦ_id⟩
  have hL_mul : ∀ z ∈ L, ∀ w ∈ L, (fun i => z i * w i) ∈ L := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨A.comp B, hK_comp A hA B hB, hΦ_comp A hA B hB⟩
  have hL_inv : ∀ z ∈ L, (fun i => (z i)⁻¹) ∈ L := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨ContinuousLinearMap.adjoint A, hK_adj A hA, hΦ_adj A hA⟩
  obtain ⟨L0, hL0_sub, hL0_one, hL0_mul, hL0_inv, hL0_conn, ⟨U, hU_open, hU_iff⟩, hL0_closed⟩ :=
    torus_closed_subgroup_open_connected hL_closed hL_unit hL_one hL_mul hL_inv
  -- Pull L0 back to H0 = {A ∈ K | Φ A ∈ L0}
  let H0 : Set (Euc n →L[ℝ] Euc n) := K ∩ Φ ⁻¹' L0
  have hH0_sub_K : H0 ⊆ K := Set.inter_subset_left
  have hH0_id : ContinuousLinearMap.id ℝ (Euc n) ∈ H0 := ⟨hK_id, by rw [Set.mem_preimage, hΦ_id]; exact hL0_one⟩
  have hH0_closed : IsClosed H0 := hK_closed.inter (hL0_closed.preimage hΦ_cont)
  have hH0_compact : IsCompact H0 := IsCompact.of_isClosed_subset hK_compact hH0_closed hH0_sub_K
  have hH0_open_K : H0 = K ∩ Φ ⁻¹' U := by
    ext A
    constructor
    · rintro ⟨hAK, hAL0⟩
      exact ⟨hAK, (hU_iff (Φ A) ⟨A, hAK, rfl⟩).mpr hAL0⟩
    · rintro ⟨hAK, hAU⟩
      exact ⟨hAK, (hU_iff (Φ A) ⟨A, hAK, rfl⟩).mp hAU⟩
  have hH0_comp : ∀ A ∈ H0, ∀ B ∈ H0, A.comp B ∈ H0 := fun A hA B hB =>
    ⟨hK_comp A hA.1 B hB.1, by rw [Set.mem_preimage, hΦ_comp A hA.1 B hB.1]; exact hL0_mul _ hA.2 _ hB.2⟩
  have hH0_adj : ∀ A ∈ H0, ContinuousLinearMap.adjoint A ∈ H0 := fun A hA =>
    ⟨hK_adj A hA.1, by rw [Set.mem_preimage, hΦ_adj A hA.1]; exact hL0_inv _ hA.2⟩
  have hΦ_H0_eq : Φ '' H0 = L0 := by
    ext z
    constructor
    · rintro ⟨A, hA, rfl⟩; exact hA.2
    · intro hz
      rcases hL0_sub hz with ⟨A, hAK, rfl⟩
      exact ⟨A, ⟨hAK, hz⟩, rfl⟩
  -- H0 is connected (continuous injective image of compact H0 is connected L0)
  have hH0_conn : IsConnected H0 := by
    refine ⟨⟨ContinuousLinearMap.id ℝ (Euc n), hH0_id⟩, ?_⟩
    intro U1 U2 hU1 hU2 hcov hne1 hne2
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hH1_eq : H0 ∩ U1 = H0 ∩ U2ᶜ := by
      ext A
      constructor
      · intro hA
        refine ⟨hA.1, fun hA2 => ?_⟩
        have : A ∈ H0 ∩ (U1 ∩ U2) := ⟨hA.1, hA.2, hA2⟩
        rw [hdisj] at this; exact this
      · rintro ⟨hA, hnot2⟩
        refine ⟨hA, (hcov hA).resolve_right hnot2⟩
    have hH2_eq : H0 ∩ U2 = H0 ∩ U1ᶜ := by
      ext A
      constructor
      · intro hA
        refine ⟨hA.1, fun hA1 => ?_⟩
        have : A ∈ H0 ∩ (U1 ∩ U2) := ⟨hA.1, hA1, hA.2⟩
        rw [hdisj] at this; exact this
      · rintro ⟨hA, hnot1⟩
        refine ⟨hA, (hcov hA).resolve_left hnot1⟩
    have hC1_closed : IsClosed (Φ '' (H0 ∩ U1)) := by
      rw [hH1_eq]
      exact ((IsCompact.of_isClosed_subset hH0_compact (hH0_closed.inter hU2.isClosed_compl)
        Set.inter_subset_left).image hΦ_cont).isClosed
    have hC2_closed : IsClosed (Φ '' (H0 ∩ U2)) := by
      rw [hH2_eq]
      exact ((IsCompact.of_isClosed_subset hH0_compact (hH0_closed.inter hU1.isClosed_compl)
        Set.inter_subset_left).image hΦ_cont).isClosed
    have hC_disj : Disjoint (Φ '' (H0 ∩ U1)) (Φ '' (H0 ∩ U2)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨A, ⟨hA0, hA1⟩, rfl⟩ ⟨B, ⟨hB0, hB2⟩, hEq⟩
      have hAB : A = B := hΦ_inj (hH0_sub_K hA0) (hH0_sub_K hB0) hEq.symm
      subst hAB
      have : A ∈ H0 ∩ (U1 ∩ U2) := ⟨hA0, hA1, hB2⟩
      rw [hdisj] at this; exact this
    have hL0_sub_union : L0 ⊆ (Φ '' (H0 ∩ U2))ᶜ ∪ (Φ '' (H0 ∩ U1))ᶜ := by
      intro z hz
      by_cases h1 : z ∈ Φ '' (H0 ∩ U1)
      · exact Or.inl (Set.disjoint_left.mp hC_disj h1)
      · exact Or.inr h1
    have hL0_ne1 : (L0 ∩ (Φ '' (H0 ∩ U2))ᶜ).Nonempty := by
      rcases hne1 with ⟨A, hA0, hA1⟩
      exact ⟨Φ A, by rw [← hΦ_H0_eq]; exact ⟨A, hA0, rfl⟩,
        Set.disjoint_left.mp hC_disj ⟨A, ⟨hA0, hA1⟩, rfl⟩⟩
    have hL0_ne2 : (L0 ∩ (Φ '' (H0 ∩ U1))ᶜ).Nonempty := by
      rcases hne2 with ⟨A, hA0, hA2⟩
      exact ⟨Φ A, by rw [← hΦ_H0_eq]; exact ⟨A, hA0, rfl⟩,
        Set.disjoint_right.mp hC_disj ⟨A, ⟨hA0, hA2⟩, rfl⟩⟩
    obtain ⟨z, hzL0, hz1, hz2⟩ :=
      hL0_conn.2 (Φ '' (H0 ∩ U2))ᶜ (Φ '' (H0 ∩ U1))ᶜ hC2_closed.isOpen_compl hC1_closed.isOpen_compl
        hL0_sub_union hL0_ne1 hL0_ne2
    rw [← hΦ_H0_eq] at hzL0
    rcases hzL0 with ⟨A, hA0, rfl⟩
    rcases hcov hA0 with hA1 | hA2
    · exact hz2 ⟨A, ⟨hA0, hA1⟩, rfl⟩
    · exact hz1 ⟨A, ⟨hA0, hA2⟩, rfl⟩
  -- H0 = connectedComponentIn K id, hence Γ-conjugation-invariant!
  have hH0_conj : ∀ (δ : Γ) (A : Euc n →L[ℝ] Euc n), A ∈ H0 →
      (orthCLM (linearPart δ.1)).comp (A.comp (orthCLM (linearPart δ.1)⁻¹)) ∈ H0 := by
    intro δ A hA
    let f : (Euc n →L[ℝ] Euc n) → (Euc n →L[ℝ] Euc n) :=
      fun X => (orthCLM (linearPart δ.1)).comp (X.comp (orthCLM (linearPart δ.1)⁻¹))
    have hcont : Continuous f :=
      (ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n) _).continuous.comp
        (((ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n)).flip _).continuous)
    have hf_conn : IsConnected (f '' H0) := hH0_conn.image f hcont.continuousOn
    have hf_sub_K : f '' H0 ⊆ K := by
      rintro _ ⟨X, hX, rfl⟩; exact hK_conj δ X (hH0_sub_K hX)
    have hf_id : ContinuousLinearMap.id ℝ (Euc n) ∈ f '' H0 := by
      refine ⟨ContinuousLinearMap.id ℝ (Euc n), hH0_id, ?_⟩
      apply ContinuousLinearMap.ext; intro x
      change linearPart δ.1 ((linearPart δ.1)⁻¹ x) = x
      exact orth_apply_inv _ x
    -- f '' H0 is a connected subset of K containing id, and H0 is clopen in K, so f '' H0 ⊆ H0!
    by_contra hnot
    have h1 : f '' H0 ⊆ Φ ⁻¹' U ∪ H0ᶜ := by
      intro X hX
      by_cases hXH : X ∈ H0
      · left; exact (hH0_open_K ▸ hXH).2
      · right; exact hXH
    have hne1 : (f '' H0 ∩ Φ ⁻¹' U).Nonempty :=
      ⟨ContinuousLinearMap.id ℝ (Euc n), hf_id, (hH0_open_K ▸ hH0_id).2⟩
    have hne2 : (f '' H0 ∩ H0ᶜ).Nonempty := ⟨f A, ⟨A, hA, rfl⟩, hnot⟩
    obtain ⟨X, hXf, hXU, hXnot⟩ :=
      hf_conn.2 (Φ ⁻¹' U) H0ᶜ (hU_open.preimage hΦ_cont) hH0_closed.isOpen_compl h1 hne1 hne2
    exact hXnot (hH0_open_K.symm ▸ ⟨hf_sub_K hXf, hXU⟩)
  -- Define Γ₀ = {g : Γ | g ∈ Γε ∧ orthCLM (linearPart g.1) ∈ H0}
  let Γ0 : Subgroup Γ :=
    { carrier := {g : Γ | g ∈ Γε ∧ orthCLM (linearPart g.1) ∈ H0}
      one_mem' := ⟨Γε.one_mem, by simpa [orthCLM_one] using hH0_id⟩
      mul_mem' := fun {a b} ha hb =>
        ⟨Γε.mul_mem ha.1 hb.1, by
          show orthCLM (linearPart (a * b).1) ∈ H0
          simp only [Subgroup.coe_mul, map_mul, orthCLM_mul]
          exact hH0_comp _ ha.2 _ hb.2⟩
      inv_mem' := fun {a} ha =>
        ⟨Γε.inv_mem ha.1, by
          show orthCLM (linearPart a⁻¹.1) ∈ H0
          simp only [Subgroup.coe_inv, map_inv, ← orthCLM_adjoint_eq_inv]
          exact hH0_adj _ ha.2⟩ }
  have hΓ0_norm : Γ0.Normal := by
    constructor
    intro g hg δ
    refine ⟨hΓε_norm.conj_mem g hg.1 δ, ?_⟩
    show orthCLM (linearPart (δ * g * δ⁻¹).1) ∈ H0
    have heq : orthCLM (linearPart (δ * g * δ⁻¹).1) =
        (orthCLM (linearPart δ.1)).comp ((orthCLM (linearPart g.1)).comp (orthCLM (linearPart δ.1)⁻¹)) := by
      apply ContinuousLinearMap.ext
      intro x
      change linearPart (δ.1 * g.1 * δ.1⁻¹) x =
        linearPart δ.1 (linearPart g.1 ((linearPart δ.1)⁻¹ x))
      rw [map_mul, map_mul, map_inv]
      rfl
    rw [heq]
    exact hH0_conj δ _ hg.2
  -- Finite index of Γ0 in Γ: first show [Γε : Γ0 ⊓ Γε] < ∞ by covering compact K with open cosets of H0!
  have hΓ0_fin : Γ0.FiniteIndex := by
    let openCoset (A : Euc n →L[ℝ] Euc n) : Set (Euc n →L[ℝ] Euc n) :=
      (fun X : Euc n →L[ℝ] Euc n => (ContinuousLinearMap.adjoint A).comp X) ⁻¹' (Φ ⁻¹' U)
    have hcos_open : ∀ A : Euc n →L[ℝ] Euc n, IsOpen (openCoset A) := fun A =>
      (hU_open.preimage hΦ_cont).preimage
        ((ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n) (ContinuousLinearMap.adjoint A)).continuous)
    have hcov : K ⊆ ⋃ A ∈ K, openCoset A := by
      intro A hA
      refine Set.mem_biUnion hA ?_
      change Φ ((ContinuousLinearMap.adjoint A).comp A) ∈ U
      rw [orthSet_adjoint_comp_self (hK_orth hA)]
      exact (hH0_open_K ▸ hH0_id).2
    obtain ⟨s, hsK, hs_fin, hs_cov⟩ := hK_compact.elim_finite_subcover_image (fun A _ => hcos_open A) hcov
    have : Finite s := hs_fin.to_subtype
    let Γ0' : Subgroup Γε := Γ0.comap Γε.subtype
    have hpick' : ∀ q : Γε ⧸ Γ0', ∃ A : s, orthCLM (linearPart (Quotient.out q).1.1) ∈ openCoset A.1 := by
      intro q
      have hmemK : orthCLM (linearPart (Quotient.out q).1.1) ∈ K :=
        subset_closure ⟨Quotient.out q, Set.mem_univ _, rfl⟩
      have hmem := hs_cov hmemK
      rw [Set.mem_iUnion₂] at hmem
      rcases hmem with ⟨A, hAs, hAopen⟩
      exact ⟨⟨A, hAs⟩, hAopen⟩
    choose f hf using hpick'
    have hinj' : Function.Injective f := by
      intro q₁ q₂ hEq
      set g₁ : Γε := Quotient.out q₁
      set g₂ : Γε := Quotient.out q₂
      have h1 := hf q₁
      have h2 := hf q₂
      rw [hEq] at h1
      set A := (f q₂).1
      have hAK : A ∈ K := hsK (f q₂).2
      have hA_g1 : (ContinuousLinearMap.adjoint A).comp (orthCLM (linearPart g₁.1.1)) ∈ H0 := by
        rw [hH0_open_K]
        exact ⟨hK_comp _ (hK_adj A hAK) _ (subset_closure ⟨g₁, Set.mem_univ _, rfl⟩), h1⟩
      have hA_g2 : (ContinuousLinearMap.adjoint A).comp (orthCLM (linearPart g₂.1.1)) ∈ H0 := by
        rw [hH0_open_K]
        exact ⟨hK_comp _ (hK_adj A hAK) _ (subset_closure ⟨g₂, Set.mem_univ _, rfl⟩), h2⟩
      have hdiff : orthCLM (linearPart (g₁⁻¹ * g₂).1.1) ∈ H0 := by
        have hcomp_eq : orthCLM (linearPart (g₁⁻¹ * g₂).1.1) =
            (ContinuousLinearMap.adjoint ((ContinuousLinearMap.adjoint A).comp (orthCLM (linearPart g₁.1.1)))).comp
              ((ContinuousLinearMap.adjoint A).comp (orthCLM (linearPart g₂.1.1))) := by
          rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
            orthCLM_adjoint_eq_inv]
          have hAA : A.comp (ContinuousLinearMap.adjoint A) = ContinuousLinearMap.id ℝ (Euc n) :=
            orthSet_comp_adjoint_self (hK_orth hAK)
          calc orthCLM (linearPart (g₁⁻¹ * g₂).1.1)
              = (orthCLM (linearPart g₁.1.1)⁻¹).comp (orthCLM (linearPart g₂.1.1)) := by
                  simp [map_mul, map_inv, orthCLM_mul]
            _ = (orthCLM (linearPart g₁.1.1)⁻¹).comp
                  ((ContinuousLinearMap.id ℝ (Euc n)).comp (orthCLM (linearPart g₂.1.1))) := by
                  simp
            _ = (orthCLM (linearPart g₁.1.1)⁻¹).comp
                  ((A.comp (ContinuousLinearMap.adjoint A)).comp (orthCLM (linearPart g₂.1.1))) := by
                  rw [hAA]
            _ = ((orthCLM (linearPart g₁.1.1)⁻¹).comp A).comp
                  ((ContinuousLinearMap.adjoint A).comp (orthCLM (linearPart g₂.1.1))) := by
                  simp [ContinuousLinearMap.comp_assoc]
        rw [hcomp_eq]
        exact hH0_comp _ (hH0_adj _ hA_g1) _ hA_g2
      have hmem_sub : g₁⁻¹ * g₂ ∈ Γ0' := ⟨(g₁⁻¹ * g₂).2, hdiff⟩
      have hrel : QuotientGroup.mk (s := Γ0') g₁ = QuotientGroup.mk (s := Γ0') g₂ := by
        rw [QuotientGroup.eq]; exact hmem_sub
      have ho1 : QuotientGroup.mk (s := Γ0') g₁ = q₁ := Quotient.out_eq q₁
      have ho2 : QuotientGroup.mk (s := Γ0') g₂ = q₂ := Quotient.out_eq q₂
      rw [← ho1, ← ho2, hrel]
    have : Finite (Γε ⧸ Γ0') := Finite.of_injective f hinj'
    have hΓ0'_fin : Γ0'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hle : Γ0 ≤ Γε := fun _ hg => hg.1
    have hindex_eq : Γ0.index = Γ0'.index * Γε.index := by
      have hrel := Subgroup.relIndex_mul_index hle
      have hrel_eq : Γ0.relIndex Γε = Γ0'.index := rfl
      rw [hrel_eq] at hrel
      exact hrel.symm
    exact ⟨by rw [hindex_eq]; exact mul_ne_zero hΓ0'_fin.index_ne_zero hΓε_fin.index_ne_zero⟩
  -- Verify closure (linearPart '' Γ0) = H0
  have hclos : closure ((fun g : Γ0 => orthCLM (linearPart g.1.1)) '' Set.univ) = H0 := by
    apply subset_antisymm
    · refine closure_minimal ?_ hH0_closed
      rintro _ ⟨g, _, rfl⟩
      exact g.2.2
    · intro A hA
      rw [mem_closure_iff]
      intro V hV_open hAV
      have hVU_open : IsOpen (V ∩ Φ ⁻¹' U) := hV_open.inter (hU_open.preimage hΦ_cont)
      have hA_VU : A ∈ V ∩ Φ ⁻¹' U := ⟨hAV, (hH0_open_K ▸ hA).2⟩
      have hAK : A ∈ closure S := hH0_sub_K hA
      obtain ⟨B, hB_VU, hBS⟩ := (mem_closure_iff.mp hAK) (V ∩ Φ ⁻¹' U) hVU_open hA_VU
      rcases hBS with ⟨g, _, rfl⟩
      have hg_H0 : orthCLM (linearPart g.1.1) ∈ H0 := by
        rw [hH0_open_K]
        exact ⟨subset_closure ⟨g, Set.mem_univ _, rfl⟩, hB_VU.2⟩
      exact ⟨orthCLM (linearPart g.1.1), hB_VU.1, ⟨⟨g.1, ⟨g.2, hg_H0⟩⟩, Set.mem_univ _, rfl⟩⟩
  refine ⟨Γ0, H0, hΓ0_norm, hΓ0_fin, hH0_conn, ?_, fun g hg => hg.2, hclos⟩
  intro A hA B hB
  exact hK_comm A (hH0_sub_K hA) B (hH0_sub_K hB)

end LebedevaOrbifolds.Proofs
