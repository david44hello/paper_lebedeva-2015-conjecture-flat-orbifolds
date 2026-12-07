module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-!
# Core Euclidean Isometry and Crystallographic Group Definitions

This module defines Euclidean space `Euc n`, its isometry group `EucIsom n`,
the linear-part homomorphism `linearPart` (via Mazur--Ulam), discrete
(properly discontinuous) subgroups, cocompact crystallographic groups,
maximal finite subgroup conjugacy classes `MaxFiniteClasses Γ`,
the unweighted count `M Γ`, the 0-dimensional count `N Γ`, the
positive-dimensional count `Mpos Γ`, the dimension-weighted sum `W Γ`,
`ℚ`-irreducibility, rational commutant dimension, and the weighted/unweighted
induction hypotheses `IHW` and `IHM`.
-/

namespace LebedevaOrbifolds

/-- Standard `n`-dimensional Euclidean space `ℝ^n`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Group of Euclidean isometries `Isom(E^n)`. -/
abbrev EucIsom (n : ℕ) := Euc n ≃ᵢ Euc n

/-- Orthogonal group `O(n)` of linear isometries of `E^n`. -/
abbrev Orth (n : ℕ) := Euc n ≃ₗᵢ[ℝ] Euc n

/-- Pure translation `x ↦ x + v` as an element of `EucIsom n`. -/
noncomputable def transIsom {n : ℕ} (v : Euc n) : EucIsom n :=
  IsometryEquiv.addRight v

@[simp]
theorem transIsom_apply {n : ℕ} (v x : Euc n) : transIsom v x = x + v :=
  rfl

@[simp]
theorem transIsom_zero {n : ℕ} : transIsom (0 : Euc n) = 1 := by
  ext x
  simp [transIsom]

theorem transIsom_add {n : ℕ} (u v : Euc n) :
    transIsom (u + v) = transIsom u * transIsom v := by
  ext x
  simp [transIsom, IsometryEquiv.mul_apply, add_assoc, add_comm]

theorem transIsom_neg {n : ℕ} (v : Euc n) :
    transIsom (-v) = (transIsom v)⁻¹ := by
  ext x
  simp [transIsom]
  rfl

/-- Linear-part homomorphism `ρ : Isom(E^n) → O(n)` via Mazur--Ulam. -/
noncomputable def linearPart {n : ℕ} : EucIsom n →* Orth n where
  toFun f := f.toRealLinearIsometryEquiv
  map_one' := by
    ext x
    simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  map_mul' f g := by
    apply LinearIsometryEquiv.ext
    intro x
    change (f * g).toRealLinearIsometryEquiv x =
      f.toRealLinearIsometryEquiv (g.toRealLinearIsometryEquiv x)
    simp only [IsometryEquiv.toRealLinearIsometryEquiv_apply, IsometryEquiv.mul_apply]
    have hf : ∀ y : Euc n, f y = f.toRealLinearIsometryEquiv y + f 0 := fun y => by
      simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
    rw [hf (g x), hf (g 0), hf (g x - g 0)]
    simp [map_sub]

theorem isom_apply_eq {n : ℕ} (f : EucIsom n) (x : Euc n) :
    f x = linearPart f x + f 0 := by
  simp [linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply]

@[simp]
theorem linearPart_transIsom {n : ℕ} (v : Euc n) :
    linearPart (transIsom v) = 1 := by
  ext x
  simp [linearPart, transIsom, IsometryEquiv.toRealLinearIsometryEquiv_apply]

/-- Discrete (equivalently, properly discontinuous) subgroup of `Isom(E^n)`. -/
def IsDiscreteIsomGroup {n : ℕ} (Γ : Subgroup (EucIsom n)) : Prop :=
  ∀ R : ℝ, Set.Finite {γ : Γ | ‖γ.1 0‖ ≤ R}

/-- Translation subgroup `L(Γ) = {v ∈ ℝ^n | transIsom v ∈ Γ}`. -/
def transLattice {n : ℕ} (Γ : Subgroup (EucIsom n)) : AddSubgroup (Euc n) where
  carrier := {v : Euc n | transIsom v ∈ Γ}
  zero_mem' := by
    show transIsom (0 : Euc n) ∈ Γ
    rw [transIsom_zero]
    exact Γ.one_mem
  add_mem' {u v} hu hv := by
    show transIsom (u + v) ∈ Γ
    rw [transIsom_add]
    exact Γ.mul_mem hu hv
  neg_mem' {v} hv := by
    show transIsom (-v) ∈ Γ
    rw [transIsom_neg]
    exact Γ.inv_mem hv

/-- Point group `G(Γ) = ρ(Γ) ≤ O(n)`. -/
noncomputable def pointGroup {n : ℕ} (Γ : Subgroup (EucIsom n)) : Subgroup (Orth n) :=
  Subgroup.map linearPart Γ

/-- Cocompact crystallographic subgroup of `Isom(E^n)`:
discrete, full-rank translation lattice, and finite point group. -/
def IsCocompactCryst {n : ℕ} (Γ : Subgroup (EucIsom n)) : Prop :=
  IsDiscreteIsomGroup Γ ∧
  Submodule.span ℝ (transLattice Γ : Set (Euc n)) = ⊤ ∧
  (pointGroup Γ : Set (Orth n)).Finite

/-- Fixed-point set `Fix_{E^n}(F)` of a subgroup `F ≤ Γ`. -/
def fixSet {n : ℕ} {Γ : Subgroup (EucIsom n)} (F : Subgroup Γ) : Set (Euc n) :=
  {x : Euc n | ∀ g ∈ F, g.1 x = x}

/-- Direction subspace of `Fix_{E^n}(F)`: the common `1`-eigenspace of `ρ(F)`. -/
noncomputable def fixDir {n : ℕ} {Γ : Subgroup (EucIsom n)} (F : Subgroup Γ) :
    Submodule ℝ (Euc n) where
  carrier := {v : Euc n | ∀ g ∈ F, linearPart g.1 v = v}
  zero_mem' g _ := map_zero _
  add_mem' {u v} hu hv g hg := by
    show linearPart g.1 (u + v) = u + v
    rw [map_add, hu g hg, hv g hg]
  smul_mem' c {v} hv g hg := by
    show linearPart g.1 (c • v) = c • v
    rw [map_smul, hv g hg]

/-- Dimension `d_F := dim_ℝ Fix_{E^n}(F)` of the fixed flat of a subgroup `F ≤ Γ`. -/
noncomputable def fixDim {n : ℕ} {Γ : Subgroup (EucIsom n)} (F : Subgroup Γ) : ℕ :=
  Module.finrank ℝ (fixDir F)

/-- A finite subgroup `F ≤ Γ` is maximal finite if no strictly larger finite subgroup of `Γ` contains it. -/
def IsMaximalFinite {n : ℕ} (Γ : Subgroup (EucIsom n)) (F : Subgroup Γ) : Prop :=
  (F : Set Γ).Finite ∧ ∀ H : Subgroup Γ, (H : Set Γ).Finite → F ≤ H → H = F

/-- `Γ`-conjugacy of subgroups of `Γ`. -/
def IsConjSubgroup {n : ℕ} {Γ : Subgroup (EucIsom n)} (F₁ F₂ : Subgroup Γ) : Prop :=
  ∃ γ : Γ, ∀ x : Γ, x ∈ F₂ ↔ γ⁻¹ * x * γ ∈ F₁

theorem isConjSubgroup_refl {n : ℕ} {Γ : Subgroup (EucIsom n)} (F : Subgroup Γ) :
    IsConjSubgroup F F :=
  ⟨1, fun x => by simp⟩

theorem isConjSubgroup_symm {n : ℕ} {Γ : Subgroup (EucIsom n)} {F₁ F₂ : Subgroup Γ}
    (h : IsConjSubgroup F₁ F₂) : IsConjSubgroup F₂ F₁ := by
  rcases h with ⟨γ, hγ⟩
  refine ⟨γ⁻¹, fun x => ?_⟩
  simpa [mul_assoc] using (hγ (γ * x * γ⁻¹)).symm

theorem isConjSubgroup_trans {n : ℕ} {Γ : Subgroup (EucIsom n)} {F₁ F₂ F₃ : Subgroup Γ}
    (h₁₂ : IsConjSubgroup F₁ F₂) (h₂₃ : IsConjSubgroup F₂ F₃) : IsConjSubgroup F₁ F₃ := by
  rcases h₁₂ with ⟨γ₁, hγ₁⟩
  rcases h₂₃ with ⟨γ₂, hγ₂⟩
  refine ⟨γ₂ * γ₁, fun x => ?_⟩
  rw [hγ₂ x, hγ₁]
  simp [mul_assoc]

/-- Setoid of `Γ`-conjugacy on maximal finite subgroups of `Γ`. -/
def conjSetoid {n : ℕ} (Γ : Subgroup (EucIsom n)) :
    Setoid {F : Subgroup Γ // IsMaximalFinite Γ F} where
  r F₁ F₂ := IsConjSubgroup F₁.1 F₂.1
  iseqv := ⟨fun F => isConjSubgroup_refl F.1, fun h => isConjSubgroup_symm h,
    fun h₁ h₂ => isConjSubgroup_trans h₁ h₂⟩

/-- Set `ℳ(Γ)` of `Γ`-conjugacy classes of maximal finite subgroups of `Γ`. -/
def MaxFiniteClasses {n : ℕ} (Γ : Subgroup (EucIsom n)) : Type :=
  Quotient (conjSetoid Γ)

theorem fixDim_eq_of_isConjSubgroup {n : ℕ} {Γ : Subgroup (EucIsom n)}
    {F₁ F₂ : Subgroup Γ} (h : IsConjSubgroup F₁ F₂) : fixDim F₁ = fixDim F₂ := by
  rcases h with ⟨γ, hγ⟩
  let e : fixDir F₁ ≃ₗ[ℝ] fixDir F₂ :=
    { toFun := fun v =>
        ⟨linearPart γ.1 v.1, fun g hg => by
          have hg' : γ⁻¹ * g * γ ∈ F₁ := (hγ g).mp hg
          have hv := v.2 (γ⁻¹ * g * γ) hg'
          have hmul : linearPart (γ⁻¹ * g * γ).1 =
              (linearPart γ.1)⁻¹ * linearPart g.1 * linearPart γ.1 := by
            simp [map_mul, map_inv]
          rw [hmul] at hv
          have := congrArg (fun w => linearPart γ.1 w) hv
          simpa using this⟩
      invFun := fun v =>
        ⟨(linearPart γ.1)⁻¹ v.1, fun g hg => by
          have hg' : γ * g * γ⁻¹ ∈ F₂ := (hγ (γ * g * γ⁻¹)).mpr (by simpa [mul_assoc] using hg)
          have hv := v.2 (γ * g * γ⁻¹) hg'
          have hmul : linearPart (γ * g * γ⁻¹).1 =
              linearPart γ.1 * linearPart g.1 * (linearPart γ.1)⁻¹ := by
            simp [map_mul, map_inv]
          rw [hmul] at hv
          have := congrArg (fun w => (linearPart γ.1)⁻¹ w) hv
          simpa using this⟩
      map_add' := fun u v => by ext; simp [map_add]
      map_smul' := fun c v => by ext; simp [map_smul]
      left_inv := fun v => by ext; simp
      right_inv := fun v => by ext; simp }
  exact e.finrank_eq

/-- Well-defined fixed-flat dimension `d_F` on a conjugacy class `[F] ∈ ℳ(Γ)`. -/
noncomputable def classDim {n : ℕ} {Γ : Subgroup (EucIsom n)} : MaxFiniteClasses Γ → ℕ :=
  Quotient.lift (fun F => fixDim F.1) (fun _ _ h => fixDim_eq_of_isConjSubgroup h)

/-- Unweighted count `M(Γ) := |ℳ(Γ)|`. -/
noncomputable def M {n : ℕ} (Γ : Subgroup (EucIsom n)) : ℕ :=
  Nat.card (MaxFiniteClasses Γ)

/-- Zero-dimensional count `N(Γ) := |{[F] ∈ ℳ(Γ) | d_F = 0}|`. -/
noncomputable def N {n : ℕ} (Γ : Subgroup (EucIsom n)) : ℕ :=
  Nat.card {c : MaxFiniteClasses Γ // classDim c = 0}

/-- Positive-dimensional count `M_+(Γ) := |{[F] ∈ ℳ(Γ) | d_F > 0}|`. -/
noncomputable def Mpos {n : ℕ} (Γ : Subgroup (EucIsom n)) : ℕ :=
  Nat.card {c : MaxFiniteClasses Γ // 0 < classDim c}

/-- Dimension-weighted maximal-subgroup sum `W(Γ) := ∑_{[F] ∈ ℳ(Γ)} 2^{d_F}`. -/
noncomputable def W {n : ℕ} (Γ : Subgroup (EucIsom n)) : ℕ :=
  ∑ᶠ c : MaxFiniteClasses Γ, (2 : ℕ) ^ classDim c

/-- Torsion-freeness of `Γ`. -/
def IsTorsionFree {n : ℕ} (Γ : Subgroup (EucIsom n)) : Prop :=
  ∀ γ : Γ, IsOfFinOrder γ → γ = 1

/-- Rational span `L ⊗_ℤ ℚ` realized canonically inside `Euc n`. -/
noncomputable def rationalSpace {n : ℕ} (Γ : Subgroup (EucIsom n)) : Submodule ℚ (Euc n) :=
  Submodule.span ℚ (transLattice Γ : Set (Euc n))

/-- A rational subspace `U ⊆ L ⊗ ℚ` preserved by the point group `G(Γ)`. -/
def IsGInvariantQSubspace {n : ℕ} (Γ : Subgroup (EucIsom n)) (U : Submodule ℚ (Euc n)) : Prop :=
  U ≤ rationalSpace Γ ∧ ∀ g ∈ pointGroup Γ, ∀ v ∈ U, g v ∈ U

/-- `ℚ`-irreducibility of the point group action on `L ⊗ ℚ`. -/
def IsQIrreducible {n : ℕ} (Γ : Subgroup (EucIsom n)) : Prop :=
  rationalSpace Γ ≠ ⊥ ∧
  ∀ U : Submodule ℚ (Euc n), IsGInvariantQSubspace Γ U → U = ⊥ ∨ U = rationalSpace Γ

/-- Rational commutant algebra `End_{ℚ[G]}(L ⊗_ℤ ℚ)`. -/
noncomputable def commutantAlgebra {n : ℕ} (Γ : Subgroup (EucIsom n)) :
    Subalgebra ℚ (Module.End ℚ (rationalSpace Γ)) where
  carrier := {φ | ∀ g ∈ pointGroup Γ, ∀ v : rationalSpace Γ,
    ∀ hv : g v.1 ∈ rationalSpace Γ, (φ ⟨g v.1, hv⟩ : Euc n) = g (φ v : Euc n)}
  mul_mem' {φ ψ} hφ hψ g hg v hv := by
    show (φ (ψ ⟨g v.1, hv⟩) : Euc n) = g (φ (ψ v) : Euc n)
    have hψv : g (ψ v : Euc n) ∈ rationalSpace Γ := by
      rw [← hψ g hg v hv]
      exact (ψ ⟨g v.1, hv⟩).2
    have hsub : ψ ⟨g v.1, hv⟩ = ⟨g (ψ v : Euc n), hψv⟩ := Subtype.ext (hψ g hg v hv)
    rw [hsub]
    exact hφ g hg (ψ v) hψv
  one_mem' _ _ _ _ := rfl
  add_mem' {φ ψ} hφ hψ g hg v hv := by
    show (φ ⟨g v.1, hv⟩ : Euc n) + (ψ ⟨g v.1, hv⟩ : Euc n) =
      g ((φ v : Euc n) + (ψ v : Euc n))
    rw [hφ g hg v hv, hψ g hg v hv, map_add]
  zero_mem' _ _ _ _ := by
    show (0 : Euc n) = _
    simp
  algebraMap_mem' q g hg v hv := by
    show q • g v.1 = g (q • v.1)
    rw [← Rat.cast_smul_eq_qsmul ℝ q (g v.1), ← Rat.cast_smul_eq_qsmul ℝ q v.1, map_smul]

/-- Rational commutant dimension `e := dim_ℚ End_{ℚ[G]}(L ⊗_ℤ ℚ)`. -/
noncomputable def commutantDim {n : ℕ} (Γ : Subgroup (EucIsom n)) : ℕ :=
  Module.finrank ℚ (commutantAlgebra Γ)

/-- Smaller-dimensional weighted induction hypothesis `IH_W(< n)`. -/
def IHW (n : ℕ) : Prop :=
  ∀ d : ℕ, d < n → ∀ Γ : Subgroup (EucIsom d), IsCocompactCryst Γ →
    Finite (MaxFiniteClasses Γ) ∧ W Γ ≤ 2 ^ d

/-- Smaller-dimensional unweighted induction hypothesis `IH_M(< n)`. -/
def IHM (n : ℕ) : Prop :=
  ∀ d : ℕ, d < n → ∀ Γ : Subgroup (EucIsom d), IsCocompactCryst Γ →
    Finite (MaxFiniteClasses Γ) ∧ M Γ ≤ 2 ^ d

end LebedevaOrbifolds
