-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

/-!
# Palomar Registry Challenge — Counting Singularities of Flat Orbifolds

Self-contained, Mathlib-only challenge for nine headline 100%-unconditional
theorems on Euclidean discrete isometric and cocompact crystallographic groups.
-/

namespace LebedevaOrbifoldsRegistry
open MeasureTheory

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev EucIsom (n : ℕ) := Euc n ≃ᵢ Euc n
abbrev Orth (n : ℕ) := Euc n ≃ₗᵢ[ℝ] Euc n

noncomputable def transIsom {n : ℕ} (v : Euc n) : EucIsom n :=
  IsometryEquiv.addRight v

noncomputable def linearPart {n : ℕ} : EucIsom n →* Orth n where
  toFun f := f.toRealLinearIsometryEquiv
  map_one' := by ext x; simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  map_mul' f g := by
    apply LinearIsometryEquiv.ext; intro x
    change (f * g).toRealLinearIsometryEquiv x =
      f.toRealLinearIsometryEquiv (g.toRealLinearIsometryEquiv x)
    simp only [IsometryEquiv.toRealLinearIsometryEquiv_apply, IsometryEquiv.mul_apply]
    have hf : ∀ y : Euc n, f y = f.toRealLinearIsometryEquiv y + f 0 := fun y => by
      simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
    rw [hf (g x), hf (g 0), hf (g x - g 0)]; simp [map_sub]

def IsDiscreteIsomGroup {n : ℕ} (Γ : Subgroup (EucIsom n)) : Prop :=
  ∀ R : ℝ, Set.Finite {γ : Γ | ‖γ.1 0‖ ≤ R}

def transLattice {n : ℕ} (Γ : Subgroup (EucIsom n)) : AddSubgroup (Euc n) where
  carrier := {v : Euc n | transIsom v ∈ Γ}
  zero_mem' := by
    have h : transIsom (0 : Euc n) = 1 := by ext x; simp [transIsom]
    show transIsom (0 : Euc n) ∈ Γ; rw [h]; exact Γ.one_mem
  add_mem' {u v} hu hv := by
    have h : transIsom (u + v) = transIsom u * transIsom v := by
      ext x; simp [transIsom, IsometryEquiv.mul_apply, add_assoc, add_comm]
    show transIsom (u + v) ∈ Γ; rw [h]; exact Γ.mul_mem hu hv
  neg_mem' {v} hv := by
    have h : transIsom (-v) = (transIsom v)⁻¹ := by ext x; simp [transIsom]; rfl
    show transIsom (-v) ∈ Γ; rw [h]; exact Γ.inv_mem hv

noncomputable def pointGroup {n : ℕ} (Γ : Subgroup (EucIsom n)) : Subgroup (Orth n) :=
  Subgroup.map linearPart Γ

def IsCocompactCryst {n : ℕ} (Γ : Subgroup (EucIsom n)) : Prop :=
  IsDiscreteIsomGroup Γ ∧
  Submodule.span ℝ (transLattice Γ : Set (Euc n)) = ⊤ ∧
  (pointGroup Γ : Set (Orth n)).Finite

def fixSet {n : ℕ} {Γ : Subgroup (EucIsom n)} (F : Subgroup Γ) : Set (Euc n) :=
  {x : Euc n | ∀ g ∈ F, g.1 x = x}

noncomputable def fixDir {n : ℕ} {Γ : Subgroup (EucIsom n)} (F : Subgroup Γ) :
    Submodule ℝ (Euc n) where
  carrier := {v : Euc n | ∀ g ∈ F, linearPart g.1 v = v}
  zero_mem' _ _ := map_zero _
  add_mem' {u v} hu hv g hg := by
    show linearPart g.1 (u + v) = u + v; rw [map_add, hu g hg, hv g hg]
  smul_mem' c {v} hv g hg := by
    show linearPart g.1 (c • v) = c • v; rw [map_smul, hv g hg]

noncomputable def fixDim {n : ℕ} {Γ : Subgroup (EucIsom n)} (F : Subgroup Γ) : ℕ :=
  Module.finrank ℝ (fixDir F)

def IsMaximalFinite {n : ℕ} (Γ : Subgroup (EucIsom n)) (F : Subgroup Γ) : Prop :=
  (F : Set Γ).Finite ∧ ∀ H : Subgroup Γ, (H : Set Γ).Finite → F ≤ H → H = F

def IsConjSubgroup {n : ℕ} {Γ : Subgroup (EucIsom n)} (F₁ F₂ : Subgroup Γ) : Prop :=
  ∃ γ : Γ, ∀ x : Γ, x ∈ F₂ ↔ γ⁻¹ * x * γ ∈ F₁

def conjSetoid {n : ℕ} (Γ : Subgroup (EucIsom n)) :
    Setoid {F : Subgroup Γ // IsMaximalFinite Γ F} where
  r F₁ F₂ := IsConjSubgroup F₁.1 F₂.1
  iseqv :=
    ⟨fun _ => ⟨1, fun _ => by simp⟩,
     fun ⟨γ, hγ⟩ => ⟨γ⁻¹, fun x => by simpa [mul_assoc] using (hγ (γ * x * γ⁻¹)).symm⟩,
     fun ⟨γ₁, hγ₁⟩ ⟨γ₂, hγ₂⟩ => ⟨γ₂ * γ₁, fun x => by rw [hγ₂ x, hγ₁]; simp [mul_assoc]⟩⟩

def MaxFiniteClasses {n : ℕ} (Γ : Subgroup (EucIsom n)) : Type :=
  Quotient (conjSetoid Γ)

noncomputable def classDim {n : ℕ} {Γ : Subgroup (EucIsom n)} : MaxFiniteClasses Γ → ℕ :=
  Quotient.lift (fun F => fixDim F.1) fun F₁ F₂ ⟨γ, hγ⟩ => by
    let e : fixDir F₁.1 ≃ₗ[ℝ] fixDir F₂.1 :=
      { toFun := fun v => ⟨linearPart γ.1 v.1, fun g hg => by
          have hv := v.2 (γ⁻¹ * g * γ) ((hγ g).mp hg)
          have hmul : linearPart (γ⁻¹ * g * γ).1 =
              (linearPart γ.1)⁻¹ * linearPart g.1 * linearPart γ.1 := by simp [map_mul, map_inv]
          rw [hmul] at hv; simpa using congrArg (fun w => linearPart γ.1 w) hv⟩
        invFun := fun v => ⟨(linearPart γ.1)⁻¹ v.1, fun g hg => by
          have hv := v.2 (γ * g * γ⁻¹) ((hγ (γ * g * γ⁻¹)).mpr (by simpa [mul_assoc] using hg))
          have hmul : linearPart (γ * g * γ⁻¹).1 =
              linearPart γ.1 * linearPart g.1 * (linearPart γ.1)⁻¹ := by simp [map_mul, map_inv]
          rw [hmul] at hv; simpa using congrArg (fun w => (linearPart γ.1)⁻¹ w) hv⟩
        map_add' := fun _ _ => by ext; simp [map_add]
        map_smul' := fun _ _ => by ext; simp [map_smul]
        left_inv := fun _ => by ext; simp
        right_inv := fun _ => by ext; simp }
    exact e.finrank_eq

noncomputable def M {n : ℕ} (Γ : Subgroup (EucIsom n)) : ℕ := Nat.card (MaxFiniteClasses Γ)
noncomputable def N {n : ℕ} (Γ : Subgroup (EucIsom n)) : ℕ :=
  Nat.card {c : MaxFiniteClasses Γ // classDim c = 0}
noncomputable def W {n : ℕ} (Γ : Subgroup (EucIsom n)) : ℕ :=
  ∑ᶠ c : MaxFiniteClasses Γ, (2 : ℕ) ^ classDim c
noncomputable def rationalSpace {n : ℕ} (Γ : Subgroup (EucIsom n)) : Submodule ℚ (Euc n) :=
  Submodule.span ℚ (transLattice Γ : Set (Euc n))

def IsGInvariantQSubspace {n : ℕ} (Γ : Subgroup (EucIsom n)) (U : Submodule ℚ (Euc n)) : Prop :=
  U ≤ rationalSpace Γ ∧ ∀ g ∈ pointGroup Γ, ∀ v ∈ U, g v ∈ U

def IsQIrreducible {n : ℕ} (Γ : Subgroup (EucIsom n)) : Prop :=
  rationalSpace Γ ≠ ⊥ ∧
  ∀ U : Submodule ℚ (Euc n), IsGInvariantQSubspace Γ U → U = ⊥ ∨ U = rationalSpace Γ

noncomputable def commutantAlgebra {n : ℕ} (Γ : Subgroup (EucIsom n)) :
    Subalgebra ℚ (Module.End ℚ (rationalSpace Γ)) where
  carrier := {φ | ∀ g ∈ pointGroup Γ, ∀ v : rationalSpace Γ,
    ∀ hv : g v.1 ∈ rationalSpace Γ, (φ ⟨g v.1, hv⟩ : Euc n) = g (φ v : Euc n)}
  mul_mem' {φ ψ} hφ hψ g hg v hv := by
    show (φ (ψ ⟨g v.1, hv⟩) : Euc n) = g (φ (ψ v) : Euc n)
    have hψv : g (ψ v : Euc n) ∈ rationalSpace Γ := by rw [← hψ g hg v hv]; exact (ψ ⟨g v.1, hv⟩).2
    rw [show ψ ⟨g v.1, hv⟩ = ⟨g (ψ v : Euc n), hψv⟩ from Subtype.ext (hψ g hg v hv)]
    exact hφ g hg (ψ v) hψv
  one_mem' _ _ _ _ := rfl
  add_mem' {φ ψ} hφ hψ g hg v hv := by
    show (φ ⟨g v.1, hv⟩ : Euc n) + (ψ ⟨g v.1, hv⟩ : Euc n) = g ((φ v : Euc n) + (ψ v : Euc n))
    rw [hφ g hg v hv, hψ g hg v hv, map_add]
  zero_mem' _ _ _ _ := by show (0 : Euc n) = _; simp
  algebraMap_mem' q g _ v _ := by
    show q • g v.1 = g (q • v.1)
    rw [← Rat.cast_smul_eq_qsmul ℝ q (g v.1), ← Rat.cast_smul_eq_qsmul ℝ q v.1, map_smul]

noncomputable def commutantDim {n : ℕ} (Γ : Subgroup (EucIsom n)) : ℕ :=
  Module.finrank ℚ (commutantAlgebra Γ)

def IHM (n : ℕ) : Prop :=
  ∀ d : ℕ, d < n → ∀ Γ : Subgroup (EucIsom d), IsCocompactCryst Γ →
    Finite (MaxFiniteClasses Γ) ∧ M Γ ≤ 2 ^ d

def orbitFlats {n : ℕ} (Γ : Subgroup (EucIsom n)) (c : MaxFiniteClasses Γ) :
    Set (Set (Euc n)) :=
  {B : Set (Euc n) | ∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F),
    Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = c ∧ B = fixSet F}

def tildeS {n : ℕ} (Γ : Subgroup (EucIsom n)) (c : MaxFiniteClasses Γ) : Set (Euc n) :=
  ⋃₀ orbitFlats Γ c

def tildeW {n : ℕ} (Γ : Subgroup (EucIsom n)) (c : MaxFiniteClasses Γ) : Set (Euc n) :=
  {z : Euc n | ∃ x p : Euc n, p ∈ tildeS Γ c ∧
    (∀ q ∈ tildeS Γ c, dist x p ≤ dist x q) ∧ z = (1 / 2 : ℝ) • (p + x)}

def IsLatticeBasis {n : ℕ} (Γ : Subgroup (EucIsom n))
    (b : Module.Basis (Fin n) ℝ (Euc n)) : Prop :=
  ∀ v : Euc n, v ∈ transLattice Γ ↔ ∀ i : Fin n, ∃ k : ℤ, b.repr v i = (k : ℝ)

def parallelotope {n : ℕ} (b : Module.Basis (Fin n) ℝ (Euc n)) : Set (Euc n) :=
  {x : Euc n | ∀ i : Fin n, 0 ≤ b.repr x i ∧ b.repr x i < 1}

def MutuallyPreserves {n : ℕ} (Γ : Subgroup (EucIsom n))
    (I : Set (MaxFiniteClasses Γ)) : Prop :=
  ∀ c₁ ∈ I, ∀ c₂ ∈ I, c₁ ≠ c₂ →
    ∀ (F₁ F₂ : Subgroup Γ) (h₁ : IsMaximalFinite Γ F₁) (h₂ : IsMaximalFinite Γ F₂),
      Quotient.mk (conjSetoid Γ) ⟨F₁, h₁⟩ = c₁ →
      Quotient.mk (conjSetoid Γ) ⟨F₂, h₂⟩ = c₂ →
      (∀ g ∈ F₂, ∀ v ∈ fixDir F₁, linearPart g.1 v ∈ fixDir F₁) ∧
      (∀ g ∈ F₁, ∀ v ∈ fixDir F₂, linearPart g.1 v ∈ fixDir F₂)

/-! ### Nine Headline Unconditional Target Theorems -/

/-- **Theorem 1.1 / Theorem 2.1 (Cocompact Reduction & Bieberbach--Zassenhaus).** -/
theorem thm_2_1_cocompact {n : ℕ} (Γ : Subgroup (EucIsom n)) (hdisc : IsDiscreteIsomGroup Γ) :
    ∃ (k : ℕ) (_ : k ≤ n) (x₀ : Euc n) (V : Submodule ℝ (Euc n))
      (Γbar : Subgroup (EucIsom k)) (φ : Γ →* Γbar),
      Module.finrank ℝ V = k ∧
      (∀ γ ∈ Γ, ∀ v ∈ V, γ (x₀ + v) - x₀ ∈ V) ∧
      (∀ γ : Γ, γ ∈ φ.ker ↔ ∀ v ∈ V, γ.1 (x₀ + v) = x₀ + v) ∧
      IsCocompactCryst Γbar ∧ Function.Surjective φ ∧ (φ.ker : Set Γ).Finite ∧
      (Finite (MaxFiniteClasses Γ) ↔ Finite (MaxFiniteClasses Γbar)) ∧
      M Γ = M Γbar ∧ W Γ ≤ 2 ^ (n - k) * W Γbar ∧
      (IHM n → Finite (MaxFiniteClasses Γ) → M Γ = 2 ^ n →
        k = n ∧ IsCocompactCryst Γ) := by
  sorry

/-- **Theorem 1.2 / Theorem 2.3 (Universal Mutual-Preservation Midpoint Disjointness).** -/
theorem thm_2_3_midpoint_disjoint {n : ℕ} (Γ : Subgroup (EucIsom n)) (hΓ : IsCocompactCryst Γ)
    (b : Module.Basis (Fin n) ℝ (Euc n)) (hb : IsLatticeBasis Γ b)
    (I : Set (MaxFiniteClasses Γ)) (hMP : MutuallyPreserves Γ I) :
    (∀ c₁ ∈ I, ∀ c₂ ∈ I, c₁ ≠ c₂ →
      volume (tildeW Γ c₁ ∩ tildeW Γ c₂ ∩ parallelotope b) = 0) ∧
    I.Finite ∧
    (∑ᶠ c : {x : MaxFiniteClasses Γ // x ∈ I}, (2 : ℕ) ^ classDim c.1) ≤ 2 ^ n := by
  sorry

/-- **Unconditional 0-Dimensional Singularity Bound (`N(Γ) ≤ 2^n`).** -/
theorem cor_zero_dim_le_two_pow {n : ℕ} (Γ : Subgroup (EucIsom n)) (hΓ : IsCocompactCryst Γ) :
    Finite {c : MaxFiniteClasses Γ // classDim c = 0} ∧ N Γ ≤ 2 ^ n := by
  sorry

/-- **Theorem 1.2 / Corollary 2.4 (Normal-Abelian Sector Bound).**
For any normal abelian subgroup `Nsub ≤ pointGroup Γ`, the set `I` of maximal finite conjugacy
classes whose linear image lies in `Nsub` is finite and satisfies the restricted weighted sum bound
`∑_{c ∈ I} 2^(classDim c) ≤ 2^n`. -/
theorem cor_2_4_normal_abelian {n : ℕ} (Γ : Subgroup (EucIsom n)) (hΓ : IsCocompactCryst Γ)
    (Nsub : Subgroup (Orth n)) (hNle : Nsub ≤ pointGroup Γ)
    (hNnorm : ∀ g ∈ pointGroup Γ, ∀ h ∈ Nsub, g * h * g⁻¹ ∈ Nsub)
    (hNab : ∀ a ∈ Nsub, ∀ b ∈ Nsub, a * b = b * a) :
    let I : Set (MaxFiniteClasses Γ) :=
      {c | ∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F),
        Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = c ∧
        Subgroup.map linearPart (F.map Γ.subtype) ≤ Nsub}
    I.Finite ∧
    (∑ᶠ c : {x : MaxFiniteClasses Γ // x ∈ I}, (2 : ℕ) ^ classDim c.1) ≤ 2 ^ n := by
  sorry

/-- **Theorem 1.2 / Corollary 2.4 (Abelian Point Groups, Full-Group Bound `W(Γ) ≤ 2^n`).**
When the entire point group `pointGroup Γ` is abelian, `MaxFiniteClasses Γ` is finite and the full
weighted sum satisfies `W(Γ) ≤ 2^n`. -/
theorem cor_2_4_abelian {n : ℕ} (Γ : Subgroup (EucIsom n)) (hΓ : IsCocompactCryst Γ)
    (hab : ∀ g₁ ∈ pointGroup Γ, ∀ g₂ ∈ pointGroup Γ, g₁ * g₂ = g₂ * g₁) :
    Finite (MaxFiniteClasses Γ) ∧ W Γ ≤ 2 ^ n := by
  sorry

/-- **Theorem 1.3(a) / Theorem 2.6 (Unweighted `ℚ`-Reducible Fibration Counting Bound).**
Given a proper nonzero `G`-invariant rational subspace `U₁` of dimension `n₁`, asserts the
existence of a cocompact crystallographic group `ΓB` in dimension `n₂ = n - n₁` and fiber
cocompact crystallographic groups `Γf α` in dimension `n₁` (indexed by `α : MaxFiniteClasses ΓB`),
with point groups realized as quotients of `pointGroup Γ` and of subgroups `H ≤ pointGroup Γ`,
satisfying `M(Γ) ≤ ∑_α M(Γf α)` and `M(Γ) ≤ M(ΓB) · B` (obtained in the proof via the geometric
quotient-by-real-span and representative-preimage fibration construction). -/
theorem thm_2_6_fibration {n : ℕ} (Γ : Subgroup (EucIsom n)) (hΓ : IsCocompactCryst Γ)
    (U₁ : Submodule ℚ (Euc n)) (hUinv : IsGInvariantQSubspace Γ U₁)
    (hUneBot : U₁ ≠ ⊥) (hUneTop : U₁ ≠ rationalSpace Γ) :
    let n₁ := Module.finrank ℚ U₁
    let n₂ := n - n₁
    ∃ (ΓB : Subgroup (EucIsom n₂))
      (Γf : MaxFiniteClasses ΓB → Subgroup (EucIsom n₁)),
      IsCocompactCryst ΓB ∧ Finite (MaxFiniteClasses ΓB) ∧
      (∃ (qB : pointGroup Γ →* pointGroup ΓB), Function.Surjective qB) ∧
      (∀ α : MaxFiniteClasses ΓB, IsCocompactCryst (Γf α) ∧ Finite (MaxFiniteClasses (Γf α)) ∧
        ∃ (H : Subgroup (pointGroup Γ)) (qf : H →* pointGroup (Γf α)),
          Function.Surjective qf) ∧
      Finite (MaxFiniteClasses Γ) ∧ M Γ ≤ ∑ᶠ α : MaxFiniteClasses ΓB, M (Γf α) ∧
      (∀ B : ℕ, (∀ α : MaxFiniteClasses ΓB, M (Γf α) ≤ B) → M Γ ≤ M ΓB * B) := by
  sorry

/-- **Theorem 1.3 Corollary (Minimal-Dimension Counterexample Structure).** -/
theorem cor_1_3_minimal_counterexample {n : ℕ} (hn : 1 ≤ n) (Γ : Subgroup (EucIsom n))
    (hdisc : IsDiscreteIsomGroup Γ) (hIHM : IHM n)
    (hfin : Finite (MaxFiniteClasses Γ)) (hgt : 2 ^ n < M Γ) :
    IsCocompactCryst Γ ∧ IsQIrreducible Γ ∧
    (∃ g₁ ∈ pointGroup Γ, ∃ g₂ ∈ pointGroup Γ, g₁ * g₂ ≠ g₂ * g₁) ∧
    3 * commutantDim Γ ≤ n ∧ (Nat.Prime n → commutantDim Γ = 1) := by
  sorry

/-- **Theorem 1.4 / Theorem 2.11 (Computer-Free 3D Cubic Counting Bound, `M(Γ) ≤ 7`).**
Establishes finiteness and the counting bound `M(Γ) ≤ 7` for every `ℚ`-irreducible 3-dimensional
cocompact crystallographic group `Γ` (proved unconditionally via the separately formalized 3D cubic
point-group and Bravais-lattice classification theorems in `LebedevaOrbifolds`). -/
theorem thm_2_11_dim3_cubic (Γ : Subgroup (EucIsom 3))
    (hΓ : IsCocompactCryst Γ) (hirr : IsQIrreducible Γ) :
    Finite (MaxFiniteClasses Γ) ∧ M Γ ≤ 7 := by
  sorry

/-- **Theorem 1.4 / Theorem 2.11 (Computer-Free Proof of Lebedeva's Conjecture for `n ≤ 3`).** -/
theorem thm_2_11_dim_le_3 {n : ℕ} (hn : n ≤ 3) (Γ : Subgroup (EucIsom n))
    (hdisc : IsDiscreteIsomGroup Γ) :
    Finite (MaxFiniteClasses Γ) ∧ M Γ ≤ 2 ^ n := by
  sorry

end LebedevaOrbifoldsRegistry
