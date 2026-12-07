module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Basic
public import LebedevaOrbifolds.Defs.Constructions
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Torus Dictionary, Projection, Normalizer Descent, and Block-Split Definitions

This module defines the flat torus `Torus Γ = Euc n ⧸ transLattice Γ`,
the point-group torus action `torusAct` (with action laws `torusAct_one` and
`torusAct_mul`), fixed-subtorus components `torusFixComponents` and `compCount`,
minimal fixed subtori and their orbit setoid `minSubtorusOrbitSetoid`,
central-inversion torus orbits `negFixOrbitCount`, subspace stabilizer `stabSubgroupU`,
first group cohomology `firstCohomology`, lift-conjugacy classes `liftClasses`,
and the block-stabilizer split-reduction structure of Theorem 3.2.
-/

namespace LebedevaOrbifolds

/-! ### 1. Flat Torus `T = ℝ^n / L` and Point-Group Action (Lemma 2.8) -/

/-- Flat torus `T = ℝ^n / L(Γ)` associated to a crystallographic group `Γ`. -/
abbrev Torus {n : ℕ} (Γ : Subgroup (EucIsom n)) :=
  Euc n ⧸ transLattice Γ

/-- Two elements of `Γ` with the same linear part differ by a translation in `L(Γ)`. -/
theorem sub_apply_mem_transLattice_of_linearPart_eq {n : ℕ} {Γ : Subgroup (EucIsom n)}
    {γ₁ γ₂ : Γ} (h : linearPart γ₁.1 = linearPart γ₂.1) (x : Euc n) :
    γ₁.1 x - γ₂.1 x ∈ transLattice Γ := by
  have hlin : linearPart (γ₁.1 * γ₂.1⁻¹) = 1 := by
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have htr : γ₁.1 * γ₂.1⁻¹ = transIsom ((γ₁.1 * γ₂.1⁻¹) 0) := by
    ext y
    rw [isom_apply_eq, hlin]
    simp [transIsom]
  have hmem : (γ₁.1 * γ₂.1⁻¹) 0 ∈ transLattice Γ := by
    show transIsom ((γ₁.1 * γ₂.1⁻¹) 0) ∈ Γ
    rw [← htr]
    exact Γ.mul_mem γ₁.2 (Γ.inv_mem γ₂.2)
  have h3 : (γ₁.1 * γ₂.1⁻¹) (γ₂.1 x) = γ₁.1 x := by
    simp [IsometryEquiv.mul_apply]
  rw [htr, transIsom_apply] at h3
  have heq : γ₁.1 x - γ₂.1 x = (γ₁.1 * γ₂.1⁻¹) 0 := (eq_sub_of_add_eq' h3).symm
  rw [heq]
  exact hmem

/-- Conjugation of a translation in `L(Γ)` by `γ ∈ Γ` lies in `L(Γ)`. -/
theorem linearPart_mem_transLattice {n : ℕ} {Γ : Subgroup (EucIsom n)}
    {γ : Γ} {v : Euc n} (hv : v ∈ transLattice Γ) :
    linearPart γ.1 v ∈ transLattice Γ := by
  have hconj : γ.1 * transIsom v * γ.1⁻¹ = transIsom (linearPart γ.1 v) := by
    apply IsometryEquiv.ext
    intro x
    simp only [IsometryEquiv.mul_apply, transIsom_apply]
    have h1 := isom_apply_eq γ.1 (γ.1⁻¹ x + v)
    have h2 := isom_apply_eq γ.1 (γ.1⁻¹ x)
    rw [h1, map_add]
    have h3 : γ.1 (γ.1⁻¹ x) = x := γ.1.apply_symm_apply x
    rw [h3] at h2
    calc linearPart γ.1 (γ.1⁻¹ x) + linearPart γ.1 v + γ.1 0
        = (linearPart γ.1 (γ.1⁻¹ x) + γ.1 0) + linearPart γ.1 v := by abel
      _ = x + linearPart γ.1 v := by rw [← h2]
  show transIsom (linearPart γ.1 v) ∈ Γ
  rw [← hconj]
  exact Γ.mul_mem (Γ.mul_mem γ.2 hv) (Γ.inv_mem γ.2)

/-- Well-defined affine action of the point group `G(Γ)` on the flat torus `T = ℝ^n / L(Γ)`. -/
noncomputable def torusAct {n : ℕ} (Γ : Subgroup (EucIsom n))
    (g : pointGroup Γ) : Torus Γ → Torus Γ :=
  Quotient.lift (fun x : Euc n => (QuotientAddGroup.mk (g.2.choose x) : Torus Γ))
    (fun x y hxy => by
      have hdiff : -x + y ∈ transLattice Γ := QuotientAddGroup.leftRel_apply.mp hxy
      have hsub : y - x ∈ transLattice Γ := by simpa [sub_eq_neg_add] using hdiff
      apply QuotientAddGroup.eq.mpr
      show -(g.2.choose x) + g.2.choose y ∈ transLattice Γ
      have heq : -(g.2.choose x) + g.2.choose y = linearPart g.2.choose (y - x) := by
        rw [isom_apply_eq g.2.choose x, isom_apply_eq g.2.choose y, map_sub]
        abel
      rw [heq]
      exact linearPart_mem_transLattice (γ := ⟨g.2.choose, g.2.choose_spec.1⟩) hsub)

theorem torusAct_one {n : ℕ} (Γ : Subgroup (EucIsom n)) (t : Torus Γ) :
    torusAct Γ 1 t = t := by
  induction t using Quotient.inductionOn' with
  | h x =>
    show torusAct Γ 1 (QuotientAddGroup.mk x) = QuotientAddGroup.mk x
    dsimp only [torusAct]
    apply QuotientAddGroup.eq.mpr
    have hlin : linearPart (1 : pointGroup Γ).2.choose = 1 :=
      (1 : pointGroup Γ).2.choose_spec.2
    have htr : (1 : pointGroup Γ).2.choose = transIsom ((1 : pointGroup Γ).2.choose 0) := by
      ext y; rw [isom_apply_eq, hlin]; simp [transIsom]
    have h0 : (1 : pointGroup Γ).2.choose 0 ∈ transLattice Γ := by
      show transIsom _ ∈ Γ; rw [← htr]; exact (1 : pointGroup Γ).2.choose_spec.1
    have heq : -((1 : pointGroup Γ).2.choose x) + x = -((1 : pointGroup Γ).2.choose 0) := by
      conv_lhs => rw [htr]
      rw [transIsom_apply]
      abel
    rw [heq]
    exact (transLattice Γ).neg_mem h0

theorem torusAct_mul {n : ℕ} (Γ : Subgroup (EucIsom n)) (a b : pointGroup Γ) (t : Torus Γ) :
    torusAct Γ (a * b) t = torusAct Γ a (torusAct Γ b t) := by
  induction t using Quotient.inductionOn' with
  | h x =>
    show torusAct Γ (a * b) (QuotientAddGroup.mk x) =
      torusAct Γ a (torusAct Γ b (QuotientAddGroup.mk x))
    dsimp only [torusAct]
    apply QuotientAddGroup.eq.mpr
    have hlin : linearPart (a * b).2.choose = linearPart (a.2.choose * b.2.choose) := by
      rw [map_mul, (a * b).2.choose_spec.2, a.2.choose_spec.2, b.2.choose_spec.2]
      rfl
    have hmem := sub_apply_mem_transLattice_of_linearPart_eq
      (γ₁ := ⟨a.2.choose * b.2.choose, Γ.mul_mem a.2.choose_spec.1 b.2.choose_spec.1⟩)
      (γ₂ := ⟨(a * b).2.choose, (a * b).2.choose_spec.1⟩) hlin.symm x
    have heq : -((a * b).2.choose x) + a.2.choose (b.2.choose x) =
        (a.2.choose * b.2.choose) x - (a * b).2.choose x := by
      simp [IsometryEquiv.mul_apply, sub_eq_neg_add]
    rw [heq]
    exact hmem

theorem torusAct_inv_apply {n : ℕ} (Γ : Subgroup (EucIsom n)) (g : pointGroup Γ) (t : Torus Γ) :
    torusAct Γ g⁻¹ (torusAct Γ g t) = t := by
  rw [← torusAct_mul, inv_mul_cancel, torusAct_one]

/-- Fixed-point set `Fix_T(H)` of a subgroup `H ≤ G(Γ)` on the flat torus `T`. -/
def torusFix {n : ℕ} (Γ : Subgroup (EucIsom n)) (H : Subgroup (pointGroup Γ)) :
    Set (Torus Γ) :=
  {t : Torus Γ | ∀ g ∈ H, torusAct Γ g t = t}

/-- Fixed linear subspace `V_H = {v ∈ ℝ^n | ∀ g ∈ H, g v = v}`. -/
def pointFixSubspace {n : ℕ} {Γ : Subgroup (EucIsom n)} (H : Subgroup (pointGroup Γ)) :
    Submodule ℝ (Euc n) where
  carrier := {v : Euc n | ∀ g ∈ H, g.1 v = v}
  zero_mem' _ _ := map_zero _
  add_mem' {u v} hu hv g hg := by
    show g.1 (u + v) = u + v
    rw [map_add, hu g hg, hv g hg]
  smul_mem' c {v} hv g hg := by
    show g.1 (c • v) = c • v
    rw [map_smul, hv g hg]

/-- Equivalence relation identifying points in the same connected component (`V_H`-coset)
of `Fix_T(H)`. -/
def torusCompSetoid {n : ℕ} (Γ : Subgroup (EucIsom n)) (H : Subgroup (pointGroup Γ)) :
    Setoid {t : Torus Γ // t ∈ torusFix Γ H} where
  r t₁ t₂ := ∃ v ∈ pointFixSubspace H, t₂.1 = t₁.1 + QuotientAddGroup.mk v
  iseqv :=
    ⟨fun _ => ⟨0, Submodule.zero_mem _, by simp⟩,
     fun {t₁ t₂} ⟨v, hv, h⟩ => ⟨-v, Submodule.neg_mem _ hv, by
       rw [h, add_assoc, ← QuotientAddGroup.mk_add, add_neg_cancel, QuotientAddGroup.mk_zero,
         add_zero]⟩,
     fun {t₁ t₂ t₃} ⟨v₁, hv₁, h₁⟩ ⟨v₂, hv₂, h₂⟩ =>
       ⟨v₁ + v₂, Submodule.add_mem _ hv₁ hv₂, by
         rw [h₂, h₁, add_assoc, ← QuotientAddGroup.mk_add]⟩⟩

/-- Set `π_0(Fix_T(H))` of connected components (fixed subtori) of `Fix_T(H)`. -/
def torusFixComponents {n : ℕ} (Γ : Subgroup (EucIsom n)) (H : Subgroup (pointGroup Γ)) :
    Type :=
  Quotient (torusCompSetoid Γ H)

/-- `ℚ`-linear action of `g ∈ G(Γ)` on the rational span `L ⊗ ℚ = rationalSpace Γ`. -/
noncomputable def pointGroupQMap {n : ℕ} (Γ : Subgroup (EucIsom n)) (g : pointGroup Γ) :
    Module.End ℚ (rationalSpace Γ) where
  toFun v := ⟨g.1 v.1, by
    have hinv : ∀ w ∈ (transLattice Γ : Set (Euc n)), g.1 w ∈ rationalSpace Γ := fun w hw => by
      have hg : g.1 w ∈ transLattice Γ := by
        have h := linearPart_mem_transLattice (γ := ⟨g.2.choose, g.2.choose_spec.1⟩) hw
        rwa [g.2.choose_spec.2] at h
      exact Submodule.subset_span hg
    have hmap : (rationalSpace Γ).map (g.1.toLinearMap.restrictScalars ℚ) ≤ rationalSpace Γ := by
      rw [rationalSpace, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      exact hinv w hw
    exact hmap ⟨v.1, v.2, rfl⟩⟩
  map_add' u v := Subtype.ext (map_add g.1 u.1 v.1)
  map_smul' q v := Subtype.ext (by
    change g.1 (q • v.1) = q • g.1 v.1
    rw [← Rat.cast_smul_eq_qsmul ℝ q v.1, ← Rat.cast_smul_eq_qsmul ℝ q (g.1 v.1), map_smul])

/-- Rational image subspace `L_1 ⊗ ℚ = im((g - I)|_{L ⊗ ℚ})` of `g ∈ G(Γ)`. -/
noncomputable def imSubspaceQ {n : ℕ} (Γ : Subgroup (EucIsom n)) (g : pointGroup Γ) :
    Submodule ℚ (rationalSpace Γ) :=
  LinearMap.range (pointGroupQMap Γ g - LinearMap.id)

/-- Restriction of `g ∈ G(Γ)` to its `ℚ`-invariant image subspace `L_1 ⊗ ℚ = im(g - I)`. -/
noncomputable def gRestrictIm {n : ℕ} (Γ : Subgroup (EucIsom n)) (g : pointGroup Γ) :
    Module.End ℚ (imSubspaceQ Γ g) :=
  (pointGroupQMap Γ g).restrict (fun v hv => by
    rcases hv with ⟨w, rfl⟩
    refine ⟨pointGroupQMap Γ g w, ?_⟩
    simp [LinearMap.sub_apply, map_sub])

/-- Characteristic polynomial of `g ∈ G(Γ)` on `L_1 ⊗ ℚ = im((g - I)|_{L ⊗ ℚ})`. -/
noncomputable def gImCharpoly {n : ℕ} (Γ : Subgroup (EucIsom n)) (g : pointGroup Γ) :
    Polynomial ℚ := by
  classical
  exact if h : Module.Finite ℚ (imSubspaceQ Γ g) then (gRestrictIm Γ g).charpoly else 1

/-- Component count `c(g) := |π_0(Fix_T(g))|` for `g ∈ G(Γ)`. -/
noncomputable def compCount {n : ℕ} (Γ : Subgroup (EucIsom n)) (g : pointGroup Γ) : ℕ :=
  Nat.card (torusFixComponents Γ (Subgroup.closure {g}))

/-- Point stabilizer `G_t ≤ G(Γ)` of a torus point `t ∈ T`. -/
noncomputable def torusStab {n : ℕ} (Γ : Subgroup (EucIsom n)) (t : Torus Γ) :
    Subgroup (pointGroup Γ) where
  carrier := {g | torusAct Γ g t = t}
  one_mem' := torusAct_one Γ t
  mul_mem' {g₁ g₂} h₁ h₂ := by
    show torusAct Γ (g₁ * g₂) t = t
    rw [torusAct_mul, h₂, h₁]
  inv_mem' {g} hg := by
    show torusAct Γ g⁻¹ t = t
    calc torusAct Γ g⁻¹ t = torusAct Γ g⁻¹ (torusAct Γ g t) := by rw [hg]
      _ = t := torusAct_inv_apply Γ g t

/-- A minimal fixed subtorus `C ⊆ T` (a nonempty component of `Fix_T(H)` on which
every point has exact stabilizer `H`). -/
def IsMinimalFixedSubtorus {n : ℕ} (Γ : Subgroup (EucIsom n)) (C : Set (Torus Γ)) : Prop :=
  ∃ (H : Subgroup (pointGroup Γ)) (t₀ : Torus Γ),
    t₀ ∈ torusFix Γ H ∧
    C = {t : Torus Γ | ∃ v ∈ pointFixSubspace H, t = t₀ + QuotientAddGroup.mk v} ∧
    ∀ t ∈ C, torusStab Γ t = H

/-- Dimension of a minimal fixed subtorus `C ⊆ T`. -/
noncomputable def minSubtorusDim {n : ℕ} (Γ : Subgroup (EucIsom n))
    (C : {S : Set (Torus Γ) // IsMinimalFixedSubtorus Γ S}) : ℕ :=
  Module.finrank ℝ (pointFixSubspace C.2.choose)

/-- Orbit-invariant dimension on `G(Γ)`-orbits of minimal fixed subtori:
defined via the stabilizer of any point `t ∈ C`. -/
noncomputable def minSubtorusClassDim {n : ℕ} (Γ : Subgroup (EucIsom n))
    (C : {S : Set (Torus Γ) // IsMinimalFixedSubtorus Γ S}) : ℕ :=
  minSubtorusDim Γ C

/-- `G(Γ)`-orbit equivalence on minimal fixed subtori of `T`. -/
def minSubtorusOrbitSetoid {n : ℕ} (Γ : Subgroup (EucIsom n)) :
    Setoid {C : Set (Torus Γ) // IsMinimalFixedSubtorus Γ C} where
  r C₁ C₂ := ∃ g : pointGroup Γ, C₂.1 = torusAct Γ g '' C₁.1
  iseqv :=
    ⟨fun _ => ⟨1, by ext t; simp [torusAct_one]⟩,
     fun ⟨g, hg⟩ => ⟨g⁻¹, by
       rw [hg]
       ext t
       constructor
       · intro ht
         exact ⟨torusAct Γ g t, ⟨t, ht, rfl⟩, torusAct_inv_apply Γ g t⟩
       · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
         rwa [torusAct_inv_apply]⟩,
     fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₂ * g₁, by
       rw [h₂, h₁]
       ext t
       simp only [Set.mem_image, torusAct_mul]
       constructor
       · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, rfl⟩
       · rintro ⟨s, hs, rfl⟩; exact ⟨torusAct Γ g₁ s, ⟨s, hs, rfl⟩, rfl⟩⟩⟩

/-- `G(Γ)`-orbit equivalence on `Fix_T(-I_n)` when `-I_n ∈ G(Γ)`. -/
def negFixOrbitSetoid {n : ℕ} (Γ : Subgroup (EucIsom n)) (hneg : negOrth n ∈ pointGroup Γ) :
    Setoid {t : Torus Γ // t ∈ torusFix Γ (Subgroup.closure {⟨negOrth n, hneg⟩})} where
  r t₁ t₂ := ∃ g : pointGroup Γ, t₂.1 = torusAct Γ g t₁.1
  iseqv :=
    ⟨fun _ => ⟨1, (torusAct_one Γ _).symm⟩,
     fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [hg, torusAct_inv_apply]⟩,
     fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₂ * g₁, by rw [h₂, h₁, torusAct_mul]⟩⟩

/-- Number `δ_{-I} · |Fix_T(-I_n) / G|` appearing in Proposition 3.1. -/
noncomputable def negFixOrbitCount {n : ℕ} (Γ : Subgroup (EucIsom n)) : ℕ := by
  classical
  exact if hneg : negOrth n ∈ pointGroup Γ then
    Nat.card (Quotient (negFixOrbitSetoid Γ hneg))
  else 0

/-- Stabilizer subgroup `G_U = {g ∈ G(Γ) | g(U) = U}` of a subspace `U ⊆ ℝ^n`. -/
noncomputable def stabSubgroupU {n : ℕ} (Γ : Subgroup (EucIsom n))
    (U : Submodule ℝ (Euc n)) : Subgroup (Orth n) where
  carrier := {g | g ∈ pointGroup Γ ∧ ∀ v ∈ U, g v ∈ U}
  one_mem' := ⟨(pointGroup Γ).one_mem, fun _ hv => hv⟩
  mul_mem' {a b} ha hb := ⟨(pointGroup Γ).mul_mem ha.1 hb.1, fun v hv => ha.2 _ (hb.2 v hv)⟩
  inv_mem' {a} ha := ⟨(pointGroup Γ).inv_mem ha.1, fun v hv => by
    let e : U →ₗ[ℝ] U :=
      { toFun := fun u => ⟨a u.1, ha.2 u.1 u.2⟩
        map_add' := fun x y => by ext; simp
        map_smul' := fun c x => by ext; simp }
    have hinj : Function.Injective e := fun x y hxy =>
      Subtype.ext (a.injective (congrArg Subtype.val hxy))
    have hsurj : Function.Surjective e := LinearMap.injective_iff_surjective.mp hinj
    rcases hsurj ⟨v, hv⟩ with ⟨w, hw⟩
    have hwa : a w.1 = v := congrArg Subtype.val hw
    have : a⁻¹ v = w.1 := by rw [← hwa]; exact a.symm_apply_apply w.1
    rw [this]
    exact w.2⟩

/-! ### 2. Normalizer-Descent Lift Classes `ℒ_Γ(R)` and `H^1(R, L)` (Proposition 3.1) -/

/-- Set of finite subgroups `J ≤ Γ` with linear image `ρ(J) = R`. -/
def finiteLifts {n : ℕ} (Γ : Subgroup (EucIsom n)) (R : Subgroup (pointGroup Γ)) : Type :=
  {J : Subgroup Γ // (J : Set Γ).Finite ∧
    Subgroup.map linearPart (J.map Γ.subtype) = R.map (pointGroup Γ).subtype}

/-- Normalizer conjugacy setoid on `finiteLifts Γ R` (conjugation by `ρ⁻¹(N_G(R))`). -/
def liftConjSetoid {n : ℕ} (Γ : Subgroup (EucIsom n)) (R : Subgroup (pointGroup Γ)) :
    Setoid (finiteLifts Γ R) where
  r J₁ J₂ := ∃ γ : Γ,
    (∀ r : Orth n, r ∈ R.map (pointGroup Γ).subtype ↔
      (linearPart γ.1)⁻¹ * r * linearPart γ.1 ∈ R.map (pointGroup Γ).subtype) ∧
    ∀ x : Γ, x ∈ J₂.1 ↔ γ⁻¹ * x * γ ∈ J₁.1
  iseqv :=
    ⟨fun _ => ⟨1, fun _ => by simp, fun _ => by simp⟩,
     fun {J₁ J₂} ⟨γ, hN, hJ⟩ => ⟨γ⁻¹,
       fun r => by simpa [mul_assoc, map_inv] using (hN (linearPart γ.1 * r * (linearPart γ.1)⁻¹)).symm,
       fun x => by simpa [mul_assoc] using (hJ (γ * x * γ⁻¹)).symm⟩,
     fun {J₁ J₂ J₃} ⟨γ₁, hN₁, hJ₁⟩ ⟨γ₂, hN₂, hJ₂⟩ =>
       ⟨γ₂ * γ₁,
        fun r => by
          rw [hN₂ r, hN₁]
          simp [mul_assoc, map_mul],
        fun x => by
          rw [hJ₂ x, hJ₁]
          simp [mul_assoc]⟩⟩

/-- Lift-conjugacy classes `ℒ_Γ(R)`. -/
def liftClasses {n : ℕ} (Γ : Subgroup (EucIsom n)) (R : Subgroup (pointGroup Γ)) : Type :=
  Quotient (liftConjSetoid Γ R)

/-- 1-cocycles `Z^1(R, L)` for a subgroup `R ≤ G(Γ)` acting on `L(Γ)`. -/
def oneCocycles {n : ℕ} (Γ : Subgroup (EucIsom n)) (R : Subgroup (pointGroup Γ)) : Type :=
  {c : R → transLattice Γ // ∀ g h : R,
    (c (g * h) : Euc n) = (c g : Euc n) + g.1.1 (c h : Euc n)}

/-- Coboundary equivalence on `Z^1(R, L)` defining `H^1(R, L) = Z^1(R, L) / B^1(R, L)`. -/
def h1Setoid {n : ℕ} (Γ : Subgroup (EucIsom n)) (R : Subgroup (pointGroup Γ)) :
    Setoid (oneCocycles Γ R) where
  r c₁ c₂ := ∃ v : transLattice Γ, ∀ g : R,
    (c₂.1 g : Euc n) - (c₁.1 g : Euc n) = g.1.1 v.1 - v.1
  iseqv :=
    ⟨fun _ => ⟨0, fun g => by simp⟩,
     fun {c₁ c₂} ⟨v, hv⟩ => ⟨-v, fun g => by
       have h := hv g
       simp only [AddSubgroup.coe_neg, map_neg]
       have := congrArg Neg.neg h
       simpa [sub_eq_add_neg, add_comm] using this⟩,
     fun {c₁ c₂ c₃} ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ => ⟨v₁ + v₂, fun g => by
       have h1 := hv₁ g
       have h2 := hv₂ g
       simp only [AddSubgroup.coe_add, map_add]
       calc (c₃.1 g : Euc n) - (c₁.1 g : Euc n)
           = ((c₃.1 g : Euc n) - (c₂.1 g : Euc n)) + ((c₂.1 g : Euc n) - (c₁.1 g : Euc n)) := by abel
         _ = (g.1.1 v₂.1 - v₂.1) + (g.1.1 v₁.1 - v₁.1) := by rw [h2, h1]
         _ = g.1.1 v₁.1 + g.1.1 v₂.1 - (v₁.1 + v₂.1) := by abel⟩⟩

/-- First group cohomology `H^1(R, L)` of `R ≤ G(Γ)` with coefficients in `L(Γ)`. -/
def firstCohomology {n : ℕ} (Γ : Subgroup (EucIsom n)) (R : Subgroup (pointGroup Γ)) : Type :=
  Quotient (h1Setoid Γ R)

/-! ### 3. Block-Stabilizer Split Reduction Structure (Theorem 3.2) -/

/-- Project a vector in `Euc (d * k)` onto its `j`-th `d`-dimensional orthogonal block. -/
noncomputable def blockProj {d k : ℕ} (j : Fin k) (v : Euc (d * k)) : Euc d :=
  WithLp.toLp 2 (fun m : Fin d => v (finProdFinEquiv (m := d) (n := k) (m, j)))

/-- Embed a `d`-dimensional vector into the `j`-th orthogonal block of `Euc (d * k)`. -/
noncomputable def blockEmbed {d k : ℕ} (j : Fin k) (u : Euc d) : Euc (d * k) :=
  WithLp.toLp 2 (fun idx =>
    let p := (finProdFinEquiv (m := d) (n := k)).symm idx
    if p.2 = j then u p.1 else 0)

/-- Lift an isometry `b : EucIsom d` to act on block `j` and trivially on all blocks `i ≠ j`. -/
noncomputable def pureBlockIsom {d k : ℕ} (j : Fin k) (b : EucIsom d) : EucIsom (d * k) where
  toFun v := WithLp.toLp 2 (fun idx =>
    let p := (finProdFinEquiv (m := d) (n := k)).symm idx
    if p.2 = j then b (blockProj j v) p.1 else v idx)
  invFun v := WithLp.toLp 2 (fun idx =>
    let p := (finProdFinEquiv (m := d) (n := k)).symm idx
    if p.2 = j then b⁻¹ (blockProj j v) p.1 else v idx)
  left_inv v := by
    ext idx
    let e := finProdFinEquiv (m := d) (n := k)
    dsimp only [WithLp.ofLp_toLp]
    rcases hp : e.symm idx with ⟨m, i⟩
    by_cases hij : i = j
    · subst hij
      have hproj : blockProj i (WithLp.toLp 2 fun idx' =>
          let p := e.symm idx'
          if p.2 = i then b (blockProj i v) p.1 else v idx') = b (blockProj i v) := by
        ext m'
        change (if (e.symm (e (m', i))).2 = i then _ else _) = _
        rw [e.symm_apply_apply]
        simp
      change (if i = i then b⁻¹ (blockProj i _) m else _) = v idx
      rw [ite_eq_left rfl, hproj]
      have hbi : b⁻¹ (b (blockProj i v)) = blockProj i v := b.symm_apply_apply _
      rw [hbi]
      have hidx : e (m, i) = idx := by simpa [hp] using e.apply_symm_apply idx
      change v (e (m, i)) = v idx
      rw [hidx]
    · simp [hij]
  right_inv v := by
    ext idx
    let e := finProdFinEquiv (m := d) (n := k)
    dsimp only [WithLp.ofLp_toLp]
    rcases hp : e.symm idx with ⟨m, i⟩
    by_cases hij : i = j
    · subst hij
      have hproj : blockProj i (WithLp.toLp 2 fun idx' =>
          let p := e.symm idx'
          if p.2 = i then b⁻¹ (blockProj i v) p.1 else v idx') = b⁻¹ (blockProj i v) := by
        ext m'
        change (if (e.symm (e (m', i))).2 = i then _ else _) = _
        rw [e.symm_apply_apply]
        simp
      change (if i = i then b (blockProj i _) m else _) = v idx
      rw [ite_eq_left rfl, hproj]
      have hbi : b (b⁻¹ (blockProj i v)) = blockProj i v := b.apply_symm_apply _
      rw [hbi]
      have hidx : e (m, i) = idx := by simpa [hp] using e.apply_symm_apply idx
      change v (e (m, i)) = v idx
      rw [hidx]
    · simp [hij]
  isometry_toFun := by
    intro u v
    rw [edist_dist, edist_dist]
    congr 1
    rw [dist_eq_norm, dist_eq_norm]
    simp only [EuclideanSpace.norm_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    congr 1
    let e := finProdFinEquiv (m := d) (n := k)
    rw [← e.sum_comp, ← e.sum_comp]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hij : i = j
    · subst hij
      have hdist : ‖b (blockProj i u) - b (blockProj i v)‖ = ‖blockProj i u - blockProj i v‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, b.dist_eq]
      have hsq : ‖b (blockProj i u) - b (blockProj i v)‖ ^ 2 =
          ‖blockProj i u - blockProj i v‖ ^ 2 := by rw [hdist]
      simp only [EuclideanSpace.norm_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
      convert hsq using 2 with m
      · have hs : e.symm (e (m, i)) = (m, i) := e.symm_apply_apply (m, i)
        change ((if (e.symm (e (m, i))).2 = i then _ else _) -
          (if (e.symm (e (m, i))).2 = i then _ else _)) ^ 2 = _
        rw [hs]; simp
      · rfl
    · apply Finset.sum_congr rfl
      intro m _
      have hs : e.symm (e (m, i)) = (m, i) := e.symm_apply_apply (m, i)
      change ((if (e.symm (e (m, i))).2 = j then _ else _) -
        (if (e.symm (e (m, i))).2 = j then _ else _)) ^ 2 = _
      rw [hs]; simp [hij]

theorem pureBlockIsom_apply {d k : ℕ} (j : Fin k) (b : EucIsom d) (v : Euc (d * k))
    (idx : Fin (d * k)) :
    pureBlockIsom j b v idx =
      let p := (finProdFinEquiv (m := d) (n := k)).symm idx
      if p.2 = j then b (blockProj j v) p.1 else v idx :=
  rfl

theorem pureBlockIsom_one {d k : ℕ} (j : Fin k) :
    pureBlockIsom (d := d) (k := k) j 1 = 1 := by
  apply IsometryEquiv.ext
  intro v
  ext idx
  rw [pureBlockIsom_apply]
  let e := finProdFinEquiv (m := d) (n := k)
  change (if (e.symm idx).2 = j then (blockProj j v) (e.symm idx).1 else v idx) = v idx
  split_ifs with h
  · change v (e ((e.symm idx).1, j)) = v idx
    rw [← h, Prod.mk.eta, e.apply_symm_apply]
  · rfl

theorem pureBlockIsom_mul {d k : ℕ} (j : Fin k) (b₁ b₂ : EucIsom d) :
    pureBlockIsom (d := d) (k := k) j (b₁ * b₂) =
      pureBlockIsom j b₁ * pureBlockIsom j b₂ := by
  apply IsometryEquiv.ext
  intro v
  ext idx
  change pureBlockIsom j (b₁ * b₂) v idx = pureBlockIsom j b₁ (pureBlockIsom j b₂ v) idx
  rw [pureBlockIsom_apply, pureBlockIsom_apply]
  let e := finProdFinEquiv (m := d) (n := k)
  dsimp only
  split_ifs with h
  · have hproj : blockProj j (pureBlockIsom j b₂ v) = b₂ (blockProj j v) := by
      ext m
      change pureBlockIsom j b₂ v (e (m, j)) = _
      rw [pureBlockIsom_apply]
      have hs : e.symm (e (m, j)) = (m, j) := e.symm_apply_apply (m, j)
      change (if (e.symm (e (m, j))).2 = j then _ else _) = _
      rw [hs]; simp
    rw [hproj]; rfl
  · rw [pureBlockIsom_apply]
    simp only [h, ↓reduceIte]

/-- Pure block subgroup `B_j ≤ Isom(E^d)` of elements of `Γ` acting trivially outside block `j`. -/
def pureBlockSubgroup {d k : ℕ} (Γ : Subgroup (EucIsom (d * k))) (j : Fin k) :
    Subgroup (EucIsom d) where
  carrier := {b : EucIsom d | pureBlockIsom j b ∈ Γ}
  one_mem' := by
    show pureBlockIsom j 1 ∈ Γ
    rw [pureBlockIsom_one]
    exact Γ.one_mem
  mul_mem' {b₁ b₂} h₁ h₂ := by
    show pureBlockIsom j (b₁ * b₂) ∈ Γ
    rw [pureBlockIsom_mul]
    exact Γ.mul_mem h₁ h₂
  inv_mem' {b} hb := by
    show pureBlockIsom j b⁻¹ ∈ Γ
    exact Γ.inv_mem hb

/-- Block-preserving split-reduction hypothesis of Theorem 3.2:
`Γ` permutes the `k` orthogonal `d`-blocks (`permHom γ ∈ S_k`), each block is rational,
and every `γ ∈ Γ` stabilizing block `j` restricts on block `j` to an element of `B_j`. -/
def IsBlockSplitGroup {d k : ℕ} (Γ : Subgroup (EucIsom (d * k)))
    (permHom : Γ →* Equiv.Perm (Fin k)) : Prop :=
  (∀ (γ : Γ) (j : Fin k), ∃ b : EucIsom d,
    ∀ v : Euc (d * k), blockProj (permHom γ j) (γ.1 v) = b (blockProj j v)) ∧
  (∀ (γ : Γ) (j : Fin k), permHom γ j = j →
    ∃ b ∈ pureBlockSubgroup Γ j, ∀ v : Euc (d * k), blockProj j (γ.1 v) = b (blockProj j v))

end LebedevaOrbifolds
