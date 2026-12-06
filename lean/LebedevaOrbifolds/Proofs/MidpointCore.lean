module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Basic
public import LebedevaOrbifolds.Defs.Midpoint
public import LebedevaOrbifolds.Defs.Constructions
public import LebedevaOrbifolds.Proofs.Basics
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Midpoint Packing, Amplified Volume Floor, and Abelian Point Groups

Proves `exists_lattice_basis`, Lemma 2.2 (`lem_2_2_midpoint_vol_floor`),
Theorem 2.3 (`thm_2_3_midpoint_disjoint`), unconditional `N(Γ) ≤ 2^n`
(`cor_zero_dim_le_two_pow`), and all three parts of Corollary 2.4
(`cor_2_4_normal_abelian`, `cor_2_4_abelian`, `cor_2_4_signed_monomial`).
-/

namespace LebedevaOrbifolds.Proofs

open LebedevaOrbifolds
open MeasureTheory Metric
open scoped RealInnerProductSpace

/-! ### 0. Reusable Projection, Measure, and Conjugation Helpers -/

lemma proj_add_proj_orth {n : ℕ} (U : Submodule ℝ (Euc n)) (v : Euc n) :
    (U.orthogonalProjectionOnto v : Euc n) + (Uᗮ.orthogonalProjectionOnto v : Euc n) = v :=
  U.starProjection_add_starProjection_orthogonal v

lemma orth_sup_eq_inf_orth {n : ℕ} (U₁ U₂ : Submodule ℝ (Euc n)) :
    (U₁ ⊔ U₂)ᗮ = U₁ᗮ ⊓ U₂ᗮ := by
  ext v
  simp only [Submodule.mem_orthogonal, Submodule.mem_inf, Submodule.mem_sup]
  constructor
  · intro h
    exact ⟨fun u hu => h u ⟨u, hu, 0, U₂.zero_mem, add_zero u⟩,
      fun u hu => h u ⟨0, U₁.zero_mem, u, hu, zero_add u⟩⟩
  · rintro ⟨h1, h2⟩ u ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rw [inner_add_left, h1 u₁ hu₁, h2 u₂ hu₂, add_zero]

lemma volume_image_add_right {n : ℕ} (S : Set (Euc n)) (v : Euc n) :
    volume ((fun x => x + v) '' S) = volume S := by
  have h : (fun x => x + v) '' S = (fun x => x + (-v)) ⁻¹' S := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨x + -v, hx, by simp⟩
  rw [h]
  exact MeasureTheory.measure_preimage_add_right volume (-v) S

lemma measurableSet_image_add_right {n : ℕ} {S : Set (Euc n)} (hS : MeasurableSet S) (v : Euc n) :
    MeasurableSet ((fun x => x + v) '' S) := by
  have h : (fun x => x + v) '' S = (fun x => x + (-v)) ⁻¹' S := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨x + -v, hx, by simp⟩
  rw [h]
  exact hS.preimage (continuous_id.add continuous_const).measurable

lemma sub_mem_orth_of_isMin_dist {n : ℕ} {U : Submodule ℝ (Euc n)} {x p : Euc n}
    (hmin : ∀ u ∈ U, ∀ t : ℝ, dist x p ≤ dist x (p + t • u)) :
    x - p ∈ Uᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  have hquad : ∀ t : ℝ, 0 ≤ -2 * t * ⟪u, x - p⟫ + t ^ 2 * ‖u‖ ^ 2 := fun t => by
    have hle : dist x p ^ 2 ≤ dist x (p + t • u) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (hmin u hu t) 2
    have hsub : x - (p + t • u) = (x - p) - t • u := by abel
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_sub_sq_real (x - p) (t • u),
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right, real_inner_comm] at hle
    linarith
  by_contra hne
  let t : ℝ := ⟪u, x - p⟫ / (‖u‖ ^ 2 + 1)
  have h1 := hquad t
  have hpos : 0 < ‖u‖ ^ 2 + 1 := by positivity
  have heq : -2 * t * ⟪u, x - p⟫ + t ^ 2 * ‖u‖ ^ 2 =
      -(⟪u, x - p⟫ ^ 2 * (‖u‖ ^ 2 + 2)) / (‖u‖ ^ 2 + 1) ^ 2 := by
    dsimp only [t]; field_simp; ring
  rw [heq] at h1
  have hneg : -(⟪u, x - p⟫ ^ 2 * (‖u‖ ^ 2 + 2)) / (‖u‖ ^ 2 + 1) ^ 2 < 0 := by
    apply div_neg_of_neg_of_pos
    · have : 0 < ⟪u, x - p⟫ ^ 2 := sq_pos_of_ne_zero hne
      nlinarith [sq_nonneg ‖u‖]
    · positivity
  linarith

/-- Conjugate subgroup `γ F γ⁻¹` inside `Γ`. -/
def conjSubgroup {n : ℕ} {Γ : Subgroup (EucIsom n)} (γ : Γ) (F : Subgroup Γ) : Subgroup Γ where
  carrier := {g : Γ | γ⁻¹ * g * γ ∈ F}
  one_mem' := by simp [F.one_mem]
  mul_mem' {a b} ha hb := by
    show γ⁻¹ * (a * b) * γ ∈ F
    have : γ⁻¹ * (a * b) * γ = (γ⁻¹ * a * γ) * (γ⁻¹ * b * γ) := by group
    rw [this]; exact F.mul_mem ha hb
  inv_mem' {a} ha := by
    show γ⁻¹ * a⁻¹ * γ ∈ F
    have : γ⁻¹ * a⁻¹ * γ = (γ⁻¹ * a * γ)⁻¹ := by group
    rw [this]; exact F.inv_mem ha

lemma isMaximalFinite_conjSubgroup {n : ℕ} {Γ : Subgroup (EucIsom n)} (γ : Γ)
    {F : Subgroup Γ} (hF : IsMaximalFinite Γ F) :
    IsMaximalFinite Γ (conjSubgroup γ F) := by
  refine ⟨(hF.1.image (fun g : Γ => γ * g * γ⁻¹)).subset
    (fun g hg => ⟨γ⁻¹ * g * γ, hg, by simp [mul_assoc]⟩), fun H hH hle => ?_⟩
  let H' : Subgroup Γ := conjSubgroup γ⁻¹ H
  have hH'fin : (H' : Set Γ).Finite :=
    (hH.image (fun g : Γ => γ⁻¹ * g * γ)).subset
      (fun g hg => ⟨γ * g * γ⁻¹, by simpa [H', conjSubgroup] using hg, by simp [mul_assoc]⟩)
  have hFle : F ≤ H' := fun g hg => by
    show (γ⁻¹)⁻¹ * g * γ⁻¹ ∈ H
    rw [inv_inv]
    exact hle (show γ⁻¹ * (γ * g * γ⁻¹) * γ ∈ F by simpa [mul_assoc] using hg)
  have hEq := hF.2 H' hH'fin hFle
  apply le_antisymm _ hle
  intro g hg
  show γ⁻¹ * g * γ ∈ F
  rw [← hEq]
  show (γ⁻¹)⁻¹ * (γ⁻¹ * g * γ) * γ⁻¹ ∈ H
  simpa [mul_assoc] using hg

lemma mem_fixSet_conjSubgroup {n : ℕ} {Γ : Subgroup (EucIsom n)} (γ : Γ)
    {F : Subgroup Γ} {p : Euc n} (hp : p ∈ fixSet F) :
    γ.1 p ∈ fixSet (conjSubgroup γ F) := by
  intro g hg
  have h1 := hp (γ⁻¹ * g * γ) hg
  change γ.1⁻¹ (g.1 (γ.1 p)) = p at h1
  have h2 := congrArg γ.1 h1
  simpa using h2

lemma mem_tildeS_image_of_mem {n : ℕ} {Γ : Subgroup (EucIsom n)} {c : MaxFiniteClasses Γ}
    (γ : Γ) {p : Euc n} (hp : p ∈ tildeS Γ c) : γ.1 p ∈ tildeS Γ c := by
  rcases hp with ⟨B, ⟨F, hF, hq, rfl⟩, hpF⟩
  have hF' := isMaximalFinite_conjSubgroup γ hF
  have hq' : Quotient.mk (conjSetoid Γ) ⟨conjSubgroup γ F, hF'⟩ = c := by
    rw [← hq]; exact Quotient.sound (isConjSubgroup_symm ⟨γ, fun _ => Iff.rfl⟩)
  exact ⟨fixSet (conjSubgroup γ F), ⟨conjSubgroup γ F, hF', hq', rfl⟩,
    mem_fixSet_conjSubgroup γ hpF⟩

/-! ### 1. Existence of a Lattice Basis and Fundamental Parallelotope Properties -/

/-- Every cocompact crystallographic group admits a `ℤ`-basis of `L(Γ)` that is an `ℝ`-basis of `Euc n`. -/
theorem exists_lattice_basis {n : ℕ} {Γ : Subgroup (EucIsom n)} (hΓ : IsCocompactCryst Γ) :
    ∃ b : Module.Basis (Fin n) ℝ (Euc n), IsLatticeBasis Γ b := by
  classical
  let L : Submodule ℤ (Euc n) := (transLattice Γ).toIntSubmodule
  have hdiscL : DiscreteTopology L := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    have hfin : ({v : Euc n | v ∈ transLattice Γ ∧ ‖v‖ ≤ 1}).Finite := by
      have h1 := hΓ.1 1
      refine ((h1.image (fun γ : Γ => γ.1 0))).subset ?_
      rintro v ⟨hv, hvn⟩
      refine ⟨⟨transIsom v, hv⟩, ?_, by simp [transIsom]⟩
      show ‖transIsom v 0‖ ≤ 1
      simpa [transIsom] using hvn
    have hfin' : ({v : Euc n | v ∈ transLattice Γ ∧ 0 < ‖v‖ ∧ ‖v‖ ≤ 1}).Finite :=
      hfin.subset fun v hv => ⟨hv.1, hv.2.2⟩
    let r : ℝ := if h : ({v : Euc n | v ∈ transLattice Γ ∧ 0 < ‖v‖ ∧ ‖v‖ ≤ 1}).Nonempty then
      (hfin'.toFinset.image (fun v => ‖v‖)).min' (by
        rcases h with ⟨v, hv⟩
        exact ⟨‖v‖, Finset.mem_image.mpr ⟨v, hfin'.mem_toFinset.mpr hv, rfl⟩⟩) / 2
      else 1
    have hrpos : 0 < r := by
      dsimp only [r]
      split_ifs with h
      · have hmem := Finset.min'_mem _ (by
          rcases h with ⟨v, hv⟩
          exact ⟨‖v‖, Finset.mem_image.mpr ⟨v, hfin'.mem_toFinset.mpr hv, rfl⟩⟩)
        rcases Finset.mem_image.mp hmem with ⟨v, hv, hveq⟩
        have hv' := hfin'.mem_toFinset.mp hv
        have hposv : 0 < ‖v‖ := hv'.2.1
        linarith [hveq, hposv]
      · norm_num
    have hopen : IsOpen (Subtype.val ⁻¹' Metric.ball (0 : Euc n) r : Set L) :=
      Metric.isOpen_ball.preimage continuous_subtype_val
    have heq : (Subtype.val ⁻¹' Metric.ball (0 : Euc n) r : Set L) = {0} := by
      ext ⟨v, hv⟩
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff,
        Subtype.ext_iff, ZeroMemClass.coe_zero]
      constructor
      · intro hvlt
        by_contra hvne
        have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
        have hrle1 : r ≤ 1 := by
          dsimp only [r]
          split_ifs with h
          · rcases h with ⟨w, hw⟩
            have hle := Finset.min'_le (hfin'.toFinset.image fun u => ‖u‖) ‖w‖
              (Finset.mem_image.mpr ⟨w, hfin'.mem_toFinset.mpr hw, rfl⟩)
            linarith [hw.2.2]
          · exact le_refl 1
        have hvle1 : ‖v‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hvlt hrle1)
        have hne : ({u : Euc n | u ∈ transLattice Γ ∧ 0 < ‖u‖ ∧ ‖u‖ ≤ 1}).Nonempty :=
          ⟨v, hv, hvpos, hvle1⟩
        have hmin : 2 * r ≤ ‖v‖ := by
          dsimp only [r]
          rw [dite_eq_left hne]
          have hle := Finset.min'_le (hfin'.toFinset.image fun u => ‖u‖) ‖v‖
            (Finset.mem_image.mpr ⟨v, hfin'.mem_toFinset.mpr ⟨hv, hvpos, hvle1⟩, rfl⟩)
          linarith
        linarith
      · intro hv0; rw [hv0, norm_zero]; exact hrpos
    rwa [← heq]
  have hZL : IsZLattice ℝ L := ⟨hΓ.2.1⟩
  have hfinL : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have hfreeL : Module.Free ℤ L := ZLattice.module_free ℝ L
  have hrank : Module.finrank ℤ L = n := by
    rw [ZLattice.rank ℝ L]
    simp [Euc]
  let bZ0 := Module.Free.chooseBasis ℤ L
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hrank]
  let e : Module.Free.ChooseBasisIndex ℤ L ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let bZ : Module.Basis (Fin n) ℤ L := bZ0.reindex e
  let bR : Module.Basis (Fin n) ℝ (Euc n) := bZ.ofZLatticeBasis ℝ L
  refine ⟨bR, fun v => ?_⟩
  constructor
  · intro hv
    let w : L := ⟨v, hv⟩
    have hw : v = ∑ i : Fin n, (bZ.repr w i : ℝ) • bR i := by
      have h1 : w = ∑ i : Fin n, bZ.repr w i • bZ i := (bZ.sum_repr w).symm
      have h2 := congrArg Subtype.val h1
      rw [AddSubmonoidClass.coe_finsetSum] at h2
      change v = ∑ i : Fin n, ((bZ.repr w i • bZ i : L) : Euc n) at h2
      rw [h2]
      apply Finset.sum_congr rfl
      intro i _
      change (bZ.repr w i : ℤ) • (bZ i : Euc n) = (bZ.repr w i : ℝ) • bR i
      rw [Int.cast_smul_eq_zsmul ℝ, Module.Basis.ofZLatticeBasis_apply]
    intro i
    refine ⟨bZ.repr w i, ?_⟩
    rw [hw, map_sum]
    simp [map_smul, Finsupp.single_apply]
  · intro hk
    choose k hk using hk
    have hv : v = ∑ i : Fin n, (k i : ℤ) • (bZ i : Euc n) := by
      have h1 : v = ∑ i : Fin n, bR.repr v i • bR i := (bR.sum_repr v).symm
      rw [h1]
      apply Finset.sum_congr rfl
      intro i _
      rw [hk i, Int.cast_smul_eq_zsmul ℝ, Module.Basis.ofZLatticeBasis_apply]
    rw [hv]
    exact (transLattice Γ).sum_mem fun i _ => (transLattice Γ).zsmul_mem (bZ i).2 (k i)

/-- `parallelotope b` is measurable, has positive finite Lebesgue measure, and is bounded. -/
theorem parallelotope_props {n : ℕ} (b : Module.Basis (Fin n) ℝ (Euc n)) :
    MeasurableSet (parallelotope b) ∧
    0 < volume (parallelotope b) ∧
    volume (parallelotope b) ≠ ⊤ ∧
    ∀ x ∈ parallelotope b, ‖x‖ ≤ ∑ i : Fin n, ‖b i‖ := by
  have hEq : parallelotope b = ZSpan.fundamentalDomain b := rfl
  have hmeas : MeasurableSet (parallelotope b) := by
    rw [hEq]
    exact ZSpan.fundamentalDomain_measurableSet b
  have hbd : ∀ x ∈ parallelotope b, ‖x‖ ≤ ∑ i : Fin n, ‖b i‖ := by
    intro x hx
    have hsum : x = ∑ i : Fin n, b.repr x i • b i := (b.sum_repr x).symm
    rw [hsum]
    calc ‖∑ i : Fin n, b.repr x i • b i‖
        ≤ ∑ i : Fin n, ‖b.repr x i • b i‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, |b.repr x i| * ‖b i‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin n, 1 * ‖b i‖ := by
          apply Finset.sum_le_sum
          intro i _
          have hi := hx i
          have habs : |b.repr x i| ≤ 1 := by
            rw [abs_of_nonneg hi.1]; exact le_of_lt hi.2
          exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ = ∑ i : Fin n, ‖b i‖ := by simp
  have hne_top : volume (parallelotope b) ≠ ⊤ := by
    have hsub : parallelotope b ⊆ Metric.closedBall 0 (∑ i : Fin n, ‖b i‖) := fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hbd x hx
    exact ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hsub)
  have hpos : 0 < volume (parallelotope b) := by
    let coord : Fin n → (Euc n →ₗ[ℝ] ℝ) := fun i =>
      { toFun := fun x => b.repr x i
        map_add' := fun x y => by simp
        map_smul' := fun c x => by simp }
    let U : Set (Euc n) := ⋂ i : Fin n, (coord i) ⁻¹' Set.Ioo (0 : ℝ) 1
    have hUopen : IsOpen U :=
      isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (coord i).continuous_of_finiteDimensional
    have hUne : U.Nonempty := by
      refine ⟨∑ i : Fin n, (1 / 2 : ℝ) • b i, ?_⟩
      simp only [U, coord, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioo, LinearMap.coe_mk,
        AddHom.coe_mk, map_sum, map_smul]
      intro i
      have hi : b.repr (∑ j : Fin n, (1 / 2 : ℝ) • b j) i = 1 / 2 := by
        simp [map_sum, map_smul, Finsupp.single_apply]
      have : (∑ j : Fin n, (1 / 2 : ℝ) • b.repr (b j)) i = 1 / 2 := by
        simp
      rw [this]
      constructor <;> norm_num
    have hUsub : U ⊆ parallelotope b := by
      intro x hx i
      have hi : b.repr x i ∈ Set.Ioo (0 : ℝ) 1 := (Set.mem_iInter.mp hx i)
      exact ⟨le_of_lt hi.1, hi.2⟩
    exact lt_of_lt_of_le (hUopen.measure_pos volume hUne) (measure_mono hUsub)
  exact ⟨hmeas, hpos, hne_top, hbd⟩

/-! ### 2. Countability and Closedness of `orbitFlats` and `tildeS` -/

/-- Any discrete subgroup of `Isom(E^n)` is countable. -/
theorem discrete_countable {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hdisc : IsDiscreteIsomGroup Γ) : Countable Γ := by
  have hunion : (Set.univ : Set Γ) = ⋃ m : ℕ, {γ : Γ | ‖γ.1 0‖ ≤ (m : ℝ)} := by
    ext γ
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨Nat.ceil ‖γ.1 0‖, Nat.le_ceil _⟩
  have hcnt : (Set.univ : Set Γ).Countable := by
    rw [hunion]
    exact Set.countable_iUnion fun m => (hdisc (m : ℝ)).countable
  exact Set.countable_univ_iff.mp hcnt

/-- `orbitFlats Γ c` is countable for any discrete `Γ`. -/
theorem orbitFlats_countable {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hdisc : IsDiscreteIsomGroup Γ) (c : MaxFiniteClasses Γ) :
    (orbitFlats Γ c).Countable := by
  induction c using Quotient.inductionOn' with
  | h F0 =>
    have hcnt : Countable Γ := discrete_countable hdisc
    have hsub : orbitFlats Γ (Quotient.mk (conjSetoid Γ) F0) ⊆
        Set.range (fun γ : Γ => γ.1 '' fixSet F0.1) := by
      rintro B ⟨F, hF, hq, rfl⟩
      rcases Quotient.exact hq with ⟨γ, hγ⟩
      refine ⟨γ⁻¹, ?_⟩
      ext x
      simp only [Set.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩ g hg
        have hg' : γ * g * γ⁻¹ ∈ F0.1 := (hγ (γ * g * γ⁻¹)).mpr (by simpa [mul_assoc] using hg)
        have hfy := hy (γ * g * γ⁻¹) hg'
        change γ.1 (g.1 (γ.1⁻¹ y)) = y at hfy
        have := congrArg (fun w => γ.1⁻¹ w) hfy
        simpa using this
      · intro hx
        refine ⟨γ.1 x, fun g hg => ?_, by simp⟩
        have hg' : γ⁻¹ * g * γ ∈ F := (hγ g).mp hg
        have hfx := hx (γ⁻¹ * g * γ) hg'
        change γ.1⁻¹ (g.1 (γ.1 x)) = x at hfx
        have := congrArg (fun w => γ.1 w) hfx
        simpa using this
    exact (Set.countable_range _).mono hsub

/-- Every fixed flat `fixSet F` is closed. -/
theorem isClosed_fixSet {n : ℕ} {Γ : Subgroup (EucIsom n)} (F : Subgroup Γ) :
    IsClosed (fixSet F) := by
  have heq : fixSet F = ⋂ g : F, {x : Euc n | g.1.1 x = x} := by
    ext x; simp [fixSet]
  rw [heq]
  exact isClosed_iInter fun g => isClosed_eq g.1.1.continuous continuous_id

/-- For cocompact crystallographic `Γ`, `tildeS Γ c` is nonempty, closed, and proximinal. -/
theorem tildeS_locally_finite_and_closed {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hΓ : IsCocompactCryst Γ) (c : MaxFiniteClasses Γ) :
    (tildeS Γ c).Nonempty ∧
    IsClosed (tildeS Γ c) ∧
    ∀ (x : Euc n), ∃ p ∈ tildeS Γ c, ∀ q ∈ tildeS Γ c, dist x p ≤ dist x q := by
  induction c using Quotient.inductionOn' with
  | h F0 =>
    rcases cartan_fixed_point F0.1 F0.2.1 with ⟨p0, hp0⟩
    have hF0B : fixSet F0.1 ∈ orbitFlats Γ (Quotient.mk (conjSetoid Γ) F0) :=
      ⟨F0.1, F0.2, rfl, rfl⟩
    have hne : (tildeS Γ (Quotient.mk (conjSetoid Γ) F0)).Nonempty :=
      ⟨p0, fixSet F0.1, hF0B, hp0⟩
    have hloc : ∀ R : ℝ,
        ({B ∈ orbitFlats Γ (Quotient.mk (conjSetoid Γ) F0) |
          (B ∩ Metric.closedBall 0 R).Nonempty}).Finite := by
      intro R
      let SR : Set Γ := {g : Γ | ‖g.1 0‖ ≤ 2 * max R 0}
      have hSRfin : SR.Finite := hΓ.1 (2 * max R 0)
      let Pfin : Set (Set Γ) := Set.powerset SR
      have hPfin : Pfin.Finite := hSRfin.powerset
      let mkFix : Set Γ → Set (Euc n) := fun S => {x : Euc n | ∀ g ∈ S, g.1 x = x}
      refine (hPfin.image mkFix).subset ?_
      rintro B ⟨⟨F, hF, _, rfl⟩, ⟨x, hxB, hxR⟩⟩
      refine ⟨(F : Set Γ), ?_, rfl⟩
      intro g hg
      show ‖g.1 0‖ ≤ 2 * max R 0
      have hgx : g.1 x = x := hxB g hg
      have h1 : dist (g.1 0) x = dist (0 : Euc n) x := by
        conv_lhs => rw [← hgx]; exact g.1.dist_eq 0 x
      have htri : dist (g.1 0) 0 ≤ dist (g.1 0) x + dist x 0 := dist_triangle _ _ _
      rw [h1, dist_comm x 0, dist_zero_right, dist_zero_left] at htri
      have hxnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hxR
      have hRm : R ≤ max R 0 := le_max_left R 0
      linarith
    have hclosed : IsClosed (tildeS Γ (Quotient.mk (conjSetoid Γ) F0)) := by
      rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro x hx
      let R : ℝ := ‖x‖ + 1
      have hfin := hloc R
      let U : Set (Euc n) := ⋃ B ∈ {B ∈ orbitFlats Γ (Quotient.mk (conjSetoid Γ) F0) |
          (B ∩ Metric.closedBall 0 R).Nonempty}, B
      have hUclosed : IsClosed U := hfin.isClosed_biUnion fun B hB => by
        rcases hB.1 with ⟨F, _, _, rfl⟩
        exact isClosed_fixSet F
      have hxU : x ∉ U := fun hx' => hx (by
        rcases Set.mem_iUnion₂.mp hx' with ⟨B, hB, hxB⟩
        exact ⟨B, hB.1, hxB⟩)
      rcases Metric.isOpen_iff.mp hUclosed.isOpen_compl x hxU with ⟨ε, hεpos, hεsub⟩
      refine ⟨min ε 1, lt_min hεpos zero_lt_one, fun y hy hyS => ?_⟩
      rcases hyS with ⟨B, hB, hyB⟩
      have hyd : dist y x < min ε 1 := Metric.mem_ball.mp hy
      have hyR : y ∈ Metric.closedBall (0 : Euc n) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hyd1 : dist y x < 1 := lt_of_lt_of_le hyd (min_le_right _ _)
        have htri : ‖y‖ ≤ ‖x‖ + dist y x := by
          have := norm_sub_le_norm_sub_add_norm_sub y x 0
          simp only [sub_zero, ← dist_eq_norm] at this
          linarith
        dsimp only [R]; linarith
      have hyU : y ∈ U := Set.mem_iUnion₂.mpr ⟨B, ⟨hB, ⟨y, hyB, hyR⟩⟩, hyB⟩
      have hyball : y ∈ Metric.ball x ε := Metric.mem_ball.mpr (lt_of_lt_of_le hyd (min_le_left _ _))
      exact hεsub hyball hyU
    refine ⟨hne, hclosed, fun x => ?_⟩
    rcases hne with ⟨q0, hq0⟩
    let K : Set (Euc n) := tildeS Γ (Quotient.mk (conjSetoid Γ) F0) ∩ Metric.closedBall x (dist x q0)
    have hKcomp : IsCompact K := (isCompact_closedBall x (dist x q0)).inter_left hclosed
    have hKne : K.Nonempty := ⟨q0, hq0, Metric.mem_closedBall.mpr (by rw [dist_comm])⟩
    rcases hKcomp.exists_isMinOn hKne (continuous_const.dist continuous_id).continuousOn with
      ⟨p, hpK, hpmin⟩
    refine ⟨p, hpK.1, fun q hq => ?_⟩
    by_cases hle : dist x q ≤ dist x q0
    · exact hpmin ⟨hq, by rwa [Metric.mem_closedBall, dist_comm]⟩
    · have hpq0 : dist x p ≤ dist x q0 := by
        have := hpK.2
        rwa [Metric.mem_closedBall, dist_comm] at this
      linarith

/-! ### 3. Amplified Midpoint Volume Floor (`C07`: Lemma 2.2) -/

/-- Orthogonal-projection dilation `T_B` acting as `1` on `U` and `2` on `Uᗮ`,
with determinant `2^(n - dim U)`. -/
noncomputable def dilationOnOrth {n : ℕ} (U : Submodule ℝ (Euc n)) :
    Euc n →ₗ[ℝ] Euc n :=
  LinearMap.id + Uᗮ.subtype.comp Uᗮ.orthogonalProjectionOnto.toLinearMap

theorem dilationOnOrth_apply {n : ℕ} (U : Submodule ℝ (Euc n)) (v : Euc n) :
    dilationOnOrth U v = v + (Uᗮ.orthogonalProjectionOnto v : Euc n) :=
  rfl

theorem dilationOnOrth_det {n : ℕ} (U : Submodule ℝ (Euc n)) :
    LinearMap.det (dilationOnOrth U) = (2 : ℝ) ^ (n - Module.finrank ℝ U) := by
  let bU := stdOrthonormalBasis ℝ U
  let bP := stdOrthonormalBasis ℝ Uᗮ
  let d1 := Module.finrank ℝ U
  let d2 := Module.finrank ℝ Uᗮ
  have hdsum : d1 + d2 = n := by
    have := Submodule.finrank_add_finrank_orthogonal U
    simpa [d1, d2, Euc] using this
  let eCompl : (U × Uᗮ) ≃ₗ[ℝ] Euc n := U.prodEquivOfIsCompl Uᗮ U.isCompl_orthogonal
  let b : Module.Basis (Fin d1 ⊕ Fin d2) ℝ (Euc n) :=
    (bU.toBasis.prod bP.toBasis).map eCompl
  rw [← LinearMap.det_toMatrix b]
  have hdiag : LinearMap.toMatrix b b (dilationOnOrth U) =
      Matrix.diagonal (Sum.elim (fun _ : Fin d1 => (1 : ℝ)) (fun _ : Fin d2 => (2 : ℝ))) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    rcases j with j1 | j2
    · have hbj : b (Sum.inl j1) = (bU j1 : Euc n) := by
        simp [b, eCompl]
      have horth : Uᗮ.orthogonalProjectionOnto (b (Sum.inl j1)) = 0 := by
        rw [hbj]
        exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
          (by rw [Submodule.orthogonal_orthogonal]; exact (bU j1).2)
      have hTv : dilationOnOrth U (b (Sum.inl j1)) = b (Sum.inl j1) := by
        rw [dilationOnOrth_apply, horth]; simp
      rw [hTv, b.repr_self, Finsupp.single_apply]
      by_cases hij : Sum.inl j1 = i
      · subst hij; simp
      · have hne : i ≠ Sum.inl j1 := Ne.symm hij
        simp [hij, hne]
    · have hbj : b (Sum.inr j2) = (bP j2 : Euc n) := by
        simp [b, eCompl]
      have horth : (Uᗮ.orthogonalProjectionOnto (b (Sum.inr j2)) : Euc n) = b (Sum.inr j2) := by
        rw [hbj]
        exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (bP j2))
      have hTv : dilationOnOrth U (b (Sum.inr j2)) = (2 : ℝ) • b (Sum.inr j2) := by
        rw [dilationOnOrth_apply, horth, two_smul]
      rw [hTv, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
      by_cases hij : Sum.inr j2 = i
      · subst hij; simp
      · have hne : i ≠ Sum.inr j2 := Ne.symm hij
        simp [hij, hne]
  rw [hdiag, Matrix.det_diagonal, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    one_pow, one_mul]
  congr 1
  omega

/-- Unique nearest-point lemma (part 1 of Lemma 2.2) via the Euclidean parallelogram identity. -/
theorem lem_2_2_unique_nearest {n : ℕ} (Γ : Subgroup (EucIsom n)) (c : MaxFiniteClasses Γ)
    {z : Euc n} (hz : z ∈ tildeW Γ c) :
    ∃! p : Euc n, p ∈ tildeS Γ c ∧ ∀ q ∈ tildeS Γ c, dist z p ≤ dist z q := by
  rcases hz with ⟨x, p, hpS, hpmin, rfl⟩
  refine ⟨p, ⟨hpS, fun q hq => ?_⟩, fun q ⟨hqS, hqmin⟩ => ?_⟩
  · have hxz : dist x ((1 / 2 : ℝ) • (p + x)) = dist ((1 / 2 : ℝ) • (p + x)) p := by
      rw [dist_eq_norm, dist_eq_norm]
      have h1 : x - (1 / 2 : ℝ) • (p + x) = (1 / 2 : ℝ) • (p + x) - p := by
        rw [smul_add]; module
      rw [h1]
    have h2 : dist x p = 2 * dist ((1 / 2 : ℝ) • (p + x)) p := by
      rw [dist_eq_norm, dist_eq_norm]
      have h1 : x - p = (2 : ℝ) • ((1 / 2 : ℝ) • (p + x) - p) := by
        rw [smul_sub, smul_add]; module
      rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have htri := dist_triangle x ((1 / 2 : ℝ) • (p + x)) q
    have hle := hpmin q hq
    linarith
  · have hle1 : dist ((1 / 2 : ℝ) • (p + x)) p ≤ dist ((1 / 2 : ℝ) • (p + x)) q := by
      have hxz : dist x ((1 / 2 : ℝ) • (p + x)) = dist ((1 / 2 : ℝ) • (p + x)) p := by
        rw [dist_eq_norm, dist_eq_norm]
        have h1 : x - (1 / 2 : ℝ) • (p + x) = (1 / 2 : ℝ) • (p + x) - p := by
          rw [smul_add]; module
        rw [h1]
      have h2 : dist x p = 2 * dist ((1 / 2 : ℝ) • (p + x)) p := by
        rw [dist_eq_norm, dist_eq_norm]
        have h1 : x - p = (2 : ℝ) • ((1 / 2 : ℝ) • (p + x) - p) := by
          rw [smul_sub, smul_add]; module
        rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have htri := dist_triangle x ((1 / 2 : ℝ) • (p + x)) q
      linarith [hpmin q hqS]
    have hle2 : dist ((1 / 2 : ℝ) • (p + x)) q ≤ dist ((1 / 2 : ℝ) • (p + x)) p := hqmin p hpS
    have heq : dist ((1 / 2 : ℝ) • (p + x)) q = dist ((1 / 2 : ℝ) • (p + x)) p := le_antisymm hle2 hle1
    let z := (1 / 2 : ℝ) • (p + x)
    have hpar : ‖(z - q) + (z - p)‖ ^ 2 + ‖(z - q) - (z - p)‖ ^ 2 =
        2 * ‖z - q‖ ^ 2 + 2 * ‖z - p‖ ^ 2 := by
      have h := parallelogram_law_with_norm ℝ (z - q) (z - p)
      nlinarith
    have hx1 : (z - q) + (z - p) = x - q := by dsimp only [z]; rw [smul_add]; module
    have hx2 : (z - q) - (z - p) = p - q := by abel
    have hxp : ‖x - p‖ = 2 * ‖z - p‖ := by
      have h1 : x - p = (2 : ℝ) • (z - p) := by dsimp only [z]; rw [smul_add]; module
      rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hzqp : ‖z - q‖ = ‖z - p‖ := by simpa [dist_eq_norm, z] using heq
    have hxq : ‖x - p‖ ≤ ‖x - q‖ := by simpa [dist_eq_norm] using hpmin q hqS
    rw [hx1, hx2, hzqp] at hpar
    have hsq : ‖x - p‖ ^ 2 ≤ ‖x - q‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hxq 2
    have hxp2 : ‖x - p‖ ^ 2 = 4 * ‖z - p‖ ^ 2 := by rw [hxp]; ring
    have hpq0 : ‖p - q‖ ^ 2 ≤ 0 := by linarith
    have hpqn : ‖p - q‖ = 0 := by nlinarith [norm_nonneg (p - q)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hpqn)).symm

/-- Each per-flat midpoint cell `W̃_c(B)` is closed (hence measurable). -/
theorem tildeWFlat_measurableSet {n : ℕ} (Γ : Subgroup (EucIsom n)) (c : MaxFiniteClasses Γ)
    (B : orbitFlats Γ c) : MeasurableSet (tildeWFlat Γ c B.1) := by
  rcases B with ⟨B, ⟨F, hF, hqC, rfl⟩⟩
  rcases cartan_fixed_point F hF.1 with ⟨b₀, hb₀⟩
  let U := fixDir F
  let projB : Euc n → Euc n := fun z => b₀ + (U.orthogonalProjectionOnto (z - b₀) : Euc n)
  let phiB : Euc n → Euc n := fun z => b₀ + dilationOnOrth U (z - b₀)
  have hchar : tildeWFlat Γ c (fixSet F) =
      ⋂ q : {q : Euc n // q ∈ tildeS Γ c}, {z : Euc n | dist (phiB z) (projB z) ≤ dist (phiB z) q.1} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, p, hpB, hpmin, rfl⟩ ⟨q, hq⟩
      have hpb : p - b₀ ∈ U := (mem_fixSet_iff_sub_mem_fixDir F hb₀).mp hpB
      have hxp_orth : x - p ∈ Uᗮ := sub_mem_orth_of_isMin_dist fun u hu t => by
        have hpt : p + t • u ∈ fixSet F := by
          rw [mem_fixSet_iff_sub_mem_fixDir F hb₀]
          have : p + t • u - b₀ = (p - b₀) + t • u := by abel
          rw [this]; exact U.add_mem hpb (U.smul_mem t hu)
        exact hpmin _ ⟨fixSet F, ⟨F, hF, hqC, rfl⟩, hpt⟩
      have hzsub : (1 / 2 : ℝ) • (p + x) - b₀ = (p - b₀) + (1 / 2 : ℝ) • (x - p) := by
        rw [smul_add, smul_sub]; module
      have hproj : projB ((1 / 2 : ℝ) • (p + x)) = p := by
        dsimp only [projB]
        rw [hzsub, map_add, map_smul]
        have h1 : (U.orthogonalProjectionOnto (p - b₀) : Euc n) = p - b₀ :=
          congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨p - b₀, hpb⟩)
        have h2 : U.orthogonalProjectionOnto (x - p) = 0 :=
          Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hxp_orth
        rw [Submodule.coe_add, h1, h2, smul_zero, ZeroMemClass.coe_zero, add_zero, add_sub_cancel]
      have hphi : phiB ((1 / 2 : ℝ) • (p + x)) = x := by
        dsimp only [phiB]
        rw [dilationOnOrth_apply, hzsub, map_add, map_smul]
        have h1 : Uᗮ.orthogonalProjectionOnto (p - b₀) = 0 :=
          Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
            (by rw [Submodule.orthogonal_orthogonal]; exact hpb)
        have h2 : (Uᗮ.orthogonalProjectionOnto (x - p) : Euc n) = x - p :=
          congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x - p, hxp_orth⟩)
        rw [h1, zero_add, SetLike.val_smul, h2]
        module
      rw [hphi, hproj]
      exact hpmin q hq
    · intro hmin
      refine ⟨phiB z, projB z, ?_, fun q hq => hmin ⟨q, hq⟩, ?_⟩
      · rw [mem_fixSet_iff_sub_mem_fixDir F hb₀]
        dsimp only [projB]
        rw [add_sub_cancel_left]
        exact (U.orthogonalProjectionOnto (z - b₀)).2
      · dsimp only [phiB, projB]
        rw [dilationOnOrth_apply]
        have hdecomp := proj_add_proj_orth U (z - b₀)
        have hsum : (b₀ + (U.orthogonalProjectionOnto (z - b₀) : Euc n)) +
            (b₀ + ((z - b₀) + (Uᗮ.orthogonalProjectionOnto (z - b₀) : Euc n))) =
            (2 : ℝ) • z := by
          calc _ = (2 : ℝ) • b₀ + (z - b₀) + ((U.orthogonalProjectionOnto (z - b₀) : Euc n) +
                  (Uᗮ.orthogonalProjectionOnto (z - b₀) : Euc n)) := by module
            _ = (2 : ℝ) • b₀ + (z - b₀) + (z - b₀) := by rw [hdecomp]
            _ = (2 : ℝ) • z := by module
        rw [hsum]; module
  rw [hchar]
  have hcl : IsClosed (⋂ q : {q : Euc n // q ∈ tildeS Γ c},
      {z : Euc n | dist (phiB z) (projB z) ≤ dist (phiB z) q.1}) := by
    refine isClosed_iInter fun q => isClosed_le ?_ ?_
    · exact (continuous_const.add ((dilationOnOrth U).continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const))).dist
        (continuous_const.add (continuous_subtype_val.comp
          (U.orthogonalProjectionOnto.continuous.comp (continuous_id.sub continuous_const))))
    · exact (continuous_const.add ((dilationOnOrth U).continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const))).dist continuous_const
  exact hcl.measurableSet

/-- **C07 (`lem_2_2_midpoint_vol_floor`):** unique nearest point and amplified midpoint volume floor. -/
theorem lem_2_2_midpoint_vol_floor_proved {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ)
    (b : Module.Basis (Fin n) ℝ (Euc n)) (hb : IsLatticeBasis Γ b)
    (c : MaxFiniteClasses Γ) :
    (∀ z ∈ tildeW Γ c, ∃! p : Euc n, p ∈ tildeS Γ c ∧
      ∀ q ∈ tildeS Γ c, dist z p ≤ dist z q) ∧
    ((2 : ENNReal) ^ classDim c) * volume (parallelotope b) ≤
      ((2 : ENNReal) ^ n) * volume (tildeW Γ c ∩ parallelotope b) := by
  refine ⟨fun z hz => lem_2_2_unique_nearest Γ c hz, ?_⟩
  rcases parallelotope_props b with ⟨hPmeas, hPpos, hPneTop, hPbd⟩
  rcases tildeS_locally_finite_and_closed hΓ c with ⟨⟨p0, hp0S⟩, hSclosed, hSnearest⟩
  let D : ℝ := ∑ i : Fin n, ‖b i‖
  have hDnonneg : 0 ≤ D := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let C : ℝ := D + ‖p0‖ + 1
  have hCpos : 0 < C := by linarith [norm_nonneg p0]
  have hS_L_inv : ∀ v ∈ transLattice Γ, ∀ q ∈ tildeS Γ c, q + v ∈ tildeS Γ c :=
    fun v hv q hq => mem_tildeS_image_of_mem (⟨transIsom v, hv⟩ : Γ) hq
  have hW_L_inv : ∀ v ∈ transLattice Γ, ∀ z ∈ tildeW Γ c, z + v ∈ tildeW Γ c := by
    intro v hv z ⟨x, p, hpS, hpmin, hz⟩
    refine ⟨x + v, p + v, hS_L_inv v hv p hpS, fun q hq => ?_, ?_⟩
    · have hqv : q + (-v) ∈ tildeS Γ c := hS_L_inv (-v) ((transLattice Γ).neg_mem hv) q hq
      have h1 := hpmin (q + (-v)) hqv
      simpa [dist_eq_norm, add_sub_add_right_eq_sub, sub_eq_add_neg, add_assoc] using h1
    · rw [hz, smul_add, smul_add]; module
  have hdist_le_C : ∀ x : Euc n, ∃ p ∈ tildeS Γ c, dist x p ≤ C := by
    intro x
    let k : Fin n → ℤ := fun i => Int.floor (b.repr (x - p0) i)
    let v : Euc n := ∑ i : Fin n, (k i : ℝ) • b i
    have hvL : v ∈ transLattice Γ := (hb v).mpr fun i => ⟨k i, by
      simp [v, map_sum, map_smul, Finsupp.single_apply]⟩
    have hrem : (x - p0) - v ∈ parallelotope b := by
      intro i
      have hri : b.repr v i = (k i : ℝ) := by simp [v, map_sum, map_smul, Finsupp.single_apply]
      rw [map_sub, Finsupp.sub_apply, hri]
      exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    refine ⟨p0 + v, hS_L_inv v hvL p0 hp0S, ?_⟩
    have heq : x - (p0 + v) = (x - p0) - v := by abel
    rw [dist_eq_norm, heq]
    have hle := hPbd _ hrem
    dsimp only [C, D]
    linarith [norm_nonneg p0]
  have hWFlat_disj : Pairwise (fun (B₁ B₂ : orbitFlats Γ c) =>
      Disjoint (tildeWFlat Γ c B₁.1) (tildeWFlat Γ c B₂.1)) := by
    intro B₁ B₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rcases hz₁ with ⟨x₁, p₁, hp₁B, hp₁min, hz₁⟩
    rcases hz₂ with ⟨x₂, p₂, hp₂B, hp₂min, hz₂⟩
    have hzW : z ∈ tildeW Γ c := ⟨x₁, p₁, ⟨B₁.1, B₁.2, hp₁B⟩, hp₁min, hz₁⟩
    rcases lem_2_2_unique_nearest Γ c hzW with ⟨p, _, hpuniq⟩
    have h1 : p₁ = p := hpuniq p₁ ⟨⟨B₁.1, B₁.2, hp₁B⟩, fun q hq => by
      have hxz : dist x₁ z = dist z p₁ := by
        rw [hz₁, dist_eq_norm, dist_eq_norm]
        have : x₁ - (1 / 2 : ℝ) • (p₁ + x₁) = (1 / 2 : ℝ) • (p₁ + x₁) - p₁ := by rw [smul_add]; module
        rw [this]
      have h2 : dist x₁ p₁ = 2 * dist z p₁ := by
        rw [hz₁, dist_eq_norm, dist_eq_norm]
        have : x₁ - p₁ = (2 : ℝ) • ((1 / 2 : ℝ) • (p₁ + x₁) - p₁) := by rw [smul_sub, smul_add]; module
        rw [this, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [dist_triangle x₁ z q, hp₁min q hq]⟩
    have h2 : p₂ = p := hpuniq p₂ ⟨⟨B₂.1, B₂.2, hp₂B⟩, fun q hq => by
      have hxz : dist x₂ z = dist z p₂ := by
        rw [hz₂, dist_eq_norm, dist_eq_norm]
        have : x₂ - (1 / 2 : ℝ) • (p₂ + x₂) = (1 / 2 : ℝ) • (p₂ + x₂) - p₂ := by rw [smul_add]; module
        rw [this]
      have h2' : dist x₂ p₂ = 2 * dist z p₂ := by
        rw [hz₂, dist_eq_norm, dist_eq_norm]
        have : x₂ - p₂ = (2 : ℝ) • ((1 / 2 : ℝ) • (p₂ + x₂) - p₂) := by rw [smul_sub, smul_add]; module
        rw [this, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [dist_triangle x₂ z q, hp₂min q hq]⟩
    have hpeq : p₁ = p₂ := h1.trans h2.symm
    have hdisj := distinct_lifts_disjoint_proved Γ hΓ.1 B₁.2 B₂.2 (fun h => hne (Subtype.ext h))
    exact Set.disjoint_left.mp hdisj hp₁B (hpeq ▸ hp₂B)
  have hball_ineq : ∀ R : ℝ, 0 < R →
      ((2 : ENNReal) ^ classDim c) * volume (Metric.closedBall (0 : Euc n) R) * volume (parallelotope b) ≤
      ((2 : ENNReal) ^ n) * volume (Metric.closedBall (0 : Euc n) (R + C + 2 * D)) *
        volume (tildeW Γ c ∩ parallelotope b) := by
    intro R hRpos
    have hcntFlats : Countable (orbitFlats Γ c) := orbitFlats_countable hΓ.1 c
    have hcov : volume (Metric.closedBall (0 : Euc n) R) ≤
        ((2 : ENNReal) ^ (n - classDim c)) *
          volume (tildeW Γ c ∩ Metric.closedBall (0 : Euc n) (R + C)) := by
      have hphi_each : ∀ B : orbitFlats Γ c, ∃ (phiB : Euc n → Euc n),
          (∀ S : Set (Euc n), volume (phiB '' S) = ((2 : ENNReal) ^ (n - classDim c)) * volume S) ∧
          (∀ (x p : Euc n), p ∈ B.1 → (∀ q ∈ tildeS Γ c, dist x p ≤ dist x q) →
            phiB ((1 / 2 : ℝ) • (p + x)) = x) := by
        rintro ⟨B, ⟨F, hF, hqC, rfl⟩⟩
        rcases cartan_fixed_point F hF.1 with ⟨b₀, hb₀⟩
        let U := fixDir F
        let phiB : Euc n → Euc n := fun z => b₀ + dilationOnOrth U (z - b₀)
        have hdim : Module.finrank ℝ U = classDim c := by
          rw [← hqC]; rfl
        refine ⟨phiB, fun S => ?_, fun x p hpB hpmin => ?_⟩
        · have hEqImg : phiB '' S =
              (fun y => y + b₀) '' (dilationOnOrth U '' ((fun y => y + (-b₀)) '' S)) := by
            ext y
            simp only [Set.mem_image, phiB, sub_eq_add_neg]
            constructor
            · rintro ⟨z, hz, rfl⟩
              exact ⟨dilationOnOrth U (z + -b₀), ⟨z + -b₀, ⟨z, hz, rfl⟩, rfl⟩, add_comm _ _⟩
            · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
              exact ⟨z, hz, add_comm _ _⟩
          rw [hEqImg, volume_image_add_right, Measure.addHaar_image_linearMap,
            volume_image_add_right, dilationOnOrth_det, hdim,
            abs_of_nonneg (by positivity)]
          congr 1
          rw [ENNReal.ofReal_pow (by norm_num)]
          norm_num
        · have hpb : p - b₀ ∈ U := (mem_fixSet_iff_sub_mem_fixDir F hb₀).mp hpB
          have hxp_orth : x - p ∈ Uᗮ := sub_mem_orth_of_isMin_dist fun u hu t => by
            have hpt : p + t • u ∈ fixSet F := by
              rw [mem_fixSet_iff_sub_mem_fixDir F hb₀]
              have : p + t • u - b₀ = (p - b₀) + t • u := by abel
              rw [this]; exact U.add_mem hpb (U.smul_mem t hu)
            exact hpmin _ ⟨fixSet F, ⟨F, hF, hqC, rfl⟩, hpt⟩
          have hzsub : (1 / 2 : ℝ) • (p + x) - b₀ = (p - b₀) + (1 / 2 : ℝ) • (x - p) := by
            rw [smul_add, smul_sub]; module
          dsimp only [phiB]
          rw [dilationOnOrth_apply, hzsub, map_add, map_smul]
          have h1 : Uᗮ.orthogonalProjectionOnto (p - b₀) = 0 :=
            Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
              (by rw [Submodule.orthogonal_orthogonal]; exact hpb)
          have h2 : (Uᗮ.orthogonalProjectionOnto (x - p) : Euc n) = x - p :=
            congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x - p, hxp_orth⟩)
          rw [h1, zero_add, SetLike.val_smul, h2]
          module
      choose phiB hphiVol hphiApp using hphi_each
      have hsub : Metric.closedBall (0 : Euc n) R ⊆
          ⋃ B : orbitFlats Γ c, phiB B '' (tildeWFlat Γ c B.1 ∩ Metric.closedBall 0 (R + C)) := by
        intro x hxR
        rcases hSnearest x with ⟨p, hpS, hpmin⟩
        rcases hpS with ⟨B, hB, hpB⟩
        refine Set.mem_iUnion.mpr ⟨⟨B, hB⟩, (1 / 2 : ℝ) • (p + x), ⟨⟨x, p, hpB, hpmin, rfl⟩, ?_⟩,
          hphiApp ⟨B, hB⟩ x p hpB hpmin⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        rcases hdist_le_C x with ⟨q, hqS, hxq⟩
        have hxp : dist x p ≤ C := le_trans (hpmin q hqS) hxq
        have hzsub : (1 / 2 : ℝ) • (p + x) = x + (1 / 2 : ℝ) • (p - x) := by rw [smul_add, smul_sub]; module
        rw [hzsub]
        have hxnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hxR
        calc ‖x + (1 / 2 : ℝ) • (p - x)‖
            ≤ ‖x‖ + ‖(1 / 2 : ℝ) • (p - x)‖ := norm_add_le _ _
          _ = ‖x‖ + (1 / 2 : ℝ) * dist x p := by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num), dist_comm, dist_eq_norm]
          _ ≤ R + C := by linarith
      calc volume (Metric.closedBall (0 : Euc n) R)
          ≤ volume (⋃ B : orbitFlats Γ c, phiB B '' (tildeWFlat Γ c B.1 ∩ Metric.closedBall 0 (R + C))) :=
            measure_mono hsub
        _ ≤ ∑' B : orbitFlats Γ c, volume (phiB B '' (tildeWFlat Γ c B.1 ∩ Metric.closedBall 0 (R + C))) :=
            measure_iUnion_le _
        _ = ∑' B : orbitFlats Γ c, ((2 : ENNReal) ^ (n - classDim c)) *
              volume (tildeWFlat Γ c B.1 ∩ Metric.closedBall 0 (R + C)) := by
            simp_rw [hphiVol]
        _ = ((2 : ENNReal) ^ (n - classDim c)) *
              ∑' B : orbitFlats Γ c, volume (tildeWFlat Γ c B.1 ∩ Metric.closedBall 0 (R + C)) := by
            rw [ENNReal.tsum_mul_left]
        _ = ((2 : ENNReal) ^ (n - classDim c)) *
              volume (⋃ B : orbitFlats Γ c, (tildeWFlat Γ c B.1 ∩ Metric.closedBall 0 (R + C))) := by
            rw [measure_iUnion]
            · intro B₁ B₂ hne
              exact (hWFlat_disj hne).mono Set.inter_subset_left Set.inter_subset_left
            · intro B
              exact (tildeWFlat_measurableSet Γ c B).inter measurableSet_closedBall
        _ = ((2 : ENNReal) ^ (n - classDim c)) *
              volume (tildeW Γ c ∩ Metric.closedBall 0 (R + C)) := by
            congr 2
            ext z
            simp only [Set.mem_iUnion, Set.mem_inter_iff, tildeW, tildeWFlat, tildeS, Set.mem_sUnion]
            constructor
            · rintro ⟨B, ⟨x, p, hpB, hpmin, rfl⟩, hball⟩
              exact ⟨⟨x, p, ⟨B.1, B.2, hpB⟩, hpmin, rfl⟩, hball⟩
            · rintro ⟨⟨x, p, ⟨B, hB, hpB⟩, hpmin, rfl⟩, hball⟩
              exact ⟨⟨B, hB⟩, ⟨x, p, hpB, hpmin, rfl⟩, hball⟩
    let lvec : (Fin n → ℤ) → Euc n := fun k => ∑ i : Fin n, (k i : ℝ) • b i
    have hlmem : ∀ k : Fin n → ℤ, lvec k ∈ transLattice Γ := fun k =>
      (hb (lvec k)).mpr fun i => ⟨k i, by simp [lvec, map_sum, map_smul, Finsupp.single_apply]⟩
    let Pk : (Fin n → ℤ) → Set (Euc n) := fun k => (fun x => x + lvec k) '' parallelotope b
    let KR : Set (Fin n → ℤ) := {k | (Pk k ∩ Metric.closedBall (0 : Euc n) (R + C)).Nonempty}
    have hPk_sub : ∀ k ∈ KR, Pk k ⊆ Metric.closedBall (0 : Euc n) (R + C + 2 * D) := by
      rintro k ⟨y, ⟨u, huP, rfl⟩, hyball⟩ _ ⟨v, hvP, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hyball ⊢
      have hdiff : ‖(v + lvec k) - (u + lvec k)‖ ≤ 2 * D := by
        rw [add_sub_add_right_eq_sub]
        calc ‖v - u‖ ≤ ‖v‖ + ‖u‖ := norm_sub_le v u
          _ ≤ D + D := add_le_add (hPbd v hvP) (hPbd u huP)
          _ = 2 * D := by ring
      calc ‖v + lvec k‖ = ‖(u + lvec k) + ((v + lvec k) - (u + lvec k))‖ := by abel_nf
        _ ≤ ‖u + lvec k‖ + ‖(v + lvec k) - (u + lvec k)‖ := norm_add_le _ _
        _ ≤ (R + C) + 2 * D := add_le_add hyball hdiff
    have hKRfin : KR.Finite := by
      have hdisc := hΓ.1 (R + C + 2 * D)
      have hinj : Function.Injective (fun k : Fin n → ℤ => (⟨transIsom (lvec k), hlmem k⟩ : Γ)) := by
        intro k₁ k₂ h
        have hv : lvec k₁ = lvec k₂ := transIsom_injective (congrArg Subtype.val h)
        ext i
        have := congrArg (fun w : Euc n => b.repr w i) hv
        simp only [lvec, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
          Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte] at this
        exact_mod_cast this
      refine (hdisc.preimage hinj.injOn).subset ?_
      intro k hk
      show ‖transIsom (lvec k) 0‖ ≤ R + C + 2 * D
      have h0P : (0 : Euc n) ∈ parallelotope b := fun i => by simp
      have hlP : lvec k ∈ Pk k := ⟨0, h0P, by simp⟩
      have hball := hPk_sub k hk hlP
      simpa [transIsom, Metric.mem_closedBall, dist_zero_right] using hball
    let KRfs : Finset (Fin n → ℤ) := hKRfin.toFinset
    have hPk_disj : Pairwise (fun k₁ k₂ : Fin n → ℤ => Disjoint (Pk k₁) (Pk k₂)) := by
      intro k₁ k₂ hne
      rw [Set.disjoint_left]
      rintro x ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
      apply hne
      ext i
      have hrepr := congrArg (fun w : Euc n => b.repr w i) heq
      simp only [map_add, Finsupp.add_apply, lvec, map_sum, map_smul, Finsupp.coe_finsetSum,
        Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
        Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hrepr
      have h1 := hu₁ i; have h2 := hu₂ i
      have hlt1 : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 := by linarith
      have hlt2 : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 := by linarith
      have hi1 : k₁ i < k₂ i + 1 := by exact_mod_cast hlt1
      have hi2 : k₂ i < k₁ i + 1 := by exact_mod_cast hlt2
      omega
    have hW_ball_le : volume (tildeW Γ c ∩ Metric.closedBall 0 (R + C)) ≤
        (KRfs.card : ENNReal) * volume (tildeW Γ c ∩ parallelotope b) := by
      have hsub : tildeW Γ c ∩ Metric.closedBall 0 (R + C) ⊆
          ⋃ k ∈ KRfs, (tildeW Γ c ∩ Pk k) := by
        intro z ⟨hzW, hzR⟩
        let k : Fin n → ℤ := fun i => Int.floor (b.repr z i)
        have hrem : z - lvec k ∈ parallelotope b := fun i => by
          rw [map_sub, Finsupp.sub_apply]
          have hri : b.repr (lvec k) i = (k i : ℝ) := by
            simp [lvec, map_sum, map_smul, Finsupp.single_apply]
          rw [hri]
          exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
        have hzPk : z ∈ Pk k := ⟨z - lvec k, hrem, sub_add_cancel z (lvec k)⟩
        have hkKR : k ∈ KRfs := hKRfin.mem_toFinset.mpr ⟨z, hzPk, hzR⟩
        exact Set.mem_iUnion₂.mpr ⟨k, hkKR, hzW, hzPk⟩
      calc volume (tildeW Γ c ∩ Metric.closedBall 0 (R + C))
          ≤ volume (⋃ k ∈ KRfs, (tildeW Γ c ∩ Pk k)) := measure_mono hsub
        _ ≤ ∑ k ∈ KRfs, volume (tildeW Γ c ∩ Pk k) := measure_biUnion_finset_le _ _
        _ = ∑ k ∈ KRfs, volume (tildeW Γ c ∩ parallelotope b) := by
            apply Finset.sum_congr rfl
            intro k _
            have hshift : tildeW Γ c ∩ Pk k = (fun x => x + lvec k) '' (tildeW Γ c ∩ parallelotope b) := by
              ext y
              simp only [Set.mem_inter_iff, Set.mem_image, Pk]
              constructor
              · rintro ⟨hyW, u, huP, rfl⟩
                have huW : u ∈ tildeW Γ c := by
                  have := hW_L_inv (-lvec k) ((transLattice Γ).neg_mem (hlmem k)) (u + lvec k) hyW
                  simpa using this
                exact ⟨u, ⟨huW, huP⟩, rfl⟩
              · rintro ⟨u, ⟨huW, huP⟩, rfl⟩
                exact ⟨hW_L_inv (lvec k) (hlmem k) u huW, u, huP, rfl⟩
            rw [hshift, volume_image_add_right]
        _ = (KRfs.card : ENNReal) * volume (tildeW Γ c ∩ parallelotope b) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hKR_vol_le : (KRfs.card : ENNReal) * volume (parallelotope b) ≤
        volume (Metric.closedBall (0 : Euc n) (R + C + 2 * D)) := by
      have hsum : (KRfs.card : ENNReal) * volume (parallelotope b) =
          volume (⋃ k ∈ KRfs, Pk k) := by
        rw [measure_biUnion_finset]
        · have : ∑ k ∈ KRfs, volume (Pk k) = ∑ _k ∈ KRfs, volume (parallelotope b) :=
            Finset.sum_congr rfl fun k _ => volume_image_add_right (parallelotope b) (lvec k)
          rw [this, Finset.sum_const, nsmul_eq_mul]
        · intro k₁ _ k₂ _ hne; exact hPk_disj hne
        · intro k _; exact measurableSet_image_add_right hPmeas (lvec k)
      rw [hsum]
      exact measure_mono (Set.iUnion₂_subset fun k hk => hPk_sub k (hKRfin.mem_toFinset.mp hk))
    have hdle : classDim c ≤ n := by
      induction c using Quotient.inductionOn' with
      | h F =>
        change Module.finrank ℝ (fixDir F.1) ≤ n
        simpa [Euc] using Submodule.finrank_le (fixDir F.1)
    have hpow : ((2 : ENNReal) ^ classDim c) * ((2 : ENNReal) ^ (n - classDim c)) = (2 : ENNReal) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hdle]
    calc ((2 : ENNReal) ^ classDim c) * volume (Metric.closedBall (0 : Euc n) R) * volume (parallelotope b)
        ≤ ((2 : ENNReal) ^ classDim c) *
            (((2 : ENNReal) ^ (n - classDim c)) * volume (tildeW Γ c ∩ Metric.closedBall 0 (R + C))) *
            volume (parallelotope b) := by
          gcongr
      _ = ((2 : ENNReal) ^ n) * volume (tildeW Γ c ∩ Metric.closedBall 0 (R + C)) * volume (parallelotope b) := by
          rw [← mul_assoc ((2 : ENNReal) ^ classDim c), hpow]
      _ ≤ ((2 : ENNReal) ^ n) * ((KRfs.card : ENNReal) * volume (tildeW Γ c ∩ parallelotope b)) *
            volume (parallelotope b) := by
          gcongr
      _ = ((2 : ENNReal) ^ n) * ((KRfs.card : ENNReal) * volume (parallelotope b)) *
            volume (tildeW Γ c ∩ parallelotope b) := by ring
      _ ≤ ((2 : ENNReal) ^ n) * volume (Metric.closedBall (0 : Euc n) (R + C + 2 * D)) *
            volume (tildeW Γ c ∩ parallelotope b) := by
          gcongr
  have hB1pos : 0 < volume (Metric.closedBall (0 : Euc n) 1) :=
    Metric.measure_closedBall_pos volume 0 zero_lt_one
  have hB1neTop : volume (Metric.closedBall (0 : Euc n) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hWneTop : volume (tildeW Γ c ∩ parallelotope b) ≠ ⊤ :=
    ne_top_of_le_ne_top hPneTop (measure_mono Set.inter_subset_right)
  have hreal : ∀ R : ℝ, 0 < R →
      ((2 : ℝ) ^ classDim c) * (volume (parallelotope b)).toReal ≤
      ((2 : ℝ) ^ n) * ((R + C + 2 * D) / R) ^ n * (volume (tildeW Γ c ∩ parallelotope b)).toReal := by
    intro R hRpos
    have h := hball_ineq R hRpos
    have hR2pos : 0 ≤ R + C + 2 * D := by linarith
    rw [Measure.addHaar_closedBall' volume (0 : Euc n) hRpos.le,
      Measure.addHaar_closedBall' volume (0 : Euc n) hR2pos] at h
    have hdimE : Module.finrank ℝ (Euc n) = n := by simp [Euc]
    rw [hdimE] at h
    have hLne : ((2 : ENNReal) ^ classDim c) * (ENNReal.ofReal (R ^ n) * volume (Metric.closedBall (0 : Euc n) 1)) *
        volume (parallelotope b) ≠ ⊤ := by
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB1neTop)) hPneTop
    have hRne : ((2 : ENNReal) ^ n) * (ENNReal.ofReal ((R + C + 2 * D) ^ n) * volume (Metric.closedBall (0 : Euc n) 1)) *
        volume (tildeW Γ c ∩ parallelotope b) ≠ ⊤ := by
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB1neTop)) hWneTop
    have hto := (ENNReal.toReal_le_toReal hLne hRne).mpr h
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (pow_nonneg hRpos.le n),
      ENNReal.toReal_ofReal (pow_nonneg hR2pos n)] at hto
    have hB1Rpos : 0 < (volume (Metric.closedBall (0 : Euc n) 1)).toReal :=
      ENNReal.toReal_pos hB1pos.ne' hB1neTop
    have hRnpos : 0 < R ^ n := pow_pos hRpos n
    have hcancel : ((2 : ℝ) ^ classDim c) * R ^ n * (volume (parallelotope b)).toReal ≤
        ((2 : ℝ) ^ n) * (R + C + 2 * D) ^ n * (volume (tildeW Γ c ∩ parallelotope b)).toReal := by
      nlinarith
    rw [div_pow]
    have := (div_le_div_iff_of_pos_right hRnpos).mpr hcancel
    have h1 : (2 : ℝ) ^ classDim c * R ^ n * (volume (parallelotope b)).toReal / R ^ n =
        (2 : ℝ) ^ classDim c * (volume (parallelotope b)).toReal := by field_simp
    have h2 : (2 : ℝ) ^ n * (R + C + 2 * D) ^ n * (volume (tildeW Γ c ∩ parallelotope b)).toReal / R ^ n =
        (2 : ℝ) ^ n * ((R + C + 2 * D) ^ n / R ^ n) * (volume (tildeW Γ c ∩ parallelotope b)).toReal := by
      ring
    linarith
  have hreal_lim : ((2 : ℝ) ^ classDim c) * (volume (parallelotope b)).toReal ≤
      ((2 : ℝ) ^ n) * (volume (tildeW Γ c ∩ parallelotope b)).toReal := by
    have htend : Filter.Tendsto (fun R : ℝ =>
        ((2 : ℝ) ^ n) * ((R + C + 2 * D) / R) ^ n * (volume (tildeW Γ c ∩ parallelotope b)).toReal)
        Filter.atTop
        (nhds (((2 : ℝ) ^ n) * (1 : ℝ) ^ n * (volume (tildeW Γ c ∩ parallelotope b)).toReal)) := by
      refine Filter.Tendsto.mul_const _ (Filter.Tendsto.const_mul _ (Filter.Tendsto.pow ?_ n))
      have h1 : Filter.Tendsto (fun R : ℝ => 1 + (C + 2 * D) / R) Filter.atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      field_simp; ring
    rw [one_pow, mul_one] at htend
    refine ge_of_tendsto htend ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    exact hreal R hR
  rw [← ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) hPneTop)
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) hWneTop)]
  simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using hreal_lim

/-! ### 4. Mutual-Preservation Midpoint Disjointness (`C08`, `C09`, `C10`, `C11`, `C12`) -/

/-- Orthogonal projection `P_{U₂}` commutes with `P_{U₁}` whenever a finite subgroup
`F₂` with fixed space `U₂` preserves `U₁`. -/
theorem orthProj_comm_of_preserve {n : ℕ} {Γ : Subgroup (EucIsom n)}
    {F₁ F₂ : Subgroup Γ} (hF₂fin : (F₂ : Set Γ).Finite)
    (hpres : ∀ g ∈ F₂, ∀ v ∈ fixDir F₁, linearPart g.1 v ∈ fixDir F₁) (v : Euc n) :
    ((fixDir F₁).orthogonalProjectionOnto ((fixDir F₂).orthogonalProjectionOnto v : Euc n) : Euc n) =
      ((fixDir F₂).orthogonalProjectionOnto ((fixDir F₁).orthogonalProjectionOnto v : Euc n) : Euc n) := by
  classical
  let : Fintype F₂ := hF₂fin.fintype
  have hpos : (0 : ℝ) < (Fintype.card F₂ : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨1⟩
  have hne : (Fintype.card F₂ : ℝ) ≠ 0 := ne_of_gt hpos
  let avg : Euc n → Euc n := fun w => ((Fintype.card F₂ : ℝ)⁻¹) • ∑ g : F₂, linearPart g.1.1 w
  have havg_eq : ∀ w : Euc n, ((fixDir F₂).orthogonalProjectionOnto w : Euc n) = avg w := by
    intro w
    have hmem : avg w ∈ fixDir F₂ := by
      intro h hh
      dsimp only [avg]
      rw [map_smul, map_sum]
      congr 1
      let hF : F₂ := ⟨h, hh⟩
      have hterm : ∀ g : F₂, linearPart h.1 (linearPart g.1.1 w) = linearPart (hF * g).1.1 w :=
        fun g => by change linearPart h.1 (linearPart g.1.1 w) = linearPart (h.1 * g.1.1) w; rw [map_mul]; rfl
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.mulLeft hF) (fun g : F₂ => linearPart g.1.1 w)
    have horth : w - avg w ∈ (fixDir F₂)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [inner_sub_right]
      have hinner : ⟪u, avg w⟫ = ⟪u, w⟫ := by
        dsimp only [avg]
        rw [inner_smul_right, inner_sum]
        have hterm : ∀ g : F₂, ⟪u, linearPart g.1.1 w⟫ = ⟪u, w⟫ := fun g => by
          have hgu : linearPart g.1.1 u = u := hu g.1 g.2
          calc ⟪u, linearPart g.1.1 w⟫ = ⟪linearPart g.1.1 u, linearPart g.1.1 w⟫ := by rw [hgu]
            _ = ⟪u, w⟫ := (linearPart g.1.1).inner_map_map u w
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
      linarith
    have h1 := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨avg w, hmem⟩
    have h2 := Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr horth
    have hdecomp : w = avg w + (w - avg w) := (add_sub_cancel _ _).symm
    conv_lhs => rw [hdecomp, map_add, h2, add_zero]
    exact congrArg Subtype.val h1
  have hcomm_g : ∀ g : F₂, ∀ w : Euc n,
      ((fixDir F₁).orthogonalProjectionOnto (linearPart g.1.1 w) : Euc n) =
        linearPart g.1.1 ((fixDir F₁).orthogonalProjectionOnto w : Euc n) := by
    intro g w
    have hpres_orth : ∀ u ∈ (fixDir F₁)ᗮ, linearPart g.1.1 u ∈ (fixDir F₁)ᗮ := by
      intro u hu
      rw [Submodule.mem_orthogonal] at hu ⊢
      intro x hx
      have hginv : (linearPart g.1.1)⁻¹ x ∈ fixDir F₁ := by
        have hg' : g.1⁻¹ ∈ F₂ := F₂.inv_mem g.2
        have h := hpres g.1⁻¹ hg' x hx
        simpa [map_inv] using h
      calc ⟪x, linearPart g.1.1 u⟫
          = ⟪(linearPart g.1.1)⁻¹ x, (linearPart g.1.1)⁻¹ (linearPart g.1.1 u)⟫ :=
            ((linearPart g.1.1)⁻¹).inner_map_map _ _ |>.symm
        _ = ⟪(linearPart g.1.1)⁻¹ x, u⟫ := by simp
        _ = 0 := hu _ hginv
    let w1 := ((fixDir F₁).orthogonalProjectionOnto w : Euc n)
    let w2 := ((fixDir F₁)ᗮ.orthogonalProjectionOnto w : Euc n)
    have hw : w = w1 + w2 := (proj_add_proj_orth (fixDir F₁) w).symm
    have h1 : linearPart g.1.1 w1 ∈ fixDir F₁ :=
      hpres g.1 g.2 w1 ((fixDir F₁).orthogonalProjectionOnto w).2
    have h2 : linearPart g.1.1 w2 ∈ (fixDir F₁)ᗮ :=
      hpres_orth w2 ((fixDir F₁)ᗮ.orthogonalProjectionOnto w).2
    conv_lhs => rw [hw, map_add, map_add]
    have hp1 := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨linearPart g.1.1 w1, h1⟩
    have hp2 := Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr h2
    rw [hp2, add_zero]
    exact congrArg Subtype.val hp1
  rw [havg_eq v, havg_eq ((fixDir F₁).orthogonalProjectionOnto v : Euc n)]
  dsimp only [avg]
  rw [map_smul, map_sum, SetLike.val_smul, AddSubmonoidClass.coe_finsetSum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact hcomm_g g v

/-- Core midpoint-bisector inequality for mutually preserving lifts (proof of Theorem 2.3). -/
theorem midpoint_pair_bisector {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hdisc : IsDiscreteIsomGroup Γ)
    {c₁ c₂ : MaxFiniteClasses Γ} (hcne : c₁ ≠ c₂)
    {F₁ F₂ : Subgroup Γ} (h₁ : IsMaximalFinite Γ F₁) (h₂ : IsMaximalFinite Γ F₂)
    (hq₁ : Quotient.mk (conjSetoid Γ) ⟨F₁, h₁⟩ = c₁)
    (hq₂ : Quotient.mk (conjSetoid Γ) ⟨F₂, h₂⟩ = c₂)
    (hpres12 : ∀ g ∈ F₂, ∀ v ∈ fixDir F₁, linearPart g.1 v ∈ fixDir F₁)
    (hpres21 : ∀ g ∈ F₁, ∀ v ∈ fixDir F₂, linearPart g.1 v ∈ fixDir F₂) :
    ∃ (a : Euc n) (r : ℝ), a ≠ 0 ∧
      tildeWFlat Γ c₁ (fixSet F₁) ∩ tildeWFlat Γ c₂ (fixSet F₂) ⊆ {z : Euc n | ⟪z, a⟫ = r} := by
  let U₁ := fixDir F₁
  let U₂ := fixDir F₂
  let E00 : Submodule ℝ (Euc n) := U₁ᗮ ⊓ U₂ᗮ
  rcases cartan_fixed_point F₁ h₁.1 with ⟨b₁, hb₁⟩
  rcases cartan_fixed_point F₂ h₂.1 with ⟨b₂, hb₂⟩
  let q₁ : Euc n := (E00.orthogonalProjectionOnto b₁ : Euc n)
  let q₂ : Euc n := (E00.orthogonalProjectionOnto b₂ : Euc n)
  have hqne : q₁ ≠ q₂ := by
    intro hqeq
    have hmem : b₁ - b₂ ∈ E00ᗮ := by
      rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff, map_sub]
      exact Subtype.ext (by simp [q₁, q₂, hqeq])
    have hE00orth : E00ᗮ = U₁ ⊔ U₂ := by
      dsimp only [E00]
      rw [← orth_sup_eq_inf_orth U₁ U₂, Submodule.orthogonal_orthogonal]
    rw [hE00orth] at hmem
    rcases Submodule.mem_sup.mp hmem with ⟨u₁, hu₁, u₂, hu₂, hsub⟩
    let p : Euc n := b₁ - u₁
    have hp1 : p ∈ fixSet F₁ := by
      rw [mem_fixSet_iff_sub_mem_fixDir F₁ hb₁]
      have : p - b₁ = -u₁ := by dsimp only [p]; abel
      rw [this]; exact U₁.neg_mem hu₁
    have hp2 : p ∈ fixSet F₂ := by
      rw [mem_fixSet_iff_sub_mem_fixDir F₂ hb₂]
      have : p - b₂ = u₂ := by
        calc p - b₂ = (b₁ - b₂) - u₁ := by dsimp only [p]; abel
          _ = (u₁ + u₂) - u₁ := by rw [← hsub]
          _ = u₂ := by abel
      rw [this]; exact hu₂
    have hBne : fixSet F₁ ≠ fixSet F₂ := by
      intro _
      have hFeq : F₁ = F₂ :=
        (eq_pointStab_of_isMaximalFinite hdisc h₁ hp1).trans
          (eq_pointStab_of_isMaximalFinite hdisc h₂ hp2).symm
      apply hcne
      rw [← hq₁, ← hq₂]
      apply Quotient.sound
      show IsConjSubgroup F₁ F₂
      rw [hFeq]
      exact isConjSubgroup_refl F₂
    exact Set.disjoint_left.mp (distinct_lifts_disjoint_proved Γ hdisc
      ⟨F₁, h₁, hq₁, rfl⟩ ⟨F₂, h₂, hq₂, rfl⟩ hBne) hp1 hp2
  have hle_dir : ∀ {cA cB : MaxFiniteClasses Γ} {FA FB : Subgroup Γ}
      (hA : IsMaximalFinite Γ FA) (hB : IsMaximalFinite Γ FB)
      (hqA : Quotient.mk (conjSetoid Γ) ⟨FA, hA⟩ = cA)
      (hpresAB : ∀ g ∈ FB, ∀ v ∈ fixDir FA, linearPart g.1 v ∈ fixDir FA)
      {z : Euc n},
      z ∈ tildeWFlat Γ cA (fixSet FA) → z ∈ tildeWFlat Γ cB (fixSet FB) →
      ∀ (pA0 pB0 : Euc n), pA0 ∈ fixSet FA → pB0 ∈ fixSet FB →
      ‖(((fixDir FA)ᗮ ⊓ (fixDir FB)ᗮ).orthogonalProjectionOnto (z - pA0) : Euc n)‖ ≤
        ‖(((fixDir FA)ᗮ ⊓ (fixDir FB)ᗮ).orthogonalProjectionOnto (z - pB0) : Euc n)‖ := by
    intro cA cB FA FB hA hB hqA hpresAB z hzA hzB pA0 pB0 hpA0 hpB0
    classical
    rcases hzA with ⟨x₁, p₁, hp₁A, hp₁min, hz₁⟩
    rcases hzB with ⟨_, p₂, hp₂B, _, _⟩
    let UA := fixDir FA
    let UB := fixDir FB
    let Eab : Submodule ℝ (Euc n) := UAᗮ ⊓ UBᗮ
    have hp1eq : Eab.orthogonalProjectionOnto (z - pA0) = Eab.orthogonalProjectionOnto (z - p₁) := by
      have hd : p₁ - pA0 ∈ UA := (mem_fixSet_iff_sub_mem_fixDir FA hpA0).mp hp₁A
      have horth : p₁ - pA0 ∈ Eabᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal UA u).mp hu.1 (p₁ - pA0) hd
      have h0 : Eab.orthogonalProjectionOnto (p₁ - pA0) = 0 :=
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr horth
      have hsub : z - pA0 = (z - p₁) + (p₁ - pA0) := by abel
      rw [hsub, map_add, h0, add_zero]
    have hp2eq : Eab.orthogonalProjectionOnto (z - pB0) = Eab.orthogonalProjectionOnto (z - p₂) := by
      have hd : p₂ - pB0 ∈ UB := (mem_fixSet_iff_sub_mem_fixDir FB hpB0).mp hp₂B
      have horth : p₂ - pB0 ∈ Eabᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal UB u).mp hu.2 (p₂ - pB0) hd
      have h0 : Eab.orthogonalProjectionOnto (p₂ - pB0) = 0 :=
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr horth
      have hsub : z - pB0 = (z - p₂) + (p₂ - pB0) := by abel
      rw [hsub, map_add, h0, add_zero]
    rw [hp1eq, hp2eq]
    let E01 : Submodule ℝ (Euc n) := UAᗮ ⊓ UB
    have hdecomp_orth : ∀ v ∈ UAᗮ,
        v = (E01.orthogonalProjectionOnto v : Euc n) + (Eab.orthogonalProjectionOnto v : Euc n) := by
      intro v hv
      have hcomm := orthProj_comm_of_preserve hB.1 hpresAB v
      have hP1v : (UA.orthogonalProjectionOnto v : Euc n) = 0 := by
        rw [Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hv]; rfl
      rw [hP1v, map_zero, ZeroMemClass.coe_zero] at hcomm
      have hv1 : (UB.orthogonalProjectionOnto v : Euc n) ∈ E01 :=
        ⟨Submodule.orthogonalProjectionOnto_eq_zero_iff.mp (Subtype.ext hcomm),
          (UB.orthogonalProjectionOnto v).2⟩
      have hv2 : (UBᗮ.orthogonalProjectionOnto v : Euc n) ∈ Eab := by
        refine ⟨?_, (UBᗮ.orthogonalProjectionOnto v).2⟩
        have hsum := proj_add_proj_orth UB v
        have hsub : (UBᗮ.orthogonalProjectionOnto v : Euc n) = v - (UB.orthogonalProjectionOnto v : Euc n) :=
          eq_sub_of_add_eq' hsum
        rw [hsub]
        exact UAᗮ.sub_mem hv hv1.1
      have hsum := proj_add_proj_orth UB v
      have horth12 : (UB.orthogonalProjectionOnto v : Euc n) ∈ Eabᗮ := by
        rw [Submodule.mem_orthogonal]; intro u hu
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal UB u).mp hu.2 _ hv1.2
      have horth21 : (UBᗮ.orthogonalProjectionOnto v : Euc n) ∈ E01ᗮ := by
        rw [Submodule.mem_orthogonal]; intro u hu
        exact (Submodule.mem_orthogonal UB _).mp hv2.2 u hu.2
      have hpe1 : (E01.orthogonalProjectionOnto v : Euc n) = (UB.orthogonalProjectionOnto v : Euc n) := by
        conv_lhs => rw [← hsum, map_add]
        rw [Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr horth21, add_zero]
        exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hv1⟩)
      have hpe2 : (Eab.orthogonalProjectionOnto v : Euc n) = (UBᗮ.orthogonalProjectionOnto v : Euc n) := by
        conv_lhs => rw [← hsum, map_add]
        rw [Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr horth12, zero_add]
        exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hv2⟩)
      rw [hpe1, hpe2, hsum]
    have hx1p1 : x₁ - p₁ ∈ UAᗮ := sub_mem_orth_of_isMin_dist fun u hu t => by
      have hpt : p₁ + t • u ∈ fixSet FA := by
        rw [mem_fixSet_iff_sub_mem_fixDir FA hp₁A]
        have : p₁ + t • u - p₁ = t • u := by abel
        rw [this]; exact UA.smul_mem t hu
      exact hp₁min _ ⟨fixSet FA, ⟨FA, hA, hqA, rfl⟩, hpt⟩
    let w₁ : Euc n := (Eab.orthogonalProjectionOnto (p₁ - p₂) : Euc n)
    let w₂ : Euc n := (Eab.orthogonalProjectionOnto (x₁ - p₂) : Euc n)
    have hEab_pres : ∀ g ∈ FB, ∀ u ∈ Eab, linearPart g.1 u ∈ Eab := by
      intro g hg u hu
      refine ⟨?_, ?_⟩
      · show linearPart g.1 u ∈ UAᗮ
        rw [Submodule.mem_orthogonal]
        intro x hx
        have hginv : (linearPart g.1)⁻¹ x ∈ UA := by
          have := hpresAB g⁻¹ (FB.inv_mem hg) x hx
          simpa [map_inv] using this
        calc ⟪x, linearPart g.1 u⟫
            = ⟪(linearPart g.1)⁻¹ x, (linearPart g.1)⁻¹ (linearPart g.1 u)⟫ :=
              ((linearPart g.1)⁻¹).inner_map_map _ _ |>.symm
          _ = ⟪(linearPart g.1)⁻¹ x, u⟫ := by simp
          _ = 0 := (Submodule.mem_orthogonal UA u).mp hu.1 _ hginv
      · show linearPart g.1 u ∈ UBᗮ
        rw [Submodule.mem_orthogonal]
        intro x hx
        have hgx : linearPart g.1 x = x := hx g hg
        calc ⟪x, linearPart g.1 u⟫
            = ⟪linearPart g.1 x, linearPart g.1 u⟫ := by rw [hgx]
          _ = ⟪x, u⟫ := (linearPart g.1).inner_map_map x u
          _ = 0 := (Submodule.mem_orthogonal UB u).mp hu.2 x hx
    have hEab_comm : ∀ g ∈ FB, ∀ v : Euc n,
        (Eab.orthogonalProjectionOnto (linearPart g.1 v) : Euc n) =
          linearPart g.1 (Eab.orthogonalProjectionOnto v : Euc n) := by
      intro g hg v
      have hpres_orth : ∀ u ∈ Eabᗮ, linearPart g.1 u ∈ Eabᗮ := by
        intro u hu
        rw [Submodule.mem_orthogonal] at hu ⊢
        intro x hx
        have hginv : (linearPart g.1)⁻¹ x ∈ Eab := by
          have := hEab_pres g⁻¹ (FB.inv_mem hg) x hx
          simpa [map_inv] using this
        calc ⟪x, linearPart g.1 u⟫
            = ⟪(linearPart g.1)⁻¹ x, (linearPart g.1)⁻¹ (linearPart g.1 u)⟫ :=
              ((linearPart g.1)⁻¹).inner_map_map _ _ |>.symm
          _ = ⟪(linearPart g.1)⁻¹ x, u⟫ := by simp
          _ = 0 := hu _ hginv
      let v1 := (Eab.orthogonalProjectionOnto v : Euc n)
      let v2 := (Eabᗮ.orthogonalProjectionOnto v : Euc n)
      have hv : v = v1 + v2 := (proj_add_proj_orth Eab v).symm
      conv_lhs => rw [hv, map_add, map_add]
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (hpres_orth v2 (Eabᗮ.orthogonalProjectionOnto v).2),
        add_zero]
      exact congrArg Subtype.val
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
          ⟨linearPart g.1 v1, hEab_pres g hg v1 (Eab.orthogonalProjectionOnto v).2⟩)
    have hkey : ∀ g ∈ FB, ‖w₂ - w₁‖ ^ 2 ≤ ‖w₂ - linearPart g.1 w₁‖ ^ 2 := by
      intro g hg
      let gp₁ : Euc n := g.1 p₁
      let uA : Euc n := (UA.orthogonalProjectionOnto (x₁ - gp₁) : Euc n)
      let qg : Euc n := gp₁ + uA
      have hqgS : qg ∈ tildeS Γ cA := by
        let F' : Subgroup Γ := conjSubgroup g FA
        have hF'max : IsMaximalFinite Γ F' := isMaximalFinite_conjSubgroup g hA
        have hgp1 : gp₁ ∈ fixSet F' := mem_fixSet_conjSubgroup g hp₁A
        have hqgF' : qg ∈ fixSet F' := by
          rw [mem_fixSet_iff_sub_mem_fixDir F' hgp1]
          have : qg - gp₁ = uA := by dsimp only [qg]; abel
          rw [this]
          intro h hh
          have hginv : (linearPart g.1)⁻¹ uA ∈ UA := by
            have := hpresAB g⁻¹ (FB.inv_mem hg) uA (UA.orthogonalProjectionOnto (x₁ - gp₁)).2
            simpa [map_inv] using this
          have h1 := hginv (g⁻¹ * h * g) hh
          have hmul : linearPart (g⁻¹ * h * g).1 = (linearPart g.1)⁻¹ * linearPart h.1 * linearPart g.1 := by
            simp [map_mul, map_inv]
          rw [hmul] at h1
          have h2 := congrArg (linearPart g.1) h1
          simpa using h2
        have hqC' : Quotient.mk (conjSetoid Γ) ⟨F', hF'max⟩ = cA := by
          rw [← hqA]
          exact Quotient.sound (isConjSubgroup_symm ⟨g, fun _ => Iff.rfl⟩)
        exact ⟨fixSet F', ⟨F', hF'max, hqC', rfl⟩, hqgF'⟩
      have hdist_le : ‖x₁ - p₁‖ ^ 2 ≤ ‖x₁ - qg‖ ^ 2 :=
        pow_le_pow_left₀ dist_nonneg (hp₁min qg hqgS) 2
      have hxq_orth : x₁ - qg ∈ UAᗮ := by
        have h1 : x₁ - qg = (x₁ - gp₁) - (UA.orthogonalProjectionOnto (x₁ - gp₁) : Euc n) := by
          dsimp only [qg, uA]; abel
        have hsum := proj_add_proj_orth UA (x₁ - gp₁)
        have h2 : (x₁ - gp₁) - (UA.orthogonalProjectionOnto (x₁ - gp₁) : Euc n) =
            (UAᗮ.orthogonalProjectionOnto (x₁ - gp₁) : Euc n) :=
          (eq_sub_of_add_eq' hsum).symm
        rw [h1, h2]
        exact (UAᗮ.orthogonalProjectionOnto (x₁ - gp₁)).2
      have hpyth : ∀ v ∈ UAᗮ, ‖v‖ ^ 2 =
          ‖(E01.orthogonalProjectionOnto v : Euc n)‖ ^ 2 +
          ‖(Eab.orthogonalProjectionOnto v : Euc n)‖ ^ 2 := by
        intro v hv
        have hd := hdecomp_orth v hv
        have horth : ⟪(E01.orthogonalProjectionOnto v : Euc n), (Eab.orthogonalProjectionOnto v : Euc n)⟫ = 0 :=
          (Submodule.mem_orthogonal UB _).mp (Eab.orthogonalProjectionOnto v).2.2 _ (E01.orthogonalProjectionOnto v).2.2
        conv_lhs => rw [hd]
        rw [norm_add_sq_real, horth]; ring
      have hgp2 : gp₁ - p₂ = linearPart g.1 (p₁ - p₂) := by
        have hg1 := isom_apply_eq g.1 p₁
        have hg2 := isom_apply_eq g.1 p₂
        have hfix2 : g.1 p₂ = p₂ := hp₂B g hg
        rw [hfix2] at hg2
        dsimp only [gp₁]
        rw [hg1, map_sub]
        calc linearPart g.1 p₁ + g.1 0 - p₂
            = (linearPart g.1 p₁ + g.1 0) - (linearPart g.1 p₂ + g.1 0) := by conv_lhs => rw [hg2]
          _ = linearPart g.1 p₁ - linearPart g.1 p₂ := by abel
      have hE01_eq : E01.orthogonalProjectionOnto (x₁ - qg) = E01.orthogonalProjectionOnto (x₁ - p₁) := by
        have h1 : x₁ - qg = (x₁ - p₁) - (gp₁ - p₁) - uA := by dsimp only [qg]; abel
        have huA0 : E01.orthogonalProjectionOnto uA = 0 :=
          Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (by
            rw [Submodule.mem_orthogonal]; intro u hu
            rw [real_inner_comm]
            exact (Submodule.mem_orthogonal UA u).mp hu.1 uA (UA.orthogonalProjectionOnto _).2)
        have hgp_eq : E01.orthogonalProjectionOnto (gp₁ - p₁) = 0 := by
          apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
          rw [Submodule.mem_orthogonal]
          intro u hu
          have hgu : linearPart g.1 u = u := hu.2 g hg
          have hdiff : gp₁ - p₁ = linearPart g.1 (p₁ - p₂) - (p₁ - p₂) := by
            calc gp₁ - p₁ = (gp₁ - p₂) - (p₁ - p₂) := by abel
              _ = linearPart g.1 (p₁ - p₂) - (p₁ - p₂) := by rw [hgp2]
          rw [hdiff, inner_sub_right]
          have hinv : ⟪u, linearPart g.1 (p₁ - p₂)⟫ = ⟪u, p₁ - p₂⟫ := by
            calc ⟪u, linearPart g.1 (p₁ - p₂)⟫
                = ⟪linearPart g.1 u, linearPart g.1 (p₁ - p₂)⟫ := by rw [hgu]
              _ = ⟪u, p₁ - p₂⟫ := (linearPart g.1).inner_map_map u (p₁ - p₂)
          linarith
        rw [h1, map_sub, map_sub, hgp_eq, huA0, sub_zero, sub_zero]
      have hEab_lhs : (Eab.orthogonalProjectionOnto (x₁ - p₁) : Euc n) = w₂ - w₁ := by
        have : x₁ - p₁ = (x₁ - p₂) - (p₁ - p₂) := by abel
        rw [this, map_sub]; rfl
      have hEab_rhs : (Eab.orthogonalProjectionOnto (x₁ - qg) : Euc n) = w₂ - linearPart g.1 w₁ := by
        have h1 : x₁ - qg = (x₁ - p₂) - (gp₁ - p₂) - uA := by dsimp only [qg]; abel
        have huA0 : Eab.orthogonalProjectionOnto uA = 0 :=
          Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (by
            rw [Submodule.mem_orthogonal]; intro u hu
            rw [real_inner_comm]
            exact (Submodule.mem_orthogonal UA u).mp hu.1 uA (UA.orthogonalProjectionOnto _).2)
        rw [h1, map_sub, map_sub, huA0, sub_zero, Submodule.coe_sub, hgp2, hEab_comm g hg]
      rw [hpyth (x₁ - p₁) hx1p1, hpyth (x₁ - qg) hxq_orth, hE01_eq, hEab_lhs, hEab_rhs] at hdist_le
      linarith
    let : Fintype FB := hB.1.fintype
    have hsum0 : ∑ g : FB, linearPart g.1.1 w₁ = 0 := by
      have hmem : (∑ g : FB, linearPart g.1.1 w₁) ∈ UB := by
        intro h hh
        rw [map_sum]
        let hF : FB := ⟨h, hh⟩
        have hterm : ∀ g : FB, linearPart h.1 (linearPart g.1.1 w₁) = linearPart (hF * g).1.1 w₁ :=
          fun g => by change linearPart h.1 (linearPart g.1.1 w₁) = linearPart (h.1 * g.1.1) w₁; rw [map_mul]; rfl
        simp_rw [hterm]
        exact Equiv.sum_comp (Equiv.mulLeft hF) (fun g : FB => linearPart g.1.1 w₁)
      have horth : (∑ g : FB, linearPart g.1.1 w₁) ∈ UBᗮ :=
        UBᗮ.sum_mem fun g _ => (hEab_pres g.1 g.2 w₁ (Eab.orthogonalProjectionOnto _).2).2
      have hzero : ⟪∑ g : FB, linearPart g.1.1 w₁, ∑ g : FB, linearPart g.1.1 w₁⟫ = 0 :=
        (Submodule.mem_orthogonal UB _).mp horth _ hmem
      exact inner_self_eq_zero.mp hzero
    have hinner_sum : ∑ g : FB, ⟪w₂, linearPart g.1.1 w₁⟫ = 0 := by
      rw [← inner_sum, hsum0, inner_zero_right]
    have hex_nonneg : ∃ g : FB, 0 ≤ ⟪w₂, linearPart g.1.1 w₁⟫ := by
      by_contra h
      push Not at h
      have hneg : ∑ g : FB, ⟪w₂, linearPart g.1.1 w₁⟫ < 0 := by
        have hne : (Finset.univ : Finset FB).Nonempty := ⟨1, Finset.mem_univ _⟩
        exact Finset.sum_neg (fun g _ => h g) hne
      linarith
    rcases hex_nonneg with ⟨g0, hg0⟩
    have hk := hkey g0.1 g0.2
    rw [norm_sub_sq_real, norm_sub_sq_real, (linearPart g0.1.1).norm_map] at hk
    have hw12 : 0 ≤ ⟪w₂, w₁⟫ := by linarith
    have hzp1 : (Eab.orthogonalProjectionOnto (z - p₁) : Euc n) = (1 / 2 : ℝ) • (w₂ - w₁) := by
      have : z - p₁ = (1 / 2 : ℝ) • ((x₁ - p₂) - (p₁ - p₂)) := by
        rw [hz₁, smul_add, smul_sub]; module
      rw [this, map_smul, map_sub]; rfl
    have hzp2 : (Eab.orthogonalProjectionOnto (z - p₂) : Euc n) = (1 / 2 : ℝ) • (w₂ + w₁) := by
      have : z - p₂ = (1 / 2 : ℝ) • ((x₁ - p₂) + (p₁ - p₂)) := by
        rw [hz₁, smul_add]; module
      rw [this, map_smul, map_add]; rfl
    rw [hzp1, hzp2, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hsq : ‖w₂ - w₁‖ ^ 2 ≤ ‖w₂ + w₁‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_add_sq_real]; linarith
    nlinarith [norm_nonneg (w₂ - w₁), norm_nonneg (w₂ + w₁)]
  refine ⟨q₁ - q₂, (‖q₁‖ ^ 2 - ‖q₂‖ ^ 2) / 2, sub_ne_zero.mpr hqne, fun z ⟨hz1, hz2⟩ => ?_⟩
  show ⟪z, q₁ - q₂⟫ = (‖q₁‖ ^ 2 - ‖q₂‖ ^ 2) / 2
  have h1 := hle_dir h₁ h₂ hq₁ hpres12 hz1 hz2 b₁ b₂ hb₁ hb₂
  have h2 := hle_dir h₂ h₁ hq₂ hpres21 hz2 hz1 b₂ b₁ hb₂ hb₁
  have h2' : ‖(E00.orthogonalProjectionOnto (z - b₂) : Euc n)‖ ≤
      ‖(E00.orthogonalProjectionOnto (z - b₁) : Euc n)‖ := by
    convert h2 using 2 <;> simp [E00, U₁, U₂, inf_comm]
  have heq : ‖(E00.orthogonalProjectionOnto (z - b₁) : Euc n)‖ =
      ‖(E00.orthogonalProjectionOnto (z - b₂) : Euc n)‖ := le_antisymm h1 h2'
  have hsq : ‖(E00.orthogonalProjectionOnto z : Euc n) - q₁‖ ^ 2 =
      ‖(E00.orthogonalProjectionOnto z : Euc n) - q₂‖ ^ 2 := by
    have ha : (E00.orthogonalProjectionOnto (z - b₁) : Euc n) = (E00.orthogonalProjectionOnto z : Euc n) - q₁ := by
      rw [map_sub]; rfl
    have hb : (E00.orthogonalProjectionOnto (z - b₂) : Euc n) = (E00.orthogonalProjectionOnto z : Euc n) - q₂ := by
      rw [map_sub]; rfl
    rw [← ha, ← hb, heq]
  rw [norm_sub_sq_real, norm_sub_sq_real] at hsq
  have hproj_in : ⟪z, q₁ - q₂⟫ = ⟪(E00.orthogonalProjectionOnto z : Euc n), q₁ - q₂⟫ := by
    have hdecomp := proj_add_proj_orth E00 z
    have hqmem : q₁ - q₂ ∈ E00 := E00.sub_mem (E00.orthogonalProjectionOnto b₁).2 (E00.orthogonalProjectionOnto b₂).2
    have h0 : ⟪(E00ᗮ.orthogonalProjectionOnto z : Euc n), q₁ - q₂⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal E00 _).mp (E00ᗮ.orthogonalProjectionOnto z).2 _ hqmem
    conv_lhs => rw [← hdecomp, inner_add_left, h0, add_zero]
  rw [hproj_in, inner_sub_right]
  linarith

/-- Every proper affine hyperplane `{z | ⟪z, a⟫ = r}` (`a ≠ 0`) has Lebesgue measure `0`. -/
theorem measure_hyperplane_zero {n : ℕ} {a : Euc n} (ha : a ≠ 0) (r : ℝ) :
    volume {z : Euc n | ⟪z, a⟫ = r} = 0 := by
  let H : Submodule ℝ (Euc n) := (ℝ ∙ a)ᗮ
  have hHne : H ≠ ⊤ := by
    intro htop
    have haH : a ∈ H := by rw [htop]; trivial
    have h0 : ⟪a, a⟫ = 0 := (Submodule.mem_orthogonal _ a).mp haH a (Submodule.mem_span_singleton_self a)
    exact ha (inner_self_eq_zero.mp h0)
  let x₀ : Euc n := (r / ‖a‖ ^ 2) • a
  have hx₀ : ⟪x₀, a⟫ = r := by
    dsimp only [x₀]
    rw [inner_smul_left, real_inner_self_eq_norm_sq]
    have hne : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    simp [div_mul_cancel₀ _ hne]
  have heq : {z : Euc n | ⟪z, a⟫ = r} = (fun v => v + x₀) '' (H : Set (Euc n)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
    constructor
    · intro hz
      refine ⟨z - x₀, ?_, sub_add_cancel z x₀⟩
      rw [Submodule.mem_orthogonal]
      intro u hu
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
      rw [inner_smul_left, real_inner_comm, inner_sub_left, hz, hx₀, sub_self, mul_zero]
    · rintro ⟨v, hv, rfl⟩
      rw [inner_add_left, hx₀]
      have h0 : ⟪v, a⟫ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal _ v).mp hv a (Submodule.mem_span_singleton_self a)
      linarith
  rw [heq, volume_image_add_right]
  exact Measure.addHaar_submodule volume H hHne

/-- **C08 (`thm_2_3_midpoint_disjoint`):** mutual preservation forces pairwise null overlap
and `∑_{c ∈ I} 2^{d_c} ≤ 2^n`. -/
theorem thm_2_3_midpoint_disjoint_proved {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ)
    (b : Module.Basis (Fin n) ℝ (Euc n)) (hb : IsLatticeBasis Γ b)
    (I : Set (MaxFiniteClasses Γ)) (hMP : MutuallyPreserves Γ I) :
    (∀ c₁ ∈ I, ∀ c₂ ∈ I, c₁ ≠ c₂ →
      volume (tildeW Γ c₁ ∩ tildeW Γ c₂ ∩ parallelotope b) = 0) ∧
    I.Finite ∧
    (∑ᶠ c : {x : MaxFiniteClasses Γ // x ∈ I}, (2 : ℕ) ^ classDim c.1) ≤ 2 ^ n := by
  have hnull : ∀ c₁ ∈ I, ∀ c₂ ∈ I, c₁ ≠ c₂ →
      volume (tildeW Γ c₁ ∩ tildeW Γ c₂ ∩ parallelotope b) = 0 := by
    intro c₁ hc₁ c₂ hc₂ hne
    have hcnt₁ : Countable (orbitFlats Γ c₁) := orbitFlats_countable hΓ.1 c₁
    have hcnt₂ : Countable (orbitFlats Γ c₂) := orbitFlats_countable hΓ.1 c₂
    have hsub : tildeW Γ c₁ ∩ tildeW Γ c₂ ∩ parallelotope b ⊆
        ⋃ p : orbitFlats Γ c₁ × orbitFlats Γ c₂,
          (tildeWFlat Γ c₁ p.1.1 ∩ tildeWFlat Γ c₂ p.2.1) := by
      rintro z ⟨⟨⟨x₁, p₁, ⟨B₁, hB₁, hp₁B⟩, hp₁m, hz₁⟩, ⟨x₂, p₂, ⟨B₂, hB₂, hp₂B⟩, hp₂m, hz₂⟩⟩, _⟩
      exact Set.mem_iUnion.mpr ⟨(⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩),
        ⟨x₁, p₁, hp₁B, hp₁m, hz₁⟩, ⟨x₂, p₂, hp₂B, hp₂m, hz₂⟩⟩
    refine measure_mono_null hsub (measure_iUnion_null fun ⟨⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩⟩ => ?_)
    rcases hB₁ with ⟨F₁, hF₁, hq₁, rfl⟩
    rcases hB₂ with ⟨F₂, hF₂, hq₂, rfl⟩
    have hpres := hMP c₁ hc₁ c₂ hc₂ hne F₁ F₂ hF₁ hF₂ hq₁ hq₂
    rcases midpoint_pair_bisector hΓ.1 hne hF₁ hF₂ hq₁ hq₂ hpres.1 hpres.2 with
      ⟨a, r, ha, hsubH⟩
    exact measure_mono_null hsubH (measure_hyperplane_zero ha r)
  rcases parallelotope_props b with ⟨hPmeas, hPpos, hPneTop, _⟩
  have hmeasW : ∀ c : MaxFiniteClasses Γ, MeasurableSet (tildeW Γ c ∩ parallelotope b) := by
    intro c
    have hcnt : Countable (orbitFlats Γ c) := orbitFlats_countable hΓ.1 c
    have hW_eq : tildeW Γ c = ⋃ B : orbitFlats Γ c, tildeWFlat Γ c B.1 := by
      ext z
      simp only [Set.mem_iUnion, tildeW, tildeWFlat, tildeS, Set.mem_sUnion]
      constructor
      · rintro ⟨x, p, ⟨B, hB, hpB⟩, hpmin, rfl⟩; exact ⟨⟨B, hB⟩, x, p, hpB, hpmin, rfl⟩
      · rintro ⟨⟨B, hB⟩, x, p, hpB, hpmin, rfl⟩; exact ⟨x, p, ⟨B, hB, hpB⟩, hpmin, rfl⟩
    rw [hW_eq]
    exact (MeasurableSet.iUnion fun B => tildeWFlat_measurableSet Γ c B).inter hPmeas
  have hfin_bound : ∀ S : Finset (MaxFiniteClasses Γ), (∀ c ∈ S, c ∈ I) →
      ∑ c ∈ S, (2 : ℕ) ^ classDim c ≤ 2 ^ n := by
    intro S hSI
    classical
    have hsum_vol : ∀ T : Finset (MaxFiniteClasses Γ), (∀ c ∈ T, c ∈ I) →
        ∑ c ∈ T, volume (tildeW Γ c ∩ parallelotope b) =
          volume (⋃ c ∈ T, (tildeW Γ c ∩ parallelotope b)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert a T ha ih =>
        intro hTI
        rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
        have hT_I : ∀ c ∈ T, c ∈ I := fun c hc => hTI c (Finset.mem_insert_of_mem hc)
        have hdisj_null : volume ((tildeW Γ a ∩ parallelotope b) ∩
            ⋃ c ∈ T, (tildeW Γ c ∩ parallelotope b)) = 0 := by
          rw [Set.inter_iUnion₂]
          refine (measure_biUnion_null_iff (Finset.countable_toSet T)).mpr fun c hc => ?_
          have hne : a ≠ c := fun h => ha (h ▸ hc)
          have hsub : (tildeW Γ a ∩ parallelotope b) ∩ (tildeW Γ c ∩ parallelotope b) ⊆
              tildeW Γ a ∩ tildeW Γ c ∩ parallelotope b := fun z ⟨⟨h1, hP⟩, ⟨h2, _⟩⟩ => ⟨⟨h1, h2⟩, hP⟩
          exact measure_mono_null hsub (hnull a (hTI a (Finset.mem_insert_self a T)) c (hT_I c hc) hne)
        have hmeasU : MeasurableSet (⋃ c ∈ T, (tildeW Γ c ∩ parallelotope b)) :=
          Finset.measurableSet_biUnion T fun c _ => hmeasW c
        have hadd := measure_union_add_inter (μ := volume) (tildeW Γ a ∩ parallelotope b) hmeasU
        rw [hdisj_null, add_zero] at hadd
        rw [ih hT_I, ← hadd]
    have hvol_ineq : ((∑ c ∈ S, (2 : ℕ) ^ classDim c : ℕ) : ENNReal) * volume (parallelotope b) ≤
        ((2 : ENNReal) ^ n) * volume (parallelotope b) := by
      calc ((∑ c ∈ S, (2 : ℕ) ^ classDim c : ℕ) : ENNReal) * volume (parallelotope b)
          = ∑ c ∈ S, ((2 : ENNReal) ^ classDim c) * volume (parallelotope b) := by
            push_cast; rw [Finset.sum_mul]
        _ ≤ ∑ c ∈ S, ((2 : ENNReal) ^ n) * volume (tildeW Γ c ∩ parallelotope b) :=
            Finset.sum_le_sum fun c _ => (lem_2_2_midpoint_vol_floor_proved Γ hΓ b hb c).2
        _ = ((2 : ENNReal) ^ n) * ∑ c ∈ S, volume (tildeW Γ c ∩ parallelotope b) := by
            rw [Finset.mul_sum]
        _ = ((2 : ENNReal) ^ n) * volume (⋃ c ∈ S, (tildeW Γ c ∩ parallelotope b)) := by
            rw [hsum_vol S hSI]
        _ ≤ ((2 : ENNReal) ^ n) * volume (parallelotope b) := by
            gcongr
            exact Set.iUnion₂_subset fun _ _ => Set.inter_subset_right
    have hto := (ENNReal.toReal_le_toReal
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hPneTop)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) hPneTop)).mpr hvol_ineq
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat] at hto
    have hPposR : 0 < (volume (parallelotope b)).toReal := ENNReal.toReal_pos hPpos.ne' hPneTop
    have hleR : ((∑ c ∈ S, (2 : ℕ) ^ classDim c : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by nlinarith
    exact_mod_cast hleR
  have hIfin : I.Finite := by
    by_contra hinf
    have hInf : Set.Infinite I := hinf
    rcases hInf.exists_subset_card_eq (2 ^ n + 1) with ⟨S, hSI, hScard⟩
    have hbound := hfin_bound S (fun c hc => hSI hc)
    have hge : S.card ≤ ∑ c ∈ S, (2 : ℕ) ^ classDim c := by
      calc S.card = ∑ _c ∈ S, (1 : ℕ) := by simp
        _ ≤ ∑ c ∈ S, (2 : ℕ) ^ classDim c := Finset.sum_le_sum fun _ _ => Nat.one_le_two_pow
    omega
  refine ⟨hnull, hIfin, ?_⟩
  let : Fintype {x : MaxFiniteClasses Γ // x ∈ I} := hIfin.fintype
  rw [finsum_eq_sum_of_fintype]
  have hsum_eq : ∑ c : {x : MaxFiniteClasses Γ // x ∈ I}, (2 : ℕ) ^ classDim c.1 =
      ∑ c ∈ hIfin.toFinset, (2 : ℕ) ^ classDim c := by
    refine Finset.sum_bij (fun c _ => c.1) (fun c _ => hIfin.mem_toFinset.mpr c.2)
      (fun _ _ _ _ h => Subtype.ext h) (fun c hc => ⟨⟨c, hIfin.mem_toFinset.mp hc⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_eq]
  exact hfin_bound hIfin.toFinset fun c hc => hIfin.mem_toFinset.mp hc

/-- **C09 (`cor_zero_dim_le_two_pow`):** unconditional 0-dimensional point bound `N(Γ) ≤ 2^n`
directly from Theorem 2.3 (every orthogonal transformation preserves `{0}`). -/
theorem cor_zero_dim_le_two_pow_proved {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ) :
    Finite {c : MaxFiniteClasses Γ // classDim c = 0} ∧ N Γ ≤ 2 ^ n := by
  rcases exists_lattice_basis hΓ with ⟨b, hb⟩
  let I : Set (MaxFiniteClasses Γ) := {c | classDim c = 0}
  have hMP : MutuallyPreserves Γ I := by
    intro c₁ hc₁ c₂ hc₂ _ F₁ F₂ h₁ h₂ hq₁ hq₂
    have hd1 : fixDir F₁ = ⊥ := by
      have h0 : Module.finrank ℝ (fixDir F₁) = 0 := by rw [← hq₁] at hc₁; exact hc₁
      exact Submodule.finrank_eq_zero.mp h0
    have hd2 : fixDir F₂ = ⊥ := by
      have h0 : Module.finrank ℝ (fixDir F₂) = 0 := by rw [← hq₂] at hc₂; exact hc₂
      exact Submodule.finrank_eq_zero.mp h0
    constructor
    · intro g _ v hv
      rw [hd1] at hv ⊢
      rw [Submodule.mem_bot] at hv
      rw [hv, map_zero]
      exact Submodule.zero_mem ⊥
    · intro g _ v hv
      rw [hd2] at hv ⊢
      rw [Submodule.mem_bot] at hv
      rw [hv, map_zero]
      exact Submodule.zero_mem ⊥
  rcases thm_2_3_midpoint_disjoint_proved Γ hΓ b hb I hMP with ⟨_, hIfin, hsum⟩
  have hfin : Finite {c : MaxFiniteClasses Γ // classDim c = 0} := hIfin
  let : Fintype {c : MaxFiniteClasses Γ // c ∈ I} := hIfin.fintype
  let : Fintype {c : MaxFiniteClasses Γ // classDim c = 0} := Fintype.ofFinite _
  refine ⟨hfin, ?_⟩
  unfold N
  rw [Nat.card_eq_fintype_card]
  have heq : Fintype.card {c : MaxFiniteClasses Γ // classDim c = 0} =
      ∑ᶠ c : {x : MaxFiniteClasses Γ // x ∈ I}, (2 : ℕ) ^ classDim c.1 := by
    rw [finsum_eq_sum_of_fintype]
    have h1 : ∀ c : {x : MaxFiniteClasses Γ // x ∈ I}, (2 : ℕ) ^ classDim c.1 = 1 := fun c => by
      have : classDim c.1 = 0 := c.2
      rw [this]; rfl
    simp_rw [h1]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    exact Fintype.card_congr (Equiv.refl _)
  rw [heq]
  exact hsum

/-- **C10 (`cor_2_4_normal_abelian`):** normal-abelian sector weighted bound `≤ 2^n`. -/
theorem cor_2_4_normal_abelian_proved {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ)
    (Nsub : Subgroup (Orth n))
    (_hNle : Nsub ≤ pointGroup Γ)
    (hNnorm : ∀ g ∈ pointGroup Γ, ∀ h ∈ Nsub, g * h * g⁻¹ ∈ Nsub)
    (hNab : ∀ a ∈ Nsub, ∀ b ∈ Nsub, a * b = b * a) :
    let I : Set (MaxFiniteClasses Γ) :=
      {c | ∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F),
        Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = c ∧
        Subgroup.map linearPart (F.map Γ.subtype) ≤ Nsub}
    I.Finite ∧
    (∑ᶠ c : {x : MaxFiniteClasses Γ // x ∈ I}, (2 : ℕ) ^ classDim c.1) ≤ 2 ^ n := by
  intro I
  rcases exists_lattice_basis hΓ with ⟨b, hb⟩
  have hlin_in_N : ∀ {c : MaxFiniteClasses Γ}, c ∈ I →
      ∀ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F),
        Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = c →
        ∀ g ∈ F, linearPart g.1 ∈ Nsub := by
    intro c ⟨F0, hF0, hq0, hF0N⟩ F hF hq g hg
    have hconj : IsConjSubgroup F0 F := Quotient.exact (hq0.trans hq.symm)
    rcases hconj with ⟨γ, hγ⟩
    have hg' : γ⁻¹ * g * γ ∈ F0 := (hγ g).mp hg
    have hmem0 : linearPart (γ⁻¹ * g * γ).1 ∈ Nsub :=
      hF0N ⟨(γ⁻¹ * g * γ).1, ⟨γ⁻¹ * g * γ, hg', rfl⟩, rfl⟩
    have hγG : linearPart γ.1 ∈ pointGroup Γ := ⟨γ.1, γ.2, rfl⟩
    have hnorm := hNnorm (linearPart γ.1) hγG (linearPart (γ⁻¹ * g * γ).1) hmem0
    have heq : linearPart γ.1 * linearPart (γ⁻¹ * g * γ).1 * (linearPart γ.1)⁻¹ = linearPart g.1 := by
      simp [map_mul, map_inv, mul_assoc]
    rwa [heq] at hnorm
  have hMP : MutuallyPreserves Γ I := by
    intro c₁ hc₁ c₂ hc₂ _ F₁ F₂ h₁ h₂ hq₁ hq₂
    constructor
    · intro g hg v hv h hh
      show linearPart h.1 (linearPart g.1 v) = linearPart g.1 v
      have hgN : linearPart g.1 ∈ Nsub := hlin_in_N hc₂ F₂ h₂ hq₂ g hg
      have hhN : linearPart h.1 ∈ Nsub := hlin_in_N hc₁ F₁ h₁ hq₁ h hh
      have hcomm := hNab _ hhN _ hgN
      calc linearPart h.1 (linearPart g.1 v)
          = (linearPart h.1 * linearPart g.1) v := rfl
        _ = (linearPart g.1 * linearPart h.1) v := by rw [hcomm]
        _ = linearPart g.1 (linearPart h.1 v) := rfl
        _ = linearPart g.1 v := by rw [hv h hh]
    · intro g hg v hv h hh
      show linearPart h.1 (linearPart g.1 v) = linearPart g.1 v
      have hgN : linearPart g.1 ∈ Nsub := hlin_in_N hc₁ F₁ h₁ hq₁ g hg
      have hhN : linearPart h.1 ∈ Nsub := hlin_in_N hc₂ F₂ h₂ hq₂ h hh
      have hcomm := hNab _ hhN _ hgN
      calc linearPart h.1 (linearPart g.1 v)
          = (linearPart h.1 * linearPart g.1) v := rfl
        _ = (linearPart g.1 * linearPart h.1) v := by rw [hcomm]
        _ = linearPart g.1 (linearPart h.1 v) := rfl
        _ = linearPart g.1 v := by rw [hv h hh]
  rcases thm_2_3_midpoint_disjoint_proved Γ hΓ b hb I hMP with ⟨_, hIfin, hsum⟩
  exact ⟨hIfin, hsum⟩

/-- **C11 (`cor_2_4_abelian`):** every cocompact crystallographic group with abelian point group
satisfies `W(Γ) ≤ 2^n`. -/
theorem cor_2_4_abelian_proved {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ)
    (hab : ∀ g₁ ∈ pointGroup Γ, ∀ g₂ ∈ pointGroup Γ, g₁ * g₂ = g₂ * g₁) :
    Finite (MaxFiniteClasses Γ) ∧ W Γ ≤ 2 ^ n := by
  have hnorm : ∀ g ∈ pointGroup Γ, ∀ h ∈ pointGroup Γ, g * h * g⁻¹ ∈ pointGroup Γ :=
    fun g hg h hh => (pointGroup Γ).mul_mem ((pointGroup Γ).mul_mem hg hh) ((pointGroup Γ).inv_mem hg)
  rcases cor_2_4_normal_abelian_proved Γ hΓ (pointGroup Γ) (le_refl _) hnorm hab with ⟨hIfin, hsum⟩
  let I : Set (MaxFiniteClasses Γ) :=
    {c | ∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F),
      Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = c ∧
      Subgroup.map linearPart (F.map Γ.subtype) ≤ pointGroup Γ}
  have huniv : I = Set.univ := by
    ext c
    simp only [I, Set.mem_univ, iff_true]
    induction c using Quotient.inductionOn' with
    | h F =>
      refine ⟨F.1, F.2, rfl, ?_⟩
      rintro _ ⟨_, ⟨g, _, rfl⟩, rfl⟩
      exact ⟨g.1, g.2, rfl⟩
  have hfin : Finite (MaxFiniteClasses Γ) := Set.finite_univ_iff.mp (huniv ▸ hIfin)
  let : Fintype (MaxFiniteClasses Γ) := Fintype.ofFinite _
  let : Fintype {x : MaxFiniteClasses Γ // x ∈ I} := hIfin.fintype
  refine ⟨hfin, ?_⟩
  unfold W
  rw [finsum_eq_sum_of_fintype]
  have heq : ∑ c : MaxFiniteClasses Γ, (2 : ℕ) ^ classDim c =
      ∑ᶠ c : {x : MaxFiniteClasses Γ // x ∈ I}, (2 : ℕ) ^ classDim c.1 := by
    rw [finsum_eq_sum_of_fintype]
    let e : MaxFiniteClasses Γ ≃ {x : MaxFiniteClasses Γ // x ∈ I} :=
      { toFun := fun c => ⟨c, by rw [huniv]; trivial⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [heq]
  exact hsum

/-- **C12 (`cor_2_4_signed_monomial`):** signed monomial `C_2^n`-sector weighted bound `≤ 2^n`. -/
theorem cor_2_4_signed_monomial_proved {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ)
    (hmon : ∀ g ∈ pointGroup Γ, ∃ (σ : Equiv.Perm (Fin n)) (s : Orth n),
      s ∈ signFlipGroup n ∧ g = s * coordPermOrth σ) :
    let I : Set (MaxFiniteClasses Γ) :=
      {c | ∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F),
        Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = c ∧
        Subgroup.map linearPart (F.map Γ.subtype) ≤ signFlipGroup n}
    I.Finite ∧
    (∑ᶠ c : {x : MaxFiniteClasses Γ // x ∈ I}, (2 : ℕ) ^ classDim c.1) ≤ 2 ^ n := by
  intro I
  let Nsub : Subgroup (Orth n) := pointGroup Γ ⊓ signFlipGroup n
  have hNle : Nsub ≤ pointGroup Γ := inf_le_left
  have hNnorm : ∀ g ∈ pointGroup Γ, ∀ h ∈ Nsub, g * h * g⁻¹ ∈ Nsub := by
    intro g hg h hh
    refine ⟨(pointGroup Γ).mul_mem ((pointGroup Γ).mul_mem hg hh.1) ((pointGroup Γ).inv_mem hg), ?_⟩
    rcases hmon g hg with ⟨σ, s, hs, rfl⟩
    rcases hh.2 with ⟨ε, hε, hhapply⟩
    rcases hs with ⟨δ, hδ, hsapply⟩
    refine ⟨fun i => ε (σ.symm i), fun i => hε (σ.symm i), fun v i => ?_⟩
    have hginv : ∀ w : Euc n, ((s * coordPermOrth σ)⁻¹ w) (σ.symm i) = (δ i : ℝ) * w i := by
      intro w
      have h1 := congrArg (fun u : Euc n => u i) ((s * coordPermOrth σ).apply_symm_apply w)
      change (s (coordPermOrth σ ((s * coordPermOrth σ)⁻¹ w))) i = w i at h1
      rw [hsapply] at h1
      change (δ i : ℝ) * (((s * coordPermOrth σ)⁻¹ w) (σ.symm i)) = w i at h1
      have hsq : (δ i : ℝ) * (δ i : ℝ) = 1 := by rcases hδ i with h' | h' <;> simp [h']
      calc ((s * coordPermOrth σ)⁻¹ w) (σ.symm i)
          = 1 * ((s * coordPermOrth σ)⁻¹ w) (σ.symm i) := (one_mul _).symm
        _ = ((δ i : ℝ) * (δ i : ℝ)) * ((s * coordPermOrth σ)⁻¹ w) (σ.symm i) := by rw [hsq]
        _ = (δ i : ℝ) * ((δ i : ℝ) * ((s * coordPermOrth σ)⁻¹ w) (σ.symm i)) := by ring
        _ = (δ i : ℝ) * w i := by rw [h1]
    change (s (coordPermOrth σ (h ((s * coordPermOrth σ)⁻¹ v)))) i = _
    rw [hsapply]
    change (δ i : ℝ) * (h ((s * coordPermOrth σ)⁻¹ v) (σ.symm i)) = _
    rw [hhapply, hginv v]
    have hsq : (δ i : ℝ) * (δ i : ℝ) = 1 := by rcases hδ i with h' | h' <;> simp [h']
    calc (δ i : ℝ) * ((ε (σ.symm i) : ℝ) * ((δ i : ℝ) * v i))
        = ((δ i : ℝ) * (δ i : ℝ)) * ((ε (σ.symm i) : ℝ) * v i) := by ring
      _ = 1 * ((ε (σ.symm i) : ℝ) * v i) := by rw [hsq]
      _ = (ε (σ.symm i) : ℝ) * v i := one_mul _
  have hNab : ∀ a ∈ Nsub, ∀ b ∈ Nsub, a * b = b * a := by
    intro a ha b hb
    rcases ha.2 with ⟨ε₁, _, ha_eq⟩
    rcases hb.2 with ⟨ε₂, _, hb_eq⟩
    apply LinearIsometryEquiv.ext; intro v; ext i
    change a (b v) i = b (a v) i
    rw [ha_eq, hb_eq, hb_eq, ha_eq]; ring
  let IN : Set (MaxFiniteClasses Γ) :=
    {c | ∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F),
      Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = c ∧
      Subgroup.map linearPart (F.map Γ.subtype) ≤ Nsub}
  rcases cor_2_4_normal_abelian_proved Γ hΓ Nsub hNle hNnorm hNab with ⟨hINfin, hINsum⟩
  have hIeq : I = IN := by
    ext c
    constructor
    · rintro ⟨F, hF, hq, hle⟩
      refine ⟨F, hF, hq, le_inf ?_ hle⟩
      rintro _ ⟨_, ⟨g, _, rfl⟩, rfl⟩
      exact ⟨g.1, g.2, rfl⟩
    · rintro ⟨F, hF, hq, hle⟩
      exact ⟨F, hF, hq, le_trans hle inf_le_right⟩
  have hIfin : I.Finite := hIeq ▸ hINfin
  let : Fintype {x : MaxFiniteClasses Γ // x ∈ I} := hIfin.fintype
  let : Fintype {x : MaxFiniteClasses Γ // x ∈ IN} := hINfin.fintype
  refine ⟨hIfin, ?_⟩
  have heq : (∑ᶠ c : {x : MaxFiniteClasses Γ // x ∈ I}, (2 : ℕ) ^ classDim c.1) =
      (∑ᶠ c : {x : MaxFiniteClasses Γ // x ∈ IN}, (2 : ℕ) ^ classDim c.1) := by
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    let e : {x : MaxFiniteClasses Γ // x ∈ I} ≃ {x : MaxFiniteClasses Γ // x ∈ IN} :=
      { toFun := fun c => ⟨c.1, hIeq ▸ c.2⟩
        invFun := fun c => ⟨c.1, hIeq.symm ▸ c.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [heq]
  exact hINsum

end LebedevaOrbifolds.Proofs
