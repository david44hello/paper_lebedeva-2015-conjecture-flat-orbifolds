module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Basic
public import LebedevaOrbifolds.Defs.Midpoint
public import LebedevaOrbifolds.Defs.Constructions
public import LebedevaOrbifolds.Defs.TorusAndDescent
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.GroupTheory.Finiteness

@[expose] public section

/-!
# Shared Geometric and Lattice Helpers for Crystallographic Groups

This module provides core Cartan barycenter, point-stabilizer finiteness,
`ℤ`-lattice basis construction, finiteness of `MaxFiniteClasses Γ`,
rational-space finiteness, and central-inversion `T[2]` lower-bound helpers.
-/

namespace LebedevaOrbifolds.Proofs.LaneB

open LebedevaOrbifolds

/-! ### 1. Cartan Fixed-Point Theorem and Fixed-Flat Structure -/

/-- Barycenter fixed point (Cartan's theorem) for any finite subgroup of `Isom(E^n)`. -/
theorem exists_mem_fixSet_of_finite {n : ℕ} {Γ : Subgroup (EucIsom n)}
    {F : Subgroup Γ} (hF : (F : Set Γ).Finite) :
    (fixSet F).Nonempty := by
  have : Finite F := hF.to_subtype
  let _ : Fintype F := Fintype.ofFinite F
  have hcard_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(⟨1, F.one_mem⟩ : F)⟩
  have hcard_ne : (Fintype.card F : ℝ) ≠ 0 := ne_of_gt hcard_pos
  refine ⟨((Fintype.card F : ℝ)⁻¹) • ∑ h : F, h.1.1 0, fun g hg => ?_⟩
  rw [isom_apply_eq, map_smul, map_sum]
  have hterm : ∀ h : F, linearPart g.1 (h.1.1 0) = (⟨g, hg⟩ * h).1.1 0 - g.1 0 := fun h => by
    have h1 := isom_apply_eq g.1 (h.1.1 0)
    change linearPart g.1 (h.1.1 0) = g.1 (h.1.1 0) - g.1 0
    rw [h1]
    abel
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
  have hreindex : (∑ h : F, (⟨g, hg⟩ * h).1.1 0) = ∑ h : F, h.1.1 0 :=
    Fintype.sum_equiv (Equiv.mulLeft (⟨g, hg⟩ : F)) _ _ (fun _ => rfl)
  rw [hreindex, smul_sub]
  have hcancel : (Fintype.card F : ℝ)⁻¹ • ((Fintype.card F : ℕ) • g.1 0) = g.1 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
  rw [hcancel]
  abel

/-- Difference of two images of an isometry equals its linear part on the difference. -/
theorem isom_sub_eq_linearPart {n : ℕ} (f : EucIsom n) (x y : Euc n) :
    f x - f y = linearPart f (x - y) := by
  rw [isom_apply_eq f x, isom_apply_eq f y, map_sub]
  abel

/-- Given a base fixed point `x₀ ∈ fixSet F`, `fixSet F = x₀ + fixDir F`. -/
theorem mem_fixSet_iff_sub_mem_fixDir {n : ℕ} {Γ : Subgroup (EucIsom n)}
    {F : Subgroup Γ} {x₀ : Euc n} (hx₀ : x₀ ∈ fixSet F) (x : Euc n) :
    x ∈ fixSet F ↔ x - x₀ ∈ fixDir F := by
  constructor
  · intro hx g hg
    show linearPart g.1 (x - x₀) = x - x₀
    rw [← isom_sub_eq_linearPart, hx g hg, hx₀ g hg]
  · intro hv g hg
    have h1 := hv g hg
    change linearPart g.1 (x - x₀) = x - x₀ at h1
    rw [← isom_sub_eq_linearPart, hx₀ g hg] at h1
    exact sub_left_inj.mp h1

/-- If `fixDir F = ⊥` and `x₀ ∈ fixSet F`, then `fixSet F = {x₀}`. -/
theorem fixSet_eq_singleton_of_fixDir_bot {n : ℕ} {Γ : Subgroup (EucIsom n)}
    {F : Subgroup Γ} {x₀ : Euc n} (hx₀ : x₀ ∈ fixSet F) (hbot : fixDir F = ⊥) :
    fixSet F = {x₀} := by
  ext x
  rw [mem_fixSet_iff_sub_mem_fixDir hx₀, hbot, Submodule.mem_bot, sub_eq_zero, Set.mem_singleton_iff]

/-- Point stabilizer `Stab_Γ(x)` as a subgroup of `Γ`. -/
def pointStab {n : ℕ} (Γ : Subgroup (EucIsom n)) (x : Euc n) : Subgroup Γ where
  carrier := {γ : Γ | γ.1 x = x}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a.1 (b.1 x) = x
    rw [hb, ha]
  inv_mem' {a} ha := by
    change a.1⁻¹ x = x
    calc a.1⁻¹ x = a.1⁻¹ (a.1 x) := by rw [ha]
      _ = x := a.1.symm_apply_apply x

/-- In a discrete isometry group, every point stabilizer is finite. -/
theorem pointStab_finite {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hdisc : IsDiscreteIsomGroup Γ) (x : Euc n) :
    (pointStab Γ x : Set Γ).Finite := by
  apply (hdisc (2 * ‖x‖)).subset
  intro γ hγ
  change ‖γ.1 0‖ ≤ 2 * ‖x‖
  have hfix : γ.1 x = x := hγ
  have hdist : ‖γ.1 0 - x‖ = ‖x‖ := by
    have h1 : dist (γ.1 0) (γ.1 x) = dist (0 : Euc n) x := γ.1.dist_eq 0 x
    rw [hfix, dist_eq_norm, dist_eq_norm, zero_sub, norm_neg] at h1
    exact h1
  calc ‖γ.1 0‖ = ‖(γ.1 0 - x) + x‖ := by abel_nf
    _ ≤ ‖γ.1 0 - x‖ + ‖x‖ := norm_add_le _ _
    _ = ‖x‖ + ‖x‖ := by rw [hdist]
    _ = 2 * ‖x‖ := by ring

/-- Any maximal finite subgroup equals the stabilizer of each of its fixed points. -/
theorem isMaximalFinite_eq_pointStab {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hdisc : IsDiscreteIsomGroup Γ) {F : Subgroup Γ} (hF : IsMaximalFinite Γ F)
    {x : Euc n} (hx : x ∈ fixSet F) :
    F = pointStab Γ x := by
  have hle : F ≤ pointStab Γ x := fun g hg => hx g hg
  exact (hF.2 (pointStab Γ x) (pointStab_finite hdisc x) hle).symm

/-- A point stabilizer whose fixed set is a singleton `{x}` is automatically maximal finite. -/
theorem isMaximalFinite_pointStab_of_fixDir_bot {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hdisc : IsDiscreteIsomGroup Γ) (x : Euc n)
    (hbot : fixDir (pointStab Γ x) = ⊥) :
    IsMaximalFinite Γ (pointStab Γ x) := by
  refine ⟨pointStab_finite hdisc x, fun H hH hle => ?_⟩
  rcases exists_mem_fixSet_of_finite hH with ⟨y, hy⟩
  have hy_stab : y ∈ fixSet (pointStab Γ x) := fun g hg => hy g (hle hg)
  have hx_stab : x ∈ fixSet (pointStab Γ x) := fun g hg => hg
  have hyx : y = x := by
    have hs := fixSet_eq_singleton_of_fixDir_bot hx_stab hbot
    rw [hs] at hy_stab
    exact hy_stab
  subst hyx
  exact le_antisymm (fun g hg => hy g hg) hle

/-- Every finite subgroup of `Γ` is contained in a maximal finite subgroup (for cocompact `Γ`,
or whenever point stabilizers are bounded — in fact for any discrete `Γ` via finite overgroups
fixing a point? Wait: for any finite `F` with `x ∈ fixSet F`, `pointStab Γ x` is finite, and
the set of finite subgroups above `F` inside `Γ` can be extended by induction on `|ρ(H)|`
when `pointGroup Γ` is finite!). -/
theorem linearPart_injective_on_finite {n : ℕ} {Γ : Subgroup (EucIsom n)}
    {F : Subgroup Γ} (hF : (F : Set Γ).Finite) :
    ∀ g₁ ∈ F, ∀ g₂ ∈ F, linearPart g₁.1 = linearPart g₂.1 → g₁ = g₂ := by
  rcases exists_mem_fixSet_of_finite hF with ⟨x₀, hx₀⟩
  intro g₁ hg₁ g₂ hg₂ hlin
  apply Subtype.ext
  apply IsometryEquiv.ext
  intro x
  have h1 := isom_sub_eq_linearPart g₁.1 x x₀
  have h2 := isom_sub_eq_linearPart g₂.1 x x₀
  rw [hx₀ g₁ hg₁] at h1
  rw [hx₀ g₂ hg₂] at h2
  rw [hlin] at h1
  exact sub_left_inj.mp (h1.trans h2.symm)

/-- In a group with finite point group, every finite subgroup has cardinality `≤ Nat.card (pointGroup Γ)`. -/
theorem card_finite_le_pointGroup {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hG : (pointGroup Γ : Set (Orth n)).Finite)
    {F : Subgroup Γ} (hF : (F : Set Γ).Finite) :
    Nat.card F ≤ Nat.card (pointGroup Γ) := by
  have : Finite (pointGroup Γ) := hG.to_subtype
  have : Finite F := hF.to_subtype
  let f : F → pointGroup Γ := fun g => ⟨linearPart g.1.1, ⟨g.1.1, g.1.2, rfl⟩⟩
  have hfinj : Function.Injective f := fun a b hab => by
    apply Subtype.ext
    exact linearPart_injective_on_finite hF a.1 a.2 b.1 b.2 (congrArg Subtype.val hab)
  exact Nat.card_le_card_of_injective f hfinj

/-- Every finite subgroup of a group with finite point group extends to a maximal finite subgroup. -/
theorem exists_maximalFinite_ge {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hG : (pointGroup Γ : Set (Orth n)).Finite)
    {F : Subgroup Γ} (hF : (F : Set Γ).Finite) :
    ∃ M : Subgroup Γ, IsMaximalFinite Γ M ∧ F ≤ M := by
  have : Finite (pointGroup Γ) := hG.to_subtype
  let B := Nat.card (pointGroup Γ)
  suffices ∀ k : ℕ, ∀ H : Subgroup Γ, (H : Set Γ).Finite → B - Nat.card H ≤ k →
      ∃ M : Subgroup Γ, IsMaximalFinite Γ M ∧ H ≤ M by
    exact this (B - Nat.card F) F hF le_rfl
  intro k
  induction k with
  | zero =>
    intro H hH hk
    refine ⟨H, ⟨hH, fun K hK hle => ?_⟩, le_rfl⟩
    have hK_le : Nat.card K ≤ B := card_finite_le_pointGroup hG hK
    have hH_ge : B ≤ Nat.card H := Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero hk)
    have : Finite K := hK.to_subtype
    have : Finite H := hH.to_subtype
    let _ : Fintype K := Fintype.ofFinite K
    let _ : Fintype H := Fintype.ofFinite H
    let incl : H → K := fun x => ⟨x.1, hle x.2⟩
    have hinj : Function.Injective incl := fun a b h => Subtype.ext (congrArg (fun z : K => z.1) h)
    have hcard_eq : Fintype.card H = Fintype.card K := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact le_antisymm (Nat.card_le_card_of_injective incl hinj) (hK_le.trans hH_ge)
    have hbij : Function.Bijective incl := (Fintype.bijective_iff_injective_and_card incl).mpr ⟨hinj, hcard_eq⟩
    apply le_antisymm _ hle
    intro x hx
    rcases hbij.2 ⟨x, hx⟩ with ⟨y, hy⟩
    have : y.1 = x := congrArg (fun z : K => z.1) hy
    rw [← this]
    exact y.2
  | succ k ih =>
    intro H hH hk
    by_cases hmax : IsMaximalFinite Γ H
    · exact ⟨H, hmax, le_rfl⟩
    · simp only [IsMaximalFinite, hH, true_and, not_forall] at hmax
      rcases hmax with ⟨K, hK, hle, hne⟩
      have hstrict : Nat.card H < Nat.card K := by
        have : Finite K := hK.to_subtype
        have : Finite H := hH.to_subtype
        let _ : Fintype K := Fintype.ofFinite K
        let _ : Fintype H := Fintype.ofFinite H
        let incl : H → K := fun x => ⟨x.1, hle x.2⟩
        have hinj : Function.Injective incl := fun a b h => Subtype.ext (congrArg (fun z : K => z.1) h)
        have hle_c : Nat.card H ≤ Nat.card K := Nat.card_le_card_of_injective incl hinj
        rcases eq_or_lt_of_le hle_c with heq | hlt
        · exfalso
          apply hne
          have hcard_eq : Fintype.card H = Fintype.card K := by
            rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
          have hbij : Function.Bijective incl :=
            (Fintype.bijective_iff_injective_and_card incl).mpr ⟨hinj, hcard_eq⟩
          apply le_antisymm _ hle
          intro x hx
          rcases hbij.2 ⟨x, hx⟩ with ⟨y, hy⟩
          have : y.1 = x := congrArg (fun z : K => z.1) hy
          rw [← this]
          exact y.2
        · exact hlt
      have hK_le : Nat.card K ≤ B := card_finite_le_pointGroup hG hK
      have hk' : B - Nat.card K ≤ k := by omega
      rcases ih K hK hk' with ⟨M, hM, hKM⟩
      exact ⟨M, hM, hle.trans hKM⟩

/-! ### 2. Lattice Basis, `ℤ`-Lattice Structure, and Finiteness of `ℳ(Γ)` -/

/-- The translation lattice of a discrete isometry group has discrete topology. -/
theorem discreteTopology_transLattice {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hdisc : IsDiscreteIsomGroup Γ) :
    DiscreteTopology (transLattice Γ).toIntSubmodule := by
  let L := (transLattice Γ).toIntSubmodule
  have hfin1 : {v : L | ‖v.1‖ ≤ 1}.Finite := by
    have hS : {γ : Γ | ‖γ.1 0‖ ≤ 1}.Finite := hdisc 1
    let f : L → Γ := fun v => ⟨transIsom v.1, v.2⟩
    have hfinj : Function.Injective f := fun a b hab => by
      have h0 := congrArg (fun g : Γ => g.1 0) hab
      simp only [f, transIsom_apply, zero_add] at h0
      exact Subtype.ext h0
    refine Set.Finite.of_finite_image (f := f) ?_ hfinj.injOn
    apply hS.subset
    rintro _ ⟨v, hv, rfl⟩
    change ‖transIsom v.1 0‖ ≤ 1
    simpa [transIsom_apply] using hv
  have hopen0 : IsOpen ({(0 : L)} : Set L) := by
    classical
    let T : Set L := {v : L | ‖v.1‖ ≤ 1} \ {0}
    have hTfin : T.Finite := hfin1.sdiff
    let r : ℝ := if h : T.Nonempty then
      min 1 ((hTfin.toFinset.image (fun v : L => ‖v.1‖)).min' (by simpa [Set.Finite.toFinset_nonempty]))
    else 1
    have hr_pos : 0 < r := by
      dsimp only [r]
      split_ifs with h
      · apply lt_min zero_lt_one
        rw [Finset.lt_min'_iff]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
        have hv' : v ∈ T := hTfin.mem_toFinset.mp hv
        have hv0 : v.1 ≠ 0 := fun h0 => hv'.2 (Subtype.ext h0)
        exact norm_pos_iff.mpr hv0
      · exact zero_lt_one
    rw [Metric.isOpen_singleton_iff]
    refine ⟨r, hr_pos, fun v hv => ?_⟩
    by_contra hne
    have hv_norm : ‖v.1‖ < r := by
      simpa [Subtype.dist_eq, dist_eq_norm] using hv
    have hv1 : ‖v.1‖ ≤ 1 := by
      have hr1 : r ≤ 1 := by
        dsimp only [r]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
      linarith
    have hvT : v ∈ T := ⟨hv1, hne⟩
    have hTne : T.Nonempty := ⟨v, hvT⟩
    have hle : r ≤ ‖v.1‖ := by
      dsimp only [r]
      rw [dite_eq_left hTne]
      exact (min_le_right _ _).trans
        (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (hTfin.mem_toFinset.mpr hvT)))
    linarith
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hcont : Continuous (fun y : L => y - x) := continuous_id.sub continuous_const
  have hpre : (fun y : L => y - x) ⁻¹' {0} = {x} := by
    ext y; simp [sub_eq_zero]
  rw [← hpre]
  exact hopen0.preimage hcont

/-- Every cocompact crystallographic group admits a `ℤ`-basis of `transLattice Γ`
which is an `ℝ`-basis of `Euc n`. -/
theorem exists_latticeBasis_of_cocompact {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hΓ : IsCocompactCryst Γ) :
    ∃ b : Module.Basis (Fin n) ℝ (Euc n), IsLatticeBasis Γ b := by
  let L : Submodule ℤ (Euc n) := (transLattice Γ).toIntSubmodule
  have : DiscreteTopology L := discreteTopology_transLattice hΓ.1
  have : IsZLattice ℝ L := ⟨hΓ.2.1⟩
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  let b0 := Module.Free.chooseBasis ℤ L
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = Fintype.card (Fin n) := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L,
      finrank_euclideanSpace_fin, Fintype.card_fin]
  let bℤ : Module.Basis (Fin n) ℤ L := b0.reindex (Fintype.equivOfCardEq hcard)
  let b : Module.Basis (Fin n) ℝ (Euc n) := bℤ.ofZLatticeBasis ℝ L
  refine ⟨b, fun v => ?_⟩
  constructor
  · intro hv i
    refine ⟨bℤ.repr (⟨v, hv⟩ : L) i, ?_⟩
    exact Module.Basis.ofZLatticeBasis_repr_apply ℝ L bℤ ⟨v, hv⟩ i
  · intro hcoord
    choose k hk using hcoord
    have hv_eq : v = ∑ i : Fin n, (k i : ℝ) • b i := by
      conv_lhs => rw [← b.sum_repr v]
      apply Finset.sum_congr rfl
      intro i _
      rw [hk i]
    rw [hv_eq]
    refine (transLattice Γ).sum_mem (fun i _ => ?_)
    have hbi : b i ∈ transLattice Γ := by
      rw [Module.Basis.ofZLatticeBasis_apply]
      exact (bℤ i).2
    rw [Int.cast_smul_eq_zsmul ℝ (k i) (b i)]
    exact (transLattice Γ).zsmul_mem hbi (k i)

/-- Every point `x ∈ Euc n` can be translated by `transLattice Γ` into `parallelotope b`. -/
theorem exists_sub_mem_parallelotope {n : ℕ} {Γ : Subgroup (EucIsom n)}
    {b : Module.Basis (Fin n) ℝ (Euc n)} (hb : IsLatticeBasis Γ b) (x : Euc n) :
    ∃ ℓ ∈ transLattice Γ, x - ℓ ∈ parallelotope b := by
  let k : Fin n → ℤ := fun i => ⌊b.repr x i⌋
  let ℓ : Euc n := ∑ i : Fin n, (k i : ℝ) • b i
  have hℓ : ℓ ∈ transLattice Γ := by
    rw [hb]
    intro i
    refine ⟨k i, ?_⟩
    simp [ℓ, map_sum, map_smul, Finsupp.single_apply]
  refine ⟨ℓ, hℓ, fun i => ?_⟩
  have hrepr : b.repr (x - ℓ) i = b.repr x i - (k i : ℝ) := by
    simp [ℓ, map_sub, map_sum, map_smul, Finsupp.single_apply]
  rw [hrepr]
  exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩

/-- The fundamental parallelotope of any basis is bounded. -/
theorem parallelotope_norm_le {n : ℕ} (b : Module.Basis (Fin n) ℝ (Euc n)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ parallelotope b, ‖x‖ ≤ R := by
  refine ⟨∑ i : Fin n, ‖b i‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _), fun x hx => ?_⟩
  calc ‖x‖ = ‖∑ i : Fin n, b.repr x i • b i‖ := by rw [b.sum_repr x]
    _ ≤ ∑ i : Fin n, ‖b.repr x i • b i‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, |b.repr x i| * ‖b i‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin n, 1 * ‖b i‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [abs_of_nonneg (hx i).1]
      exact le_of_lt (hx i).2
    _ = ∑ i : Fin n, ‖b i‖ := by simp

/-- Every cocompact crystallographic group has finitely many maximal finite subgroup classes. -/
theorem finite_maxFiniteClasses_of_cocompact {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hΓ : IsCocompactCryst Γ) :
    Finite (MaxFiniteClasses Γ) := by
  rcases exists_latticeBasis_of_cocompact hΓ with ⟨b, hb⟩
  rcases parallelotope_norm_le b with ⟨R, _, hR⟩
  let S : Set Γ := {γ : Γ | ‖γ.1 0‖ ≤ 2 * R}
  have hSfin : S.Finite := hΓ.1 (2 * R)
  have : Finite S := hSfin.to_subtype
  have : Finite (Set S) := inferInstance
  -- Map each maximal class to a representative subgroup contained in S
  have hex : ∀ c : MaxFiniteClasses Γ, ∃ A : Set S,
      ∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F),
        Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = c ∧
        (F : Set Γ) = Subtype.val '' A := by
    intro c
    induction c using Quotient.inductionOn' with
    | h F =>
      rcases exists_mem_fixSet_of_finite F.2.1 with ⟨x, hx⟩
      rcases exists_sub_mem_parallelotope hb x with ⟨ℓ, hℓ, hxℓ⟩
      let t : Γ := ⟨transIsom (-ℓ), (transLattice Γ).neg_mem hℓ⟩
      let F' : Subgroup Γ := F.1.map (MulAut.conj t).toMonoidHom
      have hconj : IsConjSubgroup F.1 F' := by
        refine ⟨t, fun g => ?_⟩
        constructor
        · rintro ⟨f, hf, rfl⟩
          simpa [MulAut.conj_apply, mul_assoc] using hf
        · intro hg
          refine ⟨t⁻¹ * g * t, hg, ?_⟩
          simp [mul_assoc]
      have hF' : IsMaximalFinite Γ F' := by
        refine ⟨F.2.1.image _, fun H hH hle => ?_⟩
        let H0 : Subgroup Γ := H.map (MulAut.conj t⁻¹).toMonoidHom
        have hH0fin : (H0 : Set Γ).Finite := hH.image _
        have hFH0 : F.1 ≤ H0 := fun f hf => by
          refine ⟨t * f * t⁻¹, hle ⟨f, hf, rfl⟩, ?_⟩
          simp [mul_assoc]
        have hH0eq : H0 = F.1 := F.2.2 H0 hH0fin hFH0
        apply le_antisymm _ hle
        intro h hh
        have : t⁻¹ * h * t ∈ F.1 := by
          rw [← hH0eq]
          exact ⟨h, hh, rfl⟩
        refine ⟨t⁻¹ * h * t, this, ?_⟩
        simp [MulAut.conj_apply, mul_assoc]
      have hsub : (F' : Set Γ) ⊆ S := by
        rintro g ⟨f, hf, rfl⟩
        change ‖(t * f * t⁻¹).1 0‖ ≤ 2 * R
        have hfix : (t * f * t⁻¹).1 (x - ℓ) = x - ℓ := by
          have htinv : t⁻¹.1 (x - ℓ) = x := by
            have : t⁻¹.1 = transIsom ℓ := by
              change (transIsom (-ℓ))⁻¹ = transIsom ℓ
              rw [← transIsom_neg, neg_neg]
            rw [this, transIsom_apply]
            abel
          change t.1 (f.1 (t⁻¹.1 (x - ℓ))) = x - ℓ
          rw [htinv, hx f hf]
          show (x + -ℓ) = x - ℓ
          abel
        have hdist : ‖(t * f * t⁻¹).1 0 - (x - ℓ)‖ = ‖x - ℓ‖ := by
          have h1 := (t * f * t⁻¹).1.dist_eq 0 (x - ℓ)
          rw [hfix, dist_eq_norm, dist_eq_norm, zero_sub, norm_neg] at h1
          exact h1
        have hnorm : ‖x - ℓ‖ ≤ R := hR (x - ℓ) hxℓ
        calc ‖(t * f * t⁻¹).1 0‖
            = ‖((t * f * t⁻¹).1 0 - (x - ℓ)) + (x - ℓ)‖ := by abel_nf
          _ ≤ ‖(t * f * t⁻¹).1 0 - (x - ℓ)‖ + ‖x - ℓ‖ := norm_add_le _ _
          _ = ‖x - ℓ‖ + ‖x - ℓ‖ := by rw [hdist]
          _ ≤ R + R := add_le_add hnorm hnorm
          _ = 2 * R := by ring
      refine ⟨{s : S | s.1 ∈ F'}, F', hF', Quotient.sound (isConjSubgroup_symm hconj), ?_⟩
      ext g
      constructor
      · intro hg
        exact ⟨⟨g, hsub hg⟩, hg, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact hs
  choose f hf using hex
  have hfinj : Function.Injective f := fun c₁ c₂ heq => by
    rcases hf c₁ with ⟨F₁, hF₁, hc₁, hset₁⟩
    rcases hf c₂ with ⟨F₂, hF₂, hc₂, hset₂⟩
    rw [heq] at hset₁
    have hFeq : F₁ = F₂ := by
      ext g
      have := Set.ext_iff.mp (hset₁.trans hset₂.symm) g
      exact this
    subst hFeq
    rw [← hc₁, ← hc₂]
  exact Finite.of_injective f hfinj

/-! ### 3. Rational Space Dimension and Basic `N ≤ W` Helper -/

/-- For a cocompact crystallographic group, `rationalSpace Γ` has `ℚ`-dimension `n`. -/
theorem rationalSpace_finite_and_finrank {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hΓ : IsCocompactCryst Γ) :
    Module.Finite ℚ (rationalSpace Γ) ∧ Module.finrank ℚ (rationalSpace Γ) = n := by
  rcases exists_latticeBasis_of_cocompact hΓ with ⟨b, hb⟩
  have hbi : ∀ i : Fin n, b i ∈ rationalSpace Γ := fun i => by
    apply Submodule.subset_span
    show b i ∈ transLattice Γ
    rw [hb]
    intro j
    by_cases hij : j = i
    · subst hij; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [hij]⟩
  let v : Fin n → rationalSpace Γ := fun i => ⟨b i, hbi i⟩
  have hli : LinearIndependent ℚ v := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hreal : ∑ j ∈ s, (c j : ℝ) • b j = 0 := by
      have h0 : (∑ j ∈ s, c j • v j).1 = 0 := congrArg Subtype.val hc
      simpa [v, Rat.cast_smul_eq_qsmul] using h0
    have hliR := b.linearIndependent
    rw [linearIndependent_iff'] at hliR
    exact_mod_cast hliR s (fun j => (c j : ℝ)) hreal i hi
  have hspan : Submodule.span ℚ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hx' : x ∈ Submodule.span ℚ (Set.range b) := by
      have hle : (transLattice Γ : Set (Euc n)) ⊆ Submodule.span ℚ (Set.range b) := by
        intro w hw
        have hcoord := (hb w).mp hw
        choose k hk using hcoord
        have hw_eq : w = ∑ i : Fin n, (k i : ℚ) • b i := by
          conv_lhs => rw [← b.sum_repr w]
          apply Finset.sum_congr rfl
          intro i _
          rw [hk i, ← Rat.cast_smul_eq_qsmul ℝ (k i : ℚ) (b i), Rat.cast_intCast]
        rw [hw_eq]
        exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      exact Submodule.span_le.mpr hle hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx' ⊢
    rcases hx' with ⟨c, hc⟩
    refine ⟨c, Subtype.ext ?_⟩
    simpa [v] using hc
  let bQ : Module.Basis (Fin n) ℚ (rationalSpace Γ) := Module.Basis.mk hli hspan.ge
  exact ⟨Module.Finite.of_basis bQ, by rw [Module.finrank_eq_card_basis bQ, Fintype.card_fin]⟩

/-- Basic inequality `N(Γ) ≤ W(Γ)` whenever `MaxFiniteClasses Γ` is finite. -/
theorem N_le_W_of_finite {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hfin : Finite (MaxFiniteClasses Γ)) :
    N Γ ≤ W Γ := by
  let _ : Fintype (MaxFiniteClasses Γ) := Fintype.ofFinite _
  classical
  rw [N, W, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  have hcard : Fintype.card {c : MaxFiniteClasses Γ // classDim c = 0} =
      (Finset.univ.filter (fun c : MaxFiniteClasses Γ => classDim c = 0)).card :=
    Fintype.card_subtype _
  rw [hcard]
  calc (Finset.univ.filter (fun c : MaxFiniteClasses Γ => classDim c = 0)).card
      = ∑ _c ∈ Finset.univ.filter (fun c : MaxFiniteClasses Γ => classDim c = 0), 1 := by simp
    _ ≤ ∑ c ∈ Finset.univ.filter (fun c : MaxFiniteClasses Γ => classDim c = 0), 2 ^ classDim c := by
        apply Finset.sum_le_sum
        intro c _
        exact Nat.one_le_two_pow
    _ ≤ ∑ c : MaxFiniteClasses Γ, 2 ^ classDim c := by
        apply Finset.sum_le_univ_sum_of_nonneg
        intro c
        exact Nat.zero_le _

/-! ### 4. Unified Central-Inversion `T[2]` Lower Bound for Conjecture 4.3 Families -/

/-- If `Γ` is cocompact crystallographic with `(negOrth n).toIsometryEquiv ∈ Γ`,
and `K ≤ pointGroup Γ` is a subgroup whose linear elements belong to `Γ` and fix every
half-lattice point `p ∈ ½ L` modulo `L` (for instance `K = {1, -I_n}` or
`K = signFlipGroup n` on `ℤ^n`), then `|K| * 2^n ≤ |G| * N(Γ)`. -/
theorem negOrth_two_torsion_lower_bound {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hΓ : IsCocompactCryst Γ)
    (hneg : (negOrth n).toIsometryEquiv ∈ Γ)
    (K : Subgroup (pointGroup Γ))
    (hK_split : ∀ k ∈ K, k.1.toIsometryEquiv ∈ Γ)
    (hK_act : ∀ k ∈ K, ∀ v ∈ transLattice Γ, k.1 ((1 / 2 : ℝ) • v) - (1 / 2 : ℝ) • v ∈ transLattice Γ) :
    Nat.card K * 2 ^ n ≤ Nat.card (pointGroup Γ) * N Γ := by
  rcases exists_latticeBasis_of_cocompact hΓ with ⟨b, hb⟩
  have : Finite (MaxFiniteClasses Γ) := finite_maxFiniteClasses_of_cocompact hΓ
  have : Finite (pointGroup Γ) := hΓ.2.2.to_subtype
  have : Finite K := inferInstance
  let _ : Fintype (pointGroup Γ) := Fintype.ofFinite _
  let _ : Fintype K := Fintype.ofFinite _
  let _ : Fintype {c : MaxFiniteClasses Γ // classDim c = 0} := Fintype.ofFinite _
  -- Half-lattice points p(ε) for ε : Fin n → Bool
  let p : (Fin n → Bool) → Euc n :=
    fun ε => ∑ i : Fin n, (if ε i then (1 / 2 : ℝ) else 0) • b i
  have h2p : ∀ ε, (2 : ℝ) • p ε ∈ transLattice Γ := fun ε => by
    rw [hb]
    intro i
    refine ⟨if ε i then 1 else 0, ?_⟩
    simp only [p, map_smul, map_sum, Finsupp.coe_smul, Finsupp.coe_finsetSum,
      Pi.smul_apply, Finset.sum_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    cases ε i <;> norm_num
  have hp_neg_fix : ∀ ε, ∃ γ ∈ pointStab Γ (p ε), linearPart γ.1 = negOrth n := fun ε => by
    let g : EucIsom n := transIsom ((2 : ℝ) • p ε) * (negOrth n).toIsometryEquiv
    have hgΓ : g ∈ Γ := Γ.mul_mem (h2p ε) hneg
    refine ⟨⟨g, hgΓ⟩, ?_, ?_⟩
    · change transIsom ((2 : ℝ) • p ε) ((negOrth n) (p ε)) = p ε
      rw [transIsom_apply]
      change -(p ε) + (2 : ℝ) • p ε = p ε
      rw [two_smul]
      abel
    · change linearPart (transIsom ((2 : ℝ) • p ε) * (negOrth n).toIsometryEquiv) = negOrth n
      rw [map_mul, linearPart_transIsom, one_mul]
      ext x
      simp [linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply, negOrth]
  have hp_bot : ∀ ε, fixDir (pointStab Γ (p ε)) = ⊥ := fun ε => by
    rcases hp_neg_fix ε with ⟨γ, hγ, hlin⟩
    rw [eq_bot_iff]
    intro v hv
    have h1 := hv γ hγ
    change linearPart γ.1 v = v at h1
    rw [hlin] at h1
    change -v = v at h1
    have h2 : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      calc v + v = -v + v := by nth_rw 1 [← h1]
        _ = 0 := neg_add_cancel v
    have : v = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
    exact (Submodule.mem_bot ℝ).mpr this
  have hp_max : ∀ ε, IsMaximalFinite Γ (pointStab Γ (p ε)) :=
    fun ε => isMaximalFinite_pointStab_of_fixDir_bot hΓ.1 (p ε) (hp_bot ε)
  have hp_dim : ∀ ε, fixDim (pointStab Γ (p ε)) = 0 := fun ε => by
    rw [fixDim, hp_bot ε, finrank_bot]
  let cls : (Fin n → Bool) → {c : MaxFiniteClasses Γ // classDim c = 0} :=
    fun ε => ⟨Quotient.mk (conjSetoid Γ) ⟨pointStab Γ (p ε), hp_max ε⟩, hp_dim ε⟩
  -- Distinct ε give distinct torus points
  have htorus_inj : Function.Injective (fun ε => (QuotientAddGroup.mk (p ε) : Torus Γ)) := by
    intro ε₁ ε₂ heq
    have hdiff : -(p ε₁) + p ε₂ ∈ transLattice Γ := QuotientAddGroup.eq.mp heq
    have hcoord := (hb (-(p ε₁) + p ε₂)).mp hdiff
    ext i
    rcases hcoord i with ⟨m, hm⟩
    have hr : b.repr (-(p ε₁) + p ε₂) i =
        (if ε₂ i then (1 / 2 : ℝ) else 0) - (if ε₁ i then (1 / 2 : ℝ) else 0) := by
      simp only [p, map_add, map_neg, map_sum, map_smul, Finsupp.coe_add, Finsupp.coe_neg,
        Finsupp.coe_finsetSum, Finsupp.coe_smul, Pi.add_apply, Pi.neg_apply, Finset.sum_apply,
        Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hr] at hm
    cases h1 : ε₁ i <;> cases h2 : ε₂ i
    · rfl
    · rw [h1, h2] at hm
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hm
      have h2m : (2 * m : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (m : ℝ) = 1)
      omega
    · rw [h1, h2] at hm
      simp only [Bool.false_eq_true, ↓reduceIte, zero_sub] at hm
      have h2m : (2 * m : ℤ) = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * (m : ℝ) = -1)
      omega
    · rfl
  -- If cls ε₁ = cls ε₂, then ∃ g ∈ pointGroup Γ sending mk (p ε₁) to mk (p ε₂)
  have hcls_orb : ∀ ε₁ ε₂, cls ε₁ = cls ε₂ →
      ∃ g : pointGroup Γ, torusAct Γ g (QuotientAddGroup.mk (p ε₁)) = QuotientAddGroup.mk (p ε₂) := by
    intro ε₁ ε₂ heq
    have hq : Quotient.mk (conjSetoid Γ) ⟨pointStab Γ (p ε₁), hp_max ε₁⟩ =
        Quotient.mk (conjSetoid Γ) ⟨pointStab Γ (p ε₂), hp_max ε₂⟩ :=
      congrArg Subtype.val heq
    rcases Quotient.exact hq with ⟨γ, hγ⟩
    have hfix2 : γ.1 (p ε₁) ∈ fixSet (pointStab Γ (p ε₂)) := by
      intro s hs
      have hconj : γ⁻¹ * s * γ ∈ pointStab Γ (p ε₁) := (hγ s).mp hs
      have h1 : (γ⁻¹ * s * γ).1 (p ε₁) = p ε₁ := hconj
      have h2 : γ.1 ((γ⁻¹ * s * γ).1 (p ε₁)) = γ.1 (p ε₁) := congrArg γ.1 h1
      simpa [IsometryEquiv.mul_apply] using h2
    have hsing : fixSet (pointStab Γ (p ε₂)) = {p ε₂} :=
      fixSet_eq_singleton_of_fixDir_bot (fun _ h => h) (hp_bot ε₂)
    rw [hsing, Set.mem_singleton_iff] at hfix2
    let g : pointGroup Γ := ⟨linearPart γ.1, ⟨γ.1, γ.2, rfl⟩⟩
    refine ⟨g, ?_⟩
    show QuotientAddGroup.mk (g.2.choose (p ε₁)) = QuotientAddGroup.mk (p ε₂)
    rw [← hfix2]
    apply QuotientAddGroup.eq.mpr
    have hlin : linearPart γ.1 = linearPart g.2.choose := g.2.choose_spec.2.symm
    have hsub := sub_apply_mem_transLattice_of_linearPart_eq
      (γ₁ := γ) (γ₂ := ⟨g.2.choose, g.2.choose_spec.1⟩) hlin (p ε₁)
    simpa [sub_eq_neg_add, add_comm] using hsub
  -- Every k ∈ K fixes mk (p ε) under torusAct
  have hK_fix : ∀ ε, ∀ k ∈ K, torusAct Γ k (QuotientAddGroup.mk (p ε)) = QuotientAddGroup.mk (p ε) := by
    intro ε k hk
    show QuotientAddGroup.mk (k.2.choose (p ε)) = QuotientAddGroup.mk (p ε)
    apply QuotientAddGroup.eq.mpr
    have hlin : linearPart k.1.toIsometryEquiv = linearPart k.2.choose := by
      have h1 : linearPart k.1.toIsometryEquiv = k.1 := by
        ext x; simp [linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply]
      exact h1.trans k.2.choose_spec.2.symm
    have hdiff1 : k.1 (p ε) - k.2.choose (p ε) ∈ transLattice Γ :=
      sub_apply_mem_transLattice_of_linearPart_eq
        (γ₁ := ⟨k.1.toIsometryEquiv, hK_split k hk⟩)
        (γ₂ := ⟨k.2.choose, k.2.choose_spec.1⟩) hlin (p ε)
    have hp_half : (1 / 2 : ℝ) • ((2 : ℝ) • p ε) = p ε := by
      rw [smul_smul]; norm_num
    have hdiff2 : k.1 (p ε) - p ε ∈ transLattice Γ := by
      have h := hK_act k hk ((2 : ℝ) • p ε) (h2p ε)
      rwa [hp_half] at h
    have hsum : -(k.2.choose (p ε)) + p ε =
        (k.1 (p ε) - k.2.choose (p ε)) - (k.1 (p ε) - p ε) := by abel
    rw [hsum]
    exact (transLattice Γ).sub_mem hdiff1 hdiff2
  -- Fiber cardinality bound: for each 0-dim class c, |fiber c| * |K| ≤ |G|
  classical
  let fiber : {c : MaxFiniteClasses Γ // classDim c = 0} → Finset (Fin n → Bool) :=
    fun c => Finset.univ.filter (fun ε => cls ε = c)
  have hfiber_le : ∀ c : {c : MaxFiniteClasses Γ // classDim c = 0},
      (fiber c).card * Fintype.card K ≤ Fintype.card (pointGroup Γ) := by
    intro c
    by_cases hne : (fiber c).Nonempty
    · rcases hne with ⟨ε₀, hε₀⟩
      have hε₀c : cls ε₀ = c := (Finset.mem_filter.mp hε₀).2
      have hex_g : ∀ ε : {x // x ∈ fiber c},
          ∃ g : pointGroup Γ, torusAct Γ g (QuotientAddGroup.mk (p ε₀)) = QuotientAddGroup.mk (p ε.1) := by
        intro ε
        have hεc : cls ε.1 = c := (Finset.mem_filter.mp ε.2).2
        exact hcls_orb ε₀ ε.1 (hε₀c.trans hεc.symm)
      choose g hg using hex_g
      let Φ : {x // x ∈ fiber c} × K → pointGroup Γ := fun pair => g pair.1 * pair.2.1
      have hΦinj : Function.Injective Φ := by
        intro a b hab
        have hact : torusAct Γ (Φ a) (QuotientAddGroup.mk (p ε₀)) =
            torusAct Γ (Φ b) (QuotientAddGroup.mk (p ε₀)) := by rw [hab]
        simp only [Φ, torusAct_mul, hK_fix ε₀ a.2.1 a.2.2, hK_fix ε₀ b.2.1 b.2.2, hg] at hact
        have heps : a.1 = b.1 := Subtype.ext (htorus_inj hact)
        have hk : a.2 = b.2 := by
          apply Subtype.ext
          have hab' : g a.1 * a.2.1 = g a.1 * b.2.1 := by simpa [Φ, heps] using hab
          exact mul_left_cancel hab'
        exact Prod.ext heps hk
      have hcard := Fintype.card_le_of_injective Φ hΦinj
      simpa [Fintype.card_prod, Fintype.card_coe] using hcard
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  -- Sum over all 0-dim classes c
  have hsum_fibers : ∑ c : {c : MaxFiniteClasses Γ // classDim c = 0}, (fiber c).card = 2 ^ n := by
    have hcard_univ : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [← hcard_univ]
    symm
    exact Finset.card_eq_sum_card_fiberwise (f := cls) (fun _ _ => Finset.mem_univ _)
  have hmain : 2 ^ n * Fintype.card K ≤
      Fintype.card {c : MaxFiniteClasses Γ // classDim c = 0} * Fintype.card (pointGroup Γ) := by
    calc 2 ^ n * Fintype.card K
        = (∑ c : {c : MaxFiniteClasses Γ // classDim c = 0}, (fiber c).card) * Fintype.card K := by
            rw [hsum_fibers]
      _ = ∑ c : {c : MaxFiniteClasses Γ // classDim c = 0}, ((fiber c).card * Fintype.card K) := by
            rw [Finset.sum_mul]
      _ ≤ ∑ _c : {c : MaxFiniteClasses Γ // classDim c = 0}, Fintype.card (pointGroup Γ) :=
            Finset.sum_le_sum (fun c _ => hfiber_le c)
      _ = Fintype.card {c : MaxFiniteClasses Γ // classDim c = 0} * Fintype.card (pointGroup Γ) := by
            simp
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, N, Nat.card_eq_fintype_card]
  linarith

end LebedevaOrbifolds.Proofs.LaneB
