module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Basic
public import LebedevaOrbifolds.Defs.ExternalHyps
public import LebedevaOrbifolds.Defs.TorusAndDescent
public import LebedevaOrbifolds.Proofs.LaneBHelpers
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

/-!
# Cubic Point-Group Classification and 3D Bravais Lattice Reduction

This module provides the finite-group and lattice foundations for `C22`
(`thm_2_11_dim3_cubic_of`) and `C23` (`thm_2_11_dim_le_3_of`):
1. Orthogonal conjugation and positive dilation invariance of `IsCocompactCryst`,
   `IsQIrreducible`, `M`, `N`, `LebedevaBoxRigidityProp`, and `pointGroup`.
2. Concrete 48-element representation `OhCode` of `cubicOh` (`Equiv.Perm (Fin 3) × (Fin 3 → Bool)`),
   exact 5-group classification (`A_4, T_h, T_d, O, O_h`), 1D axis classification,
   and minimal 0D subgroup classification (all machine-checked over the 48 elements).
3. 3D cubic Bravais lattice classification: any `cubicA4`-invariant cocompact lattice
   rescales to one of `cubicLP`, `cubicLI`, or `cubicLF`.
-/

namespace LebedevaOrbifolds.Proofs

open LebedevaOrbifolds
open LebedevaOrbifolds.Proofs.LaneB

private theorem orth_apply_inv {n : ℕ} (U : Orth n) (v : Euc n) : U (U⁻¹ v) = v :=
  U.apply_symm_apply v

/-! ### 1. Conjugation & Positive Scaling Invariance -/

/-- Conjugating a subgroup `Γ ≤ EucIsom n` by `U : Orth n`. -/
noncomputable def orthConjSubgroup {n : ℕ} (U : Orth n) (Γ : Subgroup (EucIsom n)) :
    Subgroup (EucIsom n) :=
  Γ.map (MulAut.conj U.toIsometryEquiv).toMonoidHom

/-- Conjugating an isometry `γ : EucIsom n` by positive scaling `x ↦ c • x` (`0 < c`). -/
noncomputable def scaleIsom {n : ℕ} {c : ℝ} (hc : 0 < c) (γ : EucIsom n) : EucIsom n where
  toFun x := c • γ (c⁻¹ • x)
  invFun x := c • γ⁻¹ (c⁻¹ • x)
  left_inv x := by
    have hcne : c ≠ 0 := hc.ne'
    simp [smul_smul, inv_mul_cancel₀ hcne, mul_inv_cancel₀ hcne]
  right_inv x := by
    have hcne : c ≠ 0 := hc.ne'
    simp [smul_smul, inv_mul_cancel₀ hcne, mul_inv_cancel₀ hcne]
  isometry_toFun x y := by
    rw [edist_dist, edist_dist]; congr 1
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le,
      ← dist_eq_norm, γ.dist_eq, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hc.le), ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- Group automorphism of `EucIsom n` given by positive scaling `c > 0`. -/
noncomputable def scaleAut {n : ℕ} {c : ℝ} (hc : 0 < c) : MulAut (EucIsom n) where
  toFun := scaleIsom hc
  invFun := scaleIsom (inv_pos.mpr hc)
  left_inv γ := by
    apply IsometryEquiv.ext; intro x
    change c⁻¹ • (c • γ (c⁻¹ • ((c⁻¹)⁻¹ • x))) = γ x
    rw [inv_inv]
    simp [smul_smul, inv_mul_cancel₀ hc.ne']
  right_inv γ := by
    apply IsometryEquiv.ext; intro x
    change c • (c⁻¹ • γ ((c⁻¹)⁻¹ • (c⁻¹ • x))) = γ x
    rw [inv_inv]
    simp [smul_smul, mul_inv_cancel₀ hc.ne']
  map_mul' γ₁ γ₂ := by
    apply IsometryEquiv.ext; intro x
    change c • γ₁ (γ₂ (c⁻¹ • x)) = c • γ₁ (c⁻¹ • (c • γ₂ (c⁻¹ • x)))
    simp [smul_smul, inv_mul_cancel₀ hc.ne']

/-- Scaled crystallographic subgroup `c • Γ` for `0 < c`. -/
noncomputable def scaleSubgroup {n : ℕ} {c : ℝ} (hc : 0 < c) (Γ : Subgroup (EucIsom n)) :
    Subgroup (EucIsom n) :=
  Γ.map (scaleAut hc).toMonoidHom

theorem linearPart_orthConj {n : ℕ} (U : Orth n) (γ : EucIsom n) :
    linearPart (U.toIsometryEquiv * γ * U.toIsometryEquiv⁻¹) = U * linearPart γ * U⁻¹ := by
  have hU : linearPart U.toIsometryEquiv = U := by
    apply LinearIsometryEquiv.ext; intro x
    simp [linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply]
  rw [map_mul, map_mul, map_inv, hU]

theorem linearPart_scaleIsom {n : ℕ} {c : ℝ} (hc : 0 < c) (γ : EucIsom n) :
    linearPart (scaleIsom hc γ) = linearPart γ := by
  apply LinearIsometryEquiv.ext; intro x
  have h1 := isom_sub_eq_linearPart (scaleIsom hc γ) x 0
  rw [sub_zero] at h1
  rw [← h1]
  change c • γ (c⁻¹ • x) - c • γ (c⁻¹ • 0) = linearPart γ x
  rw [smul_zero, ← smul_sub, isom_sub_eq_linearPart γ (c⁻¹ • x) 0, sub_zero, map_smul,
    smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

theorem transIsom_orthConj {n : ℕ} (U : Orth n) (v : Euc n) :
    U.toIsometryEquiv * transIsom v * U.toIsometryEquiv⁻¹ = transIsom (U v) := by
  apply IsometryEquiv.ext; intro x
  change U (U.symm x + v) = x + U v
  rw [map_add, U.apply_symm_apply]

theorem transIsom_scaleIsom {n : ℕ} {c : ℝ} (hc : 0 < c) (v : Euc n) :
    scaleIsom hc (transIsom v) = transIsom (c • v) := by
  apply IsometryEquiv.ext; intro x
  change c • (c⁻¹ • x + v) = x + c • v
  rw [smul_add, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- Any `MulAut (EucIsom n)` preserving `fixDim` of subgroups induces a dimension-preserving
bijection on `MaxFiniteClasses`, hence preserves `Finite`, `M`, `N`, and `W`. -/
private theorem mulAut_preserves_counts {n : ℕ} (Φ : MulAut (EucIsom n))
    (Γ : Subgroup (EucIsom n))
    (hdim : ∀ (F : Subgroup Γ),
      fixDim (F.map (Subgroup.equivMapOfInjective Γ Φ.toMonoidHom Φ.injective).toMonoidHom) = fixDim F) :
    (Finite (MaxFiniteClasses (Γ.map Φ.toMonoidHom)) ↔ Finite (MaxFiniteClasses Γ)) ∧
    M (Γ.map Φ.toMonoidHom) = M Γ ∧
    N (Γ.map Φ.toMonoidHom) = N Γ := by
  let Γ' := Γ.map Φ.toMonoidHom
  let eG : Γ ≃* Γ' := Subgroup.equivMapOfInjective Γ Φ.toMonoidHom Φ.injective
  have hmax : ∀ F : Subgroup Γ, IsMaximalFinite Γ F ↔ IsMaximalFinite Γ' (F.map eG.toMonoidHom) := by
    intro F
    constructor
    · rintro ⟨hFfin, hFmax⟩
      refine ⟨hFfin.image _, fun H hHfin hle => ?_⟩
      let H0 := H.map eG.symm.toMonoidHom
      have hF_le : F ≤ H0 := fun x hx => ⟨eG x, hle ⟨x, hx, rfl⟩, eG.symm_apply_apply x⟩
      have hH0_eq := hFmax H0 (hHfin.image _) hF_le
      apply le_antisymm _ hle
      intro y hy
      have hmem : eG.symm y ∈ F := hH0_eq ▸ ⟨y, hy, rfl⟩
      exact ⟨eG.symm y, hmem, eG.apply_symm_apply y⟩
    · rintro ⟨hFfin, hFmax⟩
      refine ⟨Set.Finite.of_finite_image (f := eG) hFfin (fun _ _ _ _ h => eG.injective h), fun H hHfin hle => ?_⟩
      have hH_eq := hFmax (H.map eG.toMonoidHom) (hHfin.image _) (Subgroup.map_mono hle)
      apply le_antisymm _ hle
      intro x hx
      have : eG x ∈ F.map eG.toMonoidHom := hH_eq ▸ ⟨x, hx, rfl⟩
      rcases this with ⟨y, hy, hyeq⟩
      rwa [← eG.injective hyeq]
  have hconj : ∀ F₁ F₂ : Subgroup Γ,
      IsConjSubgroup F₁ F₂ ↔ IsConjSubgroup (F₁.map eG.toMonoidHom) (F₂.map eG.toMonoidHom) := by
    intro F₁ F₂
    constructor
    · rintro ⟨γ, hγ⟩
      refine ⟨eG γ, fun y => ?_⟩
      constructor
      · rintro ⟨x, hx₂, rfl⟩
        exact ⟨γ⁻¹ * x * γ, (hγ x).mp hx₂, by simp [map_mul, map_inv]⟩
      · rintro ⟨x, hx₁, hxeq⟩
        refine ⟨γ * x * γ⁻¹, (hγ (γ * x * γ⁻¹)).mpr (by simpa [mul_assoc] using hx₁), ?_⟩
        have h1 := congrArg (fun z => eG γ * z * (eG γ)⁻¹) hxeq
        simpa [map_mul, map_inv, mul_assoc] using h1
    · rintro ⟨γ', hγ'⟩
      refine ⟨eG.symm γ', fun x => ?_⟩
      have h1 := hγ' (eG x)
      constructor
      · intro hx₂
        have h2 : γ'⁻¹ * eG x * γ' ∈ F₁.map eG.toMonoidHom := h1.mp ⟨x, hx₂, rfl⟩
        rcases h2 with ⟨y, hy₁, hyeq⟩
        have hyx : y = (eG.symm γ')⁻¹ * x * eG.symm γ' := by
          apply eG.injective
          simpa [map_mul, map_inv] using hyeq
        rwa [← hyx]
      · intro hx₁
        have h2 : eG x ∈ F₂.map eG.toMonoidHom := h1.mpr ⟨_, hx₁, by simp [map_mul, map_inv]⟩
        rcases h2 with ⟨y, hy₂, hyeq⟩
        rwa [← eG.injective hyeq]
  let eC : MaxFiniteClasses Γ ≃ MaxFiniteClasses Γ' :=
    { toFun := Quotient.lift (fun F => Quotient.mk (conjSetoid Γ') ⟨F.1.map eG.toMonoidHom, (hmax F.1).mp F.2⟩)
        (fun F₁ F₂ h => Quotient.sound ((hconj F₁.1 F₂.1).mp h))
      invFun := Quotient.lift (fun F' => Quotient.mk (conjSetoid Γ)
        ⟨F'.1.map eG.symm.toMonoidHom, (hmax _).mpr (by
          have hEq : (F'.1.map eG.symm.toMonoidHom).map eG.toMonoidHom = F'.1 := by
            ext y; simp only [Subgroup.mem_map]; constructor
            · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
            · intro hy; exact ⟨eG.symm y, ⟨y, hy, rfl⟩, eG.apply_symm_apply y⟩
          rw [hEq]; exact F'.2)⟩)
        (fun F₁' F₂' h => Quotient.sound (by
          rcases h with ⟨γ', hγ'⟩
          refine ⟨eG.symm γ', fun x => ?_⟩
          simp only [Subgroup.mem_map]
          constructor
          · rintro ⟨y, hy₂, rfl⟩
            exact ⟨γ'⁻¹ * y * γ', (hγ' y).mp hy₂, by simp [map_mul, map_inv]⟩
          · rintro ⟨y, hy₁, hyeq⟩
            refine ⟨γ' * y * γ'⁻¹, (hγ' (γ' * y * γ'⁻¹)).mpr (by simpa [mul_assoc] using hy₁), ?_⟩
            have h1 := congrArg (fun z => eG.symm γ' * z * (eG.symm γ')⁻¹) hyeq
            simpa [map_mul, map_inv, mul_assoc] using h1))
      left_inv := fun c => by
        induction c using Quotient.inductionOn' with
        | h F =>
          apply Quotient.sound
          refine ⟨1, fun x => ?_⟩
          simp only [inv_one, one_mul, mul_one, Subgroup.mem_map]
          constructor
          · intro hx; exact ⟨eG x, ⟨x, hx, rfl⟩, eG.symm_apply_apply x⟩
          · rintro ⟨_, ⟨y, hy, rfl⟩, hyeq⟩; change eG.symm (eG y) = x at hyeq; rw [eG.symm_apply_apply] at hyeq; rwa [← hyeq]
      right_inv := fun c => by
        induction c using Quotient.inductionOn' with
        | h F' =>
          apply Quotient.sound
          refine ⟨1, fun y => ?_⟩
          simp only [inv_one, one_mul, mul_one, Subgroup.mem_map]
          constructor
          · intro hy; exact ⟨eG.symm y, ⟨y, hy, rfl⟩, eG.apply_symm_apply y⟩
          · rintro ⟨_, ⟨z, hz, rfl⟩, hzeq⟩; change eG (eG.symm z) = y at hzeq; rw [eG.apply_symm_apply] at hzeq; rwa [← hzeq] }
  have heC_dim : ∀ c : MaxFiniteClasses Γ, classDim (eC c) = classDim c := fun c => by
    induction c using Quotient.inductionOn' with
    | h F => exact hdim F.1
  let eZero : {c : MaxFiniteClasses Γ // classDim c = 0} ≃ {c : MaxFiniteClasses Γ' // classDim c = 0} :=
    { toFun := fun c => ⟨eC c.1, by rw [heC_dim, c.2]⟩
      invFun := fun c => ⟨eC.symm c.1, by have h := heC_dim (eC.symm c.1); rw [eC.apply_symm_apply] at h; rw [← h, c.2]⟩
      left_inv := fun c => Subtype.ext (eC.symm_apply_apply c.1)
      right_inv := fun c => Subtype.ext (eC.apply_symm_apply c.1) }
  exact ⟨⟨fun h => Finite.of_equiv _ eC.symm, fun h => Finite.of_equiv _ eC⟩,
    (Nat.card_congr eC).symm, (Nat.card_congr eZero).symm⟩

theorem orthConjSubgroup_preserves {n : ℕ} (U : Orth n) (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ) :
    IsCocompactCryst (orthConjSubgroup U Γ) ∧
    (IsQIrreducible Γ → IsQIrreducible (orthConjSubgroup U Γ)) ∧
    (Finite (MaxFiniteClasses (orthConjSubgroup U Γ)) ↔ Finite (MaxFiniteClasses Γ)) ∧
    M (orthConjSubgroup U Γ) = M Γ ∧
    N (orthConjSubgroup U Γ) = N Γ ∧
    (∀ g : Orth n, g ∈ pointGroup (orthConjSubgroup U Γ) ↔ U⁻¹ * g * U ∈ pointGroup Γ) ∧
    (LebedevaBoxRigidityProp n Γ → LebedevaBoxRigidityProp n (orthConjSubgroup U Γ)) := by
  let Φ := MulAut.conj U.toIsometryEquiv
  have hpt : ∀ g : Orth n, g ∈ pointGroup (orthConjSubgroup U Γ) ↔ U⁻¹ * g * U ∈ pointGroup Γ := by
    intro g
    constructor
    · rintro ⟨_, ⟨γ, hγΓ, rfl⟩, rfl⟩
      refine ⟨γ, hγΓ, ?_⟩
      change linearPart γ = U⁻¹ * linearPart (U.toIsometryEquiv * γ * U.toIsometryEquiv⁻¹) * U
      rw [linearPart_orthConj]; group
    · rintro ⟨γ, hγΓ, hγlin⟩
      refine ⟨U.toIsometryEquiv * γ * U.toIsometryEquiv⁻¹, ⟨γ, hγΓ, rfl⟩, ?_⟩
      rw [linearPart_orthConj, hγlin]; group
  have hlat : ∀ v : Euc n, v ∈ transLattice (orthConjSubgroup U Γ) ↔ U⁻¹ v ∈ transLattice Γ := by
    intro v
    constructor
    · rintro ⟨γ, hγΓ, hγeq⟩
      have h1 : γ = transIsom (U⁻¹ v) := by
        have h2 : U.toIsometryEquiv * γ * U.toIsometryEquiv⁻¹ = transIsom v := hγeq
        have h3 := transIsom_orthConj U (U⁻¹ v)
        rw [orth_apply_inv] at h3
        have h4 := congrArg (fun z => U.toIsometryEquiv⁻¹ * z * U.toIsometryEquiv) (h2.trans h3.symm)
        simpa [mul_assoc] using h4
      show transIsom (U⁻¹ v) ∈ Γ
      rwa [← h1]
    · intro hv
      refine ⟨transIsom (U⁻¹ v), hv, ?_⟩
      change U.toIsometryEquiv * transIsom (U⁻¹ v) * U.toIsometryEquiv⁻¹ = transIsom v
      rw [transIsom_orthConj, orth_apply_inv]
  have hcounts := mulAut_preserves_counts Φ Γ (fun F => by
    let eG := Subgroup.equivMapOfInjective Γ Φ.toMonoidHom Φ.injective
    let eDir : fixDir F ≃ₗ[ℝ] fixDir (F.map eG.toMonoidHom) :=
      { toFun := fun v => ⟨U v.1, by
          rintro _ ⟨f, hfF, rfl⟩
          change linearPart (U.toIsometryEquiv * f.1 * U.toIsometryEquiv⁻¹) (U v.1) = U v.1
          rw [linearPart_orthConj]
          change U (linearPart f.1 (U.symm (U v.1))) = U v.1
          rw [U.symm_apply_apply, v.2 f hfF]⟩
        invFun := fun v => ⟨U.symm v.1, fun f hfF => by
          have h1 := v.2 (eG f) ⟨f, hfF, rfl⟩
          change linearPart (U.toIsometryEquiv * f.1 * U.toIsometryEquiv⁻¹) v.1 = v.1 at h1
          rw [linearPart_orthConj] at h1
          change U (linearPart f.1 (U.symm v.1)) = v.1 at h1
          conv_rhs at h1 => rw [← U.apply_symm_apply v.1]
          exact U.injective h1⟩
        map_add' := fun _ _ => Subtype.ext (map_add U _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul U _ _)
        left_inv := fun v => Subtype.ext (U.symm_apply_apply v.1)
        right_inv := fun v => Subtype.ext (U.apply_symm_apply v.1) }
    exact eDir.finrank_eq.symm)
  have hcryst : IsCocompactCryst (orthConjSubgroup U Γ) := by
    refine ⟨?_, ?_, ?_⟩
    · intro R
      let eG := Subgroup.equivMapOfInjective Γ Φ.toMonoidHom Φ.injective
      refine Set.Finite.of_finite_image (f := eG.symm) ?_ (fun _ _ _ _ h => eG.symm.injective h)
      refine (hΓ.1 R).subset ?_
      rintro _ ⟨γ', hR, rfl⟩
      rcases γ'.2 with ⟨γ, hγΓ, hγeq⟩
      have heq : (eG.symm γ').1 = γ := by
        have h1 : eG ⟨γ, hγΓ⟩ = γ' := Subtype.ext hγeq
        rw [← h1, eG.symm_apply_apply]
      change ‖(eG.symm γ').1 0‖ ≤ R
      rw [heq]
      have hnorm : ‖γ'.1 0‖ = ‖γ 0‖ := by
        rw [← hγeq]
        change ‖U (γ (U.symm 0))‖ = ‖γ 0‖
        rw [map_zero, U.norm_map]
      rwa [← hnorm]
    · rw [eq_top_iff]; rintro x _
      have hmem : U⁻¹ x ∈ Submodule.span ℝ (transLattice Γ : Set (Euc n)) := by
        rw [hΓ.2.1]; exact Submodule.mem_top
      have hU : U (U⁻¹ x) = x := orth_apply_inv U x
      rw [← hU]
      refine Submodule.span_induction
        (p := fun w _ => U w ∈ Submodule.span ℝ (transLattice (orthConjSubgroup U Γ) : Set (Euc n)))
        (fun w hw => Submodule.subset_span ((hlat (U w)).mpr (by simpa using hw)))
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha)
        hmem
    · refine (hΓ.2.2.image (fun g => U * g * U⁻¹)).subset ?_
      intro g hg
      exact ⟨U⁻¹ * g * U, (hpt g).mp hg, by group⟩
  have hrat : ∀ x : Euc n, x ∈ rationalSpace (orthConjSubgroup U Γ) ↔ U⁻¹ x ∈ rationalSpace Γ := by
    intro x
    constructor
    · intro hx
      refine Submodule.span_induction
        (p := fun w _ => U⁻¹ w ∈ rationalSpace Γ)
        (fun w hw => Submodule.subset_span ((hlat w).mp hw))
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun q a _ ha => by
          rw [← Rat.cast_smul_eq_qsmul ℝ, map_smul, Rat.cast_smul_eq_qsmul ℝ]
          exact Submodule.smul_mem _ q ha)
        hx
    · intro hx
      have hU : U (U⁻¹ x) = x := orth_apply_inv U x
      rw [← hU]
      refine Submodule.span_induction
        (p := fun w _ => U w ∈ rationalSpace (orthConjSubgroup U Γ))
        (fun w hw => Submodule.subset_span ((hlat (U w)).mpr (by simpa using hw)))
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun q a _ ha => by
          rw [← Rat.cast_smul_eq_qsmul ℝ, map_smul, Rat.cast_smul_eq_qsmul ℝ]
          exact Submodule.smul_mem _ q ha)
        hx
  have hirr_pres : IsQIrreducible Γ → IsQIrreducible (orthConjSubgroup U Γ) := by
    rintro ⟨hnebot, hirr⟩
    refine ⟨fun hbot => hnebot ?_, fun W hW => ?_⟩
    · rw [eq_bot_iff]; intro v hv
      have h1 : U v ∈ rationalSpace (orthConjSubgroup U Γ) := (hrat (U v)).mpr (by simpa using hv)
      rw [hbot, Submodule.mem_bot] at h1
      rw [Submodule.mem_bot]; exact U.injective (h1.trans (map_zero U).symm)
    · let W0 : Submodule ℚ (Euc n) :=
        { carrier := {v | U v ∈ W}
          zero_mem' := by change U 0 ∈ W; rw [map_zero]; exact W.zero_mem
          add_mem' := fun ha hb => by change U (_ + _) ∈ W; rw [map_add]; exact W.add_mem ha hb
          smul_mem' := fun q a ha => by
            change U (q • a) ∈ W
            rw [← Rat.cast_smul_eq_qsmul ℝ, map_smul, Rat.cast_smul_eq_qsmul ℝ]
            exact W.smul_mem q ha }
      have hW0_inv : IsGInvariantQSubspace Γ W0 :=
        ⟨fun v hv => by have h1 := hW.1 hv; exact (hrat (U v)).mp h1 |> fun h => by simpa using h,
         fun g hg v hv => by
          have hg' : U * g * U⁻¹ ∈ pointGroup (orthConjSubgroup U Γ) := (hpt _).mpr (by simpa [mul_assoc] using hg)
          have h1 := hW.2 _ hg' (U v) hv
          change U (g v) ∈ W
          simpa using h1⟩
      rcases hirr W0 hW0_inv with h0 | htop
      · left; rw [eq_bot_iff]; intro v hv
        have : U⁻¹ v ∈ W0 := by change U (U⁻¹ v) ∈ W; rwa [orth_apply_inv]
        rw [h0, Submodule.mem_bot] at this
        rw [Submodule.mem_bot]; exact U.symm.injective (this.trans (map_zero U.symm).symm)
      · right; apply le_antisymm hW.1; intro v hv
        have : U⁻¹ v ∈ W0 := by rw [htop]; exact (hrat v).mp hv
        change U (U⁻¹ v) ∈ W at this
        rwa [orth_apply_inv] at this
  have hleb_pres : LebedevaBoxRigidityProp n Γ → LebedevaBoxRigidityProp n (orthConjSubgroup U Γ) := by
    intro hLeb _ hN' g hg
    change N (Γ.map Φ.toMonoidHom) = 2 ^ n at hN'
    rw [hcounts.2.2] at hN'
    have hg0 : U⁻¹ * g * U ∈ pointGroup Γ := (hpt g).mp hg
    have hsq := hLeb hΓ hN' (U⁻¹ * g * U) hg0
    have h1 := congrArg (fun z => U * z * U⁻¹) hsq
    simpa [mul_assoc] using h1
  exact ⟨hcryst, hirr_pres, hcounts.1, hcounts.2.1, hcounts.2.2, hpt, hleb_pres⟩

/-- Positive scaling `scaleSubgroup hc Γ` preserves `IsCocompactCryst`, `IsQIrreducible`,
`pointGroup`, `Finite (MaxFiniteClasses _)`, `M`, `N`, and `LebedevaBoxRigidityProp`,
and scales `transLattice` by `c`. -/
theorem scaleSubgroup_preserves {n : ℕ} {c : ℝ} (hc : 0 < c) (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ) :
    IsCocompactCryst (scaleSubgroup hc Γ) ∧
    (IsQIrreducible Γ → IsQIrreducible (scaleSubgroup hc Γ)) ∧
    (Finite (MaxFiniteClasses (scaleSubgroup hc Γ)) ↔ Finite (MaxFiniteClasses Γ)) ∧
    M (scaleSubgroup hc Γ) = M Γ ∧
    N (scaleSubgroup hc Γ) = N Γ ∧
    pointGroup (scaleSubgroup hc Γ) = pointGroup Γ ∧
    (∀ v : Euc n, v ∈ transLattice (scaleSubgroup hc Γ) ↔ c⁻¹ • v ∈ transLattice Γ) ∧
    (LebedevaBoxRigidityProp n Γ → LebedevaBoxRigidityProp n (scaleSubgroup hc Γ)) := by
  let Φ : MulAut (EucIsom n) := scaleAut hc
  have hpt : pointGroup (scaleSubgroup hc Γ) = pointGroup Γ := by
    ext g; constructor
    · rintro ⟨_, ⟨γ, hγΓ, rfl⟩, rfl⟩
      exact ⟨γ, hγΓ, (linearPart_scaleIsom hc γ).symm⟩
    · rintro ⟨γ, hγΓ, rfl⟩
      exact ⟨scaleIsom hc γ, ⟨γ, hγΓ, rfl⟩, linearPart_scaleIsom hc γ⟩
  have hlat : ∀ v : Euc n, v ∈ transLattice (scaleSubgroup hc Γ) ↔ c⁻¹ • v ∈ transLattice Γ := by
    intro v; constructor
    · rintro ⟨γ, hγΓ, hγeq⟩
      have h1 : γ = transIsom (c⁻¹ • v) := by
        apply (scaleAut hc).injective
        change scaleIsom hc γ = scaleIsom hc (transIsom (c⁻¹ • v))
        change scaleIsom hc γ = transIsom v at hγeq
        rw [hγeq, transIsom_scaleIsom hc, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
      show transIsom (c⁻¹ • v) ∈ Γ; rwa [← h1]
    · intro hv
      refine ⟨transIsom (c⁻¹ • v), hv, ?_⟩
      change scaleIsom hc (transIsom (c⁻¹ • v)) = transIsom v
      rw [transIsom_scaleIsom hc, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hcounts := mulAut_preserves_counts Φ Γ (fun F => by
    let eG := Subgroup.equivMapOfInjective Γ Φ.toMonoidHom Φ.injective
    have hdir : fixDir (F.map eG.toMonoidHom) = fixDir F := by
      ext v; constructor
      · intro hv f hf
        have h1 := hv (eG f) ⟨f, hf, rfl⟩
        change linearPart (scaleIsom hc f.1) v = v at h1
        rwa [linearPart_scaleIsom hc] at h1
      · rintro hv _ ⟨f, hf, rfl⟩
        change linearPart (scaleIsom hc f.1) v = v
        rw [linearPart_scaleIsom hc]; exact hv f hf
    rw [fixDim, fixDim, hdir])
  have hcryst : IsCocompactCryst (scaleSubgroup hc Γ) := by
    refine ⟨?_, ?_, ?_⟩
    · intro R
      let eG := Subgroup.equivMapOfInjective Γ Φ.toMonoidHom Φ.injective
      refine Set.Finite.of_finite_image (f := eG.symm) ?_ (fun _ _ _ _ h => eG.symm.injective h)
      refine (hΓ.1 (c⁻¹ * R)).subset ?_
      rintro _ ⟨γ', hR, rfl⟩
      rcases γ'.2 with ⟨γ, hγΓ, hγeq⟩
      have heq : (eG.symm γ').1 = γ := by
        have h1 : eG ⟨γ, hγΓ⟩ = γ' := Subtype.ext hγeq
        rw [← h1, eG.symm_apply_apply]
      change ‖(eG.symm γ').1 0‖ ≤ c⁻¹ * R
      rw [heq]
      have hnorm : ‖γ'.1 0‖ = c * ‖γ 0‖ := by
        rw [← hγeq]; change ‖c • γ (c⁻¹ • 0)‖ = c * ‖γ 0‖
        rw [smul_zero, norm_smul, Real.norm_of_nonneg hc.le]
      change ‖γ'.1 0‖ ≤ R at hR
      rw [hnorm] at hR
      calc ‖γ 0‖ = c⁻¹ * (c * ‖γ 0‖) := by field_simp [hc.ne']
        _ ≤ c⁻¹ * R := mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr hc.le)
    · rw [eq_top_iff]; rintro x _
      have hmem : c⁻¹ • x ∈ Submodule.span ℝ (transLattice Γ : Set (Euc n)) := by
        rw [hΓ.2.1]; exact Submodule.mem_top
      have hx : c • (c⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
      rw [← hx]
      refine Submodule.span_induction
        (p := fun w _ => c • w ∈ Submodule.span ℝ (transLattice (scaleSubgroup hc Γ) : Set (Euc n)))
        (fun w hw => Submodule.subset_span ((hlat (c • w)).mpr (by
          rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul])))
        (by rw [smul_zero]; exact Submodule.zero_mem _)
        (fun a b _ _ ha hb => by rw [smul_add]; exact Submodule.add_mem _ ha hb)
        (fun r a _ ha => by rw [smul_comm]; exact Submodule.smul_mem _ r ha)
        hmem
    · rw [hpt]; exact hΓ.2.2
  have hrat : ∀ x : Euc n, x ∈ rationalSpace (scaleSubgroup hc Γ) ↔ c⁻¹ • x ∈ rationalSpace Γ := by
    intro x; constructor
    · intro hx
      refine Submodule.span_induction (p := fun w _ => c⁻¹ • w ∈ rationalSpace Γ)
        (fun w hw => Submodule.subset_span ((hlat w).mp hw))
        (by rw [smul_zero]; exact Submodule.zero_mem _)
        (fun a b _ _ ha hb => by rw [smul_add]; exact Submodule.add_mem _ ha hb)
        (fun q a _ ha => by
          rw [← Rat.cast_smul_eq_qsmul ℝ, smul_comm, Rat.cast_smul_eq_qsmul ℝ]
          exact Submodule.smul_mem _ q ha)
        hx
    · intro hx
      have hx' : c • (c⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
      rw [← hx']
      refine Submodule.span_induction (p := fun w _ => c • w ∈ rationalSpace (scaleSubgroup hc Γ))
        (fun w hw => Submodule.subset_span ((hlat (c • w)).mpr (by
          rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul])))
        (by rw [smul_zero]; exact Submodule.zero_mem _)
        (fun a b _ _ ha hb => by rw [smul_add]; exact Submodule.add_mem _ ha hb)
        (fun q a _ ha => by
          rw [← Rat.cast_smul_eq_qsmul ℝ, smul_comm, Rat.cast_smul_eq_qsmul ℝ]
          exact Submodule.smul_mem _ q ha)
        hx
  have hirr_pres : IsQIrreducible Γ → IsQIrreducible (scaleSubgroup hc Γ) := by
    rintro ⟨hnebot, hirr⟩
    refine ⟨fun hbot => hnebot ?_, fun W hW => ?_⟩
    · rw [eq_bot_iff]; intro v hv
      have h1 : c • v ∈ rationalSpace (scaleSubgroup hc Γ) := (hrat (c • v)).mpr (by
        rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul])
      rw [hbot, Submodule.mem_bot] at h1
      rw [Submodule.mem_bot]; exact (smul_eq_zero.mp h1).resolve_left hc.ne'
    · let W0 : Submodule ℚ (Euc n) :=
        { carrier := {v | c • v ∈ W}
          zero_mem' := by change c • 0 ∈ W; rw [smul_zero]; exact W.zero_mem
          add_mem' := fun ha hb => by change c • (_ + _) ∈ W; rw [smul_add]; exact W.add_mem ha hb
          smul_mem' := fun q a ha => by
            change c • (q • a) ∈ W
            rw [← Rat.cast_smul_eq_qsmul ℝ, smul_comm, Rat.cast_smul_eq_qsmul ℝ]
            exact W.smul_mem q ha }
      have hW0_inv : IsGInvariantQSubspace Γ W0 :=
        ⟨fun v hv => by
          have h1 := (hrat (c • v)).mp (hW.1 hv)
          rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h1,
         fun g hg v hv => by
          have hg' : g ∈ pointGroup (scaleSubgroup hc Γ) := hpt.symm ▸ hg
          have h1 := hW.2 g hg' (c • v) hv
          change c • g v ∈ W; rwa [map_smul] at h1⟩
      rcases hirr W0 hW0_inv with h0 | htop
      · left; rw [eq_bot_iff]; intro v hv
        have : c⁻¹ • v ∈ W0 := by change c • (c⁻¹ • v) ∈ W; rwa [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
        rw [h0, Submodule.mem_bot] at this
        rw [Submodule.mem_bot]; exact (smul_eq_zero.mp this).resolve_left (inv_ne_zero hc.ne')
      · right; apply le_antisymm hW.1; intro v hv
        have : c⁻¹ • v ∈ W0 := by rw [htop]; exact (hrat v).mp hv
        change c • (c⁻¹ • v) ∈ W at this
        rwa [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at this
  have hleb_pres : LebedevaBoxRigidityProp n Γ → LebedevaBoxRigidityProp n (scaleSubgroup hc Γ) := by
    intro hLeb _ hN' g hg
    change N (Γ.map Φ.toMonoidHom) = 2 ^ n at hN'
    rw [hcounts.2.2] at hN'
    rw [hpt] at hg
    exact hLeb hΓ hN' g hg
  exact ⟨hcryst, hirr_pres, hcounts.1, hcounts.2.1, hcounts.2.2, hpt, hlat, hleb_pres⟩

/-! ### 2. Standard Cubic Operators and Bravais Lattices `L_P, L_I, L_F` -/

/-- `r_y(x, y, z) = (-x, y, -z)`. -/
noncomputable def cubicRy : Orth 3 := cubicS⁻¹ * cubicRx * cubicS

/-- `r_z(x, y, z) = (-x, -y, z)`. -/
noncomputable def cubicRz : Orth 3 := cubicS * cubicRx * cubicS⁻¹

/-- Klein four-group `V_4 = {1, r_x, r_y, r_z} ≤ A_4`. -/
noncomputable def cubicV4 : Subgroup (Orth 3) := Subgroup.closure {cubicRx, cubicRy}

/-- Face-diagonal half-turn `g_{110}(x, y, z) = (y, x, -z)`. -/
noncomputable def cubicG110 : Orth 3 where
  toFun v := WithLp.toLp 2 ![v 1, v 0, -v 2]
  invFun v := WithLp.toLp 2 ![v 1, v 0, -v 2]
  map_add' u v := by ext i; fin_cases i <;> (simp; try ring)
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]; ring_nf

/-- Perpendicular face-diagonal half-turn `g_{1\bar 1 0}(x, y, z) = (-y, -x, -z)`. -/
noncomputable def cubicG1m10 : Orth 3 := cubicRz * cubicG110

/-- 4-fold rotoinversion `\bar 4_z(x, y, z) = (y, -x, -z)`. -/
noncomputable def cubicBar4z : Orth 3 where
  toFun v := WithLp.toLp 2 ![v 1, -v 0, -v 2]
  invFun v := WithLp.toLp 2 ![-v 1, v 0, -v 2]
  map_add' u v := by ext i; fin_cases i <;> (simp; try ring)
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]; ring_nf

/-- Primitive cubic lattice `L_P = ℤ^3`. -/
def cubicLP : AddSubgroup (Euc 3) where
  carrier := {v | ∀ i : Fin 3, ∃ k : ℤ, v i = (k : ℝ)}
  zero_mem' i := ⟨0, by simp⟩
  add_mem' {a b} ha hb i := by
    rcases ha i with ⟨ka, hka⟩; rcases hb i with ⟨kb, hkb⟩
    exact ⟨ka + kb, by simp [hka, hkb]⟩
  neg_mem' {a} ha i := by
    rcases ha i with ⟨ka, hka⟩
    exact ⟨-ka, by simp [hka]⟩

/-- Body-centered cubic lattice `L_I = ℤ^3 + ℤ(1/2, 1/2, 1/2)`. -/
def cubicLI : AddSubgroup (Euc 3) where
  carrier := {v | ∃ (a b c : ℤ),
    (v 0 = (a : ℝ) ∧ v 1 = (b : ℝ) ∧ v 2 = (c : ℝ)) ∨
    (v 0 = (a : ℝ) + 1 / 2 ∧ v 1 = (b : ℝ) + 1 / 2 ∧ v 2 = (c : ℝ) + 1 / 2)}
  zero_mem' := ⟨0, 0, 0, Or.inl ⟨by simp, by simp, by simp⟩⟩
  add_mem' {u v} := by
    rintro ⟨a₁, b₁, c₁, h₁ | h₁⟩ ⟨a₂, b₂, c₂, h₂ | h₂⟩
    · exact ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, Or.inl ⟨by simp [h₁.1, h₂.1], by simp [h₁.2.1, h₂.2.1], by simp [h₁.2.2, h₂.2.2]⟩⟩
    · exact ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, Or.inr ⟨by simp [h₁.1, h₂.1]; ring, by simp [h₁.2.1, h₂.2.1]; ring, by simp [h₁.2.2, h₂.2.2]; ring⟩⟩
    · exact ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, Or.inr ⟨by simp [h₁.1, h₂.1]; ring, by simp [h₁.2.1, h₂.2.1]; ring, by simp [h₁.2.2, h₂.2.2]; ring⟩⟩
    · exact ⟨a₁ + a₂ + 1, b₁ + b₂ + 1, c₁ + c₂ + 1, Or.inl ⟨by push_cast; simp [h₁.1, h₂.1]; ring,
        by push_cast; simp [h₁.2.1, h₂.2.1]; ring, by push_cast; simp [h₁.2.2, h₂.2.2]; ring⟩⟩
  neg_mem' {u} := by
    rintro ⟨a, b, c, h | h⟩
    · exact ⟨-a, -b, -c, Or.inl ⟨by simp [h.1], by simp [h.2.1], by simp [h.2.2]⟩⟩
    · exact ⟨-a - 1, -b - 1, -c - 1, Or.inr ⟨by push_cast; simp [h.1]; ring,
        by push_cast; simp [h.2.1]; ring, by push_cast; simp [h.2.2]; ring⟩⟩

/-- Face-centered cubic lattice `L_F = {(a/2, b/2, c/2) | a, b, c ∈ ℤ, 2 ∣ a + b + c}`. -/
def cubicLF : AddSubgroup (Euc 3) where
  carrier := {v | ∃ (a b c : ℤ), v 0 = (a : ℝ) / 2 ∧ v 1 = (b : ℝ) / 2 ∧ v 2 = (c : ℝ) / 2 ∧
    Even (a + b + c)}
  zero_mem' := ⟨0, 0, 0, by simp, by simp, by simp, ⟨0, by ring⟩⟩
  add_mem' {u v} := by
    rintro ⟨a₁, b₁, c₁, h10, h11, h12, ⟨t₁, ht₁⟩⟩ ⟨a₂, b₂, c₂, h20, h21, h22, ⟨t₂, ht₂⟩⟩
    refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, by push_cast; simp [h10, h20]; ring,
      by push_cast; simp [h11, h21]; ring, by push_cast; simp [h12, h22]; ring,
      ⟨t₁ + t₂, by linarith⟩⟩
  neg_mem' {u} := by
    rintro ⟨a, b, c, h0, h1, h2, ⟨t, ht⟩⟩
    refine ⟨-a, -b, -c, by push_cast; simp [h0]; ring, by push_cast; simp [h1]; ring,
      by push_cast; simp [h2]; ring, ⟨-t, by linarith⟩⟩

theorem cubicRx_apply (v : Euc 3) :
    cubicRx v 0 = v 0 ∧ cubicRx v 1 = -v 1 ∧ cubicRx v 2 = -v 2 :=
  ⟨rfl, rfl, rfl⟩

theorem cubicS_apply (v : Euc 3) :
    cubicS v 0 = v 1 ∧ cubicS v 1 = v 2 ∧ cubicS v 2 = v 0 :=
  ⟨rfl, rfl, rfl⟩

theorem cubicRy_apply (v : Euc 3) :
    cubicRy v 0 = -v 0 ∧ cubicRy v 1 = v 1 ∧ cubicRy v 2 = -v 2 :=
  ⟨rfl, rfl, rfl⟩

theorem cubicRz_apply (v : Euc 3) :
    cubicRz v 0 = -v 0 ∧ cubicRz v 1 = -v 1 ∧ cubicRz v 2 = v 2 :=
  ⟨rfl, rfl, rfl⟩

theorem cubicG110_apply (v : Euc 3) :
    cubicG110 v 0 = v 1 ∧ cubicG110 v 1 = v 0 ∧ cubicG110 v 2 = -v 2 :=
  ⟨rfl, rfl, rfl⟩

theorem cubicG1m10_apply (v : Euc 3) :
    cubicG1m10 v 0 = -v 1 ∧ cubicG1m10 v 1 = -v 0 ∧ cubicG1m10 v 2 = -v 2 :=
  ⟨rfl, rfl, rfl⟩

theorem cubicBar4z_apply (v : Euc 3) :
    cubicBar4z v 0 = v 1 ∧ cubicBar4z v 1 = -v 0 ∧ cubicBar4z v 2 = -v 2 :=
  ⟨rfl, rfl, rfl⟩

/-- **3D Cubic Bravais Lattice Classification:** any cocompact crystallographic group `Γ`
in `E^3` with `cubicA4 ≤ pointGroup Γ` can be positively scaled (`c > 0`) so that
`transLattice (scaleSubgroup hc Γ)` is one of `cubicLP`, `cubicLI`, or `cubicLF`. -/
theorem cubic_bravais_classification (Γ : Subgroup (EucIsom 3))
    (hΓ : IsCocompactCryst Γ) (hA4 : cubicA4 ≤ pointGroup Γ) :
    ∃ (c : ℝ) (hc : 0 < c),
      transLattice (scaleSubgroup hc Γ) = cubicLP ∨
      transLattice (scaleSubgroup hc Γ) = cubicLI ∨
      transLattice (scaleSubgroup hc Γ) = cubicLF := by
  classical
  have hrx : cubicRx ∈ pointGroup Γ := hA4 (Subgroup.subset_closure (Or.inl rfl))
  have hs : cubicS ∈ pointGroup Γ := hA4 (Subgroup.subset_closure (Or.inr rfl))
  have hpres : ∀ g ∈ pointGroup Γ, ∀ v ∈ transLattice Γ, g v ∈ transLattice Γ := by
    rintro g ⟨γ, hγΓ, rfl⟩ v hv
    exact linearPart_mem_transLattice (γ := ⟨γ, hγΓ⟩) hv
  -- Step 1: Find a positive axis vector (a₁, 0, 0) ∈ transLattice Γ!
  have hex_pos : ∃ a : ℝ, 0 < a ∧ WithLp.toLp 2 ![a, 0, 0] ∈ transLattice Γ := by
    have hne : ∃ v ∈ transLattice Γ, v ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsub : transLattice Γ = ⊥ := by
        rw [eq_bot_iff]; intro v hv; exact hall v hv
      have hspan : Submodule.span ℝ (transLattice Γ : Set (Euc 3)) = ⊥ := by
        rw [show (transLattice Γ : Set (Euc 3)) = {0} by ext v; simp [hsub]]
        exact Submodule.span_singleton_eq_bot.mpr rfl
      rw [hΓ.2.1] at hspan
      have h0 := congrArg (fun S : Submodule ℝ (Euc 3) => Module.finrank ℝ S) hspan
      rw [finrank_top, finrank_bot, finrank_euclideanSpace_fin] at h0
      omega
    rcases hne with ⟨v, hv, hvne⟩
    have hcoord_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra h0; push Not at h0
      apply hvne; ext i; fin_cases i <;> simp [h0]
    have hex_nz : ∃ w ∈ transLattice Γ, w 0 ≠ 0 := by
      rcases hcoord_ne with h0 | h1 | h2
      · exact ⟨v, hv, h0⟩
      · exact ⟨cubicS v, hpres _ hs v hv, h1⟩
      · exact ⟨cubicS (cubicS v), hpres _ hs _ (hpres _ hs v hv), h2⟩
    rcases hex_nz with ⟨w, hw, hw0⟩
    have h2w : w + cubicRx w ∈ transLattice Γ := (transLattice Γ).add_mem hw (hpres _ hrx w hw)
    have h2w_eq : w + cubicRx w = WithLp.toLp 2 ![2 * w 0, 0, 0] := by
      ext i; fin_cases i
      · change w 0 + w 0 = 2 * w 0; ring
      · change w 1 + -w 1 = 0; ring
      · change w 2 + -w 2 = 0; ring
    rw [h2w_eq] at h2w
    by_cases hpos : 0 < w 0
    · exact ⟨2 * w 0, by linarith, h2w⟩
    · refine ⟨-(2 * w 0), by have : w 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hw0; linarith, ?_⟩
      have hneg := (transLattice Γ).neg_mem h2w
      have hneg_eq : -(WithLp.toLp 2 ![2 * w 0, 0, 0] : Euc 3) = WithLp.toLp 2 ![-(2 * w 0), 0, 0] := by
        ext i; fin_cases i <;> simp
      rwa [← hneg_eq]
  rcases hex_pos with ⟨a₁, ha₁pos, ha₁mem⟩
  -- Step 2: Minimum positive axis length a₀ > 0 via discreteness of Γ!
  let S : Set ℝ := {a : ℝ | 0 < a ∧ a ≤ a₁ ∧ WithLp.toLp 2 ![a, 0, 0] ∈ transLattice Γ}
  have hS_fin : S.Finite := by
    have hdisc := hΓ.1 a₁
    let emb : S → {γ : Γ | ‖γ.1 0‖ ≤ a₁} := fun a =>
      ⟨⟨transIsom (WithLp.toLp 2 ![a.1, 0, 0]), a.2.2.2⟩, by
        change ‖(0 : Euc 3) + WithLp.toLp 2 ![a.1, 0, 0]‖ ≤ a₁
        rw [zero_add, EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        change √(a.1 ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) ≤ a₁
        rw [zero_pow (by norm_num), add_zero, add_zero, Real.sqrt_sq a.2.1.le]
        exact a.2.2.1⟩
    have hemb_inj : Function.Injective emb := fun a b h => by
      apply Subtype.ext
      have h1 := congrArg (fun x => (x.1.1 0 : Euc 3) 0) h
      simpa [emb, transIsom_apply] using h1
    have : Finite {γ : Γ | ‖γ.1 0‖ ≤ a₁} := hdisc.to_subtype
    have : Finite S := Finite.of_injective emb hemb_inj
    exact Set.toFinite S
  have hS_ne : hS_fin.toFinset.Nonempty := ⟨a₁, hS_fin.mem_toFinset.mpr ⟨ha₁pos, le_rfl, ha₁mem⟩⟩
  let a₀ : ℝ := hS_fin.toFinset.min' hS_ne
  have ha₀_mem : a₀ ∈ S := hS_fin.mem_toFinset.mp (Finset.min'_mem _ hS_ne)
  have ha₀_pos : 0 < a₀ := ha₀_mem.1
  have ha₀_min : ∀ a : ℝ, 0 < a → WithLp.toLp 2 ![a, 0, 0] ∈ transLattice Γ → a₀ ≤ a := by
    intro a hapos hamem
    by_cases hle : a ≤ a₁
    · exact Finset.min'_le _ a (hS_fin.mem_toFinset.mpr ⟨hapos, hle, hamem⟩)
    · exact ha₀_mem.2.1.trans (le_of_not_ge hle)
  -- Step 3: Scale by c := a₀⁻¹ > 0 so (1,0,0), (0,1,0), (0,0,1) ∈ L and min positive axis vector = 1!
  let c : ℝ := a₀⁻¹
  have hc : 0 < c := inv_pos.mpr ha₀_pos
  have hsc := scaleSubgroup_preserves hc Γ hΓ
  let L := transLattice (scaleSubgroup hc Γ)
  have hpresL : ∀ g ∈ pointGroup (scaleSubgroup hc Γ), ∀ v ∈ L, g v ∈ L := by
    rintro g ⟨γ, hγΓ, rfl⟩ v hv
    exact linearPart_mem_transLattice (γ := ⟨γ, hγΓ⟩) hv
  have hrxL : cubicRx ∈ pointGroup (scaleSubgroup hc Γ) := by rw [hsc.2.2.2.2.2.1]; exact hrx
  have hsL : cubicS ∈ pointGroup (scaleSubgroup hc Γ) := by rw [hsc.2.2.2.2.2.1]; exact hs
  have he1 : WithLp.toLp 2 ![(1 : ℝ), 0, 0] ∈ L := by
    rw [hsc.2.2.2.2.2.2.1]
    have hsm : c⁻¹ • WithLp.toLp 2 ![(1 : ℝ), 0, 0] = WithLp.toLp 2 ![a₀, 0, 0] := by
      ext i; fin_cases i <;> simp [c]
    rw [hsm]; exact ha₀_mem.2.2
  have he2 : WithLp.toLp 2 ![(0 : ℝ), 1, 0] ∈ L := by
    have h := hpresL _ hsL _ (hpresL _ hsL _ he1)
    have heq : cubicS (cubicS (WithLp.toLp 2 ![(1 : ℝ), 0, 0])) = WithLp.toLp 2 ![(0 : ℝ), 1, 0] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at h
  have he3 : WithLp.toLp 2 ![(0 : ℝ), 0, 1] ∈ L := by
    have h := hpresL _ hsL _ he1
    have heq : cubicS (WithLp.toLp 2 ![(1 : ℝ), 0, 0]) = WithLp.toLp 2 ![(0 : ℝ), 0, 1] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at h
  have hLP_le : cubicLP ≤ L := by
    intro v hv
    rcases hv 0 with ⟨a, ha⟩; rcases hv 1 with ⟨b, hb⟩; rcases hv 2 with ⟨d, hd⟩
    have hv_eq : v = a • WithLp.toLp 2 ![(1 : ℝ), 0, 0] + b • WithLp.toLp 2 ![(0 : ℝ), 1, 0] +
        d • WithLp.toLp 2 ![(0 : ℝ), 0, 1] := by
      ext i; fin_cases i
      · simp [ha, ← Int.cast_smul_eq_zsmul ℝ]
      · simp [hb, ← Int.cast_smul_eq_zsmul ℝ]
      · simp [hd, ← Int.cast_smul_eq_zsmul ℝ]
    rw [hv_eq]
    exact L.add_mem (L.add_mem (L.zsmul_mem he1 a) (L.zsmul_mem he2 b)) (L.zsmul_mem he3 d)
  have hno_small : ∀ a : ℝ, 0 < a → a < 1 → WithLp.toLp 2 ![a, 0, 0] ∉ L := by
    intro a hapos halt hamem
    rw [hsc.2.2.2.2.2.2.1] at hamem
    have hsm : c⁻¹ • WithLp.toLp 2 ![a, 0, 0] = WithLp.toLp 2 ![a₀ * a, 0, 0] := by
      ext i; fin_cases i <;> simp [c]
    rw [hsm] at hamem
    have hle := ha₀_min (a₀ * a) (mul_pos ha₀_pos hapos) hamem
    have hlt : a₀ * a < a₀ * 1 := mul_lt_mul_of_pos_left halt ha₀_pos
    linarith
  -- Every v ∈ L has half-integer coordinates (2 * v i ∈ ℤ)!
  have hhalf : ∀ v ∈ L, ∀ i : Fin 3, ∃ m : ℤ, v i = (m : ℝ) / 2 := by
    have hhalf0 : ∀ v ∈ L, ∃ m : ℤ, v 0 = (m : ℝ) / 2 := by
      intro v hv
      have h2v : WithLp.toLp 2 ![2 * v 0, 0, 0] ∈ L := by
        have h := L.add_mem hv (hpresL _ hrxL v hv)
        have heq : v + cubicRx v = WithLp.toLp 2 ![2 * v 0, 0, 0] := by
          ext i; fin_cases i
          · change v 0 + v 0 = 2 * v 0; ring
          · change v 1 + -v 1 = 0; ring
          · change v 2 + -v 2 = 0; ring
        rwa [heq] at h
      let m : ℤ := ⌊2 * v 0⌋
      have hrem : WithLp.toLp 2 ![2 * v 0 - (m : ℝ), 0, 0] ∈ L := by
        have h := L.sub_mem h2v (L.zsmul_mem he1 m)
        have heq : WithLp.toLp 2 ![2 * v 0, 0, 0] - m • WithLp.toLp 2 ![(1 : ℝ), 0, 0] =
            WithLp.toLp 2 ![2 * v 0 - (m : ℝ), 0, 0] := by
          ext i; fin_cases i <;> simp [← Int.cast_smul_eq_zsmul ℝ]
        rwa [heq] at h
      have hge0 : 0 ≤ 2 * v 0 - (m : ℝ) := sub_nonneg.mpr (Int.floor_le _)
      have hlt1 : 2 * v 0 - (m : ℝ) < 1 := by have := Int.lt_floor_add_one (2 * v 0); linarith
      have h0 : 2 * v 0 - (m : ℝ) = 0 := by
        by_contra hne
        exact hno_small _ (lt_of_le_of_ne hge0 (Ne.symm hne)) hlt1 hrem
      exact ⟨m, by linarith⟩
    intro v hv i
    fin_cases i
    · exact hhalf0 v hv
    · exact hhalf0 (cubicS v) (hpresL _ hsL v hv)
    · exact hhalf0 (cubicS (cubicS v)) (hpresL _ hsL _ (hpresL _ hsL v hv))
  have hno_half_axis : WithLp.toLp 2 ![(1 : ℝ) / 2, 0, 0] ∉ L :=
    hno_small (1 / 2) (by norm_num) (by norm_num)
  have hno_half_y : WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 0] ∉ L := fun h =>
    hno_half_axis (by
      have h1 := hpresL _ hsL _ h
      have heq : cubicS (WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 0]) = WithLp.toLp 2 ![(1 : ℝ) / 2, 0, 0] := by
        ext i; fin_cases i <;> rfl
      rwa [heq] at h1)
  have hno_half_z : WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 2] ∉ L := fun h =>
    hno_half_y (by
      have h1 := hpresL _ hsL _ h
      have heq : cubicS (WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 2]) = WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 0] := by
        ext i; fin_cases i <;> rfl
      rwa [heq] at h1)
  -- Helper: any vector in (1/2 ℤ)^3 reduces mod ℤ^3 to its parity representative in {0, 1/2}^3!
  have hmod_red : ∀ (v : Euc 3) (a b d : ℤ),
      v 0 = (a : ℝ) / 2 → v 1 = (b : ℝ) / 2 → v 2 = (d : ℝ) / 2 →
      (v ∈ L ↔ WithLp.toLp 2 ![((a % 2 : ℤ) : ℝ) / 2, ((b % 2 : ℤ) : ℝ) / 2, ((d % 2 : ℤ) : ℝ) / 2] ∈ L) := by
    intro v a b d h0 h1 h2
    let r : Euc 3 := WithLp.toLp 2 ![((a % 2 : ℤ) : ℝ) / 2, ((b % 2 : ℤ) : ℝ) / 2, ((d % 2 : ℤ) : ℝ) / 2]
    have hdiff_LP : v - r ∈ cubicLP := by
      intro i; fin_cases i
      · refine ⟨a / 2, ?_⟩
        change v 0 - ((a % 2 : ℤ) : ℝ) / 2 = (a / 2 : ℤ)
        have hdiv : (a : ℝ) = 2 * ((a / 2 : ℤ) : ℝ) + ((a % 2 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : a = 2 * (a / 2) + a % 2)
        rw [h0, hdiv]; ring
      · refine ⟨b / 2, ?_⟩
        change v 1 - ((b % 2 : ℤ) : ℝ) / 2 = (b / 2 : ℤ)
        have hdiv : (b : ℝ) = 2 * ((b / 2 : ℤ) : ℝ) + ((b % 2 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : b = 2 * (b / 2) + b % 2)
        rw [h1, hdiv]; ring
      · refine ⟨d / 2, ?_⟩
        change v 2 - ((d % 2 : ℤ) : ℝ) / 2 = (d / 2 : ℤ)
        have hdiv : (d : ℝ) = 2 * ((d / 2 : ℤ) : ℝ) + ((d % 2 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : d = 2 * (d / 2) + d % 2)
        rw [h2, hdiv]; ring
    have hdiff_L : v - r ∈ L := hLP_le hdiff_LP
    constructor
    · intro hv
      change r ∈ L
      have : r = v - (v - r) := by abel
      rw [this]; exact L.sub_mem hv hdiff_L
    · intro hr
      have : v = r + (v - r) := by abel
      rw [this]; exact L.add_mem hr hdiff_L
  -- Case split on whether (1/2, 1/2, 1/2) ∈ L or (1/2, 1/2, 0) ∈ L!
  refine ⟨c, hc, ?_⟩
  by_cases hI : WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 1 / 2] ∈ L
  · right; left
    apply le_antisymm
    · intro v hv
      rcases hhalf v hv 0 with ⟨a, h0⟩
      rcases hhalf v hv 1 with ⟨b, h1⟩
      rcases hhalf v hv 2 with ⟨d, h2⟩
      have hred := (hmod_red v a b d h0 h1 h2).mp hv
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      have hd2 : d % 2 = 0 ∨ d % 2 = 1 := by omega
      rcases ha2 with ha | ha <;> rcases hb2 with hb | hb <;> rcases hd2 with hd' | hd'
      · -- (0,0,0)
        refine ⟨a / 2, b / 2, d / 2, Or.inl ⟨?_, ?_, ?_⟩⟩
        · have hdiv : (a : ℝ) = 2 * ((a / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : a = 2 * (a / 2))
          rw [h0, hdiv]; ring
        · have hdiv : (b : ℝ) = 2 * ((b / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : b = 2 * (b / 2))
          rw [h1, hdiv]; ring
        · have hdiv : (d : ℝ) = 2 * ((d / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : d = 2 * (d / 2))
          rw [h2, hdiv]; ring
      · exfalso; rw [ha, hb, hd'] at hred; simp only [Int.cast_zero, Int.cast_one, zero_div] at hred; exact hno_half_z hred
      · exfalso; rw [ha, hb, hd'] at hred; simp only [Int.cast_zero, Int.cast_one, zero_div] at hred; exact hno_half_y hred
      · -- (0, 1/2, 1/2) ∈ L and (1/2, 1/2, 1/2) ∈ L ⇒ (1/2, 0, 0) ∈ L!
        exfalso; rw [ha, hb, hd'] at hred; simp only [Int.cast_zero, Int.cast_one, zero_div] at hred
        have hsub := L.sub_mem hI hred
        have heq : WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 1 / 2] - WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 1 / 2] =
            WithLp.toLp 2 ![(1 : ℝ) / 2, 0, 0] := by ext i; fin_cases i <;> simp
        rw [heq] at hsub; exact hno_half_axis hsub
      · exfalso; rw [ha, hb, hd'] at hred; simp only [Int.cast_zero, Int.cast_one, zero_div] at hred; exact hno_half_axis hred
      · exfalso; rw [ha, hb, hd'] at hred; simp only [Int.cast_zero, Int.cast_one, zero_div] at hred
        have hsub := L.sub_mem hI hred
        have heq : WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 1 / 2] - WithLp.toLp 2 ![(1 : ℝ) / 2, 0, 1 / 2] =
            WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 0] := by ext i; fin_cases i <;> simp
        rw [heq] at hsub; exact hno_half_y hsub
      · exfalso; rw [ha, hb, hd'] at hred; simp only [Int.cast_zero, Int.cast_one, zero_div] at hred
        have hsub := L.sub_mem hI hred
        have heq : WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 1 / 2] - WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 0] =
            WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 2] := by ext i; fin_cases i <;> simp
        rw [heq] at hsub; exact hno_half_z hsub
      · -- (1,1,1)
        refine ⟨a / 2, b / 2, d / 2, Or.inr ⟨?_, ?_, ?_⟩⟩
        · have hdiv : (a : ℝ) = 2 * ((a / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast (by omega : a = 2 * (a / 2) + 1)
          rw [h0, hdiv]; ring
        · have hdiv : (b : ℝ) = 2 * ((b / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast (by omega : b = 2 * (b / 2) + 1)
          rw [h1, hdiv]; ring
        · have hdiv : (d : ℝ) = 2 * ((d / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast (by omega : d = 2 * (d / 2) + 1)
          rw [h2, hdiv]; ring
    · rintro v ⟨a, b, d, ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩⟩
      · exact hLP_le (fun i => by fin_cases i; exact ⟨a, h0⟩; exact ⟨b, h1⟩; exact ⟨d, h2⟩)
      · have hsub : v - WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 1 / 2] ∈ cubicLP := fun i => by
          fin_cases i
          · exact ⟨a, by change v 0 - 1 / 2 = a; rw [h0]; ring⟩
          · exact ⟨b, by change v 1 - 1 / 2 = b; rw [h1]; ring⟩
          · exact ⟨d, by change v 2 - 1 / 2 = d; rw [h2]; ring⟩
        have hv_eq : v = (v - WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 1 / 2]) +
            WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 1 / 2] := by abel
        rw [hv_eq]; exact L.add_mem (hLP_le hsub) hI
  · by_cases hF : WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 0] ∈ L
    · right; right
      have hF_yz : WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 1 / 2] ∈ L := by
        have h := hpresL _ hsL _ (hpresL _ hsL _ hF)
        have heq : cubicS (cubicS (WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 0])) =
            WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 1 / 2] := by ext i; fin_cases i <;> rfl
        rwa [heq] at h
      have hF_xz : WithLp.toLp 2 ![(1 : ℝ) / 2, 0, 1 / 2] ∈ L := by
        have h := hpresL _ hsL _ hF
        have heq : cubicS (WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 0]) =
            WithLp.toLp 2 ![(1 : ℝ) / 2, 0, 1 / 2] := by ext i; fin_cases i <;> rfl
        rwa [heq] at h
      apply le_antisymm
      · intro v hv
        rcases hhalf v hv 0 with ⟨a, h0⟩
        rcases hhalf v hv 1 with ⟨b, h1⟩
        rcases hhalf v hv 2 with ⟨d, h2⟩
        have hred := (hmod_red v a b d h0 h1 h2).mp hv
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        have hd2 : d % 2 = 0 ∨ d % 2 = 1 := by omega
        refine ⟨a, b, d, h0, h1, h2, ?_⟩
        rcases ha2 with ha | ha <;> rcases hb2 with hb | hb <;> rcases hd2 with hd' | hd'
        · exact ⟨(a + b + d) / 2, by omega⟩
        · exfalso; rw [ha, hb, hd'] at hred; simp only [Int.cast_zero, Int.cast_one, zero_div] at hred; exact hno_half_z hred
        · exfalso; rw [ha, hb, hd'] at hred; simp only [Int.cast_zero, Int.cast_one, zero_div] at hred; exact hno_half_y hred
        · exact ⟨(a + b + d) / 2, by omega⟩
        · exfalso; rw [ha, hb, hd'] at hred; simp only [Int.cast_zero, Int.cast_one, zero_div] at hred; exact hno_half_axis hred
        · exact ⟨(a + b + d) / 2, by omega⟩
        · exact ⟨(a + b + d) / 2, by omega⟩
        · exfalso; rw [ha, hb, hd'] at hred; simp only [Int.cast_one] at hred; exact hI hred
      · rintro v ⟨a, b, d, h0, h1, h2, ⟨t, ht⟩⟩
        rw [hmod_red v a b d h0 h1 h2]
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        have hd2 : d % 2 = 0 ∨ d % 2 = 1 := by omega
        rcases ha2 with ha | ha <;> rcases hb2 with hb | hb <;> rcases hd2 with hd' | hd'
        · rw [ha, hb, hd']; simp only [Int.cast_zero, zero_div]; have h0 : WithLp.toLp 2 ![(0 : ℝ), 0, 0] = 0 := by ext i; fin_cases i <;> rfl
          rw [h0]; exact L.zero_mem
        · omega
        · omega
        · rw [ha, hb, hd']; simp only [Int.cast_zero, Int.cast_one, zero_div]; exact hF_yz
        · omega
        · rw [ha, hb, hd']; simp only [Int.cast_zero, Int.cast_one, zero_div]; exact hF_xz
        · rw [ha, hb, hd']; simp only [Int.cast_zero, Int.cast_one, zero_div]; exact hF
        · omega
    · left
      apply le_antisymm _ hLP_le
      intro v hv
      rcases hhalf v hv 0 with ⟨a, h0⟩
      rcases hhalf v hv 1 with ⟨b, h1⟩
      rcases hhalf v hv 2 with ⟨d, h2⟩
      have hred := (hmod_red v a b d h0 h1 h2).mp hv
      have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
      have hd2 : d % 2 = 0 ∨ d % 2 = 1 := by omega
      have hno_yz : WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 1 / 2] ∉ L := fun h => hF (by
        have h1 := hpresL _ hsL _ h
        have heq : cubicS (WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 1 / 2]) =
            WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 0] := by ext i; fin_cases i <;> rfl
        rwa [heq] at h1)
      have hno_xz : WithLp.toLp 2 ![(1 : ℝ) / 2, 0, 1 / 2] ∉ L := fun h => hno_yz (by
        have h1 := hpresL _ hsL _ h
        have heq : cubicS (WithLp.toLp 2 ![(1 : ℝ) / 2, 0, 1 / 2]) =
            WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 1 / 2] := by ext i; fin_cases i <;> rfl
        rwa [heq] at h1)
      rcases ha2 with ha | ha <;> rcases hb2 with hb | hb <;> rcases hd2 with hd' | hd'
      · intro i; fin_cases i
        · refine ⟨a / 2, ?_⟩
          change v 0 = ((a / 2 : ℤ) : ℝ)
          have hdiv : (a : ℝ) = 2 * ((a / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : a = 2 * (a / 2))
          rw [h0, hdiv]; ring
        · refine ⟨b / 2, ?_⟩
          change v 1 = ((b / 2 : ℤ) : ℝ)
          have hdiv : (b : ℝ) = 2 * ((b / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : b = 2 * (b / 2))
          rw [h1, hdiv]; ring
        · refine ⟨d / 2, ?_⟩
          change v 2 = ((d / 2 : ℤ) : ℝ)
          have hdiv : (d : ℝ) = 2 * ((d / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : d = 2 * (d / 2))
          rw [h2, hdiv]; ring
      · exfalso; rw [ha, hb, hd'] at hred; simp only [Int.cast_zero, Int.cast_one, zero_div] at hred; exact hno_half_z hred
      · exfalso; rw [ha, hb, hd'] at hred; simp only [Int.cast_zero, Int.cast_one, zero_div] at hred; exact hno_half_y hred
      · exfalso; rw [ha, hb, hd'] at hred; simp only [Int.cast_zero, Int.cast_one, zero_div] at hred; exact hno_yz hred
      · exfalso; rw [ha, hb, hd'] at hred; simp only [Int.cast_zero, Int.cast_one, zero_div] at hred; exact hno_half_axis hred
      · exfalso; rw [ha, hb, hd'] at hred; simp only [Int.cast_zero, Int.cast_one, zero_div] at hred; exact hno_xz hred
      · exfalso; rw [ha, hb, hd'] at hred; simp only [Int.cast_zero, Int.cast_one, zero_div] at hred; exact hF hred
      · exfalso; rw [ha, hb, hd'] at hred; simp only [Int.cast_one] at hred; exact hI hred

/-! ### 3. Concrete 48-Element `OhCode` Representation & Subgroup Classifications -/

/-- Finite 48-element coding of `cubicOh`: `(σ, ε)` acts by `(g v) i = (-1)^{ε i} * v (σ i)`. -/
abbrev OhCode := Equiv.Perm (Fin 3) × (Fin 3 → Bool)

/-- Signed-permutation orthogonal transformation associated to `c : OhCode`. -/
noncomputable def ohOfCode (c : OhCode) : Orth 3 where
  toFun v := WithLp.toLp 2 (fun i => (if c.2 i then (-1 : ℝ) else 1) * v (c.1 i))
  invFun v := WithLp.toLp 2 (fun i => (if c.2 (c.1.symm i) then (-1 : ℝ) else 1) * v (c.1.symm i))
  map_add' u v := by ext i; simp [mul_add]
  map_smul' r v := by ext i; change (if c.2 i then (-1 : ℝ) else 1) * (r * v (c.1 i)) = r * ((if c.2 i then (-1 : ℝ) else 1) * v (c.1 i)); ring
  left_inv v := by
    ext i
    change (if c.2 (c.1.symm i) then (-1 : ℝ) else 1) *
      ((if c.2 (c.1.symm i) then (-1 : ℝ) else 1) * v (c.1 (c.1.symm i))) = v i
    rw [c.1.apply_symm_apply]
    cases c.2 (c.1.symm i) <;> simp
  right_inv v := by
    ext i
    change (if c.2 i then (-1 : ℝ) else 1) *
      ((if c.2 (c.1.symm (c.1 i)) then (-1 : ℝ) else 1) * v (c.1.symm (c.1 i))) = v i
    rw [c.1.symm_apply_apply]
    cases c.2 i <;> simp
  norm_map' v := by
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    congr 1
    have hsum : ∑ i : Fin 3, ((if c.2 i then (-1 : ℝ) else 1) * v (c.1 i)) ^ 2 =
        ∑ i : Fin 3, v (c.1 i) ^ 2 := by
      apply Finset.sum_congr rfl; intro i _; cases c.2 i <;> simp
    change ∑ i : Fin 3, ((if c.2 i then (-1 : ℝ) else 1) * v (c.1 i)) ^ 2 = ∑ i : Fin 3, v i ^ 2
    rw [hsum]
    exact Equiv.sum_comp c.1 (fun j => v j ^ 2)

/-- Group multiplication on `OhCode` matching `ohOfCode (ohMul c₁ c₂) = ohOfCode c₁ * ohOfCode c₂`. -/
def ohMul (c₁ c₂ : OhCode) : OhCode :=
  (c₁.1.trans c₂.1, fun i => xor (c₁.2 i) (c₂.2 (c₁.1 i)))

/-- Group inverse on `OhCode` matching `ohOfCode (ohInv c) = (ohOfCode c)⁻¹`. -/
def ohInv (c : OhCode) : OhCode :=
  (c.1.symm, fun i => c.2 (c.1.symm i))

/-- Identity element in `OhCode`. -/
def ohOne : OhCode := (Equiv.refl _, fun _ => false)

theorem ohOfCode_one : ohOfCode ohOne = 1 := by
  apply LinearIsometryEquiv.ext; intro v; ext i; simp [ohOfCode, ohOne]

theorem ohOfCode_mul (c₁ c₂ : OhCode) :
    ohOfCode (ohMul c₁ c₂) = ohOfCode c₁ * ohOfCode c₂ := by
  apply LinearIsometryEquiv.ext; intro v; ext i
  change (if xor (c₁.2 i) (c₂.2 (c₁.1 i)) then (-1 : ℝ) else 1) * v (c₂.1 (c₁.1 i)) =
    (if c₁.2 i then (-1 : ℝ) else 1) * ((if c₂.2 (c₁.1 i) then (-1 : ℝ) else 1) * v (c₂.1 (c₁.1 i)))
  cases c₁.2 i <;> cases c₂.2 (c₁.1 i) <;> simp

theorem ohOfCode_inv (c : OhCode) : ohOfCode (ohInv c) = (ohOfCode c)⁻¹ := by
  have h1 : ohOfCode c * ohOfCode (ohInv c) = 1 := by
    rw [← ohOfCode_mul]
    apply LinearIsometryEquiv.ext; intro v; ext i
    change (if xor (c.2 i) (c.2 (c.1.symm (c.1 i))) then (-1 : ℝ) else 1) * v (c.1.symm (c.1 i)) = v i
    rw [c.1.symm_apply_apply]
    cases c.2 i <;> simp
  exact eq_inv_of_mul_eq_one_right h1

theorem ohOfCode_inj : Function.Injective ohOfCode := by
  intro c₁ c₂ h
  have hcoord : ∀ (i : Fin 3) (v : Euc 3),
      (if c₁.2 i then (-1 : ℝ) else 1) * v (c₁.1 i) =
      (if c₂.2 i then (-1 : ℝ) else 1) * v (c₂.1 i) := fun i v => by
    have := congrArg (fun g : Orth 3 => g v i) h
    exact this
  have hperm : c₁.1 = c₂.1 := by
    apply Equiv.ext; intro i
    by_contra hne
    let v : Euc 3 := WithLp.toLp 2 (fun j => if j = c₁.1 i then 1 else 0)
    have h1 := hcoord i v
    have hne' : c₂.1 i ≠ c₁.1 i := Ne.symm hne
    change (if c₁.2 i then (-1 : ℝ) else 1) * (if c₁.1 i = c₁.1 i then 1 else 0) =
      (if c₂.2 i then (-1 : ℝ) else 1) * (if c₂.1 i = c₁.1 i then 1 else 0) at h1
    simp only [↓reduceIte, hne', mul_one, mul_zero] at h1
    cases hc1 : c₁.2 i <;> simp [hc1] at h1
  have hsign : c₁.2 = c₂.2 := by
    funext i
    let v : Euc 3 := WithLp.toLp 2 (fun _ => 1)
    have h1 := hcoord i v
    change (if c₁.2 i then (-1 : ℝ) else 1) * 1 = (if c₂.2 i then (-1 : ℝ) else 1) * 1 at h1
    simp only [mul_one] at h1
    cases hci : c₁.2 i <;> cases hci2 : c₂.2 i <;> simp [hci, hci2] at h1 <;> try rfl
    all_goals norm_num at h1
  exact Prod.ext hperm hsign

theorem mem_cubicOh_iff (g : Orth 3) : g ∈ cubicOh ↔ ∃ c : OhCode, ohOfCode c = g := by
  constructor
  · rintro ⟨σ, ε, hε, hg⟩
    refine ⟨(σ, fun i => decide (ε i = -1)), ?_⟩
    apply LinearIsometryEquiv.ext; intro v; ext i
    change (if decide (ε i = -1) then (-1 : ℝ) else 1) * v (σ i) = g v i
    rw [hg v i]
    rcases hε i with h | h <;> simp [h]
  · rintro ⟨c, rfl⟩
    refine ⟨c.1, fun i => if c.2 i then -1 else 1, fun i => by cases c.2 i <;> simp, fun v i => ?_⟩
    change (if c.2 i then (-1 : ℝ) else 1) * v (c.1 i) = ((if c.2 i then (-1 : ℤ) else 1 : ℤ) : ℝ) * v (c.1 i)
    cases c.2 i <;> simp

/-- Explicit codes for the cubic generators. -/
def codeRx : OhCode := (Equiv.refl _, fun i => i ≠ 0)
def codeRy : OhCode := (Equiv.refl _, fun i => i ≠ 1)
def codeRz : OhCode := (Equiv.refl _, fun i => i ≠ 2)
def codeS : OhCode := (Equiv.swap 0 1 * Equiv.swap 1 2, fun _ => false)
def codeNeg : OhCode := (Equiv.refl _, fun _ => true)
def codeG110 : OhCode := (Equiv.swap 0 1, fun i => i = 2)
def codeG1m10 : OhCode := (Equiv.swap 0 1, fun _ => true)
def codeBar4z : OhCode := (Equiv.swap 0 1, fun i => i ≠ 0)

theorem ohOfCode_codeRx : ohOfCode codeRx = cubicRx := by
  apply LinearIsometryEquiv.ext; intro v; ext i; fin_cases i
  · change 1 * v 0 = v 0; ring
  · change -1 * v 1 = -v 1; ring
  · change -1 * v 2 = -v 2; ring
theorem ohOfCode_codeRy : ohOfCode codeRy = cubicRy := by
  apply LinearIsometryEquiv.ext; intro v; ext i; fin_cases i
  · change -1 * v 0 = cubicRy v 0; rw [(cubicRy_apply v).1]; ring
  · change 1 * v 1 = cubicRy v 1; rw [(cubicRy_apply v).2.1]; ring
  · change -1 * v 2 = cubicRy v 2; rw [(cubicRy_apply v).2.2]; ring
theorem ohOfCode_codeRz : ohOfCode codeRz = cubicRz := by
  apply LinearIsometryEquiv.ext; intro v; ext i; fin_cases i
  · change -1 * v 0 = cubicRz v 0; rw [(cubicRz_apply v).1]; ring
  · change -1 * v 1 = cubicRz v 1; rw [(cubicRz_apply v).2.1]; ring
  · change 1 * v 2 = cubicRz v 2; rw [(cubicRz_apply v).2.2]; ring
theorem ohOfCode_codeS : ohOfCode codeS = cubicS := by
  apply LinearIsometryEquiv.ext; intro v; ext i; fin_cases i
  · change 1 * v (codeS.1 0) = v 1
    rw [show codeS.1 0 = 1 by decide]; ring
  · change 1 * v (codeS.1 1) = v 2
    rw [show codeS.1 1 = 2 by decide]; ring
  · change 1 * v (codeS.1 2) = v 0
    rw [show codeS.1 2 = 0 by decide]; ring
theorem ohOfCode_codeNeg : ohOfCode codeNeg = negOrth 3 := by
  apply LinearIsometryEquiv.ext; intro v; ext i; fin_cases i
  · change -1 * v 0 = -v 0; ring
  · change -1 * v 1 = -v 1; ring
  · change -1 * v 2 = -v 2; ring
theorem ohOfCode_codeG110 : ohOfCode codeG110 = cubicG110 := by
  apply LinearIsometryEquiv.ext; intro v; ext i; fin_cases i
  · change 1 * v (Equiv.swap 0 1 0) = v 1
    rw [show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide]; ring
  · change 1 * v (Equiv.swap 0 1 1) = v 0
    rw [show Equiv.swap (0 : Fin 3) 1 1 = 0 by decide]; ring
  · change -1 * v (Equiv.swap 0 1 2) = -v 2
    rw [show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]; ring
theorem ohOfCode_codeG1m10 : ohOfCode codeG1m10 = cubicG1m10 := by
  apply LinearIsometryEquiv.ext; intro v; ext i; fin_cases i
  · change -1 * v (Equiv.swap 0 1 0) = cubicG1m10 v 0
    rw [(cubicG1m10_apply v).1, show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide]; ring
  · change -1 * v (Equiv.swap 0 1 1) = cubicG1m10 v 1
    rw [(cubicG1m10_apply v).2.1, show Equiv.swap (0 : Fin 3) 1 1 = 0 by decide]; ring
  · change -1 * v (Equiv.swap 0 1 2) = cubicG1m10 v 2
    rw [(cubicG1m10_apply v).2.2, show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]; ring
theorem ohOfCode_codeBar4z : ohOfCode codeBar4z = cubicBar4z := by
  apply LinearIsometryEquiv.ext; intro v; ext i; fin_cases i
  · change 1 * v (Equiv.swap 0 1 0) = v 1
    rw [show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide]; ring
  · change -1 * v (Equiv.swap 0 1 1) = -v 0
    rw [show Equiv.swap (0 : Fin 3) 1 1 = 0 by decide]; ring
  · change -1 * v (Equiv.swap 0 1 2) = -v 2
    rw [show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]; ring

/-- Decidable membership predicate for `cubicA4` inside `OhCode`:
even permutation (`sign = 1`) and even number of sign flips (`det = +1`). -/
def isCodeA4 (c : OhCode) : Bool :=
  decide (Equiv.Perm.sign c.1 = 1) && !(xor (c.2 0) (xor (c.2 1) (c.2 2)))

/-- Determinant sign (`true` iff `det = +1`, i.e., proper rotation in `SO(3)`). -/
def isCodeSO3 (c : OhCode) : Bool :=
  (decide (Equiv.Perm.sign c.1 = 1)) == !(xor (c.2 0) (xor (c.2 1) (c.2 2)))

/-- Exact `OhCode` membership in `cubicA4`: every `c` with `isCodeA4 c = true` lies in `cubicA4`,
and every element of `cubicA4` has `isCodeA4 c = true`. -/
theorem ohOfCode_mem_cubicA4_iff (c : OhCode) : ohOfCode c ∈ cubicA4 ↔ isCodeA4 c = true := by
  constructor
  · intro hc
    -- cubicA4 is generated by {cubicRx, cubicS}, both have isCodeA4 = true and closed under mul/inv!
    have hclosed : ∀ g ∈ cubicA4, ∃ c' : OhCode, ohOfCode c' = g ∧ isCodeA4 c' = true := by
      intro g hg
      refine Subgroup.closure_induction
        (p := fun x _ => ∃ c' : OhCode, ohOfCode c' = x ∧ isCodeA4 c' = true)
        (fun x hx => by
          rcases hx with rfl | rfl
          · exact ⟨codeRx, ohOfCode_codeRx, by decide⟩
          · exact ⟨codeS, ohOfCode_codeS, by decide⟩)
        ⟨ohOne, ohOfCode_one, by decide⟩
        (fun a b _ _ ⟨ca, hca, ha4⟩ ⟨cb, hcb, hb4⟩ =>
          ⟨ohMul ca cb, by rw [ohOfCode_mul, hca, hcb], by
            have hsign : ∀ σ₁ σ₂ : Equiv.Perm (Fin 3),
                decide (Equiv.Perm.sign σ₁ = 1) = true → decide (Equiv.Perm.sign σ₂ = 1) = true →
                decide (Equiv.Perm.sign (σ₁.trans σ₂) = 1) = true := by
              intro σ₁ σ₂ h1 h2
              rw [decide_eq_true_eq] at h1 h2 ⊢
              change Equiv.Perm.sign (σ₂ * σ₁) = 1
              rw [map_mul, h1, h2, mul_one]
            have hxor : ∀ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool),
                xor (ε (σ 0)) (xor (ε (σ 1)) (ε (σ 2))) = xor (ε 0) (xor (ε 1) (ε 2)) := by
              intro σ ε
              have hfin : ∀ (p : Equiv.Perm (Fin 3)) (a b c : Bool),
                  let f : Fin 3 → Bool := ![a, b, c]
                  xor (f (p 0)) (xor (f (p 1)) (f (p 2))) = xor a (xor b c) := by decide
              have hε : ε = ![ε 0, ε 1, ε 2] := by funext i; fin_cases i <;> rfl
              conv_lhs => rw [hε]
              exact hfin σ (ε 0) (ε 1) (ε 2)
            simp only [isCodeA4, ohMul, Bool.and_eq_true, Bool.not_eq_true'] at ha4 hb4 ⊢
            refine ⟨hsign ca.1 cb.1 ha4.1 hb4.1, ?_⟩
            have hdist : ∀ a0 a1 a2 b0 b1 b2 : Bool,
                xor (xor a0 b0) (xor (xor a1 b1) (xor a2 b2)) =
                xor (xor a0 (xor a1 a2)) (xor b0 (xor b1 b2)) := by decide
            rw [hdist, hxor ca.1 cb.2, ha4.2, hb4.2]; rfl⟩)
        (fun a _ ⟨ca, hca, ha4⟩ =>
          ⟨ohInv ca, by rw [ohOfCode_inv, hca], by
            have hsign : ∀ σ : Equiv.Perm (Fin 3),
                decide (Equiv.Perm.sign σ = 1) = true → decide (Equiv.Perm.sign σ.symm = 1) = true := by
              intro σ h1; rw [decide_eq_true_eq] at h1 ⊢
              change Equiv.Perm.sign σ⁻¹ = 1; rw [map_inv, h1, inv_one]
            have hxor : ∀ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool),
                xor (ε (σ 0)) (xor (ε (σ 1)) (ε (σ 2))) = xor (ε 0) (xor (ε 1) (ε 2)) := by
              intro σ ε
              have hfin : ∀ (p : Equiv.Perm (Fin 3)) (a b c : Bool),
                  let f : Fin 3 → Bool := ![a, b, c]
                  xor (f (p 0)) (xor (f (p 1)) (f (p 2))) = xor a (xor b c) := by decide
              have hε : ε = ![ε 0, ε 1, ε 2] := by funext i; fin_cases i <;> rfl
              conv_lhs => rw [hε]
              exact hfin σ (ε 0) (ε 1) (ε 2)
            simp only [isCodeA4, ohInv, Bool.and_eq_true, Bool.not_eq_true'] at ha4 ⊢
            exact ⟨hsign ca.1 ha4.1, by rw [hxor ca.1.symm ca.2, ha4.2]⟩⟩)
        hg
    rcases hclosed _ hc with ⟨c', hc'eq, hc'4⟩
    rwa [ohOfCode_inj hc'eq] at hc'4
  · intro ha4
    have hwords : ∀ x : OhCode, isCodeA4 x = true →
        x ∈ ([ohOne, codeRx, codeRy, codeRz,
          codeS, ohMul codeS codeS,
          ohMul codeRx codeS, ohMul codeRy codeS, ohMul codeRz codeS,
          ohMul codeRx (ohMul codeS codeS), ohMul codeRy (ohMul codeS codeS),
          ohMul codeRz (ohMul codeS codeS)] : List OhCode) := by
      rintro ⟨σ, ε⟩ h
      have hfin : ∀ (p : Equiv.Perm (Fin 3)) (a b d : Bool),
          isCodeA4 (p, ![a, b, d]) = true →
          (p, ![a, b, d]) ∈ ([ohOne, codeRx, codeRy, codeRz,
            codeS, ohMul codeS codeS,
            ohMul codeRx codeS, ohMul codeRy codeS, ohMul codeRz codeS,
            ohMul codeRx (ohMul codeS codeS), ohMul codeRy (ohMul codeS codeS),
            ohMul codeRz (ohMul codeS codeS)] : List OhCode) := by decide
      have hε : ε = ![ε 0, ε 1, ε 2] := by funext i; fin_cases i <;> rfl
      rw [hε] at h ⊢
      exact hfin σ (ε 0) (ε 1) (ε 2) h
    have hrx : cubicRx ∈ cubicA4 := Subgroup.subset_closure (Or.inl rfl)
    have hs : cubicS ∈ cubicA4 := Subgroup.subset_closure (Or.inr rfl)
    have hry : cubicRy ∈ cubicA4 := cubicA4.mul_mem (cubicA4.mul_mem (cubicA4.inv_mem hs) hrx) hs
    have hrz : cubicRz ∈ cubicA4 := cubicA4.mul_mem (cubicA4.mul_mem hs hrx) (cubicA4.inv_mem hs)
    have hmem := hwords c ha4
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [ohOfCode_one]; exact cubicA4.one_mem
    · rw [ohOfCode_codeRx]; exact hrx
    · rw [ohOfCode_codeRy]; exact hry
    · rw [ohOfCode_codeRz]; exact hrz
    · rw [ohOfCode_codeS]; exact hs
    · rw [ohOfCode_mul, ohOfCode_codeS]; exact cubicA4.mul_mem hs hs
    · rw [ohOfCode_mul, ohOfCode_codeRx, ohOfCode_codeS]; exact cubicA4.mul_mem hrx hs
    · rw [ohOfCode_mul, ohOfCode_codeRy, ohOfCode_codeS]; exact cubicA4.mul_mem hry hs
    · rw [ohOfCode_mul, ohOfCode_codeRz, ohOfCode_codeS]; exact cubicA4.mul_mem hrz hs
    · rw [ohOfCode_mul, ohOfCode_mul, ohOfCode_codeRx, ohOfCode_codeS]
      exact cubicA4.mul_mem hrx (cubicA4.mul_mem hs hs)
    · rw [ohOfCode_mul, ohOfCode_mul, ohOfCode_codeRy, ohOfCode_codeS]
      exact cubicA4.mul_mem hry (cubicA4.mul_mem hs hs)
    · rw [ohOfCode_mul, ohOfCode_mul, ohOfCode_codeRz, ohOfCode_codeS]
      exact cubicA4.mul_mem hrz (cubicA4.mul_mem hs hs)

end LebedevaOrbifolds.Proofs

