module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Basic
public import LebedevaOrbifolds.Defs.ExternalHyps
public import LebedevaOrbifolds.Defs.TorusAndDescent
public import LebedevaOrbifolds.Proofs.LaneBHelpers
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

/-!
# Proofs of Torus Dictionary, Cyclotomic Bound, Dimensional Obstruction, and Endomorphism Cliff

This module proves:
- `C16`: `lem_2_8_torus_bijection_proved` (Lemma 2.8(1))
- `C17`: `lem_2_8_cyclotomic_bound_proved` (Lemma 2.8(2))
- `C18`: `lem_2_8_fpf_normalizer_proved` (Lemma 2.8(3))
- `C19`: `lem_2_9_dim_obs_proved` (Lemma 2.9)
- `C20`: `thm_2_10_endo_cliff_of` (Theorem 2.10, hypothesis-parametrized on `N Γ ≤ 2^n`)
-/

namespace LebedevaOrbifolds.Proofs

open LebedevaOrbifolds LebedevaOrbifolds.Proofs.LaneB

/-! ### 1. Torus Stabilizer / Point Stabilizer Dictionary (Lemma 2.8(1)) -/

/-- Image of a subgroup `F ≤ Γ` inside `pointGroup Γ`. -/
noncomputable def subgroupPointImage {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (F : Subgroup Γ) : Subgroup (pointGroup Γ) where
  carrier := {g : pointGroup Γ | ∃ f ∈ F, linearPart f.1 = g.1}
  one_mem' := ⟨1, F.one_mem, map_one _⟩
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨f₁, hf₁, h₁⟩
    rcases hb with ⟨f₂, hf₂, h₂⟩
    exact ⟨f₁ * f₂, F.mul_mem hf₁ hf₂, by rw [Subgroup.coe_mul, map_mul, h₁, h₂]; rfl⟩
  inv_mem' {a} ha := by
    rcases ha with ⟨f, hf, h⟩
    exact ⟨f⁻¹, F.inv_mem hf, by rw [Subgroup.coe_inv, map_inv, h]; rfl⟩

theorem fixDir_eq_pointFixSubspace_image {n : ℕ} {Γ : Subgroup (EucIsom n)} (F : Subgroup Γ) :
    fixDir F = pointFixSubspace (subgroupPointImage F) := by
  ext v
  constructor
  · intro hv g hg
    rcases hg with ⟨f, hf, hfg⟩
    rw [← hfg]
    exact hv f hf
  · intro hv f hf
    exact hv ⟨linearPart f.1, ⟨f.1, f.2, rfl⟩⟩ ⟨f, hf, rfl⟩

theorem mem_torusStab_iff_exists_pointStab {n : ℕ} (Γ : Subgroup (EucIsom n))
    (x : Euc n) (g : pointGroup Γ) :
    g ∈ torusStab Γ (QuotientAddGroup.mk x) ↔ ∃ γ ∈ pointStab Γ x, linearPart γ.1 = g.1 := by
  constructor
  · intro hg
    have hq : QuotientAddGroup.mk (g.2.choose x) = (QuotientAddGroup.mk x : Torus Γ) := hg
    have hdiff : -(g.2.choose x) + x ∈ transLattice Γ := QuotientAddGroup.eq.mp hq
    let γ : EucIsom n := transIsom (-(g.2.choose x) + x) * g.2.choose
    have hγΓ : γ ∈ Γ := Γ.mul_mem hdiff g.2.choose_spec.1
    refine ⟨⟨γ, hγΓ⟩, ?_, ?_⟩
    · change transIsom (-(g.2.choose x) + x) (g.2.choose x) = x
      rw [transIsom_apply]; abel
    · change linearPart (transIsom _ * g.2.choose) = g.1
      rw [map_mul, linearPart_transIsom, one_mul, g.2.choose_spec.2]
  · rintro ⟨γ, hγ, hlin⟩
    show QuotientAddGroup.mk (g.2.choose x) = (QuotientAddGroup.mk x : Torus Γ)
    have hfix : γ.1 x = x := hγ
    apply QuotientAddGroup.eq.mpr
    have hsub := sub_apply_mem_transLattice_of_linearPart_eq
      (γ₁ := γ) (γ₂ := ⟨g.2.choose, g.2.choose_spec.1⟩) (hlin.trans g.2.choose_spec.2.symm) x
    have h2 : -(g.2.choose x) + x = γ.1 x - g.2.choose x := by rw [hfix]; abel
    rw [h2]; exact hsub

theorem torusStab_eq_subgroupPointImage_pointStab {n : ℕ} (Γ : Subgroup (EucIsom n)) (x : Euc n) :
    torusStab Γ (QuotientAddGroup.mk x) = subgroupPointImage (pointStab Γ x) := by
  ext g
  exact mem_torusStab_iff_exists_pointStab Γ x g

theorem torusAct_mk_add {n : ℕ} (Γ : Subgroup (EucIsom n)) (g : pointGroup Γ) (x v : Euc n) :
    torusAct Γ g (QuotientAddGroup.mk x + QuotientAddGroup.mk v) =
      torusAct Γ g (QuotientAddGroup.mk x) + QuotientAddGroup.mk (g.1 v) := by
  rw [← QuotientAddGroup.mk_add]
  show QuotientAddGroup.mk (g.2.choose (x + v)) =
    QuotientAddGroup.mk (g.2.choose x) + QuotientAddGroup.mk (g.1 v)
  rw [← QuotientAddGroup.mk_add]
  have h1 : g.2.choose (x + v) = g.2.choose x + g.1 v := by
    rw [isom_apply_eq g.2.choose (x + v), isom_apply_eq g.2.choose x, map_add, g.2.choose_spec.2]
    abel
  rw [h1]

theorem isMinimalFixedSubtorus_of_maximalFinite {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hΓ : IsCocompactCryst Γ) {F : Subgroup Γ} (hF : IsMaximalFinite Γ F) :
    IsMinimalFixedSubtorus Γ (QuotientAddGroup.mk '' fixSet F) := by
  rcases exists_mem_fixSet_of_finite hF.1 with ⟨x₀, hx₀⟩
  let H : Subgroup (pointGroup Γ) := subgroupPointImage F
  refine ⟨H, QuotientAddGroup.mk x₀, ?_, ?_, ?_⟩
  · intro g hg
    have : g ∈ torusStab Γ (QuotientAddGroup.mk x₀) := by
      rw [torusStab_eq_subgroupPointImage_pointStab, ← isMaximalFinite_eq_pointStab hΓ.1 hF hx₀]
      exact hg
    exact this
  · ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x - x₀, ?_, ?_⟩
      · rw [← fixDir_eq_pointFixSubspace_image]
        exact (mem_fixSet_iff_sub_mem_fixDir hx₀ x).mp hx
      · rw [← QuotientAddGroup.mk_add]
        congr 1; abel
    · rintro ⟨v, hv, rfl⟩
      refine ⟨x₀ + v, ?_, rfl⟩
      rw [mem_fixSet_iff_sub_mem_fixDir hx₀, fixDir_eq_pointFixSubspace_image]
      simpa using hv
  · intro t ht
    rcases ht with ⟨x, hx, rfl⟩
    rw [torusStab_eq_subgroupPointImage_pointStab, ← isMaximalFinite_eq_pointStab hΓ.1 hF hx]

theorem isMaximalFinite_pointStab_of_minSubtorus {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hΓ : IsCocompactCryst Γ) {C : Set (Torus Γ)} (hC : IsMinimalFixedSubtorus Γ C)
    {x₀ : Euc n} (hx₀ : (QuotientAddGroup.mk x₀ : Torus Γ) ∈ C) :
    IsMaximalFinite Γ (pointStab Γ x₀) ∧
    QuotientAddGroup.mk '' fixSet (pointStab Γ x₀) = C := by
  rcases hC with ⟨H, t₀, ht₀, hCeq, hmin⟩
  have hStab_x0 : torusStab Γ (QuotientAddGroup.mk x₀) = H := hmin _ hx₀
  have hH_eq : subgroupPointImage (pointStab Γ x₀) = H := by
    rw [← torusStab_eq_subgroupPointImage_pointStab, hStab_x0]
  have hfixDir : fixDir (pointStab Γ x₀) = pointFixSubspace H := by
    rw [fixDir_eq_pointFixSubspace_image, hH_eq]
  have hC_alt : C = {t : Torus Γ | ∃ v ∈ pointFixSubspace H, t = QuotientAddGroup.mk x₀ + QuotientAddGroup.mk v} := by
    have hx₀' : ∃ v₀ ∈ pointFixSubspace H, (QuotientAddGroup.mk x₀ : Torus Γ) = t₀ + QuotientAddGroup.mk v₀ := by
      rw [hCeq] at hx₀; exact hx₀
    rcases hx₀' with ⟨v₀, hv₀, hv₀eq⟩
    rw [hCeq]
    ext t
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v - v₀, Submodule.sub_mem _ hv hv₀, ?_⟩
      rw [hv₀eq, add_assoc, ← QuotientAddGroup.mk_add]
      congr 2; abel
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v₀ + v, Submodule.add_mem _ hv₀ hv, ?_⟩
      rw [hv₀eq, add_assoc, ← QuotientAddGroup.mk_add]
  have hIm : QuotientAddGroup.mk '' fixSet (pointStab Γ x₀) = C := by
    rw [hC_alt]
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hv : x - x₀ ∈ pointFixSubspace H := by
        rw [← hfixDir]
        exact (mem_fixSet_iff_sub_mem_fixDir (fun _ h => h) x).mp hx
      refine ⟨x - x₀, hv, ?_⟩
      rw [← QuotientAddGroup.mk_add]
      congr 1; abel
    · rintro ⟨v, hv, rfl⟩
      refine ⟨x₀ + v, ?_, rfl⟩
      rw [mem_fixSet_iff_sub_mem_fixDir (fun _ h => h), hfixDir]
      simpa using hv
  refine ⟨⟨pointStab_finite hΓ.1 x₀, fun K hK hle => ?_⟩, hIm⟩
  rcases exists_mem_fixSet_of_finite hK with ⟨y, hy⟩
  have hy_stab : y ∈ fixSet (pointStab Γ x₀) := fun g hg => hy g (hle hg)
  have hmyC : (QuotientAddGroup.mk y : Torus Γ) ∈ C := by
    rw [← hIm]; exact ⟨y, hy_stab, rfl⟩
  have hStab_y : torusStab Γ (QuotientAddGroup.mk y) = H := hmin _ hmyC
  apply le_antisymm _ hle
  intro k hk
  have hk_lin : (⟨linearPart k.1, ⟨k.1, k.2, rfl⟩⟩ : pointGroup Γ) ∈ H := by
    rw [← hStab_y, mem_torusStab_iff_exists_pointStab]
    exact ⟨k, hy k hk, rfl⟩
  rw [← hH_eq] at hk_lin
  rcases hk_lin with ⟨f, hf, hfk⟩
  have hkf : k = f := linearPart_injective_on_finite hK k hk f (hle hf) hfk.symm
  rw [hkf]
  exact hf

theorem minSubtorusDim_eq_of_mem {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (C : {S : Set (Torus Γ) // IsMinimalFixedSubtorus Γ S})
    {t : Torus Γ} (ht : t ∈ C.1) :
    minSubtorusDim Γ C = Module.finrank ℝ (pointFixSubspace (torusStab Γ t)) := by
  have hspec := C.2.choose_spec
  rcases hspec with ⟨t₀, _, _, hmin⟩
  rw [minSubtorusDim, hmin t ht]

/-- **C16 (Lemma 2.8(1) — Torus Fixed-Subtorus Dictionary):**
`F ↦ π_T(Fix(F))` induces a dimension-preserving bijection between `ℳ(Γ)`
and `G(Γ)`-orbits of minimal fixed subtori on `T = ℝ^n / L(Γ)`. -/
theorem lem_2_8_torus_bijection_proved {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ) :
    ∃ e : MaxFiniteClasses Γ ≃ Quotient (minSubtorusOrbitSetoid Γ),
      ∀ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F),
        ∃ C : {S : Set (Torus Γ) // IsMinimalFixedSubtorus Γ S},
          e (Quotient.mk (conjSetoid Γ) ⟨F, hF⟩) = Quotient.mk (minSubtorusOrbitSetoid Γ) C ∧
          C.1 = QuotientAddGroup.mk '' fixSet F ∧
          fixDim F = minSubtorusDim Γ C := by
  let toFun : MaxFiniteClasses Γ → Quotient (minSubtorusOrbitSetoid Γ) :=
    Quotient.lift
      (fun F => Quotient.mk (minSubtorusOrbitSetoid Γ)
        ⟨QuotientAddGroup.mk '' fixSet F.1, isMinimalFixedSubtorus_of_maximalFinite hΓ F.2⟩)
      (fun F₁ F₂ hconj => by
        apply Quotient.sound
        rcases hconj with ⟨γ, hγ⟩
        let g : pointGroup Γ := ⟨linearPart γ.1, ⟨γ.1, γ.2, rfl⟩⟩
        refine ⟨g, ?_⟩
        ext t
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hx1 : γ⁻¹.1 x ∈ fixSet F₁.1 := fun f hf => by
            have hconj_f : γ * f * γ⁻¹ ∈ F₂.1 := (hγ (γ * f * γ⁻¹)).mpr (by simpa [mul_assoc] using hf)
            have h1 := hx (γ * f * γ⁻¹) hconj_f
            have h2 := congrArg γ⁻¹.1 h1
            simpa [IsometryEquiv.mul_apply] using h2
          refine ⟨QuotientAddGroup.mk (γ⁻¹.1 x), ⟨γ⁻¹.1 x, hx1, rfl⟩, ?_⟩
          show QuotientAddGroup.mk (g.2.choose (γ⁻¹.1 x)) = QuotientAddGroup.mk x
          have hx_eq : γ.1 (γ⁻¹.1 x) = x := γ.1.apply_symm_apply x
          rw [← hx_eq]
          apply QuotientAddGroup.eq.mpr
          have hsub := sub_apply_mem_transLattice_of_linearPart_eq
            (γ₁ := γ) (γ₂ := ⟨g.2.choose, g.2.choose_spec.1⟩) g.2.choose_spec.2.symm (γ⁻¹.1 x)
          simpa [sub_eq_neg_add, add_comm] using hsub
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          have hx2 : γ.1 x ∈ fixSet F₂.1 := fun f hf => by
            have hconj_f : γ⁻¹ * f * γ ∈ F₁.1 := (hγ f).mp hf
            have h1 := hx (γ⁻¹ * f * γ) hconj_f
            have h2 := congrArg γ.1 h1
            simpa [IsometryEquiv.mul_apply] using h2
          have hsub := sub_apply_mem_transLattice_of_linearPart_eq
            (γ₁ := ⟨g.2.choose, g.2.choose_spec.1⟩) (γ₂ := γ) g.2.choose_spec.2 x
          let ℓ : Euc n := g.2.choose x - γ.1 x
          have hmk_eq : (QuotientAddGroup.mk (g.2.choose x) : Torus Γ) = QuotientAddGroup.mk (γ.1 x) := by
            apply QuotientAddGroup.eq.mpr
            have : -(g.2.choose x) + γ.1 x = -(g.2.choose x - γ.1 x) := by abel
            rw [this]; exact (transLattice Γ).neg_mem hsub
          exact ⟨γ.1 x, hx2, hmk_eq.symm⟩)
  -- Inverse map: pick x₀ with mk x₀ ∈ C, send C ↦ [pointStab Γ x₀]
  have hC_lift : ∀ C : {S : Set (Torus Γ) // IsMinimalFixedSubtorus Γ S},
      ∃ x₀ : Euc n, (QuotientAddGroup.mk x₀ : Torus Γ) ∈ C.1 := fun C => by
    rcases C.2 with ⟨H, t₀, _, hCeq, _⟩
    induction t₀ using Quotient.inductionOn' with
    | h x₀ =>
      refine ⟨x₀, ?_⟩
      rw [hCeq]
      exact ⟨0, Submodule.zero_mem _, by simp⟩
  let invFun : Quotient (minSubtorusOrbitSetoid Γ) → MaxFiniteClasses Γ :=
    Quotient.lift
      (fun C =>
        let x₀ := (hC_lift C).choose
        Quotient.mk (conjSetoid Γ)
          ⟨pointStab Γ x₀, (isMaximalFinite_pointStab_of_minSubtorus hΓ C.2 (hC_lift C).choose_spec).1⟩)
      (fun C₁ C₂ horb => by
        apply Quotient.sound
        rcases horb with ⟨g, hg⟩
        let x₁ := (hC_lift C₁).choose
        let x₂ := (hC_lift C₂).choose
        have hx₁ : (QuotientAddGroup.mk x₁ : Torus Γ) ∈ C₁.1 := (hC_lift C₁).choose_spec
        have hx₂ : (QuotientAddGroup.mk x₂ : Torus Γ) ∈ C₂.1 := (hC_lift C₂).choose_spec
        have hg_x₁ : (QuotientAddGroup.mk (g.2.choose x₁) : Torus Γ) ∈ C₂.1 := by
          rw [hg]; exact ⟨QuotientAddGroup.mk x₁, hx₁, rfl⟩
        have hF₂_im := (isMaximalFinite_pointStab_of_minSubtorus hΓ C₂.2 hx₂).2
        rw [← hF₂_im] at hg_x₁
        rcases hg_x₁ with ⟨y, hy_fix, hy_mk⟩
        have hdiff : -(g.2.choose x₁) + y ∈ transLattice Γ := QuotientAddGroup.eq.mp hy_mk.symm
        let γ : Γ := ⟨transIsom (-(g.2.choose x₁) + y) * g.2.choose,
          Γ.mul_mem hdiff g.2.choose_spec.1⟩
        have hγx₁ : γ.1 x₁ = y := by
          change g.2.choose x₁ + (-(g.2.choose x₁) + y) = y; abel
        have hStab_y : pointStab Γ y = pointStab Γ x₂ :=
          (isMaximalFinite_eq_pointStab hΓ.1
            (isMaximalFinite_pointStab_of_minSubtorus hΓ C₂.2 hx₂).1 hy_fix).symm
        refine ⟨γ, fun f => ?_⟩
        change f ∈ pointStab Γ x₂ ↔ γ⁻¹ * f * γ ∈ pointStab Γ x₁
        rw [← hStab_y]
        show f.1 y = y ↔ (γ⁻¹ * f * γ).1 x₁ = x₁
        rw [← hγx₁]
        constructor
        · intro hf
          change γ.1⁻¹ (f.1 (γ.1 x₁)) = x₁
          rw [hf, ← IsometryEquiv.mul_apply, inv_mul_cancel]; rfl
        · intro hf
          change γ.1⁻¹ (f.1 (γ.1 x₁)) = x₁ at hf
          have h := congrArg γ.1 hf
          rw [← IsometryEquiv.mul_apply, mul_inv_cancel] at h
          exact h)
  have hleft : Function.LeftInverse invFun toFun := by
    intro c
    induction c using Quotient.inductionOn' with
    | h F =>
      change invFun (Quotient.mk (minSubtorusOrbitSetoid Γ) _) = Quotient.mk (conjSetoid Γ) F
      let C : {S : Set (Torus Γ) // IsMinimalFixedSubtorus Γ S} :=
        ⟨QuotientAddGroup.mk '' fixSet F.1, isMinimalFixedSubtorus_of_maximalFinite hΓ F.2⟩
      let x₀ := (hC_lift C).choose
      have hx₀ : (QuotientAddGroup.mk x₀ : Torus Γ) ∈ QuotientAddGroup.mk '' fixSet F.1 :=
        (hC_lift C).choose_spec
      rcases hx₀ with ⟨y, hy, hyx₀⟩
      have hdiff : -y + x₀ ∈ transLattice Γ := QuotientAddGroup.eq.mp hyx₀
      let t : Γ := ⟨transIsom (-y + x₀), hdiff⟩
      apply Quotient.sound
      have hFy : F.1 = pointStab Γ y := isMaximalFinite_eq_pointStab hΓ.1 F.2 hy
      refine ⟨t⁻¹, fun f => ?_⟩
      change f ∈ F.1 ↔ t⁻¹⁻¹ * f * t⁻¹ ∈ pointStab Γ x₀
      rw [hFy]
      show f.1 y = y ↔ (t⁻¹⁻¹ * f * t⁻¹).1 x₀ = x₀
      have htx : t.1 y = x₀ := by change y + (-y + x₀) = x₀; abel
      have htinv : t⁻¹.1 x₀ = y := by rw [← htx]; exact t.1.symm_apply_apply y
      constructor
      · intro hf
        change t.1 (f.1 (t⁻¹.1 x₀)) = x₀
        rw [htinv, hf, htx]
      · intro hf
        change t.1 (f.1 (t⁻¹.1 x₀)) = x₀ at hf
        rw [htinv, ← htx] at hf
        exact t.1.injective hf
  have hright : Function.RightInverse invFun toFun := by
    intro q
    induction q using Quotient.inductionOn' with
    | h C =>
      let x₀ := (hC_lift C).choose
      have hIm := (isMaximalFinite_pointStab_of_minSubtorus hΓ C.2 (hC_lift C).choose_spec).2
      apply Quotient.sound
      refine ⟨1, ?_⟩
      change C.1 = torusAct Γ 1 '' (QuotientAddGroup.mk '' fixSet (pointStab Γ x₀))
      rw [hIm]
      ext t; simp [torusAct_one]
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun F hF => ?_⟩
  let C : {S : Set (Torus Γ) // IsMinimalFixedSubtorus Γ S} :=
    ⟨QuotientAddGroup.mk '' fixSet F, isMinimalFixedSubtorus_of_maximalFinite hΓ hF⟩
  refine ⟨C, rfl, rfl, ?_⟩
  rcases exists_mem_fixSet_of_finite hF.1 with ⟨x₀, hx₀⟩
  have ht : (QuotientAddGroup.mk x₀ : Torus Γ) ∈ C.1 := ⟨x₀, hx₀, rfl⟩
  rw [minSubtorusDim_eq_of_mem C ht, torusStab_eq_subgroupPointImage_pointStab,
    ← isMaximalFinite_eq_pointStab hΓ.1 hF hx₀, ← fixDir_eq_pointFixSubspace_image, fixDim]

/-! ### 2. FPF Normalizer Obstruction (Lemma 2.8(3), C18) -/

/-- **C18 (Lemma 2.8(3) — FPF Normalizer Obstruction):**
if `K ⊆ Fix_T(H)` is a minimal fixed subtorus of dimension `d ≥ 1` with direction `V_H`,
then every `g ∈ N_G(H)` with `ker(g|_{V_H} - I) = ⊥` moves `K` off itself. -/
theorem lem_2_8_fpf_normalizer_proved {n : ℕ} (Γ : Subgroup (EucIsom n))
    (_hΓ : IsCocompactCryst Γ)
    (H : Subgroup (pointGroup Γ)) (t₀ : Torus Γ)
    (_ht₀ : t₀ ∈ torusFix Γ H)
    (hmin : ∀ t ∈ {t : Torus Γ | ∃ v ∈ pointFixSubspace H, t = t₀ + QuotientAddGroup.mk v},
      torusStab Γ t = H)
    (hd : 1 ≤ Module.finrank ℝ (pointFixSubspace H))
    (g : pointGroup Γ)
    (hnorm : ∀ h : pointGroup Γ, h ∈ H ↔ g⁻¹ * h * g ∈ H)
    (hfpf : ∀ v ∈ pointFixSubspace H, g.1 v = v → v = 0) :
    torusAct Γ g '' {t : Torus Γ | ∃ v ∈ pointFixSubspace H, t = t₀ + QuotientAddGroup.mk v} ≠
      {t : Torus Γ | ∃ v ∈ pointFixSubspace H, t = t₀ + QuotientAddGroup.mk v} := by
  intro hEq
  set K : Set (Torus Γ) := {t : Torus Γ | ∃ v ∈ pointFixSubspace H, t = t₀ + QuotientAddGroup.mk v}
  have ht₀K : t₀ ∈ K := ⟨0, Submodule.zero_mem _, by simp⟩
  have hgt₀K : torusAct Γ g t₀ ∈ K := by
    rw [← hEq]; exact ⟨t₀, ht₀K, rfl⟩
  rcases hgt₀K with ⟨w, hw, hgw⟩
  -- g preserves pointFixSubspace H since g ∈ N_G(H)
  have hg_pres : ∀ v ∈ pointFixSubspace H, g.1 v ∈ pointFixSubspace H := fun v hv h hh => by
    have hconj : g⁻¹ * h * g ∈ H := (hnorm h).mp hh
    have h1 := hv (g⁻¹ * h * g) hconj
    change (g.1⁻¹ * h.1 * g.1) v = v at h1
    have h2 := congrArg g.1 h1
    simpa using h2
  -- Define T = (I - g)|_{V_H} : V_H →ₗ[ℝ] V_H
  let T : pointFixSubspace H →ₗ[ℝ] pointFixSubspace H :=
    { toFun := fun v => ⟨v.1 - g.1 v.1, Submodule.sub_mem _ v.2 (hg_pres v.1 v.2)⟩
      map_add' := fun u v => Subtype.ext (by simp [map_add]; abel)
      map_smul' := fun r v => Subtype.ext (by simp [map_smul, smul_sub]) }
  have hTinj : Function.Injective T := fun u v huv => by
    have h1 : u.1 - g.1 u.1 = v.1 - g.1 v.1 := congrArg Subtype.val huv
    have h2 : g.1 (u.1 - v.1) = u.1 - v.1 := by
      rw [map_sub]
      have h3 : (u.1 - v.1) - (g.1 u.1 - g.1 v.1) = 0 := by
        calc (u.1 - v.1) - (g.1 u.1 - g.1 v.1) = (u.1 - g.1 u.1) - (v.1 - g.1 v.1) := by abel
          _ = 0 := sub_eq_zero.mpr h1
      exact (sub_eq_zero.mp h3).symm
    have h3 : u.1 - v.1 = 0 := hfpf (u.1 - v.1) (Submodule.sub_mem _ u.2 v.2) h2
    exact Subtype.ext (sub_eq_zero.mp h3)
  have hTsurj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hTinj
  rcases hTsurj ⟨w, hw⟩ with ⟨v, hv⟩
  have hvw : v.1 - g.1 v.1 = w := congrArg Subtype.val hv
  have hgvw : w + g.1 v.1 = v.1 := by rw [← hvw]; abel
  -- Show t = t₀ + mk v ∈ K is fixed by g
  let t : Torus Γ := t₀ + QuotientAddGroup.mk v.1
  have htK : t ∈ K := ⟨v.1, v.2, rfl⟩
  have hgt : torusAct Γ g t = t := by
    induction t₀ using Quotient.inductionOn' with
    | h x₀ =>
      change torusAct Γ g (QuotientAddGroup.mk x₀ + QuotientAddGroup.mk v.1) =
        QuotientAddGroup.mk x₀ + QuotientAddGroup.mk v.1
      rw [torusAct_mk_add, hgw, add_assoc, ← QuotientAddGroup.mk_add, hgvw]
  have hgH : g ∈ H := by
    rw [← hmin t htK]
    exact hgt
  -- Since dim V_H ≥ 1, pick nonzero u ∈ V_H; g fixes u since g ∈ H, contradicting hfpf
  have hneBot : pointFixSubspace H ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hd
    omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hneBot with ⟨u, hu, hu0⟩
  exact hu0 (hfpf u hu (hu g hgH))

/-! ### 3. Dimensional Intersection Obstruction (Lemma 2.9, C19) -/

/-- Rational fixed subspace `U_ℚ = V_ℚ ∩ fixDir F` has `ℚ`-dimension equal to `fixDim F`. -/
theorem finrank_rational_fixDir {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hΓ : IsCocompactCryst Γ) {F : Subgroup Γ} (hF : (F : Set Γ).Finite) :
    let Uℚ : Submodule ℚ (rationalSpace Γ) :=
      { carrier := {v : rationalSpace Γ | v.1 ∈ fixDir F}
        add_mem' := fun {a b} ha hb => Submodule.add_mem (fixDir F) ha hb
        zero_mem' := Submodule.zero_mem (fixDir F)
        smul_mem' := fun q {v} hv => by
          show q • v.1 ∈ fixDir F
          rw [← Rat.cast_smul_eq_qsmul ℝ q v.1]
          exact Submodule.smul_mem _ _ hv }
    Module.finrank ℚ Uℚ = fixDim F := by
  intro Uℚ
  -- Construct a ℚ-basis of Uℚ and prove it is an ℝ-basis of fixDir F!
  have hVfin := (rationalSpace_finite_and_finrank hΓ).1
  have : Module.Finite ℚ Uℚ := inferInstance
  let bU := Module.finBasis ℚ Uℚ
  let d := Module.finrank ℚ Uℚ
  let v : Fin d → fixDir F := fun i => ⟨(bU i).1.1, (bU i).2⟩
  -- 1. Linear independence over ℝ (from a lattice basis b of L ⊂ Euc n)
  rcases exists_latticeBasis_of_cocompact hΓ with ⟨bL, hbL⟩
  have hliR : LinearIndependent ℝ v := by
    -- Express each (bU i) in terms of the ℝ-basis bL (with ℚ coordinates!)
    -- Actually even simpler: linear independence of ℚ-vectors inside rationalSpace Γ
    -- lifts to ℝ-linear independence because bL is a ℚ-basis of rationalSpace Γ AND an ℝ-basis of Euc n!
    rw [Fintype.linearIndependent_iff]
    intro r hr
    -- Use Reynolds averaging? No: for any basis bL of L, bL.repr maps rationalSpace Γ into Fin n → ℚ!
    have hrat_coord : ∀ x ∈ rationalSpace Γ, ∀ j : Fin n, ∃ q : ℚ, bL.repr x j = (q : ℝ) := by
      intro x hx
      refine Submodule.span_induction
        (p := fun w _ => ∀ j : Fin n, ∃ q : ℚ, bL.repr w j = (q : ℝ))
        (fun w hw j => by
          rcases (hbL w).mp hw j with ⟨k, hk⟩
          exact ⟨(k : ℚ), by simpa using hk⟩)
        (fun j => ⟨0, by simp⟩)
        (fun a b _ _ ha hb j => by
          rcases ha j with ⟨q₁, hq₁⟩; rcases hb j with ⟨q₂, hq₂⟩
          exact ⟨q₁ + q₂, by simp [map_add, hq₁, hq₂]⟩)
        (fun c a _ ha j => by
          rcases ha j with ⟨q, hq⟩
          exact ⟨c * q, by
            rw [← Rat.cast_smul_eq_qsmul ℝ c a, map_smul, Finsupp.coe_smul, Pi.smul_apply,
              smul_eq_mul, hq]
            push_cast; ring⟩)
        hx
    -- Define the ℚ-matrix A_{j, i} = (bL.repr (v i).1 j) ∈ ℚ
    choose A hA using fun (i : Fin d) => hrat_coord (v i).1 (bU i).1.2
    -- Columns of A are ℚ-linearly independent (since bU is ℚ-linearly independent!)
    have hA_inj : Function.Injective (Matrix.mulVec (Matrix.of (fun j i => A i j))) := by
      intro c₁ c₂ hceq
      have hdiff : Matrix.mulVec (Matrix.of (fun j i => A i j)) (c₁ - c₂) = 0 := by
        rw [Matrix.mulVec_sub, hceq, sub_self]
      have hsum0 : ∑ i : Fin d, (c₁ i - c₂ i) • bU i = 0 := by
        apply Subtype.ext; apply Subtype.ext
        apply bL.repr.injective
        ext j
        have hj := congrArg (fun f : Fin n → ℚ => f j) hdiff
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.zero_apply] at hj
        have hrepr : bL.repr (∑ i : Fin d, (c₁ i - c₂ i) • bU i : Uℚ).1.1 j =
            ((∑ i : Fin d, A i j * (c₁ i - c₂ i) : ℚ) : ℝ) := by
          have hval : (∑ i : Fin d, (c₁ i - c₂ i) • bU i : Uℚ).1.1 =
              ∑ i : Fin d, ((c₁ i - c₂ i : ℚ) : ℝ) • (v i).1 := by
            simp only [Submodule.coe_sum, Submodule.coe_smul, v]
            apply Finset.sum_congr rfl
            intro i _
            exact (Rat.cast_smul_eq_qsmul ℝ (c₁ i - c₂ i) (bU i).1.1).symm
          rw [hval, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
          push_cast
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hA i j]
          ring
        rw [hrepr, hj]; simp
      have h0 := Fintype.linearIndependent_iff.mp bU.linearIndependent (fun i => c₁ i - c₂ i) hsum0
      ext i; exact sub_eq_zero.mp (h0 i)
    -- Wait: an injective ℚ-linear map (Fin d → ℚ) → (Fin n → ℚ) has a left inverse over ℚ,
    -- hence is ALSO injective over ℝ!
    let Mℚ : (Fin d → ℚ) →ₗ[ℚ] (Fin n → ℚ) := Matrix.mulVecLin (Matrix.of (fun j i => A i j))
    have hMℚ_inj : Function.Injective Mℚ := hA_inj
    have hMℚ_ker : LinearMap.ker Mℚ = ⊥ := LinearMap.ker_eq_bot.mpr hMℚ_inj
    rcases Mℚ.exists_leftInverse_of_injective hMℚ_ker with ⟨Lℚ, hLℚ⟩
    -- Apply Lℚ.toMatrix (cast to ℝ) to the ℝ-linear combination!
    let B := LinearMap.toMatrix' Lℚ
    have hBA : B * Matrix.of (fun j i => A i j) = 1 := by
      have h1 : LinearMap.toMatrix' (Lℚ.comp Mℚ) = 1 := by rw [hLℚ]; simp
      rw [LinearMap.toMatrix'_comp] at h1
      have hM : LinearMap.toMatrix' Mℚ = Matrix.of (fun j i => A i j) := by
        ext j i
        simp [Mℚ, LinearMap.toMatrix'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hM] at h1
      exact h1
    have hMℝ_r : Matrix.mulVec (Matrix.of (fun j i => (A i j : ℝ))) r = 0 := by
      ext j
      have hj := congrArg (fun w : fixDir F => bL.repr w.1 j) hr
      have hval : (∑ i : Fin d, r i • v i : fixDir F).1 = ∑ i : Fin d, r i • (v i).1 := by
        simp
      rw [hval, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at hj
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      have hsum : (∑ i : Fin d, (A i j : ℝ) * r i) =
          ∑ i : Fin d, (bL.repr (r i • (v i).1)) j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hA i j, mul_comm]
      rw [hsum, hj]; simp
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
  -- 2. Spanning over ℝ (Reynolds averaging maps bL i into Uℚ, and fixes every element of fixDir F!)
  have hspanR : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have : Finite F := hF.to_subtype
    let _ : Fintype F := Fintype.ofFinite F
    have hcard_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨(⟨1, F.one_mem⟩ : F)⟩
    have hcard_ne : (Fintype.card F : ℝ) ≠ 0 := ne_of_gt hcard_pos
    -- Write x = ∑ j, c j • bL j, then average over F: x = ∑ j, c j • avg(bL j), and avg(bL j) ∈ Uℚ!
    let avg : Euc n → Euc n := fun w => ((Fintype.card F : ℝ)⁻¹) • ∑ f : F, linearPart f.1.1 w
    have havg_fix : ∀ w, avg w ∈ fixDir F := fun w g hg => by
      dsimp only [avg]
      rw [map_smul, map_sum]
      congr 1
      have hterm : ∀ f : F, linearPart g.1 (linearPart f.1.1 w) = linearPart ((⟨g, hg⟩ * f).1.1) w := fun f => by
        change linearPart g.1 (linearPart f.1.1 w) = linearPart (g.1 * f.1.1) w
        rw [map_mul]; rfl
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.mulLeft (⟨g, hg⟩ : F)) _ _ (fun _ => rfl)
    have havg_self : avg x = x := by
      dsimp only [avg]
      have hterm : ∀ f : F, linearPart f.1.1 x = x := fun f => hx f.1 f.2
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
    have havg_rat : ∀ j : Fin n, avg (bL j) ∈ rationalSpace Γ := fun j => by
      have hbj : bL j ∈ transLattice Γ := by
        rw [hbL]; intro k; by_cases hkj : k = j
        · subst hkj; exact ⟨1, by simp⟩
        · exact ⟨0, by simp [hkj]⟩
      have hsum_rat : (∑ f : F, linearPart f.1.1 (bL j)) ∈ rationalSpace Γ :=
        Submodule.sum_mem _ (fun f _ => Submodule.subset_span (linearPart_mem_transLattice hbj))
      have hq : avg (bL j) = ((Fintype.card F : ℚ)⁻¹) • ∑ f : F, linearPart f.1.1 (bL j) := by
        dsimp only [avg]
        rw [← Rat.cast_smul_eq_qsmul ℝ]
        simp
      rw [hq]
      exact Submodule.smul_mem _ _ hsum_rat
    have havg_mem_span : ∀ j : Fin n, (⟨avg (bL j), havg_fix (bL j)⟩ : fixDir F) ∈
        Submodule.span ℝ (Set.range v) := fun j => by
      let u : Uℚ := ⟨⟨avg (bL j), havg_rat j⟩, havg_fix (bL j)⟩
      have hu_eq : (⟨avg (bL j), havg_fix (bL j)⟩ : fixDir F) =
          ∑ i : Fin d, ((bU.repr u i : ℚ) : ℝ) • v i := by
        have h1 := bU.sum_repr u
        apply Subtype.ext
        have h2 := congrArg (fun z : Uℚ => z.1.1) h1
        change u.1.1 = (∑ i : Fin d, ((bU.repr u i : ℚ) : ℝ) • v i : fixDir F).1
        rw [← h2]
        simp only [Submodule.coe_sum, Submodule.coe_smul, v]
        apply Finset.sum_congr rfl
        intro i _
        exact (Rat.cast_smul_eq_qsmul ℝ (bU.repr u i) (bU i).1.1).symm
      rw [hu_eq]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have hx_eq : (⟨x, hx⟩ : fixDir F) =
        ∑ j : Fin n, bL.repr x j • (⟨avg (bL j), havg_fix (bL j)⟩ : fixDir F) := by
      apply Subtype.ext
      change x = (∑ j : Fin n, bL.repr x j • (⟨avg (bL j), havg_fix (bL j)⟩ : fixDir F)).1
      conv_lhs => rw [← havg_self, ← bL.sum_repr x]
      simp only [avg, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]
      rw [Finset.sum_comm, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.smul_sum, smul_comm]
    rw [hx_eq]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (havg_mem_span j))
  let bR : Module.Basis (Fin d) ℝ (fixDir F) := Module.Basis.mk hliR hspanR.ge
  rw [fixDim, Module.finrank_eq_card_basis bR, Fintype.card_fin]

/-- **C19 (Lemma 2.9 — Dimensional Intersection Obstruction and Half-Dimension Cliff):**
for maximal finite `F ≤ Γ` with `fixDim F ≥ 1`, any `γ ∈ Γ` not normalizing `F`
satisfies `2 * fixDim F + 1 ≤ finrank (fixDir F ⊓ ρ(γ)(fixDir F)) + n`; hence
`ℚ`-irreducibility forces `fixDim F + 2 ≤ n`, and `U ⊓ g(U) = ⊥` forces `2 * fixDim F + 1 ≤ n`. -/
theorem lem_2_9_dim_obs_proved {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ)
    (F : Subgroup Γ) (hF : IsMaximalFinite Γ F) (hd : 1 ≤ fixDim F) :
    (∀ γ : Γ, ¬ (∀ x : Γ, x ∈ F ↔ γ⁻¹ * x * γ ∈ F) →
      2 * fixDim F + 1 ≤
        Module.finrank ℝ (↥(fixDir F ⊓ (fixDir F).map (linearPart γ.1).toLinearMap)) + n) ∧
    (IsQIrreducible Γ → ¬ IsTorsionFree Γ → fixDim F + 2 ≤ n) ∧
    ((∃ g ∈ pointGroup Γ, fixDir F ⊓ (fixDir F).map g.toLinearMap = ⊥) →
      2 * fixDim F + 1 ≤ n) := by
  -- Part (1)
  have hpart1 : ∀ γ : Γ, ¬ (∀ x : Γ, x ∈ F ↔ γ⁻¹ * x * γ ∈ F) →
      2 * fixDim F + 1 ≤
        Module.finrank ℝ (↥(fixDir F ⊓ (fixDir F).map (linearPart γ.1).toLinearMap)) + n := by
    intro γ hnotNorm
    rcases exists_mem_fixSet_of_finite hF.1 with ⟨x₀, hx₀⟩
    have hneTop : fixDir F ⊔ (fixDir F).map (linearPart γ.1).toLinearMap ≠ ⊤ := by
      intro htop
      have hmem : γ.1 x₀ - x₀ ∈ fixDir F ⊔ (fixDir F).map (linearPart γ.1).toLinearMap := by
        rw [htop]; exact Submodule.mem_top
      rcases Submodule.mem_sup.mp hmem with ⟨u₁, hu₁, w, hw, hsum⟩
      rcases Submodule.mem_map.mp hw with ⟨u₂, hu₂, rfl⟩
      -- Set q := x₀ + u₁ = γ.1 x₀ - linearPart γ.1 u₂ = γ.1 (x₀ - u₂)
      let q : Euc n := x₀ + u₁
      have hq1 : q ∈ fixSet F := by
        rw [mem_fixSet_iff_sub_mem_fixDir hx₀]
        simpa [q] using hu₁
      have hq_eq : q = γ.1 (x₀ - u₂) := by
        have h1 : γ.1 (x₀ - u₂) = γ.1 x₀ - linearPart γ.1 u₂ := by
          have := isom_sub_eq_linearPart γ.1 (x₀ - u₂) x₀
          have hsub : x₀ - u₂ - x₀ = -u₂ := by abel
          rw [hsub, map_neg] at this
          exact eq_sub_of_add_eq' (by
            calc linearPart γ.1 u₂ + γ.1 (x₀ - u₂)
                = linearPart γ.1 u₂ + (γ.1 x₀ + -(linearPart γ.1 u₂)) := by
                    have h2 : γ.1 (x₀ - u₂) = γ.1 x₀ + -(linearPart γ.1 u₂) :=
                      eq_add_of_sub_eq' this
                    rw [h2]
              _ = γ.1 x₀ := by abel)
        rw [h1]
        have h2 : γ.1 x₀ - linearPart γ.1 u₂ = x₀ + u₁ := by
          have hsum' : u₁ + linearPart γ.1 u₂ = γ.1 x₀ - x₀ := hsum
          calc γ.1 x₀ - linearPart γ.1 u₂
              = x₀ + (γ.1 x₀ - x₀) - linearPart γ.1 u₂ := by abel
            _ = x₀ + (u₁ + linearPart γ.1 u₂) - linearPart γ.1 u₂ := by rw [← hsum']
            _ = x₀ + u₁ := by abel
        exact h2.symm
      have hq2 : x₀ - u₂ ∈ fixSet F := by
        rw [mem_fixSet_iff_sub_mem_fixDir hx₀]
        have hsub : x₀ - u₂ - x₀ = -u₂ := by abel
        rw [hsub]
        exact Submodule.neg_mem (fixDir F) hu₂
      have hFq : F = pointStab Γ q := isMaximalFinite_eq_pointStab hΓ.1 hF hq1
      have hFx2 : F = pointStab Γ (x₀ - u₂) := isMaximalFinite_eq_pointStab hΓ.1 hF hq2
      apply hnotNorm
      intro x
      have hL : x ∈ F ↔ x.1 q = q := by rw [hFq]; rfl
      have hR : γ⁻¹ * x * γ ∈ F ↔ (γ⁻¹ * x * γ).1 (x₀ - u₂) = x₀ - u₂ := by rw [hFx2]; rfl
      rw [hL, hR, hq_eq]
      constructor
      · intro hx
        change γ.1⁻¹ (x.1 (γ.1 (x₀ - u₂))) = x₀ - u₂
        rw [hx, ← IsometryEquiv.mul_apply, inv_mul_cancel]; rfl
      · intro hx
        change γ.1⁻¹ (x.1 (γ.1 (x₀ - u₂))) = x₀ - u₂ at hx
        have h := congrArg γ.1 hx
        rw [← IsometryEquiv.mul_apply, mul_inv_cancel] at h
        exact h
    have hsup_lt : Module.finrank ℝ (↥(fixDir F ⊔ (fixDir F).map (linearPart γ.1).toLinearMap)) < n := by
      have hle := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hneTop)
      rwa [finrank_top, finrank_euclideanSpace_fin] at hle
    have hmap_dim : Module.finrank ℝ (↥((fixDir F).map (linearPart γ.1).toLinearMap)) = fixDim F := by
      rw [← (Submodule.equivMapOfInjective (linearPart γ.1).toLinearMap (linearPart γ.1).injective (fixDir F)).finrank_eq, fixDim]
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (fixDir F)
      ((fixDir F).map (linearPart γ.1).toLinearMap)
    rw [hmap_dim] at hgrass
    change _ + _ = fixDim F + fixDim F at hgrass
    omega
  -- Part (2)
  have hpart2 : IsQIrreducible Γ → ¬ IsTorsionFree Γ → fixDim F + 2 ≤ n := by
    intro hirr hNotTF
    -- Since Γ is not torsion-free, F ≠ ⊥ (else a nontrivial finite-order element extends ⊥)
    have hFneBot : F ≠ ⊥ := by
      intro hFbot
      apply hNotTF
      intro γ hord
      let H : Subgroup Γ := Subgroup.zpowers γ
      have hHfin : (H : Set Γ).Finite := by
        rcases isOfFinOrder_iff_pow_eq_one.mp hord with ⟨k, hk, hpow⟩
        refine (Set.finite_range (fun i : Fin k => γ ^ i.1)).subset ?_
        rintro _ ⟨m, rfl⟩
        have hmod : (m % (k : ℤ)).toNat < k := by
          have hnn : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m (by omega)
          have hlt : m % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos m (by omega)
          omega
        refine ⟨⟨(m % (k : ℤ)).toNat, hmod⟩, ?_⟩
        have hdiv : (k : ℤ) * (m / (k : ℤ)) + m % (k : ℤ) = m := Int.mul_ediv_add_emod m k
        have hnn : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m (by omega)
        dsimp only
        conv_rhs => rw [← hdiv]
        rw [zpow_add, zpow_mul, zpow_natCast, hpow, one_zpow, one_mul,
          ← zpow_natCast, Int.toNat_of_nonneg hnn]
      have hHeq : H = F := hF.2 H hHfin (by rw [hFbot]; exact bot_le)
      have hγF : γ ∈ F := by rw [← hHeq]; exact Subgroup.mem_zpowers γ
      rw [hFbot, Subgroup.mem_bot] at hγF
      exact hγF
    have hdim_lt : fixDim F < n := by
      by_contra hge
      have htop : fixDir F = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_euclideanSpace_fin]
        have hle : fixDim F ≤ n := by
          have := Submodule.finrank_le (fixDir F)
          rwa [finrank_euclideanSpace_fin] at this
        rw [fixDim] at hge hle
        omega
      have hex_f : ∃ f ∈ F, f ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hFneBot
        rw [eq_bot_iff]
        intro f hf
        exact Subgroup.mem_bot.mpr (hall f hf)
      rcases hex_f with ⟨f, hfF, hfne⟩
      have hlin1 : linearPart f.1 = 1 := by
        apply LinearIsometryEquiv.ext
        intro v
        have hv : v ∈ fixDir F := by rw [htop]; exact Submodule.mem_top
        exact hv f hfF
      have hf1 : f = 1 := linearPart_injective_on_finite hF.1 f hfF 1 F.one_mem (hlin1.trans (map_one _).symm)
      exact hfne hf1
    -- Define rational fixed subspace U_ℚ ≤ rationalSpace Γ
    let Uℚ : Submodule ℚ (Euc n) :=
      { carrier := {v : Euc n | v ∈ rationalSpace Γ ∧ v ∈ fixDir F}
        add_mem' := fun {a b} ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
        zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem (fixDir F)⟩
        smul_mem' := fun q {v} hv =>
          ⟨Submodule.smul_mem _ q hv.1, by
            show q • v ∈ fixDir F
            rw [← Rat.cast_smul_eq_qsmul ℝ q v]
            exact Submodule.smul_mem _ _ hv.2⟩ }
    let Uℚ_sub : Submodule ℚ (rationalSpace Γ) :=
      { carrier := {v : rationalSpace Γ | v.1 ∈ fixDir F}
        add_mem' := fun {a b} ha hb => Submodule.add_mem (fixDir F) ha hb
        zero_mem' := Submodule.zero_mem (fixDir F)
        smul_mem' := fun q {v} hv => by
          show q • v.1 ∈ fixDir F
          rw [← Rat.cast_smul_eq_qsmul ℝ q v.1]
          exact Submodule.smul_mem _ _ hv }
    have hUequiv : Uℚ ≃ₗ[ℚ] Uℚ_sub :=
      { toFun := fun v => ⟨⟨v.1, v.2.1⟩, v.2.2⟩
        invFun := fun v => ⟨v.1.1, v.1.2, v.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hUdim : Module.finrank ℚ Uℚ = fixDim F := by
      rw [hUequiv.finrank_eq]
      exact finrank_rational_fixDir hΓ hF.1
    have hUneBot : Uℚ ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hUdim; omega
    have hUneTop : Uℚ ≠ rationalSpace Γ := by
      intro htop
      rw [htop, (rationalSpace_finite_and_finrank hΓ).2] at hUdim
      omega
    -- By Q-irreducibility, some g ∈ pointGroup Γ does not preserve Uℚ
    have hnotInv : ¬ IsGInvariantQSubspace Γ Uℚ := fun hinv => by
      rcases hirr.2 Uℚ hinv with hbot | htop
      · exact hUneBot hbot
      · exact hUneTop htop
    have hex_g : ∃ g ∈ pointGroup Γ, ∃ v ∈ Uℚ, g v ∉ Uℚ := by
      by_contra hall
      push Not at hall
      exact hnotInv ⟨fun v hv => hv.1, hall⟩
    rcases hex_g with ⟨g, ⟨γ, hγΓ, rfl⟩, v, hvU, hgv_not⟩
    -- Note linearPart γ preserves rationalSpace Γ, so linearPart γ v ∉ fixDir F
    have hgv_rat : linearPart γ v ∈ rationalSpace Γ := by
      have h := (pointGroupQMap Γ ⟨linearPart γ, ⟨γ, hγΓ, rfl⟩⟩ ⟨v, hvU.1⟩).2
      exact h
    have hgv_not_fix : linearPart γ v ∉ fixDir F := fun h => hgv_not ⟨hgv_rat, h⟩
    -- Hence γ does not normalize F, and fixDir F ⊓ g(fixDir F) < fixDir F
    have hnotNorm : ¬ (∀ x : Γ, x ∈ F ↔ (⟨γ, hγΓ⟩ : Γ)⁻¹ * x * ⟨γ, hγΓ⟩ ∈ F) := by
      intro hnorm
      apply hgv_not_fix
      intro f hf
      have hconj : (⟨γ, hγΓ⟩ : Γ)⁻¹ * f * ⟨γ, hγΓ⟩ ∈ F := (hnorm f).mp hf
      have h1 : linearPart ((⟨γ, hγΓ⟩ : Γ)⁻¹ * f * ⟨γ, hγΓ⟩).1 v = v := hvU.2 _ hconj
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv] at h1
      have h2 := congrArg (linearPart γ) h1
      simpa using h2
    have hinf_lt : Module.finrank ℝ (↥(fixDir F ⊓ (fixDir F).map (linearPart γ).toLinearMap)) < fixDim F := by
      have hle : fixDir F ⊓ (fixDir F).map (linearPart γ).toLinearMap < fixDir F := by
        rw [lt_iff_le_and_ne]
        refine ⟨inf_le_left, fun heq => ?_⟩
        -- If inf = fixDir F, then fixDir F ≤ g(fixDir F), so by equal finrank g(fixDir F) = fixDir F
        have hsub : fixDir F ≤ (fixDir F).map (linearPart γ).toLinearMap := by
          have hr : fixDir F ⊓ (fixDir F).map (linearPart γ).toLinearMap ≤
              (fixDir F).map (linearPart γ).toLinearMap := inf_le_right
          rwa [heq] at hr
        have hdim_eq : Module.finrank ℝ (fixDir F) =
            Module.finrank ℝ ((fixDir F).map (linearPart γ).toLinearMap) :=
          (Submodule.equivMapOfInjective (linearPart γ).toLinearMap (linearPart γ).injective (fixDir F)).finrank_eq
        have hEq_map : fixDir F = (fixDir F).map (linearPart γ).toLinearMap :=
          Submodule.eq_of_le_of_finrank_eq hsub hdim_eq
        have hmem_map : linearPart γ v ∈ (fixDir F).map (linearPart γ).toLinearMap :=
          ⟨v, hvU.2, rfl⟩
        rw [← hEq_map] at hmem_map
        exact hgv_not_fix hmem_map
      exact Submodule.finrank_lt_finrank_of_lt hle
    have hp1 := hpart1 ⟨γ, hγΓ⟩ hnotNorm
    dsimp only at hp1
    omega
  -- Part (3)
  have hpart3 : (∃ g ∈ pointGroup Γ, fixDir F ⊓ (fixDir F).map g.toLinearMap = ⊥) →
      2 * fixDim F + 1 ≤ n := by
    rintro ⟨g, ⟨γ, hγΓ, rfl⟩, hbot⟩
    have hnotNorm : ¬ (∀ x : Γ, x ∈ F ↔ (⟨γ, hγΓ⟩ : Γ)⁻¹ * x * ⟨γ, hγΓ⟩ ∈ F) := by
      intro hnorm
      have hneBot : fixDir F ≠ ⊥ := by
        intro hb; rw [fixDim, hb, finrank_bot] at hd; omega
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hneBot with ⟨v, hv, hv0⟩
      have hgv : linearPart γ v ∈ fixDir F := fun f hf => by
        have hconj : (⟨γ, hγΓ⟩ : Γ)⁻¹ * f * ⟨γ, hγΓ⟩ ∈ F := (hnorm f).mp hf
        have h1 : linearPart ((⟨γ, hγΓ⟩ : Γ)⁻¹ * f * ⟨γ, hγΓ⟩).1 v = v := hv _ hconj
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv] at h1
        have h2 := congrArg (linearPart γ) h1
        simpa using h2
      have hmem : linearPart γ v ∈ fixDir F ⊓ (fixDir F).map (linearPart γ).toLinearMap :=
        ⟨hgv, ⟨v, hv, rfl⟩⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hv0 ((linearPart γ).injective (hmem.trans (map_zero _).symm))
    have hp1 := hpart1 ⟨γ, hγΓ⟩ hnotNorm
    rw [hbot, finrank_bot, zero_add] at hp1
    exact hp1
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### 4. Universal Endomorphism-Algebra Cliff (Theorem 2.10, C20) -/

/-- Schur's lemma on `commutantAlgebra Γ`: every nonzero `φ ∈ End_{ℚ[G]}(V_ℚ)` is bijective
with inverse in `commutantAlgebra Γ`. -/
theorem commutant_exists_inv {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hΓ : IsCocompactCryst Γ) (hirr : IsQIrreducible Γ)
    {φ : commutantAlgebra Γ} (hφ : φ ≠ 0) :
    Function.Injective φ.1 ∧ ∃ ψ : commutantAlgebra Γ, ψ * φ = 1 ∧ φ * ψ = 1 := by
  have : Module.Finite ℚ (rationalSpace Γ) := (rationalSpace_finite_and_finrank hΓ).1
  -- Kernel of φ.1 as a submodule of Euc n is G-invariant
  let K : Submodule ℚ (Euc n) := (LinearMap.ker φ.1).map (rationalSpace Γ).subtype
  have hKinv : IsGInvariantQSubspace Γ K := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨v, _, rfl⟩; exact v.2
    · rintro g hg _ ⟨v, hv, rfl⟩
      have hgv : g v.1 ∈ rationalSpace Γ := (pointGroupQMap Γ ⟨g, hg⟩ v).2
      refine ⟨⟨g v.1, hgv⟩, ?_, rfl⟩
      change φ.1 ⟨g v.1, hgv⟩ = 0
      apply Subtype.ext
      rw [φ.2 g hg v hgv]
      have hv0 : (φ.1 v : Euc n) = 0 := congrArg Subtype.val hv
      rw [hv0, map_zero]
      rfl
  have hKneTop : K ≠ rationalSpace Γ := by
    intro htop
    apply hφ
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    have hvK : v.1 ∈ K := by rw [htop]; exact v.2
    rcases hvK with ⟨w, hw, hwv⟩
    have hweq : w = v := Subtype.ext hwv
    subst hweq
    exact hw
  have hKbot : K = ⊥ := (hirr.2 K hKinv).resolve_right hKneTop
  have hinj : Function.Injective φ.1 := by
    rw [← LinearMap.ker_eq_bot]
    rw [eq_bot_iff]
    intro v hv
    have hvK : v.1 ∈ K := ⟨v, hv, rfl⟩
    rw [hKbot, Submodule.mem_bot] at hvK
    exact Subtype.ext hvK
  have hsurj : Function.Surjective φ.1 := LinearMap.injective_iff_surjective.mp hinj
  let e : rationalSpace Γ ≃ₗ[ℚ] rationalSpace Γ := LinearEquiv.ofBijective φ.1 ⟨hinj, hsurj⟩
  have hψmem : e.symm.toLinearMap ∈ commutantAlgebra Γ := by
    intro g hg v hv
    set w : rationalSpace Γ := e.symm v
    have hew : φ.1 w = v := e.apply_symm_apply v
    have hgw : g w.1 ∈ rationalSpace Γ := (pointGroupQMap Γ ⟨g, hg⟩ w).2
    have hφgw : φ.1 ⟨g w.1, hgw⟩ = ⟨g v.1, hv⟩ := by
      apply Subtype.ext
      rw [φ.2 g hg w hgw, hew]
    have hinv_eq : e.symm ⟨g v.1, hv⟩ = ⟨g w.1, hgw⟩ := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact hφgw.symm
    exact congrArg Subtype.val hinv_eq
  refine ⟨hinj, ⟨e.symm.toLinearMap, hψmem⟩, ?_, ?_⟩
  · apply Subtype.ext; apply LinearMap.ext; intro v
    exact e.symm_apply_apply v
  · apply Subtype.ext; apply LinearMap.ext; intro v
    exact e.apply_symm_apply v

/-- Every `D`-invariant `ℚ`-subspace `U ≤ rationalSpace Γ` has `ℚ`-dimension divisible by
`e = commutantDim Γ`, and any proper `D`-invariant subspace `W < U` satisfies
`finrank W + e ≤ finrank U`. -/
theorem commutant_dvd_finrank_and_step {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hΓ : IsCocompactCryst Γ) (hirr : IsQIrreducible Γ) :
    (∀ (W U : Submodule ℚ (rationalSpace Γ)),
      (∀ φ : commutantAlgebra Γ, ∀ v ∈ W, φ.1 v ∈ W) →
      (∀ φ : commutantAlgebra Γ, ∀ v ∈ U, φ.1 v ∈ U) →
      W < U → Module.finrank ℚ W + commutantDim Γ ≤ Module.finrank ℚ U) ∧
    (∀ U : Submodule ℚ (rationalSpace Γ),
      (∀ φ : commutantAlgebra Γ, ∀ v ∈ U, φ.1 v ∈ U) →
      commutantDim Γ ∣ Module.finrank ℚ U) := by
  have : Module.Finite ℚ (rationalSpace Γ) := (rationalSpace_finite_and_finrank hΓ).1
  have : Module.Finite ℚ (commutantAlgebra Γ) := inferInstance
  -- Helper: given W < U both D-invariant, pick v ∈ U \ W; then W ⊓ D·v = ⊥ and D·v ⊆ U has finrank e
  have hstep_sub : ∀ (W U : Submodule ℚ (rationalSpace Γ)),
      (∀ φ : commutantAlgebra Γ, ∀ v ∈ W, φ.1 v ∈ W) →
      (∀ φ : commutantAlgebra Γ, ∀ v ∈ U, φ.1 v ∈ U) →
      W < U →
      ∃ W' : Submodule ℚ (rationalSpace Γ),
        W ≤ W' ∧ W' ≤ U ∧
        (∀ φ : commutantAlgebra Γ, ∀ v ∈ W', φ.1 v ∈ W') ∧
        Module.finrank ℚ W' = Module.finrank ℚ W + commutantDim Γ := by
    intro W U hW hU hlt
    have hex : ∃ v ∈ U, v ∉ W := by
      by_contra hall; push Not at hall
      exact hlt.ne (le_antisymm hlt.le hall)
    rcases hex with ⟨v, hvU, hvW⟩
    have hv0 : v ≠ 0 := fun h0 => hvW (h0 ▸ Submodule.zero_mem W)
    let evalV : commutantAlgebra Γ →ₗ[ℚ] rationalSpace Γ :=
      { toFun := fun φ => φ.1 v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have heval_inj : Function.Injective evalV := fun φ₁ φ₂ heq => by
      by_contra hne
      have hdiff_ne : φ₁ - φ₂ ≠ 0 := sub_ne_zero.mpr hne
      have hinj := (commutant_exists_inv hΓ hirr hdiff_ne).1
      have h0 : (φ₁ - φ₂).1 v = 0 := by
        change φ₁.1 v - φ₂.1 v = 0
        exact sub_eq_zero.mpr heq
      exact hv0 (hinj (h0.trans (map_zero _).symm))
    let Dv : Submodule ℚ (rationalSpace Γ) := LinearMap.range evalV
    have hDv_le : Dv ≤ U := by
      rintro _ ⟨φ, rfl⟩; exact hU φ v hvU
    have hDv_dim : Module.finrank ℚ Dv = commutantDim Γ := by
      rw [commutantDim]
      exact LinearMap.finrank_range_of_inj heval_inj
    have hDv_inv : ∀ φ : commutantAlgebra Γ, ∀ w ∈ Dv, φ.1 w ∈ Dv := by
      rintro φ _ ⟨ψ, rfl⟩
      exact ⟨φ * ψ, rfl⟩
    have hdisj : W ⊓ Dv = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hxW, ⟨φ, rfl⟩⟩
      by_cases hφ0 : φ = 0
      · rw [hφ0]; exact Submodule.zero_mem _
      · rcases (commutant_exists_inv hΓ hirr hφ0).2 with ⟨ψ, hψφ, _⟩
        have hv_in_W : v ∈ W := by
          have h1 : ψ.1 (φ.1 v) ∈ W := hW ψ (φ.1 v) hxW
          have h2 : ψ.1 (φ.1 v) = v := by
            change (ψ * φ).1 v = v; rw [hψφ]; rfl
          rwa [h2] at h1
        exact (hvW hv_in_W).elim
    refine ⟨W ⊔ Dv, le_sup_left, sup_le hlt.le hDv_le, ?_, ?_⟩
    · intro φ x hx
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      rw [map_add]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (hW φ a ha))
        (Submodule.mem_sup_right (hDv_inv φ b hb))
    · have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W Dv
      rw [hdisj, finrank_bot, add_zero, hDv_dim] at hgrass
      exact hgrass
  have hstep : ∀ (W U : Submodule ℚ (rationalSpace Γ)),
      (∀ φ : commutantAlgebra Γ, ∀ v ∈ W, φ.1 v ∈ W) →
      (∀ φ : commutantAlgebra Γ, ∀ v ∈ U, φ.1 v ∈ U) →
      W < U → Module.finrank ℚ W + commutantDim Γ ≤ Module.finrank ℚ U := by
    intro W U hW hU hlt
    rcases hstep_sub W U hW hU hlt with ⟨W', _, hW'U, _, hW'dim⟩
    rw [← hW'dim]
    exact Submodule.finrank_mono hW'U
  have hdvd : ∀ U : Submodule ℚ (rationalSpace Γ),
      (∀ φ : commutantAlgebra Γ, ∀ v ∈ U, φ.1 v ∈ U) →
      commutantDim Γ ∣ Module.finrank ℚ U := by
    intro U hU
    suffices ∀ m : ℕ, ∀ W : Submodule ℚ (rationalSpace Γ),
        W ≤ U → (∀ φ : commutantAlgebra Γ, ∀ v ∈ W, φ.1 v ∈ W) →
        commutantDim Γ ∣ Module.finrank ℚ W →
        Module.finrank ℚ U - Module.finrank ℚ W ≤ m →
        commutantDim Γ ∣ Module.finrank ℚ U by
      exact this (Module.finrank ℚ U) ⊥ bot_le
        (fun _ v hv => by rw [(Submodule.mem_bot ℚ).mp hv, map_zero]; exact Submodule.zero_mem _)
        (by rw [finrank_bot]; exact dvd_zero _) (by simp)
    intro m
    induction m with
    | zero =>
      intro W hWU _ hWdvd hm
      have heq : Module.finrank ℚ W = Module.finrank ℚ U := by
        have hle := Submodule.finrank_mono hWU
        omega
      rwa [← heq]
    | succ m ih =>
      intro W hWU hW hWdvd hm
      by_cases heq : W = U
      · rwa [← heq]
      · have hlt : W < U := lt_of_le_of_ne hWU heq
        rcases hstep_sub W U hW hU hlt with ⟨W', _, hW'U, hW'inv, hW'dim⟩
        have he_pos : 1 ≤ commutantDim Γ := by
          have h1ne : (1 : commutantAlgebra Γ) ≠ 0 := by
            intro h10
            rcases Submodule.exists_mem_ne_zero_of_ne_bot hirr.1 with ⟨x, hx, hx0⟩
            have h := congrArg (fun φ : commutantAlgebra Γ => (φ.1 ⟨x, hx⟩ : Euc n)) h10
            exact hx0 h
          have : Nontrivial (commutantAlgebra Γ) := ⟨⟨1, 0, h1ne⟩⟩
          exact Module.finrank_pos (R := ℚ) (M := commutantAlgebra Γ)
        have hW'dvd : commutantDim Γ ∣ Module.finrank ℚ W' := by
          rw [hW'dim]; exact dvd_add hWdvd dvd_rfl
        have hm' : Module.finrank ℚ U - Module.finrank ℚ W' ≤ m := by
          have hle := Submodule.finrank_mono hW'U
          omega
        exact ih W' hW'U hW'inv hW'dvd hm'
  exact ⟨hstep, hdvd⟩

/-- If every element of `pointGroup Γ` has order dividing 2 (`g * g = 1`), then `Γ` cannot be
`ℚ`-irreducible in dimension `n ≥ 2`. -/
theorem not_isQIrreducible_of_sq_eq_one {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hΓ : IsCocompactCryst Γ) (hn : 2 ≤ n)
    (hsq : ∀ g ∈ pointGroup Γ, g * g = 1) :
    ¬ IsQIrreducible Γ := by
  intro hirr
  have hfinV := rationalSpace_finite_and_finrank hΓ
  -- Every g ∈ pointGroup Γ commutes with every other (since g^2 = 1 => group is abelian)
  have hcomm : ∀ g₁ ∈ pointGroup Γ, ∀ g₂ ∈ pointGroup Γ, g₁ * g₂ = g₂ * g₁ := by
    intro g₁ hg₁ g₂ hg₂
    have h1 := hsq g₁ hg₁
    have h2 := hsq g₂ hg₂
    have h12 := hsq (g₁ * g₂) ((pointGroup Γ).mul_mem hg₁ hg₂)
    calc g₁ * g₂ = g₁ * g₂ * 1 := (mul_one _).symm
      _ = g₁ * g₂ * (g₂ * g₂) := by rw [h2]
      _ = g₁ * (g₂ * g₂) * g₂ := by group
      _ = g₁ * g₂ := by rw [h2, mul_one]
      _ = (g₁ * g₂) * ((g₁ * g₂) * (g₁ * g₂)) := by rw [h12, mul_one]
      _ = g₂ * g₁ := by
          calc (g₁ * g₂) * ((g₁ * g₂) * (g₁ * g₂))
              = (g₁ * g₂ * (g₁ * g₂)) * (g₁ * g₂) := by group
            _ = g₁ * g₂ := by rw [h12, one_mul]
            _ = (g₂ * g₂) * (g₁ * g₂) * (g₁ * g₁) := by rw [h1, h2, one_mul, mul_one]
            _ = g₂ * (g₂ * g₁ * g₂ * g₁) * g₁ := by group
            _ = g₂ * ((g₂ * g₁) * (g₂ * g₁)) * g₁ := by group
            _ = g₂ * 1 * g₁ := by rw [hsq (g₂ * g₁) ((pointGroup Γ).mul_mem hg₂ hg₁)]
            _ = g₂ * g₁ := by rw [mul_one]
  -- Every g ∈ pointGroup Γ acts as ±1 on V_ℚ: if any g has a nontrivial eigenspace, it splits V_ℚ;
  -- hence every g ∈ G must act as a scalar (±1) on V_ℚ!
  have hscalar : ∀ g ∈ pointGroup Γ, (∀ v ∈ rationalSpace Γ, g v = v) ∨
      (∀ v ∈ rationalSpace Γ, g v = -v) := by
    intro g hg
    let Epos : Submodule ℚ (Euc n) :=
      { carrier := {v | v ∈ rationalSpace Γ ∧ g v = v}
        add_mem' := fun {a b} ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by rw [map_add, ha.2, hb.2]⟩
        zero_mem' := ⟨Submodule.zero_mem _, map_zero _⟩
        smul_mem' := fun q {v} hv => ⟨Submodule.smul_mem _ q hv.1, by
          rw [← Rat.cast_smul_eq_qsmul ℝ q v, map_smul, hv.2]⟩ }
    have hEinv : IsGInvariantQSubspace Γ Epos := by
      refine ⟨fun _ hv => hv.1, fun h hh v hv => ⟨(pointGroupQMap Γ ⟨h, hh⟩ ⟨v, hv.1⟩).2, ?_⟩⟩
      change (g * h) v = h v
      rw [hcomm g hg h hh]
      change h (g v) = h v
      rw [hv.2]
    rcases hirr.2 Epos hEinv with hbot | htop
    · right
      intro v hv
      -- v + g v ∈ Epos = ⊥
      have hgv : g v ∈ rationalSpace Γ := (pointGroupQMap Γ ⟨g, hg⟩ ⟨v, hv⟩).2
      have hsum_mem : v + g v ∈ Epos := ⟨Submodule.add_mem _ hv hgv, by
        rw [map_add]
        have hgg : g (g v) = v := by
          change (g * g) v = v; rw [hsq g hg]; rfl
        rw [hgg, add_comm]⟩
      rw [hbot, Submodule.mem_bot] at hsum_mem
      exact eq_neg_of_add_eq_zero_right hsum_mem
    · left
      intro v hv
      have : v ∈ Epos := by rw [htop]; exact hv
      exact this.2
  -- If every g ∈ G acts as ±1 on V_ℚ, then ANY 1-dimensional ℚ-line ℚ·v is G-invariant!
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hirr.1 with ⟨v, hv, hv0⟩
  let L1 : Submodule ℚ (Euc n) := Submodule.span ℚ ({v} : Set (Euc n))
  have hL1_inv : IsGInvariantQSubspace Γ L1 := by
    refine ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv), fun g hg w hw => ?_⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨q, rfl⟩
    rw [← Rat.cast_smul_eq_qsmul ℝ q v, map_smul]
    rcases hscalar g hg with hpos | hneg
    · rw [hpos v hv, Rat.cast_smul_eq_qsmul]
      exact Submodule.mem_span_singleton.mpr ⟨q, rfl⟩
    · rw [hneg v hv, smul_neg, Rat.cast_smul_eq_qsmul, ← neg_smul]
      exact Submodule.mem_span_singleton.mpr ⟨-q, rfl⟩
  have hL1_ne_bot : L1 ≠ ⊥ := by
    intro hbot
    have : v ∈ L1 := Submodule.subset_span (Set.mem_singleton v)
    rw [hbot, Submodule.mem_bot] at this
    exact hv0 this
  have hL1_eq : L1 = rationalSpace Γ := (hirr.2 L1 hL1_inv).resolve_left hL1_ne_bot
  have hdim1 : Module.finrank ℚ L1 = 1 := finrank_span_singleton hv0
  rw [hL1_eq, hfinV.2] at hdim1
  omega

/-- **C20 (Theorem 2.10 — Universal Endomorphism-Algebra Cliff, parametrized on `N(Γ) ≤ 2^n`):**
for a `ℚ`-irreducible cocompact crystallographic group with `e = commutantDim Γ`,
`1 ≤ e`, `e ∣ n`, every maximal finite subgroup of non-torsion-free `Γ` satisfies `e ∣ d_F`
and `d_F = 0 ∨ d_F + 2 * e ≤ n`, and whenever `n ≤ 2 * e`, either `Γ` is torsion-free
(`M = 1, W = 2^n`) or `M_+ = 0, W = M = N ≤ 2^n` (strictly `< 2^n` for `n ≥ 2` under
`LebedevaBoxRigidityProp`). -/
theorem thm_2_10_endo_cliff_of {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ) (hirr : IsQIrreducible Γ)
    (hNle : N Γ ≤ 2 ^ n) :
    let e := commutantDim Γ
    1 ≤ e ∧ e ∣ n ∧
    (¬ IsTorsionFree Γ → ∀ F : Subgroup Γ, IsMaximalFinite Γ F →
      e ∣ fixDim F ∧ (fixDim F = 0 ∨ fixDim F + 2 * e ≤ n)) ∧
    (n ≤ 2 * e →
      (IsTorsionFree Γ ∧ Finite (MaxFiniteClasses Γ) ∧ M Γ = 1 ∧ W Γ = 2 ^ n) ∨
      (Finite (MaxFiniteClasses Γ) ∧ Mpos Γ = 0 ∧ W Γ = M Γ ∧ M Γ = N Γ ∧ N Γ ≤ 2 ^ n ∧
        (2 ≤ n → LebedevaBoxRigidityProp n Γ → N Γ + 1 ≤ 2 ^ n))) := by
  intro e
  have hfinV := rationalSpace_finite_and_finrank hΓ
  have : Module.Finite ℚ (rationalSpace Γ) := hfinV.1
  have : Module.Finite ℚ (commutantAlgebra Γ) := inferInstance
  have hstep_dvd := commutant_dvd_finrank_and_step hΓ hirr
  have he_pos : 1 ≤ e := by
    have h1ne : (1 : commutantAlgebra Γ) ≠ 0 := by
      intro h10
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hirr.1 with ⟨x, hx, hx0⟩
      have h := congrArg (fun φ : commutantAlgebra Γ => (φ.1 ⟨x, hx⟩ : Euc n)) h10
      exact hx0 h
    have : Nontrivial (commutantAlgebra Γ) := ⟨⟨1, 0, h1ne⟩⟩
    exact Module.finrank_pos (R := ℚ) (M := commutantAlgebra Γ)
  have he_dvd_n : e ∣ n := by
    have htop := hstep_dvd.2 ⊤ (fun _ _ _ => Submodule.mem_top)
    rw [finrank_top, hfinV.2] at htop
    exact htop
  have hnotTF_bound : ¬ IsTorsionFree Γ → ∀ F : Subgroup Γ, IsMaximalFinite Γ F →
      e ∣ fixDim F ∧ (fixDim F = 0 ∨ fixDim F + 2 * e ≤ n) := by
    intro hNotTF F hF
    let Uℚ_sub : Submodule ℚ (rationalSpace Γ) :=
      { carrier := {v : rationalSpace Γ | v.1 ∈ fixDir F}
        add_mem' := fun {a b} ha hb => Submodule.add_mem (fixDir F) ha hb
        zero_mem' := Submodule.zero_mem (fixDir F)
        smul_mem' := fun q {v} hv => by
          show q • v.1 ∈ fixDir F
          rw [← Rat.cast_smul_eq_qsmul ℝ q v.1]
          exact Submodule.smul_mem _ _ hv }
    have hU_Dinv : ∀ φ : commutantAlgebra Γ, ∀ v ∈ Uℚ_sub, φ.1 v ∈ Uℚ_sub := by
      intro φ v hv f hf
      have hfG : linearPart f.1 ∈ pointGroup Γ := ⟨f.1, f.2, rfl⟩
      have hfv : linearPart f.1 v.1 ∈ rationalSpace Γ := (pointGroupQMap Γ ⟨linearPart f.1, hfG⟩ v).2
      have hcomm_eq := φ.2 (linearPart f.1) hfG v hfv
      have hv_fix : (⟨linearPart f.1 v.1, hfv⟩ : rationalSpace Γ) = v := Subtype.ext (hv f hf)
      rw [hv_fix] at hcomm_eq
      exact hcomm_eq.symm
    have hUdim : Module.finrank ℚ Uℚ_sub = fixDim F := finrank_rational_fixDir hΓ hF.1
    have he_dvd_d : e ∣ fixDim F := by
      rw [← hUdim]
      exact hstep_dvd.2 Uℚ_sub hU_Dinv
    refine ⟨he_dvd_d, ?_⟩
    by_cases hd0 : fixDim F = 0
    · exact Or.inl hd0
    · right
      have hd1 : 1 ≤ fixDim F := Nat.pos_of_ne_zero hd0
      have hobs := (lem_2_9_dim_obs_proved Γ hΓ F hF hd1).2.1 hirr hNotTF
      -- We know e ∣ fixDim F, e ∣ n, and fixDim F + 2 ≤ n; rule out fixDim F + e = n!
      rcases he_dvd_d with ⟨r, hr⟩
      rcases he_dvd_n with ⟨k, hk⟩
      have hr_lt_k : r < k := by nlinarith
      by_cases hrk : r + 1 = k
      · exfalso
        -- Then fixDim F = n - e ≥ 1, so Uℚ_sub is a proper nonzero rational subspace
        let Uℚ : Submodule ℚ (Euc n) := Uℚ_sub.map (rationalSpace Γ).subtype
        have hUℚ_dim : Module.finrank ℚ Uℚ = fixDim F := by
          rw [← (Submodule.equivMapOfInjective (rationalSpace Γ).subtype Subtype.val_injective Uℚ_sub).finrank_eq, hUdim]
        have hUneBot : Uℚ ≠ ⊥ := by intro hb; rw [hb, finrank_bot] at hUℚ_dim; omega
        have hUneTop : Uℚ ≠ rationalSpace Γ := by intro ht; rw [ht, hfinV.2] at hUℚ_dim; omega
        have hnotInv : ¬ IsGInvariantQSubspace Γ Uℚ := fun hi =>
          (hirr.2 Uℚ hi).elim hUneBot hUneTop
        have hex_g : ∃ g ∈ pointGroup Γ, ∃ v ∈ Uℚ, g v ∉ Uℚ := by
          by_contra hall; push Not at hall
          exact hnotInv ⟨by rintro _ ⟨w, _, rfl⟩; exact w.2, hall⟩
        rcases hex_g with ⟨g, ⟨γ, hγΓ, rfl⟩, x, ⟨v, hvU, rfl⟩, hgx_not⟩
        -- g(Uℚ_sub) is a D-invariant subspace of rationalSpace Γ not equal to Uℚ_sub!
        let gQ : Module.End ℚ (rationalSpace Γ) := pointGroupQMap Γ ⟨linearPart γ, ⟨γ, hγΓ, rfl⟩⟩
        let gU : Submodule ℚ (rationalSpace Γ) := Uℚ_sub.map gQ
        have hgU_Dinv : ∀ φ : commutantAlgebra Γ, ∀ w ∈ gU, φ.1 w ∈ gU := by
          rintro φ _ ⟨u, hu, rfl⟩
          refine ⟨φ.1 u, hU_Dinv φ u hu, ?_⟩
          apply Subtype.ext
          exact (φ.2 (linearPart γ) ⟨γ, hγΓ, rfl⟩ u (gQ u).2).symm
        have hsup_Dinv : ∀ φ : commutantAlgebra Γ, ∀ w ∈ Uℚ_sub ⊔ gU, φ.1 w ∈ Uℚ_sub ⊔ gU := by
          intro φ w hw
          rcases Submodule.mem_sup.mp hw with ⟨a, ha, b, hb, rfl⟩
          rw [map_add]
          exact Submodule.add_mem _ (Submodule.mem_sup_left (hU_Dinv φ a ha))
            (Submodule.mem_sup_right (hgU_Dinv φ b hb))
        have hU_lt_sup : Uℚ_sub < Uℚ_sub ⊔ gU := by
          rw [lt_iff_le_and_ne]
          refine ⟨le_sup_left, fun heq => ?_⟩
          have hmem : gQ v ∈ Uℚ_sub := by
            rw [heq]; exact Submodule.mem_sup_right ⟨v, hvU, rfl⟩
          exact hgx_not ⟨gQ v, hmem, rfl⟩
        have hsup_ge := hstep_dvd.1 Uℚ_sub (Uℚ_sub ⊔ gU) hU_Dinv hsup_Dinv hU_lt_sup
        have hsup_eq_top : Uℚ_sub ⊔ gU = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          have hle : Module.finrank ℚ (↥(Uℚ_sub ⊔ gU)) ≤ n := by
            have h1 := Submodule.finrank_le (Uℚ_sub ⊔ gU)
            rwa [hfinV.2] at h1
          rw [hfinV.2]
          nlinarith
        -- Hence fixDir F ⊔ g(fixDir F) = ⊤ (spans all of Euc n because it contains transLattice Γ!)
        have hR_top : fixDir F ⊔ (fixDir F).map (linearPart γ).toLinearMap = ⊤ := by
          rw [eq_top_iff, ← hΓ.2.1, Submodule.span_le]
          intro w hw
          have hwV : w ∈ rationalSpace Γ := Submodule.subset_span hw
          have hwSup : (⟨w, hwV⟩ : rationalSpace Γ) ∈ Uℚ_sub ⊔ gU := by
            rw [hsup_eq_top]; exact Submodule.mem_top
          rcases Submodule.mem_sup.mp hwSup with ⟨a, ha, b, ⟨u, hu, rfl⟩, hab⟩
          have hweq : w = a.1 + linearPart γ u.1 := (congrArg Subtype.val hab).symm
          rw [hweq]
          exact Submodule.add_mem _ (Submodule.mem_sup_left ha)
            (Submodule.mem_sup_right ⟨u.1, hu, rfl⟩)
        -- γ cannot normalize F (since gQ v ∉ Uℚ_sub)
        have hnotNorm : ¬ (∀ z : Γ, z ∈ F ↔ (⟨γ, hγΓ⟩ : Γ)⁻¹ * z * ⟨γ, hγΓ⟩ ∈ F) := by
          intro hnorm
          apply hgx_not
          refine ⟨gQ v, ?_, rfl⟩
          intro f hf
          have hconj : (⟨γ, hγΓ⟩ : Γ)⁻¹ * f * ⟨γ, hγΓ⟩ ∈ F := (hnorm f).mp hf
          have h1 : linearPart ((⟨γ, hγΓ⟩ : Γ)⁻¹ * f * ⟨γ, hγΓ⟩).1 v.1 = v.1 := hvU _ hconj
          rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv] at h1
          have h2 := congrArg (linearPart γ) h1
          simpa [gQ, pointGroupQMap] using h2
        have hobs1 := (lem_2_9_dim_obs_proved Γ hΓ F hF hd1).1 ⟨γ, hγΓ⟩ hnotNorm
        dsimp only at hobs1
        have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (fixDir F)
          ((fixDir F).map (linearPart γ).toLinearMap)
        rw [hR_top, finrank_top, finrank_euclideanSpace_fin,
          ← (Submodule.equivMapOfInjective (linearPart γ).toLinearMap (linearPart γ).injective (fixDir F)).finrank_eq] at hgrass
        change n + _ = fixDim F + fixDim F at hgrass
        omega
      · have : r + 2 ≤ k := by omega
        nlinarith
  have hhalf : n ≤ 2 * e →
      (IsTorsionFree Γ ∧ Finite (MaxFiniteClasses Γ) ∧ M Γ = 1 ∧ W Γ = 2 ^ n) ∨
      (Finite (MaxFiniteClasses Γ) ∧ Mpos Γ = 0 ∧ W Γ = M Γ ∧ M Γ = N Γ ∧ N Γ ≤ 2 ^ n ∧
        (2 ≤ n → LebedevaBoxRigidityProp n Γ → N Γ + 1 ≤ 2 ^ n)) := by
    intro h2e
    have hfin : Finite (MaxFiniteClasses Γ) := finite_maxFiniteClasses_of_cocompact hΓ
    let _ : Fintype (MaxFiniteClasses Γ) := Fintype.ofFinite _
    by_cases hTF : IsTorsionFree Γ
    · left
      -- Unique maximal finite subgroup is ⊥, with fixDim ⊥ = n
      have hbot_max : IsMaximalFinite Γ (⊥ : Subgroup Γ) := by
        refine ⟨Set.finite_singleton _, fun H hH _ => ?_⟩
        rw [eq_bot_iff]
        intro γ hγH
        have : Finite H := hH.to_subtype
        have hord : IsOfFinOrder (⟨γ, hγH⟩ : H) := isOfFinOrder_of_finite _
        have hordΓ : IsOfFinOrder γ := by
          rcases isOfFinOrder_iff_pow_eq_one.mp hord with ⟨k, hk, hpow⟩
          exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, congrArg Subtype.val hpow⟩
        exact Subgroup.mem_bot.mpr (hTF γ hordΓ)
      have huniq : ∀ c : MaxFiniteClasses Γ, c = Quotient.mk (conjSetoid Γ) ⟨⊥, hbot_max⟩ := by
        intro c
        induction c using Quotient.inductionOn' with
        | h F =>
          apply Quotient.sound
          have hFeq : F.1 = ⊥ := by
            rw [eq_bot_iff]
            intro γ hγF
            have : Finite F.1 := F.2.1.to_subtype
            rcases isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨γ, hγF⟩ : F.1)) with ⟨k, hk, hpow⟩
            exact Subgroup.mem_bot.mpr (hTF γ (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, congrArg Subtype.val hpow⟩))
          change IsConjSubgroup F.1 ⊥
          rw [hFeq]
          exact isConjSubgroup_refl ⊥
      have hbot_dim : fixDim (⊥ : Subgroup Γ) = n := by
        have htop : fixDir (⊥ : Subgroup Γ) = ⊤ := by
          rw [eq_top_iff]
          intro v _ g hg
          rw [Subgroup.mem_bot.mp hg, Subgroup.coe_one, map_one]
          rfl
        rw [fixDim, htop, finrank_top, finrank_euclideanSpace_fin]
      have hM1 : M Γ = 1 := by
        rw [M, Nat.card_eq_fintype_card]
        have : Unique (MaxFiniteClasses Γ) :=
          ⟨⟨Quotient.mk (conjSetoid Γ) ⟨⊥, hbot_max⟩⟩, huniq⟩
        exact Fintype.card_unique
      have hW2n : W Γ = 2 ^ n := by
        rw [W, finsum_eq_sum_of_fintype]
        have : Unique (MaxFiniteClasses Γ) :=
          ⟨⟨Quotient.mk (conjSetoid Γ) ⟨⊥, hbot_max⟩⟩, huniq⟩
        rw [Fintype.sum_unique]
        have hdef : (default : MaxFiniteClasses Γ) = Quotient.mk (conjSetoid Γ) ⟨⊥, hbot_max⟩ :=
          huniq default
        rw [hdef]
        exact congrArg (2 ^ ·) hbot_dim
      exact ⟨hTF, hfin, hM1, hW2n⟩
    · right
      have hall0 : ∀ c : MaxFiniteClasses Γ, classDim c = 0 := by
        intro c
        induction c using Quotient.inductionOn' with
        | h F =>
          change fixDim F.1 = 0
          have hbd := (hnotTF_bound hTF F.1 F.2).2
          rcases hbd with h0 | hle
          · exact h0
          · omega
      have hMpos0 : Mpos Γ = 0 := by
        rw [Mpos, Nat.card_eq_fintype_card]
        have : IsEmpty {c : MaxFiniteClasses Γ // 0 < classDim c} :=
          ⟨fun c => by have := hall0 c.1; omega⟩
        exact Fintype.card_eq_zero
      have hMN : M Γ = N Γ := by
        rw [M, N, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact (Fintype.card_congr (Equiv.subtypeUnivEquiv hall0)).symm
      have hWM : W Γ = M Γ := by
        rw [W, M, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
        simp [hall0]
      refine ⟨hfin, hMpos0, hWM, hMN, hNle, fun hn2 hLeb => ?_⟩
      rcases lt_or_eq_of_le hNle with hlt | heq
      · omega
      · exfalso
        exact not_isQIrreducible_of_sq_eq_one hΓ hn2 (hLeb hΓ heq) hirr
  exact ⟨he_pos, he_dvd_n, hnotTF_bound, hhalf⟩

end LebedevaOrbifolds.Proofs
