module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Basic
public import LebedevaOrbifolds.Defs.ExternalHyps
public import LebedevaOrbifolds.Proofs.Basics
public import LebedevaOrbifolds.Proofs.LaneBHelpers
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

@[expose] public section

/-!
# Cocompact Reduction (Theorem 2.1 / C04, Theorem 1.1 / C05, Theorem 1.4 / C25)

This module proves:
- `maxFiniteClassesEquivOfSurj`: reusable quotient bijection on `MaxFiniteClasses`
  under any surjective homomorphism with finite kernel.
- `C04`: `thm_2_1_cocompact_proved` (and `thm_2_1_cocompact_core`)
- `C05`: `thm_1_1_cocompact_n_le_5_proved`
- `C25`: `thm_1_4_lowdim_n_le_4_proved`
-/

namespace LebedevaOrbifolds.Proofs

open LebedevaOrbifolds

/-! ### 0. Self-Contained Orthogonal Projection Helpers (Zero Deprecated API) -/

lemma sub_orthProj_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) (x : E) :
    x - (U.orthogonalProjectionOnto x : E) ∈ Uᗮ := by
  have h := U.starProjection_add_starProjection_orthogonal x
  have heq : x - (U.orthogonalProjectionOnto x : E) = (Uᗮ.orthogonalProjectionOnto x : E) :=
    (eq_sub_of_add_eq' h).symm
  rw [heq]
  exact (Uᗮ.orthogonalProjectionOnto x).2

lemma orthProj_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) (u : U) :
    U.orthogonalProjectionOnto u.1 = u := by
  apply Subtype.ext
  have h1 : u.1 - (U.orthogonalProjectionOnto u.1 : E) ∈ U :=
    U.sub_mem u.2 (U.orthogonalProjectionOnto u.1).2
  have h2 : u.1 - (U.orthogonalProjectionOnto u.1 : E) ∈ Uᗮ := sub_orthProj_mem U u.1
  have hbot : u.1 - (U.orthogonalProjectionOnto u.1 : E) ∈ U ⊓ Uᗮ := ⟨h1, h2⟩
  rw [Submodule.inf_orthogonal_eq_bot] at hbot
  exact (sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp hbot)).symm

lemma orthProj_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) (x : E) :
    U.orthogonalProjectionOnto x = 0 ↔ x ∈ Uᗮ := by
  constructor
  · intro h
    have h1 := sub_orthProj_mem U x
    rw [h] at h1
    simpa using h1
  · intro hx
    apply Subtype.ext
    have h1 : (U.orthogonalProjectionOnto x : E) ∈ U := (U.orthogonalProjectionOnto x).2
    have h2 : (U.orthogonalProjectionOnto x : E) ∈ Uᗮ := by
      have hsub : x - (U.orthogonalProjectionOnto x : E) ∈ Uᗮ := sub_orthProj_mem U x
      have heq : (U.orthogonalProjectionOnto x : E) = x - (x - (U.orthogonalProjectionOnto x : E)) := by abel
      rw [heq]; exact Uᗮ.sub_mem hx hsub
    have hbot : (U.orthogonalProjectionOnto x : E) ∈ U ⊓ Uᗮ := ⟨h1, h2⟩
    rw [Submodule.inf_orthogonal_eq_bot] at hbot
    exact (Submodule.mem_bot ℝ).mp hbot

noncomputable def submoduleIsoEuc {n k : ℕ} (V : Submodule ℝ (Euc n))
    (hk : Module.finrank ℝ V = k) : V ≃ₗᵢ[ℝ] Euc k := by
  subst hk
  exact (stdOrthonormalBasis ℝ V).repr

/-! ### 1. Quotient Bijection on `MaxFiniteClasses` under Finite-Kernel Surjection -/

lemma finite_comap_of_finite_ker {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (hker : (φ.ker : Set G).Finite)
    {S : Subgroup H} (hS : (S : Set H).Finite) :
    ((S.comap φ : Subgroup G) : Set G).Finite := by
  have h1 : ((S.comap φ : Subgroup G) : Set G) = ⋃ y ∈ (S : Set H), {x : G | φ x = y} := by
    ext x; simp
  rw [h1]
  refine hS.biUnion fun y _ => ?_
  by_cases hne : {x : G | φ x = y}.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    have hfib : {x : G | φ x = y} = (fun k : G => x₀ * k) '' (φ.ker : Set G) := by
      ext x
      constructor
      · intro hx
        refine ⟨x₀⁻¹ * x, ?_, by group⟩
        show φ (x₀⁻¹ * x) = 1
        rw [map_mul, map_inv, hx₀, hx, inv_mul_cancel]
      · rintro ⟨k, hk, rfl⟩
        show φ (x₀ * k) = y
        rw [map_mul, hx₀, hk, mul_one]
    rw [hfib]
    exact hker.image _
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

lemma maxFinite_map_of_finite_ker {n k : ℕ}
    {Γ : Subgroup (EucIsom n)} {Γbar : Subgroup (EucIsom k)}
    (φ : Γ →* Γbar) (hsurj : Function.Surjective φ)
    (hker : (φ.ker : Set Γ).Finite)
    {F : Subgroup Γ} (hF : IsMaximalFinite Γ F) :
    IsMaximalFinite Γbar (F.map φ) ∧ (F.map φ).comap φ = F := by
  have hcomap_fin : (((F.map φ).comap φ : Subgroup Γ) : Set Γ).Finite :=
    finite_comap_of_finite_ker φ hker (hF.1.image φ)
  have hle_comap : F ≤ (F.map φ).comap φ := fun x hx => ⟨x, hx, rfl⟩
  have hcomap_eq : (F.map φ).comap φ = F := hF.2 _ hcomap_fin hle_comap
  refine ⟨⟨hF.1.image φ, fun H hH hFH => ?_⟩, hcomap_eq⟩
  have hH_comap_fin : ((H.comap φ : Subgroup Γ) : Set Γ).Finite :=
    finite_comap_of_finite_ker φ hker hH
  have hF_le_Hc : F ≤ H.comap φ := fun x hx => hFH ⟨x, hx, rfl⟩
  have hHc_eq : H.comap φ = F := hF.2 _ hH_comap_fin hF_le_Hc
  apply le_antisymm _ hFH
  intro y hy
  rcases hsurj y with ⟨x, rfl⟩
  have hx : x ∈ H.comap φ := hy
  rw [hHc_eq] at hx
  exact ⟨x, hx, rfl⟩

lemma maxFinite_comap_of_finite_ker {n k : ℕ}
    {Γ : Subgroup (EucIsom n)} {Γbar : Subgroup (EucIsom k)}
    (φ : Γ →* Γbar) (hsurj : Function.Surjective φ)
    (hker : (φ.ker : Set Γ).Finite)
    {H : Subgroup Γbar} (hH : IsMaximalFinite Γbar H) :
    IsMaximalFinite Γ (H.comap φ) ∧ (H.comap φ).map φ = H := by
  have hmap_eq : (H.comap φ).map φ = H := Subgroup.map_comap_eq_self_of_surjective hsurj H
  refine ⟨⟨finite_comap_of_finite_ker φ hker hH.1, fun K hK hHK => ?_⟩, hmap_eq⟩
  have hKm_fin : ((K.map φ : Subgroup Γbar) : Set Γbar).Finite := hK.image φ
  have hH_le_Km : H ≤ K.map φ := by
    rw [← hmap_eq]
    exact Subgroup.map_mono hHK
  have hKm_eq : K.map φ = H := hH.2 _ hKm_fin hH_le_Km
  apply le_antisymm _ hHK
  intro x hx
  show φ x ∈ H
  rw [← hKm_eq]
  exact ⟨x, hx, rfl⟩

noncomputable def maxFiniteClassesEquivOfSurj {n k : ℕ}
    {Γ : Subgroup (EucIsom n)} {Γbar : Subgroup (EucIsom k)}
    (φ : Γ →* Γbar) (hsurj : Function.Surjective φ)
    (hker : (φ.ker : Set Γ).Finite) :
    MaxFiniteClasses Γ ≃ MaxFiniteClasses Γbar where
  toFun := Quotient.lift
    (fun F => Quotient.mk (conjSetoid Γbar)
      ⟨F.1.map φ, (maxFinite_map_of_finite_ker φ hsurj hker F.2).1⟩)
    (fun F₁ F₂ hconj => by
      apply Quotient.sound
      rcases hconj with ⟨γ, hγ⟩
      refine ⟨φ γ, fun y => ?_⟩
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨γ⁻¹ * x * γ, (hγ x).mp hx, ?_⟩
        simp [map_mul, map_inv]
      · rintro ⟨x, hx, hxy⟩
        have h' : y = φ (γ * x * γ⁻¹) := by
          have := congrArg (fun z => φ γ * z * (φ γ)⁻¹) hxy
          simpa [map_mul, map_inv, mul_assoc] using this.symm
        rw [h']
        exact ⟨γ * x * γ⁻¹, (hγ (γ * x * γ⁻¹)).mpr (by simpa [mul_assoc] using hx), rfl⟩)
  invFun := Quotient.lift
    (fun H => Quotient.mk (conjSetoid Γ)
      ⟨H.1.comap φ, (maxFinite_comap_of_finite_ker φ hsurj hker H.2).1⟩)
    (fun H₁ H₂ hconj => by
      apply Quotient.sound
      rcases hconj with ⟨γb, hγb⟩
      rcases hsurj γb with ⟨γ, rfl⟩
      refine ⟨γ, fun x => ?_⟩
      show φ x ∈ H₂.1 ↔ φ (γ⁻¹ * x * γ) ∈ H₁.1
      rw [map_mul, map_mul, map_inv]
      exact hγb (φ x))
  left_inv c := by
    induction c using Quotient.inductionOn' with
    | h F =>
      apply Quotient.sound
      show IsConjSubgroup ((F.1.map φ).comap φ) F.1
      rw [(maxFinite_map_of_finite_ker φ hsurj hker F.2).2]
      exact isConjSubgroup_refl F.1
  right_inv c := by
    induction c using Quotient.inductionOn' with
    | h H =>
      apply Quotient.sound
      show IsConjSubgroup ((H.1.comap φ).map φ) H.1
      rw [(maxFinite_comap_of_finite_ker φ hsurj hker H.2).2]
      exact isConjSubgroup_refl H.1

/-! ### 2. Common Fixed Point of an Abelian Family of Affine Isometries -/

private lemma isom_lin_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E ≃ᵢ E) (x : E) :
    (a * b).toRealLinearIsometryEquiv x =
      a.toRealLinearIsometryEquiv (b.toRealLinearIsometryEquiv x) := by
  simp only [IsometryEquiv.toRealLinearIsometryEquiv_apply, IsometryEquiv.mul_apply]
  have ha : ∀ y : E, a y = a.toRealLinearIsometryEquiv y + a 0 := fun y => by
    simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  rw [ha (b x), ha (b 0), ha (b x - b 0)]
  simp [map_sub]

private lemma isom_lin_inv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E ≃ᵢ E) : f⁻¹.toRealLinearIsometryEquiv = f.toRealLinearIsometryEquiv.symm := by
  apply LinearIsometryEquiv.ext; intro x
  have h1 : (f * f⁻¹).toRealLinearIsometryEquiv x = x := by
    simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  rw [isom_lin_mul] at h1
  exact f.toRealLinearIsometryEquiv.injective (by simpa using h1)

private lemma exists_fixed_point_abelian_aux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ (m : ℕ) (W : Submodule ℝ E), Module.finrank ℝ W ≤ m →
      ∀ (G : Subgroup (W ≃ᵢ W)),
        (∀ a ∈ G, ∀ b ∈ G, a * b = b * a) →
        (∀ v : W, (∀ a ∈ G, a.toRealLinearIsometryEquiv v = v) → v = 0) →
        ∃ q : W, ∀ a ∈ G, a q = q := by
  intro m
  induction m with
  | zero =>
    intro W hW G _ _
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hW)
    refine ⟨0, fun a _ => Subtype.ext ?_⟩
    have : (a 0).1 ∈ (⊥ : Submodule ℝ E) := hbot ▸ (a 0).2
    exact (Submodule.mem_bot ℝ).mp this
  | succ m ih =>
    intro W hW G hGab hGnoFix
    by_cases hW0 : Module.finrank ℝ W = 0
    · exact ih W (by omega) G hGab hGnoFix
    · have hWne : W ≠ ⊥ := fun h => hW0 (by rw [h, finrank_bot])
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hWne with ⟨x0, hx0, hx0ne⟩
      let w₀ : W := ⟨x0, hx0⟩
      have hw₀ : w₀ ≠ 0 := fun h => hx0ne (congrArg Subtype.val h)
      have hex_f0 : ∃ f₀ ∈ G, f₀.toRealLinearIsometryEquiv w₀ ≠ w₀ := by
        by_contra hall; push Not at hall; exact hw₀ (hGnoFix w₀ hall)
      rcases hex_f0 with ⟨f₀, hf₀G, hf₀ne⟩
      let A₀ : W ≃ₗᵢ[ℝ] W := f₀.toRealLinearIsometryEquiv
      let U : Submodule ℝ W := LinearMap.ker (A₀.toLinearMap - LinearMap.id)
      let Uperp : Submodule ℝ W := Uᗮ
      have hlin_comm : ∀ f ∈ G, ∀ v : W,
          f.toRealLinearIsometryEquiv (A₀ v) = A₀ (f.toRealLinearIsometryEquiv v) := by
        intro f hf v
        have hmul : (f * f₀).toRealLinearIsometryEquiv v = (f₀ * f).toRealLinearIsometryEquiv v := by
          rw [hGab f hf f₀ hf₀G]
        rw [isom_lin_mul, isom_lin_mul] at hmul
        exact hmul
      have hpresU : ∀ f ∈ G, ∀ v ∈ U, f.toRealLinearIsometryEquiv v ∈ U := by
        intro f hf v hv
        have hv' : A₀ v = v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
        change A₀ (f.toRealLinearIsometryEquiv v) = f.toRealLinearIsometryEquiv v
        rw [← hlin_comm f hf v, hv']
      have hpresUperp : ∀ f ∈ G, ∀ v ∈ Uperp, f.toRealLinearIsometryEquiv v ∈ Uperp := by
        intro f hf v hv u hu
        have hu' : f.toRealLinearIsometryEquiv.symm u ∈ U := by
          rw [← isom_lin_inv f]; exact hpresU f⁻¹ (G.inv_mem hf) u hu
        calc @inner ℝ W _ u (f.toRealLinearIsometryEquiv v)
            = @inner ℝ W _ (f.toRealLinearIsometryEquiv (f.toRealLinearIsometryEquiv.symm u))
                (f.toRealLinearIsometryEquiv v) := by simp
          _ = @inner ℝ W _ (f.toRealLinearIsometryEquiv.symm u) v :=
                f.toRealLinearIsometryEquiv.inner_map_map _ _
          _ = 0 := hv _ hu'
      let L0 : Uperp →ₗ[ℝ] Uperp :=
        { toFun := fun x => ⟨A₀ x.1 - x.1, Uperp.sub_mem (hpresUperp f₀ hf₀G x.1 x.2) x.2⟩
          map_add' := fun x y => by ext; simp [map_add]; abel
          map_smul' := fun c x => by ext; simp [map_smul, smul_sub] }
      have hL0_inj : Function.Injective L0 := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        have hxU : x.1 ∈ U := LinearMap.mem_ker.mpr (congrArg Subtype.val hx)
        have hbot : x.1 ∈ U ⊓ Uperp := ⟨hxU, x.2⟩
        rw [Submodule.inf_orthogonal_eq_bot] at hbot
        exact Subtype.ext ((Submodule.mem_bot ℝ).mp hbot)
      have hL0_surj : Function.Surjective L0 := LinearMap.injective_iff_surjective.mp hL0_inj
      let pUperp : W →ₗ[ℝ] Uperp := Uperp.orthogonalProjectionOnto.toLinearMap
      rcases hL0_surj (-(pUperp (f₀ 0))) with ⟨u, hu⟩
      have hu_eq : A₀ u.1 - u.1 = -(pUperp (f₀ 0)).1 := congrArg Subtype.val hu
      have hpU_inv : ∀ f ∈ G, ∀ x : W, pUperp (f x) = pUperp (f (pUperp x).1) := by
        intro f hf x
        have hdiff : x - (pUperp x).1 ∈ U := by
          have : x - (pUperp x).1 ∈ Uperpᗮ := sub_orthProj_mem Uperp x
          rwa [Submodule.orthogonal_orthogonal] at this
        have hfx : f x - f (pUperp x).1 = f.toRealLinearIsometryEquiv (x - (pUperp x).1) := by
          have h1 : f x = f.toRealLinearIsometryEquiv x + f 0 := by simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
          have h2 : f (pUperp x).1 = f.toRealLinearIsometryEquiv (pUperp x).1 + f 0 := by simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
          rw [h1, h2, map_sub]; abel
        have h0 : pUperp (f x - f (pUperp x).1) = 0 := by
          change Uperp.orthogonalProjectionOnto _ = 0
          rw [orthProj_eq_zero_iff, Submodule.orthogonal_orthogonal, hfx]
          exact hpresU f hf _ hdiff
        rw [map_sub] at h0
        exact sub_eq_zero.mp h0
      have hu_fix_f0 : pUperp (f₀ u.1) = u := by
        apply Subtype.ext
        have hf0u : f₀ u.1 = A₀ u.1 + f₀ 0 := by simp [A₀, IsometryEquiv.toRealLinearIsometryEquiv_apply]
        rw [hf0u, map_add]
        have hA0u : pUperp (A₀ u.1) = ⟨A₀ u.1, hpresUperp f₀ hf₀G u.1 u.2⟩ :=
          orthProj_self Uperp ⟨A₀ u.1, hpresUperp f₀ hf₀G u.1 u.2⟩
        change (pUperp (A₀ u.1)).1 + (pUperp (f₀ 0)).1 = u.1
        rw [hA0u]
        have hadd : A₀ u.1 + (pUperp (f₀ 0)).1 = u.1 := by
          have := congrArg (fun z => z + u.1 + (pUperp (f₀ 0)).1) hu_eq
          simpa [sub_add_cancel] using this
        exact hadd
      have hu_fix_all : ∀ f ∈ G, pUperp (f u.1) = u := by
        intro f hf
        have hcomm : pUperp (f₀ (pUperp (f u.1)).1) = pUperp (f u.1) := by
          rw [← hpU_inv f₀ hf₀G (f u.1)]
          have : f₀ (f u.1) = f (f₀ u.1) := by
            change (f₀ * f) u.1 = (f * f₀) u.1; rw [hGab f₀ hf₀G f hf]
          rw [this, hpU_inv f hf (f₀ u.1), hu_fix_f0]
        set y : Uperp := pUperp (f u.1)
        have hL0y : L0 y = -(pUperp (f₀ 0)) := by
          apply Subtype.ext
          have hf0y : f₀ y.1 = A₀ y.1 + f₀ 0 := by simp [A₀, IsometryEquiv.toRealLinearIsometryEquiv_apply]
          have h1 := congrArg Subtype.val hcomm
          rw [hf0y, map_add] at h1
          have hA0y : (pUperp (A₀ y.1)).1 = A₀ y.1 :=
            congrArg Subtype.val (orthProj_self Uperp ⟨A₀ y.1, hpresUperp f₀ hf₀G y.1 y.2⟩)
          change A₀ y.1 - y.1 = -(pUperp (f₀ 0)).1
          change (pUperp (A₀ y.1)).1 + (pUperp (f₀ 0)).1 = y.1 at h1
          rw [hA0y] at h1
          exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, h1, sub_self])
        exact hL0_inj (hL0y.trans hu.symm)
      let U' : Submodule ℝ E := U.map W.subtype
      have hU_lt : Module.finrank ℝ U' ≤ m := by
        have hlt : Module.finrank ℝ U < Module.finrank ℝ W := by
          rw [← finrank_top ℝ W]
          apply Submodule.finrank_lt_finrank_of_lt
          rw [lt_top_iff_ne_top]
          intro htop
          have hwU : w₀ ∈ U := htop ▸ Submodule.mem_top
          exact hf₀ne (sub_eq_zero.mp (LinearMap.mem_ker.mp hwU))
        have heq : Module.finrank ℝ U' = Module.finrank ℝ U := Submodule.finrank_map_subtype_eq W U
        omega
      have hmap_aff : ∀ f ∈ G, ∀ y : U, f (u.1 + y.1) - u.1 ∈ U := by
        intro f hf y
        have hproj : pUperp (f (u.1 + y.1) - u.1) = 0 := by
          rw [map_sub, hpU_inv f hf (u.1 + y.1)]
          have hy0 : pUperp y.1 = 0 := by
            change Uperp.orthogonalProjectionOnto y.1 = 0
            rw [orthProj_eq_zero_iff, Submodule.orthogonal_orthogonal]; exact y.2
          have hu_self : pUperp u.1 = u := orthProj_self Uperp u
          have huy : pUperp (u.1 + y.1) = u := by
            rw [map_add, hy0, add_zero, hu_self]
          rw [huy, hu_fix_all f hf, hu_self, sub_self]
        change Uperp.orthogonalProjectionOnto _ = 0 at hproj
        rw [orthProj_eq_zero_iff, Submodule.orthogonal_orthogonal] at hproj
        exact hproj
      let eU : U ≃ᵢ U' :=
        { toFun := fun y => ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
          invFun := fun z =>
            have hzW : z.1 ∈ W := by rcases z.2 with ⟨w, _, hw⟩; rw [← hw]; exact w.2
            have hzU : (⟨z.1, hzW⟩ : W) ∈ U := by
              rcases z.2 with ⟨w, hw, hweq⟩
              have h1 : w = ⟨z.1, hzW⟩ := Subtype.ext hweq
              rwa [← h1]
            ⟨⟨z.1, hzW⟩, hzU⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl }
      let resFun : G → (U ≃ᵢ U) := fun f =>
        { toFun := fun y => ⟨f.1 (u.1 + y.1) - u.1, hmap_aff f.1 f.2 y⟩
          invFun := fun y => ⟨f.1⁻¹ (u.1 + y.1) - u.1, hmap_aff f.1⁻¹ (G.inv_mem f.2) y⟩
          left_inv := fun y => by apply Subtype.ext; change f.1⁻¹ (u.1 + (f.1 (u.1 + y.1) - u.1)) - u.1 = y.1; simp
          right_inv := fun y => by apply Subtype.ext; change f.1 (u.1 + (f.1⁻¹ (u.1 + y.1) - u.1)) - u.1 = y.1; simp
          isometry_toFun := Isometry.of_dist_eq fun y₁ y₂ => by
            change dist (f.1 (u.1 + y₁.1) - u.1) (f.1 (u.1 + y₂.1) - u.1) = dist y₁.1 y₂.1
            rw [dist_sub_right, f.1.dist_eq, dist_add_left] }
      let resHom : G →* (U' ≃ᵢ U') :=
        { toFun := fun f => (eU.symm.trans (resFun f)).trans eU
          map_one' := by
            apply IsometryEquiv.ext; intro y; apply Subtype.ext
            change ((1 : W ≃ᵢ W) (u.1 + (eU.symm y).1) - u.1).1 = y.1
            simp; rfl
          map_mul' := fun f g => by
            apply IsometryEquiv.ext; intro y; apply Subtype.ext
            change (f.1 (g.1 (u.1 + (eU.symm y).1)) - u.1).1 =
              (f.1 (u.1 + (g.1 (u.1 + (eU.symm y).1) - u.1)) - u.1).1
            simp }
      have hG'_ab : ∀ a ∈ resHom.range, ∀ b ∈ resHom.range, a * b = b * a := by
        rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
        rw [← map_mul, ← map_mul]
        congr 1; exact Subtype.ext (hGab f.1 f.2 g.1 g.2)
      have hG'_noFix : ∀ v : U', (∀ a ∈ resHom.range, a.toRealLinearIsometryEquiv v = v) → v = 0 := by
        intro v hv
        apply Subtype.ext
        have hvW : (eU.symm v).1 = 0 := by
          apply hGnoFix (eU.symm v).1
          intro f hf
          have h1 := congrArg Subtype.val (hv (resHom ⟨f, hf⟩) ⟨⟨f, hf⟩, rfl⟩)
          have h0e : eU.symm 0 = 0 := by apply Subtype.ext; apply Subtype.ext; rfl
          have hve : (eU.symm v).1.1 = v.1 := rfl
          have h2 : (resFun ⟨f, hf⟩ (eU.symm v)).1 - (resFun ⟨f, hf⟩ 0).1 = (eU.symm v).1 := by
            apply Subtype.ext
            simpa [resHom, eU, IsometryEquiv.toRealLinearIsometryEquiv_apply, h0e, hve] using h1
          have h3 : f (u.1 + (eU.symm v).1) - f u.1 = (eU.symm v).1 := by
            simpa [resFun] using h2
          have h4 : f.toRealLinearIsometryEquiv (eU.symm v).1 = f (u.1 + (eU.symm v).1) - f u.1 := by
            have ha : f (u.1 + (eU.symm v).1) = f.toRealLinearIsometryEquiv (u.1 + (eU.symm v).1) + f 0 := by
              simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
            have hb : f u.1 = f.toRealLinearIsometryEquiv u.1 + f 0 := by
              simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
            rw [ha, hb, map_add]; abel
          rw [h4, h3]
        change (eU.symm v).1.1 = 0
        rw [hvW]; rfl
      rcases ih U' hU_lt resHom.range hG'_ab hG'_noFix with ⟨q', hq'⟩
      refine ⟨u.1 + (eU.symm q').1, fun f hf => ?_⟩
      have h1 := hq' (resHom ⟨f, hf⟩) ⟨⟨f, hf⟩, rfl⟩
      have h2 : resFun ⟨f, hf⟩ (eU.symm q') = eU.symm q' := by
        have := congrArg eU.symm h1; simpa [resHom] using this
      have h3 : f (u.1 + (eU.symm q').1) - u.1 = (eU.symm q').1 := congrArg Subtype.val h2
      exact eq_add_of_sub_eq' h3

private lemma exists_unique_fixed_point_of_abelian_isom {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Subgroup (E ≃ᵢ E))
    (hab : ∀ f ∈ H, ∀ g ∈ H, f * g = g * f)
    (hnoFix : ∀ v : E, (∀ f ∈ H, f.toRealLinearIsometryEquiv v = v) → v = 0) :
    ∃! q : E, ∀ f ∈ H, f q = q := by
  have huniq : ∀ q₁ q₂ : E, (∀ f ∈ H, f q₁ = q₁) → (∀ f ∈ H, f q₂ = q₂) → q₁ = q₂ := by
    intro q₁ q₂ h1 h2
    have hdiff : q₁ - q₂ = 0 := by
      apply hnoFix
      intro f hf
      have heq : f.toRealLinearIsometryEquiv (q₁ - q₂) = f q₁ - f q₂ := by
        rw [map_sub, IsometryEquiv.toRealLinearIsometryEquiv_apply,
          IsometryEquiv.toRealLinearIsometryEquiv_apply]; abel
      rw [heq, h1 f hf, h2 f hf]
    exact sub_eq_zero.mp hdiff
  let eTop : E ≃ᵢ (⊤ : Submodule ℝ E) :=
    { toFun := fun x => ⟨x, Submodule.mem_top⟩
      invFun := fun x => x.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl }
  let conjH : (E ≃ᵢ E) →* ((⊤ : Submodule ℝ E) ≃ᵢ (⊤ : Submodule ℝ E)) :=
    { toFun := fun f => (eTop.symm.trans f).trans eTop
      map_one' := by apply IsometryEquiv.ext; intro x; rfl
      map_mul' := fun f g => by apply IsometryEquiv.ext; intro x; rfl }
  rcases exists_fixed_point_abelian_aux (Module.finrank ℝ E) ⊤ (by simp) (H.map conjH)
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; rw [← map_mul, ← map_mul, hab a ha b hb])
    (by
      intro v hv
      apply Subtype.ext
      apply hnoFix v.1
      intro f hf
      have h1 := congrArg Subtype.val (hv (conjH f) ⟨f, hf, rfl⟩)
      have hv0 : eTop.symm v = v.1 := rfl
      have h00 : eTop.symm 0 = 0 := rfl
      simpa [conjH, eTop, IsometryEquiv.toRealLinearIsometryEquiv_apply, hv0, h00] using h1) with ⟨q, hq⟩
  have hqfix : ∀ f ∈ H, f q.1 = q.1 := fun f hf => by
    have h1 := congrArg Subtype.val (hq (conjH f) ⟨f, hf, rfl⟩)
    exact h1
  exact ⟨q.1, hqfix, fun q' hq' => huniq q' q.1 hq' hqfix⟩

/-! ### 3. Theorem 2.1 Helpers & Main Core (`C04`) -/

private lemma cocompact_step1_abelian_and_flat {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hdisc : IsDiscreteIsomGroup Γ)
    (hBZ : BieberbachZassenhausProp n Γ) :
    ∃ (Γ₀ : Subgroup Γ) (V₀ : Submodule ℝ (Euc n)) (q₁ : Euc n),
      Γ₀.Normal ∧ Γ₀.FiniteIndex ∧
      (∀ g ∈ Γ₀, ∀ v ∈ V₀, linearPart g.1 v = v) ∧
      (∀ γ : Γ, ∀ v ∈ V₀, linearPart γ.1 v ∈ V₀) ∧
      (∀ γ : Γ, ∀ v ∈ V₀, γ.1 (q₁ + v) - q₁ ∈ V₀) := by
  rcases hBZ hdisc with ⟨Γ₀, H0, hΓ₀_norm, hΓ₀_fi, hH0_conn, hH0_comm, hΓ₀_in_H0, hH0_clos⟩
  let V₀ : Submodule ℝ (Euc n) :=
    { carrier := {v : Euc n | ∀ g ∈ Γ₀, linearPart g.1 v = v}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun {u v} hu hv g hg => by rw [map_add, hu g hg, hv g hg]
      smul_mem' := fun c {v} hv g hg => by rw [map_smul, hv g hg] }
  let V₁ : Submodule ℝ (Euc n) := V₀ᗮ
  have hV₀_inv : ∀ γ : Γ, ∀ v ∈ V₀, linearPart γ.1 v ∈ V₀ := by
    intro γ v hv g hg
    have hconj : γ⁻¹ * g * γ ∈ Γ₀ := by
      have := hΓ₀_norm.conj_mem g hg γ⁻¹; simpa [mul_assoc] using this
    have hfix := hv (γ⁻¹ * g * γ) hconj
    change linearPart (γ.1⁻¹ * g.1 * γ.1) v = v at hfix
    rw [map_mul, map_mul, map_inv] at hfix
    have := congrArg (fun w => linearPart γ.1 w) hfix
    simpa using this
  have hV₁_inv : ∀ γ : Γ, ∀ v ∈ V₁, linearPart γ.1 v ∈ V₁ := by
    intro γ v hv u hu
    have hu' : (linearPart γ.1)⁻¹ u ∈ V₀ := by
      have := hV₀_inv γ⁻¹ u hu; simpa [map_inv] using this
    calc @inner ℝ (Euc n) _ u (linearPart γ.1 v)
        = @inner ℝ (Euc n) _ (linearPart γ.1 ((linearPart γ.1)⁻¹ u)) (linearPart γ.1 v) := by simp
      _ = @inner ℝ (Euc n) _ ((linearPart γ.1)⁻¹ u) v := (linearPart γ.1).inner_map_map _ _
      _ = 0 := hv _ hu'
  have htrans_V₀ : ∀ t : Euc n, transIsom t ∈ Γ → t ∈ V₀ := by
    intro t ht
    let ev : (Euc n →L[ℝ] Euc n) → Euc n := fun A => A t
    have hev_cont : Continuous ev := (ContinuousLinearMap.apply ℝ (Euc n) t).continuous
    have horb_sub : ev '' ((fun g : Γ₀ => ((linearPart g.1.1 : Orth n) : Euc n →L[ℝ] Euc n)) '' Set.univ) ⊆
        (fun γ : Γ => γ.1 0) '' {γ : Γ | ‖γ.1 0‖ ≤ ‖t‖} := by
      rintro _ ⟨_, ⟨g, _, rfl⟩, rfl⟩
      have hmem : transIsom (linearPart g.1.1 t) ∈ Γ := by
        have h1 : g.1.1 * transIsom t * g.1.1⁻¹ = transIsom (linearPart g.1.1 t) := by
          apply IsometryEquiv.ext; intro x
          simp only [IsometryEquiv.mul_apply, transIsom_apply]
          have hgx := isom_apply_eq g.1.1 (g.1.1⁻¹ x + t)
          have h0 := isom_apply_eq g.1.1 (g.1.1⁻¹ x)
          rw [map_add (linearPart g.1.1)] at hgx
          have hcancel : g.1.1 (g.1.1⁻¹ x) = x := g.1.1.apply_symm_apply x
          rw [hcancel] at h0
          have heq : g.1.1 (g.1.1⁻¹ x + t) = (linearPart g.1.1 (g.1.1⁻¹ x) + g.1.1 0) + linearPart g.1.1 t := by
            rw [hgx]; abel
          rw [heq, ← h0]
        rw [← h1]
        exact Γ.mul_mem (Γ.mul_mem g.1.2 ht) (Γ.inv_mem g.1.2)
      refine ⟨⟨transIsom (linearPart g.1.1 t), hmem⟩, ?_, by simp [ev]⟩
      show ‖(transIsom (linearPart g.1.1 t)) 0‖ ≤ ‖t‖
      simp
    have horb_fin : (ev '' ((fun g : Γ₀ => ((linearPart g.1.1 : Orth n) : Euc n →L[ℝ] Euc n)) '' Set.univ)).Finite :=
      ((hdisc ‖t‖).image _).subset horb_sub
    have hH0_ev_sub : ev '' H0 ⊆ ev '' ((fun g : Γ₀ => ((linearPart g.1.1 : Orth n) : Euc n →L[ℝ] Euc n)) '' Set.univ) := by
      rw [← hH0_clos]
      calc ev '' closure _ ⊆ closure (ev '' _) := image_closure_subset_closure_image hev_cont
        _ = ev '' _ := horb_fin.isClosed.closure_eq
    have hH0_ev_fin : (ev '' H0).Finite := horb_fin.subset hH0_ev_sub
    have hH0_ev_conn : IsConnected (ev '' H0) := hH0_conn.image ev hev_cont.continuousOn
    have hsubsing : (ev '' H0).Subsingleton := by
      intro x hx y hy
      by_contra hne
      have hclosed_x : IsClosed ({x} : Set (Euc n)) := isClosed_singleton
      have hclosed_rest : IsClosed ((ev '' H0) \ {x}) := hH0_ev_fin.sdiff.isClosed
      have hcov : ev '' H0 ⊆ {x} ∪ ((ev '' H0) \ {x}) := fun z hz => by
        by_cases hzx : z = x; exact Or.inl hzx; exact Or.inr ⟨hz, hzx⟩
      have hne_inter := isPreconnected_closed_iff.mp hH0_ev_conn.2 {x} ((ev '' H0) \ {x})
        hclosed_x hclosed_rest hcov ⟨x, hx, rfl⟩ ⟨y, hy, hy, Ne.symm hne⟩
      rcases hne_inter with ⟨z, _, hz1, _, hz2⟩
      exact hz2 hz1
    have h1_mem : t ∈ ev '' H0 :=
      ⟨((linearPart (1 : Γ).1 : Orth n) : Euc n →L[ℝ] Euc n), hΓ₀_in_H0 1 Γ₀.one_mem, by simp [ev]⟩
    intro g hg
    exact hsubsing ⟨((linearPart g.1 : Orth n) : Euc n →L[ℝ] Euc n), hΓ₀_in_H0 g hg, rfl⟩ h1_mem
  have hΓ₀_ab : ∀ g₁ ∈ Γ₀, ∀ g₂ ∈ Γ₀, g₁ * g₂ = g₂ * g₁ := by
    intro g₁ hg₁ g₂ hg₂
    have hlin_comm : linearPart g₁.1 * linearPart g₂.1 = linearPart g₂.1 * linearPart g₁.1 := by
      apply LinearIsometryEquiv.ext; intro x
      have hc := hH0_comm _ (hΓ₀_in_H0 g₁ hg₁) _ (hΓ₀_in_H0 g₂ hg₂)
      exact congrArg (fun L : Euc n →L[ℝ] Euc n => L x) hc
    let c : Γ := g₁ * g₂ * g₁⁻¹ * g₂⁻¹
    have hclin : linearPart c.1 = 1 := by
      change linearPart (g₁.1 * g₂.1 * g₁.1⁻¹ * g₂.1⁻¹) = 1
      simp only [map_mul, map_inv]
      calc linearPart g₁.1 * linearPart g₂.1 * (linearPart g₁.1)⁻¹ * (linearPart g₂.1)⁻¹
          = (linearPart g₂.1 * linearPart g₁.1) * (linearPart g₁.1)⁻¹ * (linearPart g₂.1)⁻¹ := by rw [hlin_comm]
        _ = 1 := by group
    have hc_trans : c.1 = transIsom (c.1 0) := by
      apply IsometryEquiv.ext; intro x; rw [isom_apply_eq c.1 x, hclin]; simp [transIsom]
    have hc0_V₀ : c.1 0 ∈ V₀ := htrans_V₀ (c.1 0) (by rw [← hc_trans]; exact c.2)
    have hc0_V₁ : c.1 0 ∈ V₁ := by
      have hc_eq : c.1 0 = (linearPart g₁.1 (g₂.1 0) - g₂.1 0) - (linearPart g₂.1 (g₁.1 0) - g₁.1 0) := by
        have hcg : c.1 ((g₂ * g₁).1 0) = (g₁ * g₂).1 0 := by
          have : c.1 * (g₂.1 * g₁.1) = g₁.1 * g₂.1 := by
            change (g₁.1 * g₂.1 * g₁.1⁻¹ * g₂.1⁻¹) * (g₂.1 * g₁.1) = g₁.1 * g₂.1; group
          exact congrArg (fun f : EucIsom n => f 0) this
        rw [hc_trans, transIsom_apply] at hcg
        have h12 : (g₁ * g₂).1 0 = linearPart g₁.1 (g₂.1 0) + g₁.1 0 := isom_apply_eq g₁.1 (g₂.1 0)
        have h21 : (g₂ * g₁).1 0 = linearPart g₂.1 (g₁.1 0) + g₂.1 0 := isom_apply_eq g₂.1 (g₁.1 0)
        have : c.1 0 = (g₁ * g₂).1 0 - (g₂ * g₁).1 0 := eq_sub_of_add_eq' hcg
        rw [this, h12, h21]; abel
      rw [hc_eq]
      have hmemV1 : ∀ g ∈ Γ₀, ∀ w : Euc n, linearPart g.1 w - w ∈ V₁ := by
        intro g hg w u hu
        have hgu : (linearPart g.1)⁻¹ u = u := by
          have := hu g⁻¹ (Γ₀.inv_mem hg); simpa [map_inv] using this
        rw [inner_sub_right]
        have : @inner ℝ (Euc n) _ u (linearPart g.1 w) = @inner ℝ (Euc n) _ u w := by
          calc @inner ℝ (Euc n) _ u (linearPart g.1 w)
              = @inner ℝ (Euc n) _ (linearPart g.1 ((linearPart g.1)⁻¹ u)) (linearPart g.1 w) := by simp
            _ = @inner ℝ (Euc n) _ ((linearPart g.1)⁻¹ u) w := (linearPart g.1).inner_map_map _ _
            _ = @inner ℝ (Euc n) _ u w := by rw [hgu]
        rw [this, sub_self]
      exact V₁.sub_mem (hmemV1 g₁ hg₁ (g₂.1 0)) (hmemV1 g₂ hg₂ (g₁.1 0))
    have hc0_zero : c.1 0 = 0 := by
      have hbot : c.1 0 ∈ V₀ ⊓ V₁ := ⟨hc0_V₀, hc0_V₁⟩
      rw [Submodule.inf_orthogonal_eq_bot] at hbot
      exact (Submodule.mem_bot ℝ).mp hbot
    have hc1 : c = 1 := Subtype.ext (by change c.1 = 1; rw [hc_trans, hc0_zero, transIsom_zero])
    have : g₁ * g₂ * g₁⁻¹ * g₂⁻¹ = 1 := hc1
    calc g₁ * g₂ = (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) * (g₂ * g₁) := by group
      _ = g₂ * g₁ := by rw [this, one_mul]
  let pV₁ : Euc n →ₗ[ℝ] V₁ := V₁.orthogonalProjectionOnto.toLinearMap
  have hpV₁_inv : ∀ (γ : Γ) (x : Euc n), pV₁ (γ.1 x) = pV₁ (γ.1 (pV₁ x).1) := by
    intro γ x
    have hdiff : x - (pV₁ x).1 ∈ V₀ := by
      have : x - (pV₁ x).1 ∈ V₁ᗮ := sub_orthProj_mem V₁ x
      rwa [Submodule.orthogonal_orthogonal] at this
    have hgx : γ.1 x - γ.1 (pV₁ x).1 = linearPart γ.1 (x - (pV₁ x).1) := by
      rw [isom_apply_eq γ.1 x, isom_apply_eq γ.1 (pV₁ x).1, map_sub]; abel
    have h0 : pV₁ (γ.1 x - γ.1 (pV₁ x).1) = 0 := by
      change V₁.orthogonalProjectionOnto _ = 0
      rw [orthProj_eq_zero_iff, Submodule.orthogonal_orthogonal, hgx]; exact hV₀_inv γ _ hdiff
    rw [map_sub] at h0; exact sub_eq_zero.mp h0
  let act₁Fun : Γ → (V₁ ≃ᵢ V₁) := fun γ =>
    { toFun := fun y => pV₁ (γ.1 y.1)
      invFun := fun y => pV₁ (γ.1⁻¹ y.1)
      left_inv := fun y => by
        change pV₁ (γ.1⁻¹ (pV₁ (γ.1 y.1)).1) = y
        have hinv : (γ⁻¹ : Γ).1 = γ.1⁻¹ := rfl
        rw [← hinv, ← hpV₁_inv γ⁻¹ (γ.1 y.1), hinv]
        change V₁.orthogonalProjectionOnto (γ.1⁻¹ (γ.1 y.1)) = y
        simp
      right_inv := fun y => by
        change pV₁ (γ.1 (pV₁ (γ.1⁻¹ y.1)).1) = y
        rw [← hpV₁_inv γ (γ.1⁻¹ y.1)]
        change V₁.orthogonalProjectionOnto (γ.1 (γ.1⁻¹ y.1)) = y
        simp
      isometry_toFun := Isometry.of_dist_eq fun y₁ y₂ => by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : (pV₁ (γ.1 y₁.1) - pV₁ (γ.1 y₂.1)).1 = linearPart γ.1 (y₁.1 - y₂.1) := by
          rw [← map_sub]
          have hdiff : γ.1 y₁.1 - γ.1 y₂.1 = linearPart γ.1 (y₁.1 - y₂.1) := by
            rw [isom_apply_eq γ.1 y₁.1, isom_apply_eq γ.1 y₂.1, map_sub]; abel
          rw [hdiff]
          exact congrArg Subtype.val (orthProj_self V₁ ⟨linearPart γ.1 (y₁.1 - y₂.1), hV₁_inv γ _ (V₁.sub_mem y₁.2 y₂.2)⟩)
        change ‖(pV₁ (γ.1 y₁.1) - pV₁ (γ.1 y₂.1)).1‖ = ‖y₁.1 - y₂.1‖
        rw [hsub, (linearPart γ.1).norm_map] }
  let act₁ : Γ →* (V₁ ≃ᵢ V₁) :=
    { toFun := act₁Fun
      map_one' := by apply IsometryEquiv.ext; intro y; exact orthProj_self V₁ y
      map_mul' := fun γ₁ γ₂ => by apply IsometryEquiv.ext; intro y; exact hpV₁_inv γ₁ (γ₂.1 y.1) }
  have hact₁_lin : ∀ (γ : Γ) (v : V₁), ((act₁ γ).toRealLinearIsometryEquiv v).1 = linearPart γ.1 v.1 := by
    intro γ v
    have h1 : (act₁ γ v - act₁ γ 0).1 = linearPart γ.1 v.1 := by
      change (pV₁ (γ.1 v.1) - pV₁ (γ.1 0)).1 = linearPart γ.1 v.1
      rw [← map_sub]
      have hsub : γ.1 v.1 - γ.1 0 = linearPart γ.1 v.1 := by rw [isom_apply_eq γ.1 v.1]; abel
      rw [hsub]
      exact congrArg Subtype.val (orthProj_self V₁ ⟨linearPart γ.1 v.1, hV₁_inv γ v.1 v.2⟩)
    simpa [IsometryEquiv.toRealLinearIsometryEquiv_apply] using h1
  rcases exists_unique_fixed_point_of_abelian_isom (Γ₀.map act₁)
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; rw [← map_mul, ← map_mul, hΓ₀_ab a ha b hb])
    (by
      intro v hv
      apply Subtype.ext
      have hv0 : v.1 ∈ V₀ := fun g hg => by
        have := congrArg Subtype.val (hv (act₁ g) ⟨g, hg, rfl⟩)
        rwa [hact₁_lin] at this
      have hbot : v.1 ∈ V₀ ⊓ V₁ := ⟨hv0, v.2⟩
      rw [Submodule.inf_orthogonal_eq_bot] at hbot
      exact (Submodule.mem_bot ℝ).mp hbot) with ⟨q₁, hq₁_fix, hq₁_uniq⟩
  have hq₁_Γ : ∀ γ : Γ, act₁ γ q₁ = q₁ := by
    intro γ
    apply hq₁_uniq (act₁ γ q₁)
    rintro _ ⟨g, hg, rfl⟩
    have hconj : γ⁻¹ * g * γ ∈ Γ₀ := by
      have := hΓ₀_norm.conj_mem g hg γ⁻¹; simpa [mul_assoc] using this
    have hfix := hq₁_fix (act₁ (γ⁻¹ * g * γ)) ⟨γ⁻¹ * g * γ, hconj, rfl⟩
    have := congrArg (act₁ γ) hfix
    simpa [map_mul, map_inv, IsometryEquiv.mul_apply] using this
  refine ⟨Γ₀, V₀, q₁.1, hΓ₀_norm, hΓ₀_fi, fun g hg v hv => hv g hg, hV₀_inv, ?_⟩
  intro γ v hv
  have hp : pV₁ (γ.1 (q₁.1 + v) - q₁.1) = 0 := by
    rw [map_sub, hpV₁_inv γ (q₁.1 + v)]
    have hv0 : pV₁ v = 0 := by
      change V₁.orthogonalProjectionOnto v = 0
      rw [orthProj_eq_zero_iff, Submodule.orthogonal_orthogonal]; exact hv
    have hq1v : pV₁ (q₁.1 + v) = q₁ := by rw [map_add, hv0, add_zero]; exact orthProj_self V₁ q₁
    rw [hq1v]
    change act₁ γ q₁ - V₁.orthogonalProjectionOnto q₁.1 = 0
    rw [hq₁_Γ γ, orthProj_self V₁ q₁, sub_self]
  change V₁.orthogonalProjectionOnto _ = 0 at hp
  rw [orthProj_eq_zero_iff, Submodule.orthogonal_orthogonal] at hp
  exact hp

/-- Internal core of Theorem 2.1, also exporting `k = n → IsCocompactCryst Γ` for Corollary 1.3. -/
theorem thm_2_1_cocompact_core {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hdisc : IsDiscreteIsomGroup Γ)
    (hBZ : BieberbachZassenhausProp n Γ) :
    ∃ (k : ℕ) (_ : k ≤ n) (x₀ : Euc n) (V : Submodule ℝ (Euc n))
      (Γbar : Subgroup (EucIsom k)) (φ : Γ →* Γbar),
      Module.finrank ℝ V = k ∧
      (∀ γ ∈ Γ, ∀ v ∈ V, γ (x₀ + v) - x₀ ∈ V) ∧
      (∀ γ : Γ, γ ∈ φ.ker ↔ ∀ v ∈ V, γ.1 (x₀ + v) = x₀ + v) ∧
      IsCocompactCryst Γbar ∧
      Function.Surjective φ ∧
      (φ.ker : Set Γ).Finite ∧
      (Finite (MaxFiniteClasses Γ) ↔ Finite (MaxFiniteClasses Γbar)) ∧
      M Γ = M Γbar ∧
      W Γ ≤ 2 ^ (n - k) * W Γbar ∧
      (k = n → IsCocompactCryst Γ) := by
  rcases cocompact_step1_abelian_and_flat Γ hdisc hBZ with
    ⟨Γ₀, V₀, q₁, hΓ₀_norm, hΓ₀_fi, hΓ₀_fixV₀, hV₀_inv, hE₀_inv⟩
  let τ : Γ₀ → Euc n := fun g => g.1.1 q₁ - q₁
  have hτ_V₀ : ∀ g : Γ₀, τ g ∈ V₀ := fun g => by simpa [τ] using hE₀_inv g.1 0 V₀.zero_mem
  have hτ_act : ∀ (g : Γ₀) (v : Euc n), v ∈ V₀ → g.1.1 (q₁ + v) = q₁ + v + τ g := by
    intro g v hv
    have h1 := isom_apply_eq g.1.1 (q₁ + v)
    have h2 := isom_apply_eq g.1.1 q₁
    rw [map_add (linearPart g.1.1), hΓ₀_fixV₀ g.1 g.2 v hv] at h1
    simp only [τ]; rw [h1, h2]; abel
  let V : Submodule ℝ (Euc n) := Submodule.span ℝ (Set.range τ)
  have hV_le_V₀ : V ≤ V₀ := Submodule.span_le.mpr (by rintro _ ⟨g, rfl⟩; exact hτ_V₀ g)
  have hV_lin_inv : ∀ (γ : Γ) (v : Euc n), v ∈ V → linearPart γ.1 v ∈ V := by
    intro γ v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨g, rfl⟩
      have hconj : γ * g.1 * γ⁻¹ ∈ Γ₀ := hΓ₀_norm.conj_mem g.1 g.2 γ
      have hτ_conj : linearPart γ.1 (τ g) = τ ⟨γ * g.1 * γ⁻¹, hconj⟩ := by
        have hqγ : γ.1⁻¹ q₁ - q₁ ∈ V₀ := by simpa using hE₀_inv γ⁻¹ 0 V₀.zero_mem
        have h1 : g.1.1 (γ.1⁻¹ q₁) = γ.1⁻¹ q₁ + τ g := by
          have := hτ_act g (γ.1⁻¹ q₁ - q₁) hqγ; simpa [add_sub_cancel] using this
        have h2 : (γ.1 * g.1.1 * γ.1⁻¹) q₁ = γ.1 (γ.1⁻¹ q₁ + τ g) := by
          change γ.1 (g.1.1 (γ.1⁻¹ q₁)) = _; rw [h1]
        have h3 : γ.1 (γ.1⁻¹ q₁ + τ g) = q₁ + linearPart γ.1 (τ g) := by
          have ha := isom_apply_eq γ.1 (γ.1⁻¹ q₁ + τ g)
          have hb := isom_apply_eq γ.1 (γ.1⁻¹ q₁)
          rw [map_add (linearPart γ.1)] at ha
          have hcancel : γ.1 (γ.1⁻¹ q₁) = q₁ := γ.1.apply_symm_apply q₁
          rw [hcancel] at hb
          rw [ha]; rw [add_comm (linearPart γ.1 (γ.1⁻¹ q₁)), add_assoc, ← hb]; abel
        simp only [τ]
        change linearPart γ.1 (τ g) = (γ.1 * g.1.1 * γ.1⁻¹) q₁ - q₁
        rw [h2, h3]; abel
      rw [hτ_conj]
      exact Submodule.subset_span ⟨⟨γ * g.1 * γ⁻¹, hconj⟩, rfl⟩
    | zero => rw [map_zero]; exact V.zero_mem
    | add x y _ _ ihx ihy => rw [map_add]; exact V.add_mem ihx ihy
    | smul c x _ ihx => rw [map_smul]; exact V.smul_mem c ihx
  let Vp : Submodule ℝ (Euc n) := V₀ ⊓ Vᗮ
  have hVp_lin_inv : ∀ (γ : Γ) (v : Euc n), v ∈ Vp → linearPart γ.1 v ∈ Vp := by
    intro γ v ⟨hv0, hvV⟩
    refine ⟨hV₀_inv γ v hv0, fun u hu => ?_⟩
    have hu' : (linearPart γ.1)⁻¹ u ∈ V := by
      have := hV_lin_inv γ⁻¹ u hu; simpa [map_inv] using this
    calc @inner ℝ (Euc n) _ u (linearPart γ.1 v)
        = @inner ℝ (Euc n) _ (linearPart γ.1 ((linearPart γ.1)⁻¹ u)) (linearPart γ.1 v) := by simp
      _ = @inner ℝ (Euc n) _ ((linearPart γ.1)⁻¹ u) v := (linearPart γ.1).inner_map_map _ _
      _ = 0 := hvV _ hu'
  let pVp : Euc n →ₗ[ℝ] Vp := Vp.orthogonalProjectionOnto.toLinearMap
  have hV₀_in_Vp_perp_mem_V : ∀ d : Euc n, d ∈ V₀ → d ∈ Vpᗮ → d ∈ V := by
    intro d hd0 hdperp
    have hd_vp : d - (V.orthogonalProjectionOnto d : Euc n) ∈ Vp :=
      ⟨V₀.sub_mem hd0 (hV_le_V₀ (V.orthogonalProjectionOnto d).2), sub_orthProj_mem V d⟩
    have hd_orth : @inner ℝ (Euc n) _ (d - (V.orthogonalProjectionOnto d : Euc n))
        (d - (V.orthogonalProjectionOnto d : Euc n)) = 0 := by
      rw [inner_sub_right, hdperp _ hd_vp, real_inner_comm, hd_vp.2 _ (V.orthogonalProjectionOnto d).2, sub_self]
    rw [sub_eq_zero.mp (inner_self_eq_zero.mp hd_orth)]
    exact (V.orthogonalProjectionOnto d).2
  have hpVp_act : ∀ (γ : Γ) (y : Vp),
      pVp (γ.1 (q₁ + y.1) - q₁) = pVp (γ.1 q₁ - q₁) + ⟨linearPart γ.1 y.1, hVp_lin_inv γ y.1 y.2⟩ := by
    intro γ y
    have h1 : γ.1 (q₁ + y.1) - q₁ = (γ.1 q₁ - q₁) + linearPart γ.1 y.1 := by
      rw [isom_apply_eq γ.1 (q₁ + y.1), isom_apply_eq γ.1 q₁, map_add]; abel
    rw [h1, map_add]
    congr 1; exact orthProj_self Vp ⟨linearPart γ.1 y.1, hVp_lin_inv γ y.1 y.2⟩
  have hpVp_Γ₀ : ∀ (g : Γ₀) (y : Vp), pVp (g.1.1 (q₁ + y.1) - q₁) = y := by
    intro g y
    rw [hτ_act g y.1 y.2.1]
    have h1 : q₁ + y.1 + τ g - q₁ = y.1 + τ g := by abel
    rw [h1, map_add]
    have hy : pVp y.1 = y := orthProj_self Vp y
    have hτ0 : pVp (τ g) = 0 := by
      change Vp.orthogonalProjectionOnto (τ g) = 0
      rw [orthProj_eq_zero_iff]; intro u hu; rw [real_inner_comm]; exact hu.2 (τ g) (Submodule.subset_span ⟨g, rfl⟩)
    rw [hy, hτ0, add_zero]
  let actP : Γ → (Vp → Vp) := fun γ y => pVp (γ.1 (q₁ + y.1) - q₁)
  have hactP_mul : ∀ (γ₁ γ₂ : Γ) (y : Vp), actP (γ₁ * γ₂) y = actP γ₁ (actP γ₂ y) := by
    intro γ₁ γ₂ y
    have hmem : γ₂.1 (q₁ + y.1) - q₁ ∈ V₀ := hE₀_inv γ₂ y.1 y.2.1
    have hdiff_V : (γ₂.1 (q₁ + y.1) - q₁) - (actP γ₂ y).1 ∈ V :=
      hV₀_in_Vp_perp_mem_V _ (V₀.sub_mem hmem (actP γ₂ y).2.1) (sub_orthProj_mem Vp _)
    have hsub : γ₁.1 (γ₂.1 (q₁ + y.1)) - γ₁.1 (q₁ + (actP γ₂ y).1) =
        linearPart γ₁.1 ((γ₂.1 (q₁ + y.1) - q₁) - (actP γ₂ y).1) := by
      have ha := isom_apply_eq γ₁.1 (γ₂.1 (q₁ + y.1))
      have hb := isom_apply_eq γ₁.1 (q₁ + (actP γ₂ y).1)
      rw [ha, hb]
      have h1 : (linearPart γ₁.1 (γ₂.1 (q₁ + y.1)) + γ₁.1 0) -
          (linearPart γ₁.1 (q₁ + (actP γ₂ y).1) + γ₁.1 0) =
          linearPart γ₁.1 (γ₂.1 (q₁ + y.1)) - linearPart γ₁.1 (q₁ + (actP γ₂ y).1) := by abel
      rw [h1, ← map_sub]; congr 1; abel
    have h0 : pVp ((γ₁.1 (γ₂.1 (q₁ + y.1)) - q₁) - (γ₁.1 (q₁ + (actP γ₂ y).1) - q₁)) = 0 := by
      have hrew : (γ₁.1 (γ₂.1 (q₁ + y.1)) - q₁) - (γ₁.1 (q₁ + (actP γ₂ y).1) - q₁) =
          linearPart γ₁.1 ((γ₂.1 (q₁ + y.1) - q₁) - (actP γ₂ y).1) := by rw [← hsub]; abel
      rw [hrew]; change Vp.orthogonalProjectionOnto _ = 0
      rw [orthProj_eq_zero_iff]; intro u hu; rw [real_inner_comm]; exact hu.2 _ (hV_lin_inv γ₁ _ hdiff_V)
    rw [map_sub] at h0; exact sub_eq_zero.mp h0
  have : Finite (Γ ⧸ Γ₀) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (Γ ⧸ Γ₀) := Fintype.ofFinite (Γ ⧸ Γ₀)
  have hactP_coset : ∀ γ₁ γ₂ : Γ, (QuotientGroup.leftRel Γ₀).r γ₁ γ₂ →
      actP γ₁ 0 = actP γ₂ 0 := by
    intro γ₁ γ₂ hq
    have hmem : γ₁⁻¹ * γ₂ ∈ Γ₀ := QuotientGroup.leftRel_apply.mp hq
    have h0' : actP (γ₁⁻¹ * γ₂) 0 = 0 := hpVp_Γ₀ ⟨γ₁⁻¹ * γ₂, hmem⟩ 0
    have heq : actP γ₂ 0 = actP γ₁ 0 := by
      calc actP γ₂ 0 = actP (γ₁ * (γ₁⁻¹ * γ₂)) 0 := by simp
        _ = actP γ₁ (actP (γ₁⁻¹ * γ₂) 0) := hactP_mul _ _ _
        _ = actP γ₁ 0 := by rw [h0']
    exact heq.symm
  let cosetPt : (Γ ⧸ Γ₀) → Vp := Quotient.lift (fun γ => actP γ 0) hactP_coset
  let q' : Vp := ((Fintype.card (Γ ⧸ Γ₀) : ℝ)⁻¹) • ∑ c : Γ ⧸ Γ₀, cosetPt c
  have hq'_fix : ∀ γ : Γ, actP γ q' = q' := by
    intro γ
    have hcard_pos : (0 : ℝ) < (Fintype.card (Γ ⧸ Γ₀) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨QuotientGroup.mk 1⟩
    have hcard_ne : (Fintype.card (Γ ⧸ Γ₀) : ℝ) ≠ 0 := ne_of_gt hcard_pos
    rw [show actP γ q' = pVp (γ.1 q₁ - q₁) + ⟨linearPart γ.1 q'.1, hVp_lin_inv γ q'.1 q'.2⟩ from hpVp_act γ q']
    have hlin_sum : (⟨linearPart γ.1 q'.1, hVp_lin_inv γ q'.1 q'.2⟩ : Vp) =
        ((Fintype.card (Γ ⧸ Γ₀) : ℝ)⁻¹) • ∑ c : Γ ⧸ Γ₀,
          ⟨linearPart γ.1 (cosetPt c).1, hVp_lin_inv γ (cosetPt c).1 (cosetPt c).2⟩ := by
      apply Subtype.ext
      change linearPart γ.1 (((Fintype.card (Γ ⧸ Γ₀) : ℝ)⁻¹) • (∑ c : Γ ⧸ Γ₀, cosetPt c).1) = _
      rw [map_smul, AddSubmonoidClass.coe_finsetSum, map_sum]
      simp
    rw [hlin_sum]
    have hshift : pVp (γ.1 q₁ - q₁) =
        ((Fintype.card (Γ ⧸ Γ₀) : ℝ)⁻¹) • ∑ _c : Γ ⧸ Γ₀, pVp (γ.1 q₁ - q₁) := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hcard_ne, one_smul]
    conv_lhs => rw [hshift, ← smul_add, ← Finset.sum_add_distrib]
    congr 1
    let perm : Equiv.Perm (Γ ⧸ Γ₀) := Equiv.mulLeft (QuotientGroup.mk γ)
    refine Fintype.sum_equiv perm _ _ (fun c => ?_)
    induction c using Quotient.inductionOn' with
    | h δ =>
      change pVp (γ.1 q₁ - q₁) + ⟨linearPart γ.1 (actP δ 0).1, _⟩ = actP (γ * δ) 0
      rw [← hpVp_act γ (actP δ 0)]
      exact (hactP_mul γ δ 0).symm
  let x₀ : Euc n := q₁ + q'.1
  have hx₀_inv : ∀ γ ∈ Γ, ∀ v ∈ V, γ (x₀ + v) - x₀ ∈ V := by
    intro γ hγ v hv
    let g : Γ := ⟨γ, hγ⟩
    have h1 : γ (x₀ + v) - x₀ = (γ (q₁ + q'.1) - q₁) - q'.1 + linearPart γ v := by
      rw [isom_apply_eq γ (x₀ + v), isom_apply_eq γ (q₁ + q'.1), map_add]; simp only [x₀]; abel
    have h2 : (γ (q₁ + q'.1) - q₁) - q'.1 ∈ V := by
      have hp0 : pVp ((γ (q₁ + q'.1) - q₁) - q'.1) = 0 := by
        rw [map_sub]
        change actP g q' - Vp.orthogonalProjectionOnto q'.1 = 0
        rw [hq'_fix g, orthProj_self Vp q', sub_self]
      change Vp.orthogonalProjectionOnto _ = 0 at hp0
      rw [orthProj_eq_zero_iff] at hp0
      exact hV₀_in_Vp_perp_mem_V _ (V₀.sub_mem (hE₀_inv g q'.1 q'.2.1) q'.2.1) hp0
    rw [h1]; exact V.add_mem h2 (hV_lin_inv g v hv)
  let k : ℕ := Module.finrank ℝ V
  have hk : k ≤ n := by
    have := Submodule.finrank_le V; simpa [k, finrank_euclideanSpace_fin] using this
  let ι : V ≃ₗᵢ[ℝ] Euc k := submoduleIsoEuc V rfl
  let φ0Fun : Γ → (EucIsom k) := fun γ =>
    { toFun := fun y => ι ⟨γ.1 (x₀ + (ι.symm y).1) - x₀, hx₀_inv γ.1 γ.2 (ι.symm y).1 (ι.symm y).2⟩
      invFun := fun y => ι ⟨γ.1⁻¹ (x₀ + (ι.symm y).1) - x₀, hx₀_inv γ.1⁻¹ (Γ.inv_mem γ.2) (ι.symm y).1 (ι.symm y).2⟩
      left_inv := fun y => by
        have h1 : x₀ + (γ.1 (x₀ + (ι.symm y).1) - x₀) = γ.1 (x₀ + (ι.symm y).1) := by abel
        simp [h1]
      right_inv := fun y => by
        have h1 : x₀ + (γ.1⁻¹ (x₀ + (ι.symm y).1) - x₀) = γ.1⁻¹ (x₀ + (ι.symm y).1) := by abel
        simp [h1]
      isometry_toFun := Isometry.of_dist_eq fun y₁ y₂ => by
        rw [ι.dist_map]
        change dist (γ.1 (x₀ + (ι.symm y₁).1) - x₀) (γ.1 (x₀ + (ι.symm y₂).1) - x₀) = dist y₁ y₂
        rw [dist_sub_right, γ.1.dist_eq, dist_add_left]
        exact ι.symm.dist_map y₁ y₂ }
  let φ0 : Γ →* EucIsom k :=
    { toFun := φ0Fun
      map_one' := by apply IsometryEquiv.ext; intro y; simp [φ0Fun]
      map_mul' := fun γ₁ γ₂ => by
        apply IsometryEquiv.ext; intro y
        change ι ⟨(γ₁ * γ₂).1 (x₀ + (ι.symm y).1) - x₀, _⟩ =
          ι ⟨γ₁.1 (x₀ + (ι.symm (ι ⟨γ₂.1 (x₀ + (ι.symm y).1) - x₀, _⟩)).1) - x₀, _⟩
        congr 1; apply Subtype.ext; simp }
  let Γbar : Subgroup (EucIsom k) := φ0.range
  let φ : Γ →* Γbar := φ0.rangeRestrict
  have hφ_surj : Function.Surjective φ := φ0.rangeRestrict_surjective
  have hφ_ker_iff : ∀ γ : Γ, γ ∈ φ.ker ↔ ∀ v ∈ V, γ.1 (x₀ + v) = x₀ + v := by
    intro γ
    constructor
    · intro hker v hv
      have h1 : φ0 γ (ι ⟨v, hv⟩) = ι ⟨v, hv⟩ := congrArg (fun f : Γbar => f.1 (ι ⟨v, hv⟩)) hker
      have h2 : γ.1 (x₀ + v) - x₀ = v := by
        have h3 : (⟨γ.1 (x₀ + (ι.symm (ι ⟨v, hv⟩)).1) - x₀, hx₀_inv γ.1 γ.2 (ι.symm (ι ⟨v, hv⟩)).1 (ι.symm (ι ⟨v, hv⟩)).2⟩ : V) = ⟨v, hv⟩ :=
          ι.injective h1
        have h4 := congrArg Subtype.val h3
        simpa using h4
      exact eq_add_of_sub_eq' h2
    · intro hfix
      apply Subtype.ext; apply IsometryEquiv.ext; intro y
      change ι ⟨γ.1 (x₀ + (ι.symm y).1) - x₀, _⟩ = y
      have h1 : (⟨γ.1 (x₀ + (ι.symm y).1) - x₀, hx₀_inv γ.1 γ.2 (ι.symm y).1 (ι.symm y).2⟩ : V) = ι.symm y := by
        apply Subtype.ext; change γ.1 (x₀ + (ι.symm y).1) - x₀ = (ι.symm y).1
        rw [hfix (ι.symm y).1 (ι.symm y).2]; abel
      rw [h1]; exact ι.apply_symm_apply y
  have hφ_ker_fin : (φ.ker : Set Γ).Finite := by
    refine (pointStab_finite hdisc x₀).subset fun γ hγ => ?_
    change γ.1 x₀ = x₀
    have := (hφ_ker_iff γ).mp hγ 0 V.zero_mem
    simpa using this
  have hφ0_Γ₀ : ∀ g : Γ₀, φ0 g.1 = transIsom (ι ⟨τ g, Submodule.subset_span ⟨g, rfl⟩⟩) := by
    intro g
    apply IsometryEquiv.ext; intro z
    change ι ⟨g.1.1 (x₀ + (ι.symm z).1) - x₀, _⟩ = z + ι ⟨τ g, _⟩
    have hmem : q'.1 + (ι.symm z).1 ∈ V₀ := V₀.add_mem q'.2.1 (hV_le_V₀ (ι.symm z).2)
    have hact := hτ_act g (q'.1 + (ι.symm z).1) hmem
    have h2 : (⟨g.1.1 (x₀ + (ι.symm z).1) - x₀, hx₀_inv g.1.1 g.1.2 (ι.symm z).1 (ι.symm z).2⟩ : V) =
        ι.symm z + ⟨τ g, Submodule.subset_span ⟨g, rfl⟩⟩ := by
      apply Subtype.ext
      change g.1.1 (x₀ + (ι.symm z).1) - x₀ = (ι.symm z).1 + τ g
      simp only [x₀]; rw [add_assoc, hact]; abel
    rw [h2, map_add, ι.apply_symm_apply]
  have hΓbar_cryst : IsCocompactCryst Γbar := by
    refine ⟨?_, ?_, ?_⟩
    · intro R
      have hsub : (Subtype.val '' {γb : Γbar | ‖γb.1 0‖ ≤ R}) ⊆
          (fun γ : Γ => φ0 γ) '' {γ : Γ | ‖γ.1 0‖ ≤ R + 2 * ‖x₀‖} := by
        rintro _ ⟨⟨f, ⟨γ, rfl⟩⟩, hR, rfl⟩
        refine ⟨γ, ?_, rfl⟩
        change ‖φ0 γ 0‖ ≤ R at hR
        have hnorm : ‖γ.1 x₀ - x₀‖ ≤ R := by
          have h0 : φ0 γ 0 = ι ⟨γ.1 x₀ - x₀, by simpa using hx₀_inv γ.1 γ.2 0 V.zero_mem⟩ := by
            simp [φ0, φ0Fun]
          have hn : ‖φ0 γ 0‖ = ‖γ.1 x₀ - x₀‖ := by rw [h0, ι.norm_map]; rfl
          rwa [← hn]
        have hd : ‖γ.1 0 - γ.1 x₀‖ = ‖x₀‖ := by
          have := γ.1.dist_eq 0 x₀; simpa [dist_eq_norm, norm_neg] using this
        have htri1 := norm_add_le (γ.1 0 - γ.1 x₀) (γ.1 x₀ - x₀)
        have htri2 := norm_add_le ((γ.1 0 - γ.1 x₀) + (γ.1 x₀ - x₀)) x₀
        have heq0 : (γ.1 0 - γ.1 x₀) + (γ.1 x₀ - x₀) + x₀ = γ.1 0 := by abel
        rw [heq0] at htri2
        change ‖γ.1 0‖ ≤ R + 2 * ‖x₀‖
        linarith
      exact (((hdisc (R + 2 * ‖x₀‖)).image _).subset hsub).of_finite_image Subtype.val_injective.injOn
    · rw [eq_top_iff]
      intro y _
      have hlin_span : ∀ v : V, ι v ∈ Submodule.span ℝ (transLattice Γbar : Set (Euc k)) := by
        intro ⟨v, hv⟩
        induction hv using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨g, rfl⟩
          exact Submodule.subset_span ⟨g.1, hφ0_Γ₀ g⟩
        | zero => change ι 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _
        | add a b ha hb iha ihb =>
          change ι (⟨a, ha⟩ + ⟨b, hb⟩) ∈ _; rw [map_add]; exact Submodule.add_mem _ iha ihb
        | smul c a ha iha =>
          change ι (c • ⟨a, ha⟩) ∈ _; rw [map_smul]; exact Submodule.smul_mem _ c iha
      simpa using hlin_span (ι.symm y)
    · have hker_G0 : ∀ g ∈ Γ₀, linearPart (φ0 g) = 1 := fun g hg => by
        rw [hφ0_Γ₀ ⟨g, hg⟩, linearPart_transIsom]
      have hdesc : ∀ γ₁ γ₂ : Γ, (QuotientGroup.leftRel Γ₀).r γ₁ γ₂ →
          linearPart (φ0 γ₁) = linearPart (φ0 γ₂) := by
        intro γ₁ γ₂ hq
        have h1 := hker_G0 (γ₁⁻¹ * γ₂) (QuotientGroup.leftRel_apply.mp hq)
        rw [map_mul, map_mul, map_inv, map_inv] at h1
        exact inv_mul_eq_one.mp h1
      let qLin : (Γ ⧸ Γ₀) → Orth k := Quotient.lift (fun γ => linearPart (φ0 γ)) hdesc
      refine (Set.finite_univ.image qLin).subset ?_
      rintro g ⟨f, ⟨γ, rfl⟩, rfl⟩
      exact ⟨QuotientGroup.mk γ, trivial, rfl⟩
  let eqv := maxFiniteClassesEquivOfSurj φ hφ_surj hφ_ker_fin
  have hfin_iff : Finite (MaxFiniteClasses Γ) ↔ Finite (MaxFiniteClasses Γbar) :=
    ⟨fun _ => Finite.of_equiv _ eqv, fun _ => Finite.of_equiv _ eqv.symm⟩
  have hM_eq : M Γ = M Γbar := Nat.card_congr eqv
  have hlin_φ : ∀ (γ : Γ) (v : V), linearPart (φ0 γ) (ι v) = ι ⟨linearPart γ.1 v.1, hV_lin_inv γ v.1 v.2⟩ := by
    intro γ v
    have h1 : φ0 γ (ι v) - φ0 γ 0 = ι ⟨linearPart γ.1 v.1, hV_lin_inv γ v.1 v.2⟩ := by
      change ι ⟨γ.1 (x₀ + (ι.symm (ι v)).1) - x₀, _⟩ - ι ⟨γ.1 (x₀ + (ι.symm 0).1) - x₀, _⟩ = _
      rw [← map_sub]; congr 1; apply Subtype.ext
      change (γ.1 (x₀ + (ι.symm (ι v)).1) - x₀) - (γ.1 (x₀ + (ι.symm 0).1) - x₀) = linearPart γ.1 v.1
      simp only [LinearIsometryEquiv.symm_apply_apply, map_zero, Submodule.coe_zero, add_zero]
      rw [isom_apply_eq γ.1 (x₀ + v.1), isom_apply_eq γ.1 x₀, map_add (linearPart γ.1)]; abel
    simpa [linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply] using h1
  have hdim_le : ∀ c : MaxFiniteClasses Γ, classDim c ≤ classDim (eqv c) + (n - k) := by
    intro c
    induction c using Quotient.inductionOn' with
    | h F =>
      change fixDim F.1 ≤ fixDim (F.1.map φ) + (n - k)
      let L : fixDir F.1 →ₗ[ℝ] Vᗮ := Vᗮ.orthogonalProjectionOnto.toLinearMap.comp (fixDir F.1).subtype
      have hker_le : Module.finrank ℝ (LinearMap.ker L) ≤ fixDim (F.1.map φ) := by
        let j : LinearMap.ker L →ₗ[ℝ] fixDir (F.1.map φ) :=
          { toFun := fun w =>
              have hwV : w.1.1 ∈ V := by
                have h0 : Vᗮ.orthogonalProjectionOnto w.1.1 = 0 := LinearMap.mem_ker.mp w.2
                rw [orthProj_eq_zero_iff, Submodule.orthogonal_orthogonal] at h0; exact h0
              ⟨ι ⟨w.1.1, hwV⟩, by
                rintro _ ⟨g, hg, rfl⟩
                change linearPart (φ0 g) (ι ⟨w.1.1, hwV⟩) = ι ⟨w.1.1, hwV⟩
                rw [hlin_φ]; congr 1; apply Subtype.ext; exact w.1.2 g hg⟩
            map_add' := fun x y => by apply Subtype.ext; simp [← map_add]
            map_smul' := fun c x => by apply Subtype.ext; simp [← map_smul] }
        have hj_inj : Function.Injective j := fun x y hxy => by
          have h1 : x.1.1 = y.1.1 :=
            congrArg (Subtype.val : V → Euc n) (ι.injective (congrArg Subtype.val hxy))
          exact Subtype.ext (Subtype.ext h1)
        exact LinearMap.finrank_le_finrank_of_injective hj_inj
      have hrng_le : Module.finrank ℝ (LinearMap.range L) ≤ n - k := by
        have h1 : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ Vᗮ := Submodule.finrank_le _
        have h2 : Module.finrank ℝ V + Module.finrank ℝ Vᗮ = n := by
          have := Submodule.finrank_add_finrank_orthogonal V; simpa [finrank_euclideanSpace_fin] using this
        omega
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      change Module.finrank ℝ (fixDir F.1) ≤ fixDim (F.1.map φ) + (n - k)
      omega
  have hW_le : W Γ ≤ 2 ^ (n - k) * W Γbar := by
    have : Finite (MaxFiniteClasses Γbar) := LaneB.finite_maxFiniteClasses_of_cocompact hΓbar_cryst
    have : Finite (MaxFiniteClasses Γ) := hfin_iff.mpr inferInstance
    let _ : Fintype (MaxFiniteClasses Γ) := Fintype.ofFinite _
    let _ : Fintype (MaxFiniteClasses Γbar) := Fintype.ofFinite _
    rw [W, W, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
    calc ∑ c : MaxFiniteClasses Γ, 2 ^ classDim c
        ≤ ∑ c : MaxFiniteClasses Γ, 2 ^ (classDim (eqv c) + (n - k)) :=
          Finset.sum_le_sum fun c _ => Nat.pow_le_pow_right (by norm_num) (hdim_le c)
      _ = ∑ c : MaxFiniteClasses Γ, 2 ^ (n - k) * 2 ^ classDim (eqv c) :=
          Finset.sum_congr rfl fun c _ => by rw [pow_add, mul_comm]
      _ = ∑ cb : MaxFiniteClasses Γbar, 2 ^ (n - k) * 2 ^ classDim cb :=
          Fintype.sum_equiv eqv _ _ (fun _ => rfl)
  have hkn_cryst : k = n → IsCocompactCryst Γ := by
    intro hkn
    have hVtop : V = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa [k, finrank_euclideanSpace_fin] using hkn)
    have htr_sub : ∀ w ∈ transLattice Γbar, (ι.symm w).1 ∈ transLattice Γ := by
      intro w hw
      rcases hw with ⟨γ, hγ⟩
      have hlin : linearPart γ.1 = 1 := by
        apply LinearIsometryEquiv.ext; intro v
        have hv : v ∈ V := hVtop ▸ Submodule.mem_top
        have h1 : linearPart (φ0 γ) (ι ⟨v, hv⟩) = ι ⟨v, hv⟩ := by rw [hγ, linearPart_transIsom]; rfl
        rw [hlin_φ γ ⟨v, hv⟩] at h1
        exact congrArg Subtype.val (ι.injective h1)
      have hγ0 : γ.1 x₀ - x₀ = (ι.symm w).1 := by
        have h1 : φ0 γ 0 = w := by rw [hγ]; simp
        have h2 : φ0 γ 0 = ι ⟨γ.1 x₀ - x₀, by simpa using hx₀_inv γ.1 γ.2 0 V.zero_mem⟩ := by
          simp [φ0, φ0Fun]
        have := congrArg ι.symm (h2.symm.trans h1)
        simpa using congrArg Subtype.val this
      have hγ_eq : γ.1 = transIsom (ι.symm w).1 := by
        apply IsometryEquiv.ext; intro x
        have h1 := isom_apply_eq γ.1 x
        have h2 := isom_apply_eq γ.1 x₀
        rw [hlin] at h1 h2
        have hx0 : γ.1 0 = (ι.symm w).1 := by
          have : x₀ + γ.1 0 = γ.1 x₀ := by simpa using h2.symm
          rw [← hγ0, ← this]; abel
        rw [h1, hx0]; simp
      show transIsom (ι.symm w).1 ∈ Γ
      rw [← hγ_eq]; exact γ.2
    refine ⟨hdisc, ?_, ?_⟩
    · rw [eq_top_iff]
      intro v _
      have hv_mem : ι ⟨v, hVtop ▸ Submodule.mem_top⟩ ∈ Submodule.span ℝ (transLattice Γbar : Set (Euc k)) :=
        hΓbar_cryst.2.1 ▸ Submodule.mem_top
      have hmap : ∀ u ∈ Submodule.span ℝ (transLattice Γbar : Set (Euc k)),
          (ι.symm u).1 ∈ Submodule.span ℝ (transLattice Γ : Set (Euc n)) := by
        intro u hu
        induction hu using Submodule.span_induction with
        | mem w hw => exact Submodule.subset_span (htr_sub w hw)
        | zero => simp
        | add a b _ _ iha ihb =>
          rw [map_add]; exact Submodule.add_mem _ iha ihb
        | smul c a _ iha =>
          change (ι.symm (c • a)).1 ∈ _; rw [map_smul]; exact Submodule.smul_mem _ c iha
      simpa using hmap _ hv_mem
    · let eTop : Euc n ≃ₗᵢ[ℝ] V :=
        { toFun := fun x => ⟨x, hVtop ▸ Submodule.mem_top⟩
          invFun := fun x => x.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          norm_map' := fun _ => rfl }
      let liftOrth : Orth k → Orth n := fun g => ((eTop.trans ι).trans g).trans (eTop.trans ι).symm
      refine (hΓbar_cryst.2.2.image liftOrth).subset ?_
      rintro g ⟨f, hf, rfl⟩
      refine ⟨linearPart (φ0 ⟨f, hf⟩), ⟨φ0 ⟨f, hf⟩, ⟨⟨f, hf⟩, rfl⟩, rfl⟩, ?_⟩
      apply LinearIsometryEquiv.ext; intro v
      have hv : v ∈ V := hVtop ▸ Submodule.mem_top
      change (ι.symm (linearPart (φ0 ⟨f, hf⟩) (ι ⟨v, hv⟩))).1 = linearPart f v
      rw [hlin_φ ⟨f, hf⟩ ⟨v, hv⟩]; simp
  exact ⟨k, hk, x₀, V, Γbar, φ, rfl, hx₀_inv, hφ_ker_iff, hΓbar_cryst, hφ_surj,
    hφ_ker_fin, hfin_iff, hM_eq, hW_le, hkn_cryst⟩

theorem thm_2_1_cocompact_proved {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hdisc : IsDiscreteIsomGroup Γ)
    (hBZ : BieberbachZassenhausProp n Γ) :
    ∃ (k : ℕ) (_ : k ≤ n) (x₀ : Euc n) (V : Submodule ℝ (Euc n))
      (Γbar : Subgroup (EucIsom k)) (φ : Γ →* Γbar),
      Module.finrank ℝ V = k ∧
      (∀ γ ∈ Γ, ∀ v ∈ V, γ (x₀ + v) - x₀ ∈ V) ∧
      (∀ γ : Γ, γ ∈ φ.ker ↔ ∀ v ∈ V, γ.1 (x₀ + v) = x₀ + v) ∧
      IsCocompactCryst Γbar ∧
      Function.Surjective φ ∧
      (φ.ker : Set Γ).Finite ∧
      (Finite (MaxFiniteClasses Γ) ↔ Finite (MaxFiniteClasses Γbar)) ∧
      M Γ = M Γbar ∧
      W Γ ≤ 2 ^ (n - k) * W Γbar ∧
      (IHM n → Finite (MaxFiniteClasses Γ) → M Γ = 2 ^ n →
        k = n ∧ IsCocompactCryst Γ) := by
  rcases thm_2_1_cocompact_core Γ hdisc hBZ with
    ⟨k, hk, x₀, V, Γbar, φ, hdim, hinv, hker_iff, hΓbar, hsurj, hker_fin, hfin_iff, hM, hW, hkn⟩
  refine ⟨k, hk, x₀, V, Γbar, φ, hdim, hinv, hker_iff, hΓbar, hsurj, hker_fin, hfin_iff, hM, hW, ?_⟩
  intro hIHM _ hMeq
  have hkeq : k = n := by
    by_contra hne
    have hlt : k < n := lt_of_le_of_ne hk hne
    have hle : M Γbar ≤ 2 ^ k := (hIHM k hlt Γbar hΓbar).2
    have hpow : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hlt
    omega
  exact ⟨hkeq, hkn hkeq⟩

private lemma dim0_cocompact_MW (Γ : Subgroup (EucIsom 0)) :
    Finite (MaxFiniteClasses Γ) ∧ M Γ = 1 ∧ W Γ = 1 := by
  have hsub : Subsingleton (EucIsom 0) :=
    ⟨fun f g => IsometryEquiv.ext fun x => Subsingleton.elim _ _⟩
  have htf : IsTorsionFree Γ := fun γ _ => Subtype.ext (Subsingleton.elim γ.1 1)
  have h := torsionFree_MW Γ htf
  simpa using h

theorem thm_1_1_cocompact_n_le_5_proved {n : ℕ} (hn : n ≤ 5) (Γ : Subgroup (EucIsom n))
    (hdisc : IsDiscreteIsomGroup Γ)
    (hBZ : BieberbachZassenhausProp n Γ)
    (hBBNWZ : BBNWZCensusDim2to4Prop)
    (hfin : Finite (MaxFiniteClasses Γ))
    (hM : M Γ = 2 ^ n) :
    IsCocompactCryst Γ := by
  have hIHM : IHM n := by
    intro d hd Δ hΔ
    by_cases hd0 : d = 0
    · subst hd0; exact ⟨(dim0_cocompact_MW Δ).1, by rw [(dim0_cocompact_MW Δ).2.1]; norm_num⟩
    · by_cases hd1 : d = 1
      · subst hd1
        have h1 := thm_1_4_dim1_exact_proved.1 Δ hΔ
        exact ⟨h1.1, h1.2.1⟩
      · have h24 := hBBNWZ d (by omega) (by omega) Δ hΔ
        exact ⟨h24.1, h24.2.1⟩
  rcases thm_2_1_cocompact_proved Γ hdisc hBZ with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrig⟩
  exact (hrig hIHM hfin hM).2

theorem thm_1_4_lowdim_n_le_4_proved {n : ℕ} (hn : n ≤ 4) (Γ : Subgroup (EucIsom n))
    (hdisc : IsDiscreteIsomGroup Γ)
    (hBZ : BieberbachZassenhausProp n Γ)
    (hBBNWZ : BBNWZCensusDim2to4Prop) :
    Finite (MaxFiniteClasses Γ) ∧
    M Γ ≤ 2 ^ n ∧
    W Γ ≤ 2 ^ n ∧
    (M Γ = 2 ^ n → ∀ c : MaxFiniteClasses Γ, classDim c = 0) := by
  rcases thm_2_1_cocompact_proved Γ hdisc hBZ with
    ⟨k, hk, _, _, Γbar, _, _, _, _, hΓbar, _, _, hfin_iff, hM, hW, _⟩
  have hbar : Finite (MaxFiniteClasses Γbar) ∧ M Γbar ≤ 2 ^ k ∧ W Γbar ≤ 2 ^ k := by
    by_cases hk0 : k = 0
    · subst hk0
      have h0 := dim0_cocompact_MW Γbar
      exact ⟨h0.1, by rw [h0.2.1]; norm_num, by rw [h0.2.2]; norm_num⟩
    · by_cases hk1 : k = 1
      · subst hk1
        have h1 := thm_1_4_dim1_exact_proved.1 Γbar hΓbar
        exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
      · have h24 := hBBNWZ k (by omega) (by omega) Γbar hΓbar
        exact ⟨h24.1, h24.2.1, h24.2.2.1⟩
  have hfin : Finite (MaxFiniteClasses Γ) := hfin_iff.mpr hbar.1
  have hMle : M Γ ≤ 2 ^ n := by
    rw [hM]; exact hbar.2.1.trans (Nat.pow_le_pow_right (by norm_num) hk)
  have hWle : W Γ ≤ 2 ^ n := by
    calc W Γ ≤ 2 ^ (n - k) * W Γbar := hW
      _ ≤ 2 ^ (n - k) * 2 ^ k := Nat.mul_le_mul_left _ hbar.2.2
      _ = 2 ^ ((n - k) + k) := (pow_add 2 (n - k) k).symm
      _ = 2 ^ n := by rw [Nat.sub_add_cancel hk]
  refine ⟨hfin, hMle, hWle, fun hMeq => (basic_equality_rigidity_proved Γ hfin hMeq hWle).1⟩

end LebedevaOrbifolds.Proofs
