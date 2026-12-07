module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Basic
public import LebedevaOrbifolds.Defs.Constructions
public import LebedevaOrbifolds.Proofs.LaneBHelpers
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

@[expose] public section

/-!
# Proofs of Conjecture 4.3 Explicit Lower-Bound Families (C31, C32, C33)

This module proves the three explicit lower-bound crystallographic families
from Section 4 (Conjecture 4.3):
1. Imprimitive monomial family `ℤ^n ⋊ (C_2^n ⋊ C_n)` (`W ≥ N ≥ 2^n / n`).
2. Cyclotomic family `ℤ[ζ_p] ⋊ D_{2p}` (`W ≥ N ≥ 2^n / (2n + 2)`).
3. Steinberg root-lattice family `A_p ⋊ (PSL_2(p) × {±I_p})` (`W ≥ N ≥ 2^{p+1} / (p(p^2 - 1))`).
-/

namespace LebedevaOrbifolds.Proofs

open LebedevaOrbifolds LebedevaOrbifolds.Proofs.LaneB

/-! ### 0. Shared Split-Extension Helpers -/

theorem linearPart_toIsometryEquiv {n : ℕ} (g : Orth n) :
    linearPart g.toIsometryEquiv = g := by
  ext x; simp [linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply]

/-- Split crystallographic group `L ⋊ G ≤ Isom(E^n)` built from a `G`-invariant
`AddSubgroup` `L` and a subgroup `G ≤ O(n)`. -/
def splitCrystGroup {n : ℕ} (L : AddSubgroup (Euc n)) (G : Subgroup (Orth n))
    (hinv : ∀ g ∈ G, ∀ v ∈ L, g v ∈ L) : Subgroup (EucIsom n) where
  carrier := {γ : EucIsom n | linearPart γ ∈ G ∧ γ 0 ∈ L}
  one_mem' := ⟨by rw [map_one]; exact G.one_mem, L.zero_mem⟩
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · rw [map_mul]; exact G.mul_mem ha.1 hb.1
    · change a (b 0) ∈ L
      rw [isom_apply_eq a (b 0)]
      exact L.add_mem (hinv _ ha.1 _ hb.2) ha.2
  inv_mem' {a} ha := by
    refine ⟨?_, ?_⟩
    · rw [map_inv]; exact G.inv_mem ha.1
    · have h0 : a (a⁻¹ 0) = 0 := a.apply_symm_apply 0
      rw [isom_apply_eq a (a⁻¹ 0)] at h0
      have h1 : linearPart a (a⁻¹ 0) = -(a 0) := eq_neg_of_add_eq_zero_left h0
      have h2 : a⁻¹ 0 = (linearPart a)⁻¹ (-(a 0)) := by
        rw [← h1]; exact ((linearPart a).symm_apply_apply (a⁻¹ 0)).symm
      rw [h2]
      exact hinv _ (G.inv_mem ha.1) _ (L.neg_mem ha.2)

theorem transLattice_splitCrystGroup {n : ℕ} (L : AddSubgroup (Euc n)) (G : Subgroup (Orth n))
    (hinv : ∀ g ∈ G, ∀ v ∈ L, g v ∈ L) :
    transLattice (splitCrystGroup L G hinv) = L := by
  ext v
  show (linearPart (transIsom v) ∈ G ∧ transIsom v 0 ∈ L) ↔ v ∈ L
  simp [linearPart_transIsom, G.one_mem, transIsom_apply]

theorem pointGroup_splitCrystGroup {n : ℕ} (L : AddSubgroup (Euc n)) (G : Subgroup (Orth n))
    (hinv : ∀ g ∈ G, ∀ v ∈ L, g v ∈ L) :
    pointGroup (splitCrystGroup L G hinv) = G := by
  ext g
  constructor
  · rintro ⟨γ, hγ, rfl⟩; exact hγ.1
  · intro hg
    refine ⟨g.toIsometryEquiv, ⟨?_, ?_⟩, linearPart_toIsometryEquiv g⟩
    · rwa [linearPart_toIsometryEquiv]
    · show g 0 ∈ L; rw [map_zero]; exact L.zero_mem

theorem mem_splitCrystGroup_of_mem_G {n : ℕ} {L : AddSubgroup (Euc n)} {G : Subgroup (Orth n)}
    {hinv : ∀ g ∈ G, ∀ v ∈ L, g v ∈ L} {g : Orth n} (hg : g ∈ G) :
    g.toIsometryEquiv ∈ splitCrystGroup L G hinv :=
  ⟨by rwa [linearPart_toIsometryEquiv], by show g 0 ∈ L; rw [map_zero]; exact L.zero_mem⟩

theorem isCocompactCryst_splitCrystGroup {n : ℕ} (L : AddSubgroup (Euc n)) (G : Subgroup (Orth n))
    (hinv : ∀ g ∈ G, ∀ v ∈ L, g v ∈ L)
    (hLdisc : ∀ R : ℝ, {v : Euc n | v ∈ L ∧ ‖v‖ ≤ R}.Finite)
    (hLspan : Submodule.span ℝ (L : Set (Euc n)) = ⊤)
    (hGfin : (G : Set (Orth n)).Finite) :
    IsCocompactCryst (splitCrystGroup L G hinv) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R
    have hfinP : ((G : Set (Orth n)) ×ˢ {v : Euc n | v ∈ L ∧ ‖v‖ ≤ R}).Finite :=
      hGfin.prod (hLdisc R)
    let f : splitCrystGroup L G hinv → Orth n × Euc n := fun γ => (linearPart γ.1, γ.1 0)
    have hfinj : Function.Injective f := fun a b hab => by
      have h1 : linearPart a.1 = linearPart b.1 := congrArg Prod.fst hab
      have h2 : a.1 0 = b.1 0 := congrArg Prod.snd hab
      apply Subtype.ext
      apply IsometryEquiv.ext
      intro x
      rw [isom_apply_eq a.1 x, isom_apply_eq b.1 x, h1, h2]
    refine Set.Finite.of_finite_image (f := f) ?_ hfinj.injOn
    apply hfinP.subset
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨γ.2.1, γ.2.2, hγ⟩
  · rw [transLattice_splitCrystGroup]; exact hLspan
  · rw [pointGroup_splitCrystGroup]; exact hGfin

theorem isom_eq_trans_mul_linear {n : ℕ} (γ : EucIsom n) :
    γ = transIsom (γ 0) * (linearPart γ).toIsometryEquiv := by
  apply IsometryEquiv.ext
  intro x
  rw [isom_apply_eq γ x]
  change linearPart γ x + γ 0 = (linearPart γ x) + γ 0
  rfl

/-- Any `ℤ`-span of an `ℝ`-basis `b` of `Euc n` is discrete (bounded subsets are finite)
and spans `⊤` over `ℝ`. -/
theorem zspan_basis_disc_and_span {n : ℕ} (b : Module.Basis (Fin n) ℝ (Euc n)) :
    (∀ R : ℝ, {v : Euc n | v ∈ Submodule.span ℤ (Set.range b) ∧ ‖v‖ ≤ R}.Finite) ∧
    Submodule.span ℝ ((Submodule.span ℤ (Set.range b) : Submodule ℤ (Euc n)) : Set (Euc n)) = ⊤ := by
  constructor
  · intro R
    let L : Submodule ℤ (Euc n) := Submodule.span ℤ (Set.range b)
    have hdisc : DiscreteTopology L := inferInstance
    have hcl : IsClosed (L : Set (Euc n)) := by
      have : DiscreteTopology L.toAddSubgroup := hdisc
      exact AddSubgroup.isClosed_of_discreteTopology (U := L.toAddSubgroup)
    have hfin := Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      (Metric.isBounded_closedBall (x := (0 : Euc n)) (r := R)) hcl
    refine hfin.subset ?_
    intro v ⟨hvL, hvn⟩
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hvn, hvL⟩
  · rw [eq_top_iff]
    rw [← b.span_eq]
    exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)

theorem negOrth_mul_comm {n : ℕ} (g : Orth n) : negOrth n * g = g * negOrth n := by
  apply LinearIsometryEquiv.ext
  intro x
  change -(g x) = g (-x)
  exact (map_neg g x).symm

theorem negOrth_mul_self {n : ℕ} : negOrth n * negOrth n = 1 := by
  apply LinearIsometryEquiv.ext
  intro x
  change -(-x) = x
  exact neg_neg x

theorem negOrth_two_torsion_split {n : ℕ} {L : AddSubgroup (Euc n)} {G : Subgroup (Orth n)}
    {hinv : ∀ g ∈ G, ∀ v ∈ L, g v ∈ L}
    (hΓ : IsCocompactCryst (splitCrystGroup L G hinv))
    (hn : 1 ≤ n) (hnegG : negOrth n ∈ G) :
    2 * 2 ^ n ≤ Nat.card G * N (splitCrystGroup L G hinv) := by
  set Γ := splitCrystGroup L G hinv
  have hnegΓ : (negOrth n).toIsometryEquiv ∈ Γ := mem_splitCrystGroup_of_mem_G hnegG
  have hnegPG : negOrth n ∈ pointGroup Γ := by
    rw [pointGroup_splitCrystGroup]; exact hnegG
  let K : Subgroup (pointGroup Γ) := Subgroup.closure ({⟨negOrth n, hnegPG⟩} : Set (pointGroup Γ))
  have hneg_ne : (⟨negOrth n, hnegPG⟩ : pointGroup Γ) ≠ 1 := by
    intro h
    have h1 : negOrth n = 1 := congrArg Subtype.val h
    let e0 : Euc n := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have h2 : (negOrth n) e0 = e0 := congrArg (fun f : Orth n => f e0) h1
    have h3 : (-(e0) : Euc n) ⟨0, by omega⟩ = e0 ⟨0, by omega⟩ :=
      congrArg (fun v : Euc n => v ⟨0, by omega⟩) h2
    simp [e0] at h3
    linarith
  have : Finite (pointGroup Γ) := hΓ.2.2.to_subtype
  have : Finite K := inferInstance
  have hK2 : 2 ≤ Nat.card K := by
    let f : Bool → K := fun b =>
      if b then ⟨⟨negOrth n, hnegPG⟩, Subgroup.subset_closure rfl⟩ else ⟨1, K.one_mem⟩
    have hfinj : Function.Injective f := by
      intro a b hab
      cases a <;> cases b
      · rfl
      · exfalso; exact hneg_ne (congrArg Subtype.val hab).symm
      · exfalso; exact hneg_ne (congrArg Subtype.val hab)
      · rfl
    simpa using Nat.card_le_card_of_injective f hfinj
  have hK_mem : ∀ k ∈ K, k.1 = 1 ∨ k.1 = negOrth n := by
    intro k hk
    refine Subgroup.closure_induction (p := fun x _ => x.1 = 1 ∨ x.1 = negOrth n)
      (fun x hx => Or.inr (congrArg Subtype.val hx))
      (Or.inl rfl)
      (fun x y _ _ hx hy => by
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · left; change x.1 * y.1 = 1; rw [hx, hy, mul_one]
        · right; change x.1 * y.1 = negOrth n; rw [hx, hy, one_mul]
        · right; change x.1 * y.1 = negOrth n; rw [hx, hy, mul_one]
        · left; change x.1 * y.1 = 1; rw [hx, hy, negOrth_mul_self])
      (fun x _ hx => by
        rcases hx with hx | hx
        · left; change x.1⁻¹ = 1; rw [hx, inv_one]
        · right; change x.1⁻¹ = negOrth n
          rw [hx]; exact inv_eq_of_mul_eq_one_right negOrth_mul_self)
      hk
  have hK_split : ∀ k ∈ K, k.1.toIsometryEquiv ∈ Γ := fun k _ => by
    have hkG : k.1 ∈ G := by rw [← pointGroup_splitCrystGroup L G hinv]; exact k.2
    exact mem_splitCrystGroup_of_mem_G hkG
  have hK_act : ∀ k ∈ K, ∀ v ∈ transLattice Γ,
      k.1 ((1 / 2 : ℝ) • v) - (1 / 2 : ℝ) • v ∈ transLattice Γ := by
    intro k hk v hv
    rcases hK_mem k hk with h1 | hnegk
    · rw [h1]; simp [(transLattice Γ).zero_mem]
    · rw [hnegk]
      have heq : negOrth n ((1 / 2 : ℝ) • v) - (1 / 2 : ℝ) • v = -v := by
        change -((1 / 2 : ℝ) • v) - (1 / 2 : ℝ) • v = -v
        rw [sub_eq_add_neg, ← neg_add, ← add_smul]
        norm_num
      rw [heq]
      exact (transLattice Γ).neg_mem hv
  have hbound := negOrth_two_torsion_lower_bound hΓ hnegΓ K hK_split hK_act
  have hGcard : Nat.card (pointGroup Γ) = Nat.card G := by
    rw [pointGroup_splitCrystGroup]
  rw [hGcard] at hbound
  exact (Nat.mul_le_mul_right (2 ^ n) hK2).trans hbound

/-! ### 1. Family 1: Imprimitive Monomial Group `ℤ^n ⋊ (C_2^n ⋊ C_n)` (C31) -/

/-- Standard integer lattice `ℤ^n` as an `AddSubgroup (Euc n)`. -/
def znAddSubgroup (n : ℕ) : AddSubgroup (Euc n) where
  carrier := znLattice n
  zero_mem' i := ⟨0, by simp⟩
  add_mem' {u v} hu hv i := by
    rcases hu i with ⟨a, ha⟩
    rcases hv i with ⟨b, hb⟩
    exact ⟨a + b, by simp [ha, hb]⟩
  neg_mem' {v} hv i := by
    rcases hv i with ⟨a, ha⟩
    exact ⟨-a, by simp [ha]⟩

theorem znAddSubgroup_eq_zspan (n : ℕ) :
    (znAddSubgroup n : Set (Euc n)) =
      (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) : Set (Euc n)) := by
  ext v
  constructor
  · intro hv
    choose k hk using hv
    have hv_eq : v = ∑ i : Fin n, (k i : ℤ) • (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i := by
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      have hterm : ∀ x : Fin n,
          ((k x : ℤ) • (EuclideanSpace.basisFun (Fin n) ℝ).toBasis x).ofLp i =
            if i = x then (k x : ℝ) else 0 := fun x => by
        simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, zsmul_eq_mul]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq]
      simp [hk i]
    rw [hv_eq]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  · intro hv
    refine Submodule.span_induction (p := fun w _ => w ∈ znAddSubgroup n)
      (fun x hx => by
        rcases hx with ⟨i, rfl⟩
        intro j
        by_cases hji : j = i
        · subst hji; exact ⟨1, by simp⟩
        · exact ⟨0, by simp [hji]⟩)
      (znAddSubgroup n).zero_mem
      (fun _ _ _ _ ha hb => (znAddSubgroup n).add_mem ha hb)
      (fun a _ _ hx => (znAddSubgroup n).zsmul_mem hx a)
      hv

theorem coordPermOrth_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    coordPermOrth (σ * τ) = coordPermOrth σ * coordPermOrth τ := by
  ext v i
  change v ((σ * τ)⁻¹ i) = v (τ⁻¹ (σ⁻¹ i))
  simp [Equiv.Perm.mul_def]

theorem coordPermOrth_one {n : ℕ} : coordPermOrth (1 : Equiv.Perm (Fin n)) = 1 := by
  ext v i; rfl

theorem coordPermOrth_pow {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    (coordPermOrth σ) ^ k = coordPermOrth (σ ^ k) := by
  induction k with
  | zero => simp [coordPermOrth_one]
  | succ k ih => rw [pow_succ, pow_succ, ih, coordPermOrth_mul]

theorem cycShiftPerm_pow_apply {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (i : Fin n) :
    ((cycShiftPerm n ^ k) i).1 = (i.1 + k) % n := by
  cases n with
  | zero => omega
  | succ m =>
    induction k with
    | zero => simpa using (Nat.mod_eq_of_lt i.2).symm
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      change (((cycShiftPerm (m + 1) ^ k) i).1 + 1) % (m + 1) = (i.1 + (k + 1)) % (m + 1)
      rw [ih, Nat.mod_add_mod, add_assoc]

theorem cycShiftPerm_pow_n {n : ℕ} (hn : 1 ≤ n) : cycShiftPerm n ^ n = 1 := by
  ext i
  rw [cycShiftPerm_pow_apply hn n i, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  rfl

/-- Point group `C_2^n ⋊ C_n ≤ O(n)` of the imprimitive monomial family. -/
noncomputable def monomialG (n : ℕ) : Subgroup (Orth n) :=
  Subgroup.closure ((signFlipGroup n : Set (Orth n)) ∪ {coordPermOrth (cycShiftPerm n)})

theorem monomialG_preserves_zn (n : ℕ) :
    ∀ g ∈ monomialG n, ∀ v ∈ znAddSubgroup n, g v ∈ znAddSubgroup n := by
  intro g hg
  have hboth : (∀ v ∈ znAddSubgroup n, g v ∈ znAddSubgroup n) ∧
      (∀ v ∈ znAddSubgroup n, g⁻¹ v ∈ znAddSubgroup n) := by
    refine Subgroup.closure_induction
      (p := fun x _ => (∀ v ∈ znAddSubgroup n, x v ∈ znAddSubgroup n) ∧
        (∀ v ∈ znAddSubgroup n, x⁻¹ v ∈ znAddSubgroup n))
      (fun x hx => by
        rcases hx with hx | hx
        · have hxinv : x⁻¹ ∈ signFlipGroup n := (signFlipGroup n).inv_mem hx
          refine ⟨fun v hv i => ?_, fun v hv i => ?_⟩
          · rcases hx with ⟨ε, _, hxf⟩
            rcases hv i with ⟨k, hk⟩
            exact ⟨ε i * k, by rw [hxf v i, hk]; push_cast; ring⟩
          · rcases hxinv with ⟨ε, _, hxf⟩
            rcases hv i with ⟨k, hk⟩
            exact ⟨ε i * k, by rw [hxf v i, hk]; push_cast; ring⟩
        · rw [Set.mem_singleton_iff] at hx
          subst hx
          refine ⟨fun v hv i => hv ((cycShiftPerm n).symm i),
            fun v hv i => hv (cycShiftPerm n i)⟩)
      ⟨fun _ hv => hv, fun _ hv => hv⟩
      (fun x y _ _ hx hy =>
        ⟨fun v hv => hx.1 (y v) (hy.1 v hv),
         fun v hv => by
           have : (x * y)⁻¹ v = y⁻¹ (x⁻¹ v) := by rw [mul_inv_rev]; rfl
           rw [this]; exact hy.2 (x⁻¹ v) (hx.2 v hv)⟩)
      (fun x _ hx => ⟨hx.2, by simpa using hx.1⟩)
      hg
  exact hboth.1

theorem coordPermOrth_mul_signFlip {n : ℕ} (σ : Equiv.Perm (Fin n)) {s : Orth n}
    (hs : s ∈ signFlipGroup n) :
    ∃ s' ∈ signFlipGroup n, coordPermOrth σ * s = s' * coordPermOrth σ := by
  rcases hs with ⟨ε, hε, hsf⟩
  let s' : Orth n :=
    { toFun := fun v => WithLp.toLp 2 (fun i => (ε (σ.symm i) : ℝ) * v i)
      invFun := fun v => WithLp.toLp 2 (fun i => (ε (σ.symm i) : ℝ) * v i)
      map_add' := fun u v => by ext i; simp [mul_add]
      map_smul' := fun r v => by ext i; simp; ring
      left_inv := fun v => by
        ext i
        change (ε (σ.symm i) : ℝ) * ((ε (σ.symm i) : ℝ) * v i) = v i
        rcases hε (σ.symm i) with h | h <;> simp [h]
      right_inv := fun v => by
        ext i
        change (ε (σ.symm i) : ℝ) * ((ε (σ.symm i) : ℝ) * v i) = v i
        rcases hε (σ.symm i) with h | h <;> simp [h]
      norm_map' := fun v => by
        simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        change ((ε (σ.symm i) : ℝ) * v i) ^ 2 = (v i) ^ 2
        rcases hε (σ.symm i) with h | h <;> simp [h] }
  have hs' : s' ∈ signFlipGroup n := ⟨fun i => ε (σ.symm i), fun i => hε (σ.symm i), fun _ _ => rfl⟩
  refine ⟨s', hs', ?_⟩
  ext v i
  change s v (σ.symm i) = (ε (σ.symm i) : ℝ) * v (σ.symm i)
  exact hsf v (σ.symm i)

theorem monomialG_mem_form {n : ℕ} (hn : 1 ≤ n) {g : Orth n} (hg : g ∈ monomialG n) :
    ∃ (s : Orth n), s ∈ signFlipGroup n ∧ ∃ j : Fin n,
      g = s * coordPermOrth (cycShiftPerm n ^ j.1) := by
  refine Subgroup.closure_induction
    (p := fun x _ => ∃ s ∈ signFlipGroup n, ∃ j : Fin n,
      x = s * coordPermOrth (cycShiftPerm n ^ j.1))
    (fun x hx => by
      rcases hx with hx | hx
      · refine ⟨x, hx, ⟨0, hn⟩, ?_⟩
        simp [coordPermOrth_one]
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        refine ⟨1, (signFlipGroup n).one_mem, ⟨1 % n, Nat.mod_lt 1 hn⟩, ?_⟩
        rw [one_mul]
        by_cases hn1 : n = 1
        · subst hn1
          ext v i; fin_cases i; rfl
        · have hlt : 1 < n := by omega
          dsimp only
          rw [Nat.mod_eq_of_lt hlt, pow_one])
    ⟨1, (signFlipGroup n).one_mem, ⟨0, hn⟩, by simp [coordPermOrth_one]⟩
    (fun x y _ _ hx hy => by
      rcases hx with ⟨s₁, hs₁, j₁, rfl⟩
      rcases hy with ⟨s₂, hs₂, j₂, rfl⟩
      rcases coordPermOrth_mul_signFlip (cycShiftPerm n ^ j₁.1) hs₂ with ⟨s₂', hs₂', hcomm⟩
      refine ⟨s₁ * s₂', (signFlipGroup n).mul_mem hs₁ hs₂',
        ⟨(j₁.1 + j₂.1) % n, Nat.mod_lt _ hn⟩, ?_⟩
      have hpow : cycShiftPerm n ^ j₁.1 * cycShiftPerm n ^ j₂.1 =
          cycShiftPerm n ^ ((j₁.1 + j₂.1) % n) := by
        rw [← pow_add]
        have hdiv := Nat.div_add_mod (j₁.1 + j₂.1) n
        conv_lhs => rw [← hdiv]
        rw [pow_add, pow_mul, cycShiftPerm_pow_n hn, one_pow, one_mul]
      calc s₁ * coordPermOrth (cycShiftPerm n ^ j₁.1) * (s₂ * coordPermOrth (cycShiftPerm n ^ j₂.1))
          = s₁ * (coordPermOrth (cycShiftPerm n ^ j₁.1) * s₂) * coordPermOrth (cycShiftPerm n ^ j₂.1) := by
              group
        _ = s₁ * (s₂' * coordPermOrth (cycShiftPerm n ^ j₁.1)) * coordPermOrth (cycShiftPerm n ^ j₂.1) := by
              rw [hcomm]
        _ = (s₁ * s₂') * (coordPermOrth (cycShiftPerm n ^ j₁.1) * coordPermOrth (cycShiftPerm n ^ j₂.1)) := by
              group
        _ = (s₁ * s₂') * coordPermOrth (cycShiftPerm n ^ ((j₁.1 + j₂.1) % n)) := by
              rw [← coordPermOrth_mul, hpow])
    (fun x _ hx => by
      rcases hx with ⟨s, hs, j, rfl⟩
      have hinv_pow : (coordPermOrth (cycShiftPerm n ^ j.1))⁻¹ =
          coordPermOrth (cycShiftPerm n ^ ((n - j.1) % n)) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← coordPermOrth_mul, ← pow_add]
        have hadd : j.1 + (n - j.1) % n = if j.1 = 0 then 0 else n := by
          split_ifs with h0
          · rw [h0]; simp
          · have hlt : n - j.1 < n := by omega
            rw [Nat.mod_eq_of_lt hlt]; omega
        rw [hadd]
        split_ifs
        · simp [coordPermOrth_one]
        · rw [cycShiftPerm_pow_n hn, coordPermOrth_one]
      rcases coordPermOrth_mul_signFlip (cycShiftPerm n ^ ((n - j.1) % n)) ((signFlipGroup n).inv_mem hs) with
        ⟨s', hs', hcomm⟩
      refine ⟨s', hs', ⟨(n - j.1) % n, Nat.mod_lt _ hn⟩, ?_⟩
      rw [mul_inv_rev, hinv_pow, hcomm])
    hg

theorem monomialCnGroup_eq_split (n : ℕ) :
    monomialCnGroup n = splitCrystGroup (znAddSubgroup n) (monomialG n) (monomialG_preserves_zn n) := by
  apply le_antisymm
  · rw [monomialCnGroup, Subgroup.closure_le]
    intro γ hγ
    rcases hγ with (⟨g, hg, rfl⟩ | hγ) | ⟨v, hv, rfl⟩
    · exact mem_splitCrystGroup_of_mem_G (Subgroup.subset_closure (Or.inl hg))
    · rw [Set.mem_singleton_iff] at hγ
      subst hγ
      exact mem_splitCrystGroup_of_mem_G (Subgroup.subset_closure (Or.inr rfl))
    · refine ⟨by rw [linearPart_transIsom]; exact (monomialG n).one_mem, ?_⟩
      rw [transIsom_apply, zero_add]
      exact hv
  · intro γ ⟨hlin, h0⟩
    rw [isom_eq_trans_mul_linear γ]
    apply Subgroup.mul_mem
    · exact Subgroup.subset_closure (Or.inr ⟨γ 0, h0, rfl⟩)
    · refine Subgroup.closure_induction
        (p := fun g _ => g.toIsometryEquiv ∈ monomialCnGroup n)
        (fun g hg => by
          rcases hg with hg | hg
          · exact Subgroup.subset_closure (Or.inl (Or.inl ⟨g, hg, rfl⟩))
          · rw [Set.mem_singleton_iff] at hg
            subst hg
            exact Subgroup.subset_closure (Or.inl (Or.inr rfl)))
        (by
          have : (1 : Orth n).toIsometryEquiv = 1 := by ext x; rfl
          rw [this]; exact (monomialCnGroup n).one_mem)
        (fun a b _ _ ha hb => by
          have : (a * b).toIsometryEquiv = a.toIsometryEquiv * b.toIsometryEquiv := by ext x; rfl
          rw [this]; exact (monomialCnGroup n).mul_mem ha hb)
        (fun a _ ha => by
          have : a⁻¹.toIsometryEquiv = a.toIsometryEquiv⁻¹ := by ext x; rfl
          rw [this]; exact (monomialCnGroup n).inv_mem ha)
        hlin

/-- Build an element of `signFlipGroup n` from a boolean sign tuple. -/
noncomputable def signFlipOfBool {n : ℕ} (ε : Fin n → Bool) : Orth n where
  toFun v := WithLp.toLp 2 (fun i => (if ε i then (-1 : ℝ) else 1) * v i)
  invFun v := WithLp.toLp 2 (fun i => (if ε i then (-1 : ℝ) else 1) * v i)
  map_add' u v := by ext i; simp [mul_add]
  map_smul' r v := by ext i; dsimp; ring
  left_inv v := by
    ext i
    dsimp only [WithLp.ofLp_toLp]
    cases ε i <;> simp
  right_inv v := by
    ext i
    dsimp only [WithLp.ofLp_toLp]
    cases ε i <;> simp
  norm_map' v := by
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change ((if ε i then (-1 : ℝ) else 1) * v i) ^ 2 = (v i) ^ 2
    cases ε i <;> simp

theorem signFlipOfBool_mem {n : ℕ} (ε : Fin n → Bool) :
    signFlipOfBool ε ∈ signFlipGroup n := by
  refine ⟨fun i => if ε i then -1 else 1, fun i => by cases ε i <;> simp, fun v i => ?_⟩
  change (if ε i then (-1 : ℝ) else 1) * v i = ((if ε i then (-1 : ℤ) else 1 : ℤ) : ℝ) * v i
  cases ε i <;> simp

theorem signFlipOfBool_surj {n : ℕ} {s : Orth n} (hs : s ∈ signFlipGroup n) :
    ∃ ε : Fin n → Bool, signFlipOfBool ε = s := by
  rcases hs with ⟨e, he, hsf⟩
  refine ⟨fun i => decide (e i = -1), ?_⟩
  ext v i
  change (if decide (e i = -1) then (-1 : ℝ) else 1) * v i = s v i
  rw [hsf v i]
  rcases he i with h | h <;> simp [h]

/-- **C31 (Conjecture 4.3 Family 1 — Imprimitive Monomial):**
`ℤ^n ⋊ (C_2^n ⋊ C_n)` is cocompact crystallographic and attains `W ≥ N ≥ 2^n / n`. -/
theorem conj_4_3_monomial_lower_proved {n : ℕ} (hn : 1 ≤ n) :
    IsCocompactCryst (monomialCnGroup n) ∧
    Finite (MaxFiniteClasses (monomialCnGroup n)) ∧
    2 ^ n ≤ n * N (monomialCnGroup n) ∧
    N (monomialCnGroup n) ≤ W (monomialCnGroup n) := by
  have heq := monomialCnGroup_eq_split n
  -- Finite and cardinality bound on monomialG n
  let surjMap : (Fin n → Bool) × Fin n → Orth n :=
    fun p => signFlipOfBool p.1 * coordPermOrth (cycShiftPerm n ^ p.2.1)
  have hGsub : (monomialG n : Set (Orth n)) ⊆ Set.range surjMap := by
    intro g hg
    rcases monomialG_mem_form hn hg with ⟨s, hs, j, rfl⟩
    rcases signFlipOfBool_surj hs with ⟨ε, rfl⟩
    exact ⟨(ε, j), rfl⟩
  have hGfin : (monomialG n : Set (Orth n)).Finite := (Set.finite_range surjMap).subset hGsub
  have : Finite (monomialG n) := hGfin.to_subtype
  have hGcard : Nat.card (monomialG n) ≤ 2 ^ n * n := by
    have hsurj : Function.Surjective (fun p : (Fin n → Bool) × Fin n =>
        (⟨surjMap p, (monomialG n).mul_mem
          (Subgroup.subset_closure (Or.inl (signFlipOfBool_mem p.1)))
          (by
            rw [← coordPermOrth_pow]
            have hmem : coordPermOrth (cycShiftPerm n) ∈ monomialG n :=
              Subgroup.subset_closure (Or.inr (Set.mem_singleton _))
            exact Subgroup.pow_mem _ hmem p.2.1)⟩ : monomialG n)) := by
      rintro ⟨g, hg⟩
      rcases hGsub hg with ⟨p, hp⟩
      exact ⟨p, Subtype.ext hp⟩
    have hle := Nat.card_le_card_of_surjective _ hsurj
    simpa [Nat.card_prod, Fintype.card_bool, Fintype.card_fin] using hle
  -- Cocompact crystallographic
  have hdisc_span := zspan_basis_disc_and_span (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hLdisc : ∀ R : ℝ, {v : Euc n | v ∈ znAddSubgroup n ∧ ‖v‖ ≤ R}.Finite := by
    intro R
    convert hdisc_span.1 R using 1
    ext v; simp [← SetLike.mem_coe, znAddSubgroup_eq_zspan]
  have hLspan : Submodule.span ℝ (znAddSubgroup n : Set (Euc n)) = ⊤ := by
    rw [znAddSubgroup_eq_zspan]; exact hdisc_span.2
  have hΓsplit : IsCocompactCryst (splitCrystGroup (znAddSubgroup n) (monomialG n) (monomialG_preserves_zn n)) :=
    isCocompactCryst_splitCrystGroup _ _ _ hLdisc hLspan hGfin
  have hΓ : IsCocompactCryst (monomialCnGroup n) := heq ▸ hΓsplit
  have hfin : Finite (MaxFiniteClasses (monomialCnGroup n)) := finite_maxFiniteClasses_of_cocompact hΓ
  -- Apply negOrth_two_torsion_lower_bound with K = signFlipGroup n (|K| = 2^n)
  have hnegG : negOrth n ∈ monomialG n := by
    apply Subgroup.subset_closure
    left
    refine ⟨fun _ => -1, fun _ => Or.inr rfl, fun v i => by simp [negOrth]⟩
  have hnegΓ : (negOrth n).toIsometryEquiv ∈ monomialCnGroup n := by
    rw [heq]; exact mem_splitCrystGroup_of_mem_G hnegG
  let K : Subgroup (pointGroup (monomialCnGroup n)) :=
    Subgroup.comap (pointGroup (monomialCnGroup n)).subtype (signFlipGroup n)
  have : Finite (pointGroup (monomialCnGroup n)) := hΓ.2.2.to_subtype
  have : Finite K := inferInstance
  have hKcard : 2 ^ n ≤ Nat.card K := by
    let inj : (Fin n → Bool) → K := fun ε =>
      ⟨⟨signFlipOfBool ε, by
        rw [heq, pointGroup_splitCrystGroup]
        exact Subgroup.subset_closure (Or.inl (signFlipOfBool_mem ε))⟩,
       signFlipOfBool_mem ε⟩
    have hinj : Function.Injective inj := by
      intro ε₁ ε₂ hab
      have h1 : signFlipOfBool ε₁ = signFlipOfBool ε₂ :=
        congrArg (fun z : K => z.1.1) hab
      ext i
      let ei : Euc n := EuclideanSpace.single i (1 : ℝ)
      have h2 := congrArg (fun f : Orth n => f ei i) h1
      change (if ε₁ i then (-1 : ℝ) else 1) * ei i = (if ε₂ i then (-1 : ℝ) else 1) * ei i at h2
      have hei : ei i = 1 := by simp [ei]
      rw [hei, mul_one, mul_one] at h2
      cases hε₁ : ε₁ i <;> cases hε₂ : ε₂ i <;> simp [hε₁, hε₂] at h2 ⊢
      · linarith
      · linarith
    simpa [Fintype.card_bool, Fintype.card_fin] using Nat.card_le_card_of_injective inj hinj
  have hK_split : ∀ k ∈ K, k.1.toIsometryEquiv ∈ monomialCnGroup n := fun k _ => by
    have hkG : k.1 ∈ monomialG n := by
      let g : Orth n := k.1
      have h : g ∈ pointGroup (monomialCnGroup n) := k.2
      rw [heq, pointGroup_splitCrystGroup] at h
      exact h
    have hmem : k.1.toIsometryEquiv ∈
        splitCrystGroup (znAddSubgroup n) (monomialG n) (monomialG_preserves_zn n) :=
      mem_splitCrystGroup_of_mem_G hkG
    rwa [← heq] at hmem
  have hK_act : ∀ k ∈ K, ∀ v ∈ transLattice (monomialCnGroup n),
      k.1 ((1 / 2 : ℝ) • v) - (1 / 2 : ℝ) • v ∈ transLattice (monomialCnGroup n) := by
    intro k hk v hv
    have hv' : v ∈ znAddSubgroup n := by
      rwa [heq, transLattice_splitCrystGroup] at hv
    have hres : k.1 ((1 / 2 : ℝ) • v) - (1 / 2 : ℝ) • v ∈ znAddSubgroup n := by
      rcases hk with ⟨e, he, hkf⟩
      intro i
      rcases hv' i with ⟨m, hm⟩
      have hkf' : (k.1 ((1 / 2 : ℝ) • v)) i = (e i : ℝ) * (((1 / 2 : ℝ) • v) i) :=
        hkf ((1 / 2 : ℝ) • v) i
      have hcoord : (k.1 ((1 / 2 : ℝ) • v) - (1 / 2 : ℝ) • v) i =
          ((e i : ℝ) - 1) / 2 * (m : ℝ) := by
        rw [PiLp.sub_apply, hkf', PiLp.smul_apply, smul_eq_mul, hm]
        ring
      rw [hcoord]
      rcases he i with h | h
      · refine ⟨0, ?_⟩; rw [h]; norm_num
      · refine ⟨-m, ?_⟩; rw [h]; push_cast; ring
    have hres' : k.1 ((1 / 2 : ℝ) • v) - (1 / 2 : ℝ) • v ∈
        transLattice (splitCrystGroup (znAddSubgroup n) (monomialG n) (monomialG_preserves_zn n)) := by
      rwa [transLattice_splitCrystGroup]
    rwa [← heq] at hres'
  have hbound := negOrth_two_torsion_lower_bound hΓ hnegΓ K hK_split hK_act
  have hPGcard : Nat.card (pointGroup (monomialCnGroup n)) = Nat.card (monomialG n) := by
    rw [heq, pointGroup_splitCrystGroup]
  rw [hPGcard] at hbound
  have hmul : 2 ^ n * 2 ^ n ≤ 2 ^ n * (n * N (monomialCnGroup n)) := by
    calc 2 ^ n * 2 ^ n ≤ Nat.card K * 2 ^ n := Nat.mul_le_mul_right _ hKcard
      _ ≤ Nat.card (monomialG n) * N (monomialCnGroup n) := hbound
      _ ≤ (2 ^ n * n) * N (monomialCnGroup n) := Nat.mul_le_mul_right _ hGcard
      _ = 2 ^ n * (n * N (monomialCnGroup n)) := by ring
  have hlow : 2 ^ n ≤ n * N (monomialCnGroup n) :=
    Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos n)
  exact ⟨hΓ, hfin, hlow, N_le_W_of_finite hfin⟩

/-! ### 2. Family 2: Cyclotomic Group `ℤ[ζ_p] ⋊ D_{2p}` (C32) -/

/-- Rotation angle `θ_j = 2π(j + 1)/(2m + 1)` on the `j`-th complex plane. -/
noncomputable def cycloTheta (m : ℕ) (j : Fin m) : ℝ :=
  2 * Real.pi * ((j.1 : ℝ) + 1) / (2 * (m : ℝ) + 1)

theorem blockRot2Orth_apply_zero (m : ℕ) (c s : Fin m → ℝ)
    (hcs : ∀ j : Fin m, (c j) ^ 2 + (s j) ^ 2 = 1) (v : Euc (2 * m)) (j : Fin m) :
    blockRot2Orth m c s hcs v (finProdFinEquiv (m := 2) (n := m) (0, j)) =
      c j * v (finProdFinEquiv (m := 2) (n := m) (0, j)) -
      s j * v (finProdFinEquiv (m := 2) (n := m) (1, j)) := by
  change (if ((finProdFinEquiv (m := 2) (n := m)).symm
      (finProdFinEquiv (m := 2) (n := m) (0, j))).1 = 0 then _ else _) = _
  rw [Equiv.symm_apply_apply]
  simp

theorem blockRot2Orth_apply_one (m : ℕ) (c s : Fin m → ℝ)
    (hcs : ∀ j : Fin m, (c j) ^ 2 + (s j) ^ 2 = 1) (v : Euc (2 * m)) (j : Fin m) :
    blockRot2Orth m c s hcs v (finProdFinEquiv (m := 2) (n := m) (1, j)) =
      s j * v (finProdFinEquiv (m := 2) (n := m) (0, j)) +
      c j * v (finProdFinEquiv (m := 2) (n := m) (1, j)) := by
  change (if ((finProdFinEquiv (m := 2) (n := m)).symm
      (finProdFinEquiv (m := 2) (n := m) (1, j))).1 = 0 then _ else _) = _
  rw [Equiv.symm_apply_apply]
  simp

theorem cycloZetaOrth_pow_eq (m k : ℕ) :
    (cycloZetaOrth m) ^ k =
      blockRot2Orth m (fun j => Real.cos ((k : ℝ) * cycloTheta m j))
        (fun j => Real.sin ((k : ℝ) * cycloTheta m j))
        (fun _ => Real.cos_sq_add_sin_sq _) := by
  induction k with
  | zero =>
    ext v idx
    let e := finProdFinEquiv (m := 2) (n := m)
    have hidx : e (e.symm idx) = idx := e.apply_symm_apply idx
    rcases hp : e.symm idx with ⟨a, j⟩
    have hbi : e (a, j) = idx := by simpa [hp] using hidx
    rw [← hbi, pow_zero]
    fin_cases a
    · change ((1 : Orth (2 * m)) v) (finProdFinEquiv (m := 2) (n := m) (0, j)) =
        blockRot2Orth m _ _ _ v (finProdFinEquiv (m := 2) (n := m) (0, j))
      rw [blockRot2Orth_apply_zero]; simp
    · change ((1 : Orth (2 * m)) v) (finProdFinEquiv (m := 2) (n := m) (1, j)) =
        blockRot2Orth m _ _ _ v (finProdFinEquiv (m := 2) (n := m) (1, j))
      rw [blockRot2Orth_apply_one]; simp
  | succ k ih =>
    rw [pow_succ', ih]
    ext v idx
    let e := finProdFinEquiv (m := 2) (n := m)
    have hidx : e (e.symm idx) = idx := e.apply_symm_apply idx
    rcases hp : e.symm idx with ⟨a, j⟩
    have hbi : e (a, j) = idx := by simpa [hp] using hidx
    rw [← hbi]
    have hadd : ((k + 1 : ℕ) : ℝ) * cycloTheta m j = cycloTheta m j + (k : ℝ) * cycloTheta m j := by
      push_cast; ring
    set w : Euc (2 * m) := blockRot2Orth m (fun j => Real.cos ((k : ℝ) * cycloTheta m j))
      (fun j => Real.sin ((k : ℝ) * cycloTheta m j)) (fun _ => Real.cos_sq_add_sin_sq _) v
    have hw0 : w (finProdFinEquiv (m := 2) (n := m) (0, j)) =
        Real.cos ((k : ℝ) * cycloTheta m j) * v (finProdFinEquiv (m := 2) (n := m) (0, j)) -
        Real.sin ((k : ℝ) * cycloTheta m j) * v (finProdFinEquiv (m := 2) (n := m) (1, j)) :=
      blockRot2Orth_apply_zero _ _ _ _ v j
    have hw1 : w (finProdFinEquiv (m := 2) (n := m) (1, j)) =
        Real.sin ((k : ℝ) * cycloTheta m j) * v (finProdFinEquiv (m := 2) (n := m) (0, j)) +
        Real.cos ((k : ℝ) * cycloTheta m j) * v (finProdFinEquiv (m := 2) (n := m) (1, j)) :=
      blockRot2Orth_apply_one _ _ _ _ v j
    fin_cases a
    · change cycloZetaOrth m w (finProdFinEquiv (m := 2) (n := m) (0, j)) =
        blockRot2Orth m _ _ _ v (finProdFinEquiv (m := 2) (n := m) (0, j))
      conv_lhs => rw [cycloZetaOrth, blockRot2Orth_apply_zero, hw0, hw1]
      conv_rhs => rw [blockRot2Orth_apply_zero]
      rw [hadd, Real.cos_add, Real.sin_add]
      change Real.cos (cycloTheta m j) * _ - Real.sin (cycloTheta m j) * _ = _
      ring
    · change cycloZetaOrth m w (finProdFinEquiv (m := 2) (n := m) (1, j)) =
        blockRot2Orth m _ _ _ v (finProdFinEquiv (m := 2) (n := m) (1, j))
      conv_lhs => rw [cycloZetaOrth, blockRot2Orth_apply_one, hw0, hw1]
      conv_rhs => rw [blockRot2Orth_apply_one]
      rw [hadd, Real.cos_add, Real.sin_add]
      change Real.sin (cycloTheta m j) * _ + Real.cos (cycloTheta m j) * _ = _
      ring

theorem cycloZetaOrth_pow_p (m : ℕ) :
    (cycloZetaOrth m) ^ (2 * m + 1) = 1 := by
  rw [cycloZetaOrth_pow_eq]
  ext v idx
  let e := finProdFinEquiv (m := 2) (n := m)
  have hidx : e (e.symm idx) = idx := e.apply_symm_apply idx
  rcases hp : e.symm idx with ⟨a, j⟩
  have hbi : e (a, j) = idx := by simpa [hp] using hidx
  rw [← hbi]
  have hne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hang : ((2 * m + 1 : ℕ) : ℝ) * cycloTheta m j = ((j.1 + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    unfold cycloTheta
    push_cast
    field_simp [hne]
  have hcos : Real.cos (((2 * m + 1 : ℕ) : ℝ) * cycloTheta m j) = 1 := by
    rw [hang, Real.cos_nat_mul_two_pi]
  have hsin : Real.sin (((2 * m + 1 : ℕ) : ℝ) * cycloTheta m j) = 0 := by
    rw [hang]
    have h0 := Real.sin_add_nat_mul_two_pi 0 (j.1 + 1)
    simpa using h0
  fin_cases a
  · change blockRot2Orth m _ _ _ v (finProdFinEquiv (m := 2) (n := m) (0, j)) =
      ((1 : Orth (2 * m)) v) (finProdFinEquiv (m := 2) (n := m) (0, j))
    rw [blockRot2Orth_apply_zero, hcos, hsin]; simp
  · change blockRot2Orth m _ _ _ v (finProdFinEquiv (m := 2) (n := m) (1, j)) =
      ((1 : Orth (2 * m)) v) (finProdFinEquiv (m := 2) (n := m) (1, j))
    rw [blockRot2Orth_apply_one, hcos, hsin]; simp

theorem cycloConjOrth_mul_self (m : ℕ) :
    cycloConjOrth m * cycloConjOrth m = 1 := by
  ext v idx
  change (if ((finProdFinEquiv (m := 2) (n := m)).symm idx).1 = 0 then
    (if ((finProdFinEquiv (m := 2) (n := m)).symm idx).1 = 0 then v idx else -v idx)
    else -(if ((finProdFinEquiv (m := 2) (n := m)).symm idx).1 = 0 then v idx else -v idx)) = v idx
  split_ifs <;> simp

theorem cycloConjOrth_apply_zero (m : ℕ) (v : Euc (2 * m)) (j : Fin m) :
    cycloConjOrth m v (finProdFinEquiv (m := 2) (n := m) (0, j)) =
      v (finProdFinEquiv (m := 2) (n := m) (0, j)) := by
  change (if ((finProdFinEquiv (m := 2) (n := m)).symm
      (finProdFinEquiv (m := 2) (n := m) (0, j))).1 = 0 then _ else _) = _
  rw [Equiv.symm_apply_apply]; simp

theorem cycloConjOrth_apply_one (m : ℕ) (v : Euc (2 * m)) (j : Fin m) :
    cycloConjOrth m v (finProdFinEquiv (m := 2) (n := m) (1, j)) =
      -v (finProdFinEquiv (m := 2) (n := m) (1, j)) := by
  change (if ((finProdFinEquiv (m := 2) (n := m)).symm
      (finProdFinEquiv (m := 2) (n := m) (1, j))).1 = 0 then _ else _) = _
  rw [Equiv.symm_apply_apply]; simp

theorem cycloConjOrth_mul_zeta (m : ℕ) :
    cycloConjOrth m * cycloZetaOrth m = (cycloZetaOrth m)⁻¹ * cycloConjOrth m := by
  have h1 : cycloConjOrth m * cycloZetaOrth m * cycloConjOrth m = (cycloZetaOrth m)⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    ext v idx
    let e := finProdFinEquiv (m := 2) (n := m)
    have hidx : e (e.symm idx) = idx := e.apply_symm_apply idx
    rcases hp : e.symm idx with ⟨a, j⟩
    have hbi : e (a, j) = idx := by simpa [hp] using hidx
    rw [← hbi]
    have hsq := Real.cos_sq_add_sin_sq (cycloTheta m j)
    fin_cases a
    · change cycloZetaOrth m (cycloConjOrth m (cycloZetaOrth m (cycloConjOrth m v)))
        (finProdFinEquiv (m := 2) (n := m) (0, j)) = v (finProdFinEquiv (m := 2) (n := m) (0, j))
      rw [cycloZetaOrth, blockRot2Orth_apply_zero, cycloConjOrth_apply_zero, cycloConjOrth_apply_one,
        blockRot2Orth_apply_zero, blockRot2Orth_apply_one, cycloConjOrth_apply_zero, cycloConjOrth_apply_one]
      change Real.cos (cycloTheta m j) * (Real.cos (cycloTheta m j) * v (e (0, j)) -
          Real.sin (cycloTheta m j) * (-v (e (1, j)))) -
        Real.sin (cycloTheta m j) * -(Real.sin (cycloTheta m j) * v (e (0, j)) +
          Real.cos (cycloTheta m j) * (-v (e (1, j)))) = v (e (0, j))
      calc _ = (Real.cos (cycloTheta m j) ^ 2 + Real.sin (cycloTheta m j) ^ 2) * v (e (0, j)) := by ring
        _ = 1 * v (e (0, j)) := by rw [hsq]
        _ = v (e (0, j)) := one_mul _
    · change cycloZetaOrth m (cycloConjOrth m (cycloZetaOrth m (cycloConjOrth m v)))
        (finProdFinEquiv (m := 2) (n := m) (1, j)) = v (finProdFinEquiv (m := 2) (n := m) (1, j))
      rw [cycloZetaOrth, blockRot2Orth_apply_one, cycloConjOrth_apply_zero, cycloConjOrth_apply_one,
        blockRot2Orth_apply_zero, blockRot2Orth_apply_one, cycloConjOrth_apply_zero, cycloConjOrth_apply_one]
      change Real.sin (cycloTheta m j) * (Real.cos (cycloTheta m j) * v (e (0, j)) -
          Real.sin (cycloTheta m j) * (-v (e (1, j)))) +
        Real.cos (cycloTheta m j) * -(Real.sin (cycloTheta m j) * v (e (0, j)) +
          Real.cos (cycloTheta m j) * (-v (e (1, j)))) = v (e (1, j))
      calc _ = (Real.cos (cycloTheta m j) ^ 2 + Real.sin (cycloTheta m j) ^ 2) * v (e (1, j)) := by ring
        _ = 1 * v (e (1, j)) := by rw [hsq]
        _ = v (e (1, j)) := one_mul _
  calc cycloConjOrth m * cycloZetaOrth m
      = (cycloConjOrth m * cycloZetaOrth m) * (cycloConjOrth m * cycloConjOrth m) := by
          rw [cycloConjOrth_mul_self, mul_one]
    _ = (cycloConjOrth m * cycloZetaOrth m * cycloConjOrth m) * cycloConjOrth m := by group
    _ = (cycloZetaOrth m)⁻¹ * cycloConjOrth m := by rw [h1]

theorem cycloZetaOrth_inv_eq_pow (m : ℕ) :
    (cycloZetaOrth m)⁻¹ = (cycloZetaOrth m) ^ (2 * m) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ', cycloZetaOrth_pow_p]

theorem cycloConjOrth_mul_zeta_pow (m k : ℕ) :
    cycloConjOrth m * (cycloZetaOrth m) ^ k =
      ((cycloZetaOrth m) ^ ((2 * m + 1 - k % (2 * m + 1)) % (2 * m + 1))) * cycloConjOrth m := by
  have hmod : ∀ a : ℕ, (cycloZetaOrth m) ^ a = (cycloZetaOrth m) ^ (a % (2 * m + 1)) := fun a => by
    conv_lhs => rw [← Nat.div_add_mod a (2 * m + 1)]
    rw [pow_add, pow_mul, cycloZetaOrth_pow_p, one_pow, one_mul]
  have hinv_k : cycloConjOrth m * (cycloZetaOrth m) ^ k = ((cycloZetaOrth m)⁻¹) ^ k * cycloConjOrth m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, cycloConjOrth_mul_zeta, ← mul_assoc, ← pow_succ]
  rw [hinv_k, cycloZetaOrth_inv_eq_pow, ← pow_mul, hmod (2 * m * k)]
  congr 2
  have h1 : 2 * m * k ≡ (2 * m + 1 - k % (2 * m + 1)) [MOD 2 * m + 1] := by
    have hk : k % (2 * m + 1) < 2 * m + 1 := Nat.mod_lt k (Nat.succ_pos _)
    have hsum : 2 * m * k + k % (2 * m + 1) ≡ (2 * m + 1 - k % (2 * m + 1)) + k % (2 * m + 1) [MOD 2 * m + 1] := by
      rw [Nat.sub_add_cancel (le_of_lt hk)]
      calc 2 * m * k + k % (2 * m + 1)
          ≡ 2 * m * k + k [MOD 2 * m + 1] := Nat.ModEq.add_left _ (Nat.mod_modEq k (2 * m + 1))
        _ = (2 * m + 1) * k := by ring
        _ ≡ 0 [MOD 2 * m + 1] := by rw [Nat.modEq_zero_iff_dvd]; exact dvd_mul_right _ _
        _ ≡ 2 * m + 1 [MOD 2 * m + 1] := by rw [Nat.ModEq]; simp
    exact Nat.ModEq.add_right_cancel' (k % (2 * m + 1)) hsum
  exact h1

/-- Point group `D_{2p} = ⟨ζ_p, conj, -I⟩ ≤ O(2m)` of the cyclotomic family. -/
noncomputable def cycloG (m : ℕ) : Subgroup (Orth (2 * m)) :=
  Subgroup.closure {cycloZetaOrth m, cycloConjOrth m, negOrth (2 * m)}

theorem cycloG_mem_form (m : ℕ) {g : Orth (2 * m)} (hg : g ∈ cycloG m) :
    ∃ (a : Fin (2 * m + 1)) (b c : Fin 2),
      g = (cycloZetaOrth m) ^ a.1 * (cycloConjOrth m) ^ b.1 * (negOrth (2 * m)) ^ c.1 := by
  have hmod : ∀ t : ℕ, (cycloZetaOrth m) ^ t = (cycloZetaOrth m) ^ (t % (2 * m + 1)) := fun t => by
    conv_lhs => rw [← Nat.div_add_mod t (2 * m + 1)]
    rw [pow_add, pow_mul, cycloZetaOrth_pow_p, one_pow, one_mul]
  have hconj2 : ∀ t : ℕ, (cycloConjOrth m) ^ t = (cycloConjOrth m) ^ (t % 2) := fun t => by
    conv_lhs => rw [← Nat.div_add_mod t 2]
    rw [pow_add, pow_mul, pow_two, cycloConjOrth_mul_self, one_pow, one_mul]
  have hneg2 : ∀ t : ℕ, (negOrth (2 * m)) ^ t = (negOrth (2 * m)) ^ (t % 2) := fun t => by
    conv_lhs => rw [← Nat.div_add_mod t 2]
    rw [pow_add, pow_mul, pow_two, negOrth_mul_self, one_pow, one_mul]
  have hneg_comm_pow : ∀ (x : Orth (2 * m)) (c : ℕ),
      (negOrth (2 * m)) ^ c * x = x * (negOrth (2 * m)) ^ c := fun x c => by
    induction c with
    | zero => simp
    | succ c ih => rw [pow_succ, mul_assoc, negOrth_mul_comm, ← mul_assoc, ih, mul_assoc]
  refine Subgroup.closure_induction
    (p := fun x _ => ∃ (a : Fin (2 * m + 1)) (b c : Fin 2),
      x = (cycloZetaOrth m) ^ a.1 * (cycloConjOrth m) ^ b.1 * (negOrth (2 * m)) ^ c.1)
    (fun x hx => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨⟨1 % (2 * m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩, 0, 0, by
          rw [← hmod 1]; simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩)
    ⟨0, 0, 0, by simp⟩
    (fun x y _ _ hx hy => by
      rcases hx with ⟨a₁, b₁, c₁, rfl⟩
      rcases hy with ⟨a₂, b₂, c₂, rfl⟩
      -- Move negOrth^c₁ past zeta^a₂ * conj^b₂
      have hmove : (cycloZetaOrth m) ^ a₁.1 * (cycloConjOrth m) ^ b₁.1 * (negOrth (2 * m)) ^ c₁.1 *
          ((cycloZetaOrth m) ^ a₂.1 * (cycloConjOrth m) ^ b₂.1 * (negOrth (2 * m)) ^ c₂.1) =
          (cycloZetaOrth m) ^ a₁.1 * ((cycloConjOrth m) ^ b₁.1 * (cycloZetaOrth m) ^ a₂.1) *
          (cycloConjOrth m) ^ b₂.1 * (negOrth (2 * m)) ^ (c₁.1 + c₂.1) := by
        calc _ = (cycloZetaOrth m) ^ a₁.1 * (cycloConjOrth m) ^ b₁.1 *
              ((negOrth (2 * m)) ^ c₁.1 * ((cycloZetaOrth m) ^ a₂.1 * (cycloConjOrth m) ^ b₂.1)) *
              (negOrth (2 * m)) ^ c₂.1 := by group
          _ = (cycloZetaOrth m) ^ a₁.1 * (cycloConjOrth m) ^ b₁.1 *
              (((cycloZetaOrth m) ^ a₂.1 * (cycloConjOrth m) ^ b₂.1) * (negOrth (2 * m)) ^ c₁.1) *
              (negOrth (2 * m)) ^ c₂.1 := by rw [hneg_comm_pow]
          _ = _ := by rw [pow_add]; group
      rw [hmove]
      fin_cases b₁
      · refine ⟨⟨(a₁.1 + a₂.1) % (2 * m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
          b₂, ⟨(c₁.1 + c₂.1) % 2, Nat.mod_lt _ (by omega)⟩, ?_⟩
        dsimp only [Fin.zero_eta, Fin.val_zero]
        rw [pow_zero, one_mul, ← pow_add, ← hmod, ← hneg2]
      · let a₂' := (2 * m + 1 - a₂.1 % (2 * m + 1)) % (2 * m + 1)
        refine ⟨⟨(a₁.1 + a₂') % (2 * m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
          ⟨(1 + b₂.1) % 2, Nat.mod_lt _ (by omega)⟩,
          ⟨(c₁.1 + c₂.1) % 2, Nat.mod_lt _ (by omega)⟩, ?_⟩
        dsimp only [Fin.mk_one, Fin.val_one]
        rw [pow_one, cycloConjOrth_mul_zeta_pow]
        calc (cycloZetaOrth m) ^ a₁.1 * ((cycloZetaOrth m) ^ a₂' * cycloConjOrth m) *
              (cycloConjOrth m) ^ b₂.1 * (negOrth (2 * m)) ^ (c₁.1 + c₂.1)
            = ((cycloZetaOrth m) ^ a₁.1 * (cycloZetaOrth m) ^ a₂') *
              (cycloConjOrth m * (cycloConjOrth m) ^ b₂.1) * (negOrth (2 * m)) ^ (c₁.1 + c₂.1) := by
                group
          _ = (cycloZetaOrth m) ^ (a₁.1 + a₂') * (cycloConjOrth m) ^ (1 + b₂.1) *
              (negOrth (2 * m)) ^ (c₁.1 + c₂.1) := by
                rw [← pow_add, ← pow_succ', add_comm 1 b₂.1]
          _ = (cycloZetaOrth m) ^ ((a₁.1 + a₂') % (2 * m + 1)) *
              (cycloConjOrth m) ^ ((1 + b₂.1) % 2) *
              (negOrth (2 * m)) ^ ((c₁.1 + c₂.1) % 2) := by
                rw [← hmod, ← hconj2, ← hneg2])
    (fun x _ hx => by
      rcases hx with ⟨a, b, c, rfl⟩
      have hinv_z : ((cycloZetaOrth m) ^ a.1)⁻¹ =
          (cycloZetaOrth m) ^ ((2 * m + 1 - a.1 % (2 * m + 1)) % (2 * m + 1)) := by
        rw [← inv_pow, cycloZetaOrth_inv_eq_pow, ← pow_mul, hmod]
        congr 1
        have h1 : 2 * m * a.1 ≡ (2 * m + 1 - a.1 % (2 * m + 1)) [MOD 2 * m + 1] := by
          have hk : a.1 % (2 * m + 1) < 2 * m + 1 := Nat.mod_lt a.1 (Nat.succ_pos _)
          have hsum : 2 * m * a.1 + a.1 % (2 * m + 1) ≡
              (2 * m + 1 - a.1 % (2 * m + 1)) + a.1 % (2 * m + 1) [MOD 2 * m + 1] := by
            rw [Nat.sub_add_cancel (le_of_lt hk)]
            calc 2 * m * a.1 + a.1 % (2 * m + 1)
                ≡ 2 * m * a.1 + a.1 [MOD 2 * m + 1] := Nat.ModEq.add_left _ (Nat.mod_modEq a.1 _)
              _ = (2 * m + 1) * a.1 := by ring
              _ ≡ 0 [MOD 2 * m + 1] := by rw [Nat.modEq_zero_iff_dvd]; exact dvd_mul_right _ _
              _ ≡ 2 * m + 1 [MOD 2 * m + 1] := by rw [Nat.ModEq]; simp
          exact Nat.ModEq.add_right_cancel' (a.1 % (2 * m + 1)) hsum
        exact h1
      have hinv_b : ((cycloConjOrth m) ^ b.1)⁻¹ = (cycloConjOrth m) ^ b.1 := by
        fin_cases b
        · simp
        · simp [inv_eq_of_mul_eq_one_right (cycloConjOrth_mul_self m)]
      have hinv_c : ((negOrth (2 * m)) ^ c.1)⁻¹ = (negOrth (2 * m)) ^ c.1 := by
        fin_cases c
        · simp
        · simp [inv_eq_of_mul_eq_one_right (negOrth_mul_self (n := 2 * m))]
      rw [mul_inv_rev, mul_inv_rev, hinv_c, hinv_b, hinv_z]
      rw [hneg_comm_pow]
      fin_cases b
      · refine ⟨⟨(2 * m + 1 - a.1 % (2 * m + 1)) % (2 * m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
          0, c, ?_⟩
        simp
      · refine ⟨a, 1, c, ?_⟩
        dsimp only [Fin.mk_one, Fin.val_one]
        rw [pow_one, cycloConjOrth_mul_zeta_pow]
        congr 2
        have ha : a.1 < 2 * m + 1 := a.2
        have h1 : (2 * m + 1 - (2 * m + 1 - a.1 % (2 * m + 1)) % (2 * m + 1) % (2 * m + 1)) % (2 * m + 1) = a.1 := by
          rw [Nat.mod_eq_of_lt ha]
          by_cases h0 : a.1 = 0
          · simp [h0]
          · have hlt : 2 * m + 1 - a.1 < 2 * m + 1 := by omega
            rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
            have : 2 * m + 1 - (2 * m + 1 - a.1) = a.1 := by omega
            rw [this, Nat.mod_eq_of_lt ha]
        rw [h1])
    hg

theorem cycloG_preserves_cycloLattice (m : ℕ) :
    ∀ g ∈ cycloG m, ∀ v ∈ cycloLattice m, g v ∈ cycloLattice m := by
  have hzeta_mem : ∀ v ∈ cycloLattice m, cycloZetaOrth m v ∈ cycloLattice m := by
    intro v hv
    refine AddSubgroup.closure_induction
      (p := fun w _ => cycloZetaOrth m w ∈ cycloLattice m)
      (fun x hx => by
        rcases hx with ⟨j, rfl⟩
        have heq : cycloZetaOrth m ((cycloZetaOrth m ^ j.1) (cycloOneVec m)) =
            (cycloZetaOrth m ^ ((j.1 + 1) % (2 * m + 1))) (cycloOneVec m) := by
          change ((cycloZetaOrth m) * (cycloZetaOrth m ^ j.1)) (cycloOneVec m) = _
          rw [← pow_succ']
          conv_lhs => rw [← Nat.div_add_mod (j.1 + 1) (2 * m + 1)]
          rw [pow_add, pow_mul, cycloZetaOrth_pow_p, one_pow, one_mul]
        rw [heq]
        exact AddSubgroup.subset_closure ⟨⟨(j.1 + 1) % (2 * m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩, rfl⟩)
      (by rw [map_zero]; exact (cycloLattice m).zero_mem)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact (cycloLattice m).add_mem ha hb)
      (fun _ _ ha => by rw [map_neg]; exact (cycloLattice m).neg_mem ha)
      hv
  have hconj_one : cycloConjOrth m (cycloOneVec m) = cycloOneVec m := by
    ext idx
    change (if ((finProdFinEquiv (m := 2) (n := m)).symm idx).1 = 0 then
      (if ((finProdFinEquiv (m := 2) (n := m)).symm idx).1 = 0 then (1 : ℝ) else 0)
      else -(if ((finProdFinEquiv (m := 2) (n := m)).symm idx).1 = 0 then (1 : ℝ) else 0)) =
      (if ((finProdFinEquiv (m := 2) (n := m)).symm idx).1 = 0 then (1 : ℝ) else 0)
    split_ifs <;> simp
  have hconj_mem : ∀ v ∈ cycloLattice m, cycloConjOrth m v ∈ cycloLattice m := by
    intro v hv
    refine AddSubgroup.closure_induction
      (p := fun w _ => cycloConjOrth m w ∈ cycloLattice m)
      (fun x hx => by
        rcases hx with ⟨j, rfl⟩
        have heq : cycloConjOrth m ((cycloZetaOrth m ^ j.1) (cycloOneVec m)) =
            (cycloZetaOrth m ^ ((2 * m + 1 - j.1 % (2 * m + 1)) % (2 * m + 1))) (cycloOneVec m) := by
          change (cycloConjOrth m * cycloZetaOrth m ^ j.1) (cycloOneVec m) = _
          rw [cycloConjOrth_mul_zeta_pow]
          change (cycloZetaOrth m ^ _) (cycloConjOrth m (cycloOneVec m)) = _
          rw [hconj_one]
        rw [heq]
        exact AddSubgroup.subset_closure ⟨⟨_, Nat.mod_lt _ (Nat.succ_pos _)⟩, rfl⟩)
      (by rw [map_zero]; exact (cycloLattice m).zero_mem)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact (cycloLattice m).add_mem ha hb)
      (fun _ _ ha => by rw [map_neg]; exact (cycloLattice m).neg_mem ha)
      hv
  have hneg_mem : ∀ v ∈ cycloLattice m, negOrth (2 * m) v ∈ cycloLattice m :=
    fun v hv => (cycloLattice m).neg_mem hv
  have hpow_mem : ∀ (k : ℕ) (v : Euc (2 * m)), v ∈ cycloLattice m →
      (cycloZetaOrth m ^ k) v ∈ cycloLattice m := by
    intro k
    induction k with
    | zero => intro v hv; exact hv
    | succ k ih =>
      intro v hv
      rw [pow_succ']
      exact hzeta_mem _ (ih v hv)
  intro g hg v hv
  rcases cycloG_mem_form m hg with ⟨a, b, c, rfl⟩
  have h1 : ((negOrth (2 * m)) ^ c.1) v ∈ cycloLattice m := by
    fin_cases c
    · exact hv
    · simpa using hneg_mem v hv
  have h2 : ((cycloConjOrth m) ^ b.1) (((negOrth (2 * m)) ^ c.1) v) ∈ cycloLattice m := by
    fin_cases b
    · exact h1
    · simpa using hconj_mem _ h1
  exact hpow_mem a.1 _ h2

theorem cyclo_sum_zero (m : ℕ) :
    ∑ j : Fin (2 * m + 1), (cycloZetaOrth m ^ j.1) (cycloOneVec m) = 0 := by
  set S : Euc (2 * m) := ∑ j : Fin (2 * m + 1), (cycloZetaOrth m ^ j.1) (cycloOneVec m)
  have hfix : cycloZetaOrth m S = S := by
    rw [map_sum]
    let σ : Equiv.Perm (Fin (2 * m + 1)) := cycShiftPerm (2 * m + 1)
    refine Fintype.sum_equiv σ _ _ (fun j => ?_)
    have hpow : cycloZetaOrth m ((cycloZetaOrth m ^ j.1) (cycloOneVec m)) =
        (cycloZetaOrth m ^ (σ j).1) (cycloOneVec m) := by
      change (cycloZetaOrth m * cycloZetaOrth m ^ j.1) (cycloOneVec m) = _
      rw [← pow_succ']
      have hσ : (σ j).1 = (j.1 + 1) % (2 * m + 1) := rfl
      rw [hσ]
      conv_lhs => rw [← Nat.div_add_mod (j.1 + 1) (2 * m + 1)]
      rw [pow_add, pow_mul, cycloZetaOrth_pow_p, one_pow, one_mul]
    exact hpow
  ext idx
  let e := finProdFinEquiv (m := 2) (n := m)
  have hidx : e (e.symm idx) = idx := e.apply_symm_apply idx
  rcases hp : e.symm idx with ⟨a, j⟩
  have hbi : e (a, j) = idx := by simpa [hp] using hidx
  rw [← hbi]
  have h0 := congrArg (fun v : Euc (2 * m) => v (e (0, j))) hfix
  have h1 := congrArg (fun v : Euc (2 * m) => v (e (1, j))) hfix
  rw [cycloZetaOrth, blockRot2Orth_apply_zero] at h0
  rw [cycloZetaOrth, blockRot2Orth_apply_one] at h1
  set x := S (e (0, j))
  set y := S (e (1, j))
  set c := Real.cos (cycloTheta m j)
  set s := Real.sin (cycloTheta m j)
  have h0' : c * x - s * y = x := h0
  have h1' : s * x + c * y = y := h1
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hlt1 : c < 1 := by
    have hpos : 0 < cycloTheta m j := by
      unfold cycloTheta
      have hpi := Real.pi_pos
      positivity
    have hltpi : cycloTheta m j < Real.pi := by
      unfold cycloTheta
      have hpi := Real.pi_pos
      have hjm : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
      have hden : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hden]
      nlinarith
    have hcos_le : c ≤ 1 := Real.cos_le_one _
    rcases lt_or_eq_of_le hcos_le with h | heq
    · exact h
    · exfalso
      have hsin0 : s = 0 := by nlinarith
      have hsin_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi hpos hltpi
      linarith
  have hsq0 : 2 * (1 - c) * (x ^ 2 + y ^ 2) = 0 := by
    have ha1 : (c - 1) * x - s * y = 0 := by linarith [h0']
    have ha2 : s * x + (c - 1) * y = 0 := by linarith [h1']
    nlinarith
  have hxy0 : x ^ 2 + y ^ 2 = 0 := by nlinarith
  have hx0 : x = 0 := by nlinarith
  have hy0 : y = 0 := by nlinarith
  fin_cases a
  · exact hx0
  · exact hy0

theorem cyclo_vec_apply (m k : ℕ) (j : Fin m) :
    ((cycloZetaOrth m ^ k) (cycloOneVec m)) (finProdFinEquiv (m := 2) (n := m) (0, j)) =
      Real.cos ((k : ℝ) * cycloTheta m j) ∧
    ((cycloZetaOrth m ^ k) (cycloOneVec m)) (finProdFinEquiv (m := 2) (n := m) (1, j)) =
      Real.sin ((k : ℝ) * cycloTheta m j) := by
  rw [cycloZetaOrth_pow_eq]
  have hone0 : cycloOneVec m (finProdFinEquiv (m := 2) (n := m) (0, j)) = 1 := by
    change (if ((finProdFinEquiv (m := 2) (n := m)).symm
      (finProdFinEquiv (m := 2) (n := m) (0, j))).1 = 0 then (1 : ℝ) else 0) = 1
    rw [Equiv.symm_apply_apply]; simp
  have hone1 : cycloOneVec m (finProdFinEquiv (m := 2) (n := m) (1, j)) = 0 := by
    change (if ((finProdFinEquiv (m := 2) (n := m)).symm
      (finProdFinEquiv (m := 2) (n := m) (1, j))).1 = 0 then (1 : ℝ) else 0) = 0
    rw [Equiv.symm_apply_apply]; simp
  constructor
  · rw [blockRot2Orth_apply_zero, hone0, hone1]; ring
  · rw [blockRot2Orth_apply_one, hone0, hone1]; ring

theorem cyclo_linearIndependent (m : ℕ) :
    LinearIndependent ℝ (fun a : Fin (2 * m) => (cycloZetaOrth m ^ a.1) (cycloOneVec m)) := by
  rw [Fintype.linearIndependent_iff]
  intro r hr
  let p : ℕ := 2 * m + 1
  let P : Polynomial ℂ := ∑ a : Fin (2 * m), Polynomial.C (r a : ℂ) * Polynomial.X ^ a.1
  let ω : ℕ → ℂ := fun k => Complex.exp (↑(2 * Real.pi * (k : ℝ) / (p : ℝ)) * Complex.I)
  have hω_pow : ∀ k a : ℕ, ω k ^ a =
      (Real.cos ((a : ℝ) * (2 * Real.pi * (k : ℝ) / (p : ℝ))) : ℂ) +
      (Real.sin ((a : ℝ) * (2 * Real.pi * (k : ℝ) / (p : ℝ))) : ℂ) * Complex.I := fun k a => by
    rw [← Complex.exp_nat_mul]
    have harg : (a : ℂ) * (↑(2 * Real.pi * (k : ℝ) / (p : ℝ)) * Complex.I) =
        ↑((a : ℝ) * (2 * Real.pi * (k : ℝ) / (p : ℝ))) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hroot_low : ∀ j : Fin m, P.eval (ω (j.1 + 1)) = 0 := by
    intro j
    have h0 := congrArg (fun v : Euc (2 * m) => v (finProdFinEquiv (m := 2) (n := m) (0, j))) hr
    have h1 := congrArg (fun v : Euc (2 * m) => v (finProdFinEquiv (m := 2) (n := m) (1, j))) hr
    simp only [PiLp.zero_apply] at h0 h1
    have hcos_sum : ∑ a : Fin (2 * m), r a * Real.cos ((a.1 : ℝ) * cycloTheta m j) = 0 := by
      have heq_sum : (∑ a : Fin (2 * m), r a * Real.cos ((a.1 : ℝ) * cycloTheta m j)) =
          ∑ a : Fin (2 * m), r a * ((cycloZetaOrth m ^ a.1) (cycloOneVec m))
            (finProdFinEquiv (m := 2) (n := m) (0, j)) :=
        Finset.sum_congr rfl (fun a _ => by rw [(cyclo_vec_apply m a.1 j).1])
      rw [heq_sum]
      simpa [WithLp.ofLp_sum] using h0
    have hsin_sum : ∑ a : Fin (2 * m), r a * Real.sin ((a.1 : ℝ) * cycloTheta m j) = 0 := by
      have heq_sum : (∑ a : Fin (2 * m), r a * Real.sin ((a.1 : ℝ) * cycloTheta m j)) =
          ∑ a : Fin (2 * m), r a * ((cycloZetaOrth m ^ a.1) (cycloOneVec m))
            (finProdFinEquiv (m := 2) (n := m) (1, j)) :=
        Finset.sum_congr rfl (fun a _ => by rw [(cyclo_vec_apply m a.1 j).2])
      rw [heq_sum]
      simpa [WithLp.ofLp_sum] using h1
    have hth : 2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (p : ℝ) = cycloTheta m j := by
      unfold cycloTheta p; push_cast; ring
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hω_pow, hth]
    have hre : (∑ a : Fin (2 * m), (r a : ℂ) *
        ((Real.cos ((a.1 : ℝ) * cycloTheta m j) : ℂ) +
         (Real.sin ((a.1 : ℝ) * cycloTheta m j) : ℂ) * Complex.I)) =
        (↑(∑ a : Fin (2 * m), r a * Real.cos ((a.1 : ℝ) * cycloTheta m j)) : ℂ) +
        (↑(∑ a : Fin (2 * m), r a * Real.sin ((a.1 : ℝ) * cycloTheta m j)) : ℂ) * Complex.I := by
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _; ring
    rw [hre, hcos_sum, hsin_sum]
    simp
  have hconj_eval : ∀ z : ℂ, P.eval (starRingEnd ℂ z) = starRingEnd ℂ (P.eval z) := fun z => by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul, map_pow, Complex.conj_ofReal]
  have hroot_all : ∀ k ∈ Finset.Icc 1 (2 * m), P.eval (ω k) = 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    by_cases hkm : k ≤ m
    · have hk1 : 1 ≤ k := hk.1
      have hj : k - 1 < m := by omega
      have hkeq : (⟨k - 1, hj⟩ : Fin m).1 + 1 = k := by dsimp; omega
      rw [← hkeq]
      exact hroot_low ⟨k - 1, hj⟩
    · have hk1 : 1 ≤ k := hk.1
      have hk2 : k ≤ 2 * m := hk.2
      have hj : 2 * m - k < m := by omega
      have hconj_eq : ω k = starRingEnd ℂ (ω ((⟨2 * m - k, hj⟩ : Fin m).1 + 1)) := by
        have hp_ne : (p : ℝ) ≠ 0 := by unfold p; positivity
        have hang : 2 * Real.pi * (k : ℝ) / (p : ℝ) =
            2 * Real.pi - 2 * Real.pi * (((2 * m - k : ℕ) + 1 : ℕ) : ℝ) / (p : ℝ) := by
          field_simp [hp_ne]
          have hsum_nat : (2 * m - k + 1) + k = 2 * m + 1 := by omega
          have hR : ((2 * m - k + 1 : ℕ) : ℝ) + (k : ℝ) = (p : ℝ) := by
            unfold p; exact_mod_cast hsum_nat
          nlinarith
        dsimp only [ω]
        rw [Complex.exp_mul_I, Complex.exp_mul_I]
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        rw [hang, Real.cos_two_pi_sub, Real.sin_two_pi_sub]
        simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      rw [hconj_eq, hconj_eval, hroot_low ⟨2 * m - k, hj⟩, map_zero]
  have hω_inj : Set.InjOn ω (Finset.Icc 1 (2 * m) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    rcases heq with ⟨t, ht⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by unfold p; positivity
    have hre : 2 * Real.pi * (k₁ : ℝ) / (p : ℝ) =
        2 * Real.pi * (k₂ : ℝ) / (p : ℝ) + (t : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im ht
      have h1 : (↑(2 * Real.pi * (k₁ : ℝ) / (p : ℝ)) * Complex.I).im =
          2 * Real.pi * (k₁ : ℝ) / (p : ℝ) := by simp
      have h2 : (↑(2 * Real.pi * (k₂ : ℝ) / (p : ℝ)) * Complex.I +
          (t : ℂ) * (2 * ↑Real.pi * Complex.I)).im =
          2 * Real.pi * (k₂ : ℝ) / (p : ℝ) + (t : ℝ) * (2 * Real.pi) := by
        have htC : ((t : ℂ) * (2 * ↑Real.pi * Complex.I)) = ↑((t : ℝ) * (2 * Real.pi)) * Complex.I := by
          push_cast; ring
        rw [htC]
        simp
      rw [h1, h2] at him
      exact him
    have hdiff : ((k₁ : ℝ) - (k₂ : ℝ)) = (t : ℝ) * (p : ℝ) := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have h1 : (2 * Real.pi) * (((k₁ : ℝ) - (k₂ : ℝ)) / (p : ℝ)) = (2 * Real.pi) * (t : ℝ) := by
        have hlin : 2 * Real.pi * (k₁ : ℝ) / (p : ℝ) - 2 * Real.pi * (k₂ : ℝ) / (p : ℝ) =
            (t : ℝ) * (2 * Real.pi) := by linarith
        calc (2 * Real.pi) * (((k₁ : ℝ) - (k₂ : ℝ)) / (p : ℝ))
            = 2 * Real.pi * (k₁ : ℝ) / (p : ℝ) - 2 * Real.pi * (k₂ : ℝ) / (p : ℝ) := by ring
          _ = (t : ℝ) * (2 * Real.pi) := hlin
          _ = (2 * Real.pi) * (t : ℝ) := by ring
      have h2 := mul_left_cancel₀ h2pi h1
      exact (div_eq_iff (ne_of_gt hp_pos)).mp h2
    have hlt1 : -((p : ℝ)) < (k₁ : ℝ) - (k₂ : ℝ) := by
      unfold p; push_cast
      have : (k₁ : ℝ) ≥ 1 := by exact_mod_cast hk₁.1
      have : (k₂ : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hk₂.2
      linarith
    have hlt2 : (k₁ : ℝ) - (k₂ : ℝ) < (p : ℝ) := by
      unfold p; push_cast
      have : (k₂ : ℝ) ≥ 1 := by exact_mod_cast hk₂.1
      have : (k₁ : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hk₁.2
      linarith
    have ht0 : t = 0 := by
      have ht_gt : (-1 : ℝ) < (t : ℝ) := by nlinarith
      have ht_lt : (t : ℝ) < 1 := by nlinarith
      have h1 : (-1 : ℤ) < t := by exact_mod_cast ht_gt
      have h2 : t < 1 := by exact_mod_cast ht_lt
      omega
    rw [ht0, Int.cast_zero, zero_mul, sub_eq_zero] at hdiff
    exact_mod_cast hdiff
  have hP0 : P = 0 := by
    by_contra hPne
    let S : Finset ℂ := (Finset.Icc 1 (2 * m)).image ω
    have hScard : S.card = 2 * m := by
      rw [Finset.card_image_of_injOn hω_inj, Nat.card_Icc]
      omega
    have hSsub : S ⊆ P.roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      exact hroot_all k hk
    have hdeg_lt : P.natDegree < 2 * m := by
      have hmpos : 0 < 2 * m := by
        by_contra h0
        have hm0 : 2 * m = 0 := by omega
        apply hPne
        simp [P, hm0]
      have hdeg_le : P.natDegree ≤ 2 * m - 1 := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun a _ => ?_⟩
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.natDegree_X_pow]
        omega
      omega
    have hle : 2 * m ≤ P.natDegree := by
      calc 2 * m = S.card := hScard.symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hSsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
    omega
  intro a
  have hcoeff : P.coeff a.1 = (r a : ℂ) := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      have : a.1 ≠ b.1 := fun h => hba (Fin.ext h.symm)
      simp [this]
    · intro h; exact (h (Finset.mem_univ a)).elim
  rw [hP0, Polynomial.coeff_zero] at hcoeff
  exact_mod_cast hcoeff.symm

theorem cyclotomicD2pGroup_eq_split (m : ℕ) :
    cyclotomicD2pGroup m =
      splitCrystGroup (cycloLattice m) (cycloG m) (cycloG_preserves_cycloLattice m) := by
  apply le_antisymm
  · rw [cyclotomicD2pGroup, Subgroup.closure_le]
    intro γ hγ
    rcases hγ with hγ | ⟨v, hv, rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
      rcases hγ with rfl | rfl | rfl
      · exact mem_splitCrystGroup_of_mem_G (Subgroup.subset_closure (by simp))
      · exact mem_splitCrystGroup_of_mem_G (Subgroup.subset_closure (by simp))
      · exact mem_splitCrystGroup_of_mem_G (Subgroup.subset_closure (by simp))
    · refine ⟨by rw [linearPart_transIsom]; exact (cycloG m).one_mem, ?_⟩
      rw [transIsom_apply, zero_add]
      exact hv
  · intro γ ⟨hlin, h0⟩
    rw [isom_eq_trans_mul_linear γ]
    apply Subgroup.mul_mem
    · exact Subgroup.subset_closure (Or.inr ⟨γ 0, h0, rfl⟩)
    · refine Subgroup.closure_induction
        (p := fun g _ => g.toIsometryEquiv ∈ cyclotomicD2pGroup m)
        (fun g hg => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
          rcases hg with rfl | rfl | rfl
          · exact Subgroup.subset_closure (Or.inl (by simp))
          · exact Subgroup.subset_closure (Or.inl (by simp))
          · exact Subgroup.subset_closure (Or.inl (by simp)))
        (by
          have : (1 : Orth (2 * m)).toIsometryEquiv = 1 := by ext x; rfl
          rw [this]; exact (cyclotomicD2pGroup m).one_mem)
        (fun a b _ _ ha hb => by
          have : (a * b).toIsometryEquiv = a.toIsometryEquiv * b.toIsometryEquiv := by ext x; rfl
          rw [this]; exact (cyclotomicD2pGroup m).mul_mem ha hb)
        (fun a _ ha => by
          have : a⁻¹.toIsometryEquiv = a.toIsometryEquiv⁻¹ := by ext x; rfl
          rw [this]; exact (cyclotomicD2pGroup m).inv_mem ha)
        hlin

/-- **C32 (Conjecture 4.3 Family 2 — Cyclotomic `ℤ[ζ_p] ⋊ D_{2p}`):**
for prime `p = 2m + 1 ≥ 5`, `cyclotomicD2pGroup m` is cocompact crystallographic
and attains `W ≥ N ≥ 2^{2m} / (4m + 2)`. -/
theorem conj_4_3_cyclotomic_lower_proved {m : ℕ} (_hp : Nat.Prime (2 * m + 1)) (h5 : 5 ≤ 2 * m + 1) :
    IsCocompactCryst (cyclotomicD2pGroup m) ∧
    Finite (MaxFiniteClasses (cyclotomicD2pGroup m)) ∧
    2 ^ (2 * m) ≤ (4 * m + 2) * N (cyclotomicD2pGroup m) ∧
    N (cyclotomicD2pGroup m) ≤ W (cyclotomicD2pGroup m) := by
  have heq := cyclotomicD2pGroup_eq_split m
  -- Build ℝ-basis from the first 2m powers of ζ_p on cycloOneVec m
  let v : Fin (2 * m) → Euc (2 * m) := fun a => (cycloZetaOrth m ^ a.1) (cycloOneVec m)
  have hcard : Fintype.card (Fin (2 * m)) = Module.finrank ℝ (Euc (2 * m)) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  let b : Module.Basis (Fin (2 * m)) ℝ (Euc (2 * m)) :=
    basisOfLinearIndependentOfCardEqFinrank (cyclo_linearIndependent m) hcard
  have hb_apply : ∀ a : Fin (2 * m), b a = (cycloZetaOrth m ^ a.1) (cycloOneVec m) := fun a => by
    simp [b]
  -- Show cycloLattice m = Submodule.span ℤ (Set.range b)
  have hL_eq : (cycloLattice m : Set (Euc (2 * m))) =
      (Submodule.span ℤ (Set.range b) : Set (Euc (2 * m))) := by
    ext x
    constructor
    · intro hx
      refine AddSubgroup.closure_induction
        (p := fun w _ => w ∈ Submodule.span ℤ (Set.range b))
        (fun y hy => by
          rcases hy with ⟨j, rfl⟩
          dsimp only
          by_cases hlt : j.1 < 2 * m
          · have : (cycloZetaOrth m ^ j.1) (cycloOneVec m) = b ⟨j.1, hlt⟩ := (hb_apply ⟨j.1, hlt⟩).symm
            rw [this]
            exact Submodule.subset_span ⟨⟨j.1, hlt⟩, rfl⟩
          · have hj : j.1 = 2 * m := by omega
            have hsum := cyclo_sum_zero m
            rw [Fin.sum_univ_castSucc] at hsum
            have hlast : (cycloZetaOrth m ^ j.1) (cycloOneVec m) =
                -(∑ a : Fin (2 * m), b a) := by
              rw [hj]
              have h1 : (∑ a : Fin (2 * m), (cycloZetaOrth m ^ a.1) (cycloOneVec m)) +
                  (cycloZetaOrth m ^ (2 * m)) (cycloOneVec m) = 0 := by
                simpa using hsum
              have h2 : (cycloZetaOrth m ^ (2 * m)) (cycloOneVec m) =
                  -(∑ a : Fin (2 * m), (cycloZetaOrth m ^ a.1) (cycloOneVec m)) :=
                eq_neg_of_add_eq_zero_right h1
              rw [h2]
              congr 1
              apply Finset.sum_congr rfl
              intro a _; exact (hb_apply a).symm
            rw [hlast]
            exact Submodule.neg_mem _ (Submodule.sum_mem _ (fun a _ => Submodule.subset_span ⟨a, rfl⟩)))
        (Submodule.zero_mem _)
        (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
        (fun _ _ ha => Submodule.neg_mem _ ha)
        hx
    · intro hx
      refine Submodule.span_induction (p := fun w _ => w ∈ cycloLattice m)
        (fun y hy => by
          rcases hy with ⟨a, rfl⟩
          rw [hb_apply a]
          exact AddSubgroup.subset_closure ⟨⟨a.1, by omega⟩, rfl⟩)
        (cycloLattice m).zero_mem
        (fun _ _ _ _ ha hb => (cycloLattice m).add_mem ha hb)
        (fun c _ _ hx => (cycloLattice m).zsmul_mem hx c)
        hx
  -- Finite and cardinality bound on cycloG m
  let surjMap : Fin (2 * m + 1) × Fin 2 × Fin 2 → Orth (2 * m) :=
    fun p => (cycloZetaOrth m) ^ p.1.1 * (cycloConjOrth m) ^ p.2.1.1 * (negOrth (2 * m)) ^ p.2.2.1
  have hGsub : (cycloG m : Set (Orth (2 * m))) ⊆ Set.range surjMap := by
    intro g hg
    rcases cycloG_mem_form m hg with ⟨a, b, c, rfl⟩
    exact ⟨(a, b, c), rfl⟩
  have hGfin : (cycloG m : Set (Orth (2 * m))).Finite := (Set.finite_range surjMap).subset hGsub
  have : Finite (cycloG m) := hGfin.to_subtype
  have hGcard : Nat.card (cycloG m) ≤ 2 * (4 * m + 2) := by
    have hsurj : Function.Surjective (fun p : Fin (2 * m + 1) × Fin 2 × Fin 2 =>
        (⟨surjMap p, (cycloG m).mul_mem
          ((cycloG m).mul_mem
            (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) p.1.1)
            (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) p.2.1.1))
          (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) p.2.2.1)⟩ : cycloG m)) := by
      rintro ⟨g, hg⟩
      rcases hGsub hg with ⟨p, hp⟩
      exact ⟨p, Subtype.ext hp⟩
    have hle := Nat.card_le_card_of_surjective _ hsurj
    have hcard_prod : Nat.card (Fin (2 * m + 1) × Fin 2 × Fin 2) = 2 * (4 * m + 2) := by
      simp
      ring
    rwa [hcard_prod] at hle
  -- Cocompact crystallographic
  have hdisc_span := zspan_basis_disc_and_span b
  have hLdisc : ∀ R : ℝ, {v : Euc (2 * m) | v ∈ cycloLattice m ∧ ‖v‖ ≤ R}.Finite := by
    intro R
    convert hdisc_span.1 R using 1
    ext x; simp [← SetLike.mem_coe, hL_eq]
  have hLspan : Submodule.span ℝ (cycloLattice m : Set (Euc (2 * m))) = ⊤ := by
    rw [hL_eq]; exact hdisc_span.2
  have hΓsplit : IsCocompactCryst
      (splitCrystGroup (cycloLattice m) (cycloG m) (cycloG_preserves_cycloLattice m)) :=
    isCocompactCryst_splitCrystGroup _ _ _ hLdisc hLspan hGfin
  have hΓ : IsCocompactCryst (cyclotomicD2pGroup m) := heq ▸ hΓsplit
  have hfin : Finite (MaxFiniteClasses (cyclotomicD2pGroup m)) :=
    finite_maxFiniteClasses_of_cocompact hΓ
  have hnegG : negOrth (2 * m) ∈ cycloG m := Subgroup.subset_closure (by simp)
  have hbound := negOrth_two_torsion_split hΓsplit (by omega : 1 ≤ 2 * m) hnegG
  rw [← heq] at hbound
  have hmul : 2 * 2 ^ (2 * m) ≤ 2 * ((4 * m + 2) * N (cyclotomicD2pGroup m)) := by
    calc 2 * 2 ^ (2 * m) ≤ Nat.card (cycloG m) * N (cyclotomicD2pGroup m) := hbound
      _ ≤ (2 * (4 * m + 2)) * N (cyclotomicD2pGroup m) := Nat.mul_le_mul_right _ hGcard
      _ = 2 * ((4 * m + 2) * N (cyclotomicD2pGroup m)) := by ring
  have hlow : 2 ^ (2 * m) ≤ (4 * m + 2) * N (cyclotomicD2pGroup m) :=
    Nat.le_of_mul_le_mul_left hmul (by norm_num)
  exact ⟨hΓ, hfin, hlow, N_le_W_of_finite hfin⟩

/-! ### 3. Family 3: Steinberg Root-Lattice Group `A_p ⋊ (PSL_2(p) × {±I_p})` (C33) -/

theorem mobiusAction_one (p : ℕ) [Fact p.Prime] (x : Option (ZMod p)) :
    mobiusAction p 1 x = x := by
  cases x with
  | none =>
    simp [mobiusAction]
  | some z =>
    simp [mobiusAction]

theorem mobiusAction_mul (p : ℕ) [Fact p.Prime]
    (A B : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) (x : Option (ZMod p)) :
    mobiusAction p (A * B) x = mobiusAction p A (mobiusAction p B x) := by
  set a := A.1 0 0; set b := A.1 0 1; set c := A.1 1 0; set d := A.1 1 1
  set e := B.1 0 0; set f := B.1 0 1; set g := B.1 1 0; set h := B.1 1 1
  have hdetA : a * d - b * c = 1 := by
    have hd := A.2
    rw [Matrix.det_fin_two] at hd
    exact hd
  have hdetB : e * h - f * g = 1 := by
    have hd := B.2
    rw [Matrix.det_fin_two] at hd
    exact hd
  have hAB00 : (A * B).1 0 0 = a * e + b * g := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, e, g]
  have hAB01 : (A * B).1 0 1 = a * f + b * h := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, f, h]
  have hAB10 : (A * B).1 1 0 = c * e + d * g := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, c, d, e, g]
  have hAB11 : (A * B).1 1 1 = c * f + d * h := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, c, d, f, h]
  cases x with
  | none =>
    show (if (A * B).1 1 0 = 0 then none else some ((A * B).1 0 0 / (A * B).1 1 0)) =
      mobiusAction p A (if g = 0 then none else some (e / g))
    rw [hAB00, hAB10]
    by_cases hg : g = 0
    · have he : e ≠ 0 := by intro h0; rw [hg, h0] at hdetB; simp at hdetB
      have hce : c * e + d * g = c * e := by rw [hg]; ring
      have hae : a * e + b * g = a * e := by rw [hg]; ring
      rw [ite_eq_left hg, hce, hae]
      show (if c * e = 0 then none else some ((a * e) / (c * e))) =
        (if c = 0 then none else some (a / c))
      by_cases hc : c = 0
      · rw [hc, zero_mul, ite_eq_left rfl, ite_eq_left rfl]
      · have hce_ne : c * e ≠ 0 := mul_ne_zero hc he
        rw [ite_eq_right hce_ne, ite_eq_right hc]
        congr 1; field_simp [hc, he]
    · rw [ite_eq_right hg]
      show (if c * e + d * g = 0 then none else some ((a * e + b * g) / (c * e + d * g))) =
        (if c * (e / g) + d = 0 then none else some ((a * (e / g) + b) / (c * (e / g) + d)))
      have hden : c * (e / g) + d = (c * e + d * g) / g := by field_simp [hg]
      have hiff : c * (e / g) + d = 0 ↔ c * e + d * g = 0 := by
        rw [hden, div_eq_zero_iff]; simp [hg]
      by_cases h0 : c * e + d * g = 0
      · rw [ite_eq_left h0, ite_eq_left (hiff.mpr h0)]
      · have h0' : c * (e / g) + d ≠ 0 := fun h1 => h0 (hiff.mp h1)
        rw [ite_eq_right h0, ite_eq_right h0']
        congr 1; field_simp [hg, h0, h0']
  | some z =>
    show (if (A * B).1 1 0 * z + (A * B).1 1 1 = 0 then none
        else some (((A * B).1 0 0 * z + (A * B).1 0 1) / ((A * B).1 1 0 * z + (A * B).1 1 1))) =
      mobiusAction p A (if g * z + h = 0 then none else some ((e * z + f) / (g * z + h)))
    rw [hAB00, hAB01, hAB10, hAB11]
    by_cases hgz : g * z + h = 0
    · have hez : e * z + f ≠ 0 := by
        intro h0
        have h2 : (e * h - f * g) = e * (g * z + h) - g * (e * z + f) := by ring
        rw [hdetB, hgz, h0] at h2
        simp at h2
      have hnum : (a * e + b * g) * z + (a * f + b * h) = a * (e * z + f) + b * (g * z + h) := by ring
      have hden : (c * e + d * g) * z + (c * f + d * h) = c * (e * z + f) + d * (g * z + h) := by ring
      rw [hnum, hden, ite_eq_left hgz, hgz, mul_zero, add_zero, mul_zero, add_zero]
      show (if c * (e * z + f) = 0 then none else some ((a * (e * z + f)) / (c * (e * z + f)))) =
        (if c = 0 then none else some (a / c))
      by_cases hc : c = 0
      · rw [hc, zero_mul, ite_eq_left rfl, ite_eq_left rfl]
      · have hcz : c * (e * z + f) ≠ 0 := mul_ne_zero hc hez
        rw [ite_eq_right hcz, ite_eq_right hc]
        congr 1; field_simp [hc, hez]
    · rw [ite_eq_right hgz]
      show (if (c * e + d * g) * z + (c * f + d * h) = 0 then none
          else some (((a * e + b * g) * z + (a * f + b * h)) / ((c * e + d * g) * z + (c * f + d * h)))) =
        (if c * ((e * z + f) / (g * z + h)) + d = 0 then none
          else some ((a * ((e * z + f) / (g * z + h)) + b) / (c * ((e * z + f) / (g * z + h)) + d)))
      have hden : c * ((e * z + f) / (g * z + h)) + d =
          ((c * e + d * g) * z + (c * f + d * h)) / (g * z + h) := by
        rw [eq_div_iff hgz]
        calc (c * ((e * z + f) / (g * z + h)) + d) * (g * z + h)
            = c * (((e * z + f) / (g * z + h)) * (g * z + h)) + d * (g * z + h) := by ring
          _ = c * (e * z + f) + d * (g * z + h) := by rw [div_mul_cancel₀ _ hgz]
          _ = (c * e + d * g) * z + (c * f + d * h) := by ring
      have hiff : c * ((e * z + f) / (g * z + h)) + d = 0 ↔
          (c * e + d * g) * z + (c * f + d * h) = 0 := by
        rw [hden, div_eq_zero_iff]; simp [hgz]
      by_cases h0 : (c * e + d * g) * z + (c * f + d * h) = 0
      · rw [ite_eq_left h0, ite_eq_left (hiff.mpr h0)]
      · have h0' : c * ((e * z + f) / (g * z + h)) + d ≠ 0 := fun h1 => h0 (hiff.mp h1)
        rw [ite_eq_right h0, ite_eq_right h0']
        congr 1; field_simp [hgz, h0, h0']; ring

theorem mobiusAction_neg (p : ℕ) [Fact p.Prime]
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) (x : Option (ZMod p)) :
    mobiusAction p (-A) x = mobiusAction p A x := by
  have h00 : (-A).1 0 0 = -(A.1 0 0) := rfl
  have h01 : (-A).1 0 1 = -(A.1 0 1) := rfl
  have h10 : (-A).1 1 0 = -(A.1 1 0) := rfl
  have h11 : (-A).1 1 1 = -(A.1 1 1) := rfl
  cases x with
  | none =>
    simp only [mobiusAction, h00, h10]
    by_cases hc : A.1 1 0 = 0
    · simp [hc]
    · have hnc : -(A.1 1 0) ≠ 0 := neg_ne_zero.mpr hc
      rw [ite_eq_right hnc, ite_eq_right hc, neg_div_neg_eq]
  | some z =>
    simp only [mobiusAction, h00, h01, h10, h11]
    have hden : -(A.1 1 0) * z + -(A.1 1 1) = -(A.1 1 0 * z + A.1 1 1) := by ring
    have hnum : -(A.1 0 0) * z + -(A.1 0 1) = -(A.1 0 0 * z + A.1 0 1) := by ring
    rw [hden, hnum]
    by_cases hc : A.1 1 0 * z + A.1 1 1 = 0
    · simp [hc]
    · have hnc : -(A.1 1 0 * z + A.1 1 1) ≠ 0 := neg_ne_zero.mpr hc
      rw [ite_eq_right hnc, ite_eq_right hc, neg_div_neg_eq]

/-- Möbius action of `A ∈ SL_2(𝔽_p)` as a permutation of `Option (ZMod p)`. -/
noncomputable def mobiusPerm (p : ℕ) [Fact p.Prime]
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) : Equiv.Perm (Option (ZMod p)) where
  toFun := mobiusAction p A
  invFun := mobiusAction p A⁻¹
  left_inv x := by rw [← mobiusAction_mul, inv_mul_cancel, mobiusAction_one]
  right_inv x := by rw [← mobiusAction_mul, mul_inv_cancel, mobiusAction_one]

/-- Linear isometry on `zeroSumSpace p` induced by `(A, ε) ∈ SL_2(𝔽_p) × {±1}`. -/
noncomputable def steinbergZeroSumOrth (p : ℕ) [Fact p.Prime]
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    zeroSumSpace p ≃ₗᵢ[ℝ] zeroSumSpace p where
  toFun v :=
    ⟨WithLp.toLp 2 (fun y => (ε : ℝ) * v.1 ((mobiusPerm p A).symm y)), by
      show ∑ y : Option (ZMod p), (ε : ℝ) * v.1 ((mobiusPerm p A).symm y) = 0
      rw [← Finset.mul_sum]
      have hsum : ∑ y : Option (ZMod p), v.1 ((mobiusPerm p A).symm y) =
          ∑ x : Option (ZMod p), v.1 x :=
        Fintype.sum_equiv (mobiusPerm p A).symm _ _ (fun _ => rfl)
      rw [hsum, v.2, mul_zero]⟩
  invFun v :=
    ⟨WithLp.toLp 2 (fun y => (ε : ℝ) * v.1 (mobiusPerm p A y)), by
      show ∑ y : Option (ZMod p), (ε : ℝ) * v.1 (mobiusPerm p A y) = 0
      rw [← Finset.mul_sum]
      have hsum : ∑ y : Option (ZMod p), v.1 (mobiusPerm p A y) =
          ∑ x : Option (ZMod p), v.1 x :=
        Fintype.sum_equiv (mobiusPerm p A) _ _ (fun _ => rfl)
      rw [hsum, v.2, mul_zero]⟩
  map_add' u v := by ext y; simp [mul_add]
  map_smul' r v := by ext y; dsimp; ring
  left_inv v := by
    ext y
    change (ε : ℝ) * ((ε : ℝ) * v.1 ((mobiusPerm p A).symm (mobiusPerm p A y))) = v.1 y
    rw [(mobiusPerm p A).symm_apply_apply]
    rcases hε with rfl | rfl <;> simp
  right_inv v := by
    ext y
    change (ε : ℝ) * ((ε : ℝ) * v.1 (mobiusPerm p A ((mobiusPerm p A).symm y))) = v.1 y
    rw [(mobiusPerm p A).apply_symm_apply]
    rcases hε with rfl | rfl <;> simp
  norm_map' v := by
    change ‖WithLp.toLp 2 (fun y => (ε : ℝ) * v.1 ((mobiusPerm p A).symm y))‖ = ‖v.1‖
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    congr 1
    refine Fintype.sum_equiv (mobiusPerm p A).symm _ _ (fun y => ?_)
    change ((ε : ℝ) * v.1 ((mobiusPerm p A).symm y)) ^ 2 = (v.1 ((mobiusPerm p A).symm y)) ^ 2
    rcases hε with rfl | rfl <;> simp

theorem steinbergZeroSumOrth_apply (p : ℕ) [Fact p.Prime]
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (v : zeroSumSpace p) (x : Option (ZMod p)) :
    (steinbergZeroSumOrth p A ε hε v).1 (mobiusAction p A x) = (ε : ℝ) * v.1 x := by
  change (ε : ℝ) * v.1 ((mobiusPerm p A).symm (mobiusPerm p A x)) = (ε : ℝ) * v.1 x
  rw [(mobiusPerm p A).symm_apply_apply]

/-- Steinberg orthogonal point group `PSL_2(p) × {±I_p} ≤ O(p)` via `ι : H_p ≃ₗᵢ[ℝ] Euc p`. -/
def steinbergG (p : ℕ) [Fact p.Prime] (ι : zeroSumSpace p ≃ₗᵢ[ℝ] Euc p) : Subgroup (Orth p) where
  carrier := {g : Orth p | ∃ (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) (ε : ℤ),
    (ε = 1 ∨ ε = -1) ∧
    ∀ (v : zeroSumSpace p) (x : Option (ZMod p)),
      (ι.symm (g (ι v))).1 (mobiusAction p A x) = (ε : ℝ) * v.1 x}
  one_mem' := ⟨1, 1, Or.inl rfl, fun v x => by simp [mobiusAction_one]⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    rcases h₁ with ⟨A₁, ε₁, hε₁, hg₁⟩
    rcases h₂ with ⟨A₂, ε₂, hε₂, hg₂⟩
    refine ⟨A₁ * A₂, ε₁ * ε₂, ?_, fun v x => ?_⟩
    · rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> simp
    · rw [mobiusAction_mul]
      change (ι.symm (g₁ (g₂ (ι v)))).1 (mobiusAction p A₁ (mobiusAction p A₂ x)) = _
      have h2 : g₂ (ι v) = ι (ι.symm (g₂ (ι v))) := (ι.apply_symm_apply _).symm
      rw [h2, hg₁, hg₂]
      push_cast; ring
  inv_mem' {g} hg := by
    rcases hg with ⟨A, ε, hε, hg⟩
    refine ⟨A⁻¹, ε, hε, fun v x => ?_⟩
    have h1 := hg (ι.symm (g⁻¹ (ι v))) (mobiusAction p A⁻¹ x)
    have hginv : g (g⁻¹ (ι v)) = ι v := g.apply_symm_apply (ι v)
    rw [ι.apply_symm_apply, hginv, ι.symm_apply_apply,
      ← mobiusAction_mul, mul_inv_cancel, mobiusAction_one] at h1
    have hsq : (ε : ℝ) * (ε : ℝ) = 1 := by rcases hε with rfl | rfl <;> simp
    calc (ι.symm (g⁻¹ (ι v))).1 (mobiusAction p A⁻¹ x)
        = 1 * (ι.symm (g⁻¹ (ι v))).1 (mobiusAction p A⁻¹ x) := (one_mul _).symm
      _ = ((ε : ℝ) * (ε : ℝ)) * (ι.symm (g⁻¹ (ι v))).1 (mobiusAction p A⁻¹ x) := by rw [hsq]
      _ = (ε : ℝ) * ((ε : ℝ) * (ι.symm (g⁻¹ (ι v))).1 (mobiusAction p A⁻¹ x)) := by ring
      _ = (ε : ℝ) * v.1 x := by rw [← h1]

theorem card_SL2_zmod_le (p : ℕ) [Fact p.Prime] :
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) ≤ p * (p ^ 2 - 1) := by
  let Φ : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) →
      {v : ZMod p × ZMod p // v ≠ (0, 0)} × ZMod p :=
    fun A =>
      (⟨(A.1 0 0, A.1 1 0), by
        intro h0
        have ha : A.1 0 0 = 0 := congrArg Prod.fst h0
        have hc : A.1 1 0 = 0 := congrArg Prod.snd h0
        have hd := A.2
        rw [Matrix.det_fin_two, ha, hc] at hd
        simp at hd⟩,
       if A.1 0 0 ≠ 0 then A.1 0 1 else A.1 1 1)
  have hΦinj : Function.Injective Φ := by
    intro A B hAB
    have hcol : (A.1 0 0, A.1 1 0) = (B.1 0 0, B.1 1 0) :=
      congrArg (fun z => z.1.1) hAB
    have ha : A.1 0 0 = B.1 0 0 := congrArg Prod.fst hcol
    have hc : A.1 1 0 = B.1 1 0 := congrArg Prod.snd hcol
    have hsec : (if A.1 0 0 ≠ 0 then A.1 0 1 else A.1 1 1) =
        (if B.1 0 0 ≠ 0 then B.1 0 1 else B.1 1 1) := congrArg Prod.snd hAB
    have hdetA : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
      have h := A.2; rwa [Matrix.det_fin_two] at h
    have hdetB : B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 = 1 := by
      have h := B.2; rwa [Matrix.det_fin_two] at h
    apply Subtype.ext
    ext i j
    by_cases ha0 : A.1 0 0 = 0
    · have hb0 : B.1 0 0 = 0 := ha.symm.trans ha0
      have hc0 : A.1 1 0 ≠ 0 := by
        intro h0; rw [ha0, h0] at hdetA; simp at hdetA
      have hd : A.1 1 1 = B.1 1 1 := by simpa [ha0, hb0] using hsec
      have hb : A.1 0 1 = B.1 0 1 := by
        rw [ha0, zero_mul, zero_sub] at hdetA
        rw [hb0, zero_mul, zero_sub, ← hc] at hdetB
        have hmul : A.1 0 1 * A.1 1 0 = B.1 0 1 * A.1 1 0 := by
          have : -(A.1 0 1 * A.1 1 0) = -(B.1 0 1 * A.1 1 0) := hdetA.trans hdetB.symm
          exact neg_inj.mp this
        exact mul_right_cancel₀ hc0 hmul
      fin_cases i <;> fin_cases j <;> assumption
    · have hb0 : B.1 0 0 ≠ 0 := ha ▸ ha0
      have hb : A.1 0 1 = B.1 0 1 := by simpa [ha0, hb0] using hsec
      have hd : A.1 1 1 = B.1 1 1 := by
        rw [← ha, ← hb, ← hc] at hdetB
        have hmul : A.1 0 0 * A.1 1 1 = A.1 0 0 * B.1 1 1 := by
          have : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 =
              A.1 0 0 * B.1 1 1 - A.1 0 1 * A.1 1 0 := hdetA.trans hdetB.symm
          exact sub_left_inj.mp this
        exact mul_left_cancel₀ ha0 hmul
      fin_cases i <;> fin_cases j <;> assumption
  have hle := Fintype.card_le_of_injective Φ hΦinj
  have hcard : Fintype.card ({v : ZMod p × ZMod p // v ≠ (0, 0)} × ZMod p) = p * (p ^ 2 - 1) := by
    rw [Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_prod,
      ZMod.card, Fintype.card_unique]
    ring_nf
  omega

theorem steinbergG_card_le (p : ℕ) [Fact p.Prime] (hp : 13 ≤ p)
    (ι : zeroSumSpace p ≃ₗᵢ[ℝ] Euc p) :
    (steinbergG p ι : Set (Orth p)).Finite ∧ Nat.card (steinbergG p ι) ≤ p * (p ^ 2 - 1) := by
  let mkG : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) × Bool → Orth p := fun pair =>
    ι.symm.trans ((steinbergZeroSumOrth p pair.1 (if pair.2 then -1 else 1)
      (by cases pair.2 <;> simp)).trans ι)
  have hmkG_mem : ∀ pair, mkG pair ∈ steinbergG p ι := fun ⟨A, b⟩ => by
    refine ⟨A, if b then -1 else 1, by cases b <;> simp, fun v x => ?_⟩
    simp only [mkG, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    exact steinbergZeroSumOrth_apply p A _ _ v x
  have hGsub : (steinbergG p ι : Set (Orth p)) ⊆ Set.range mkG := by
    intro g ⟨A, ε, hε, hgf⟩
    refine ⟨(A, decide (ε = -1)), ?_⟩
    apply LinearIsometryEquiv.ext
    intro w
    apply ι.symm.injective
    apply Subtype.ext
    ext y
    obtain ⟨x, rfl⟩ := (mobiusPerm p A).surjective y
    have h1 := hgf (ι.symm w) x
    rw [ι.apply_symm_apply] at h1
    have h2 : (ι.symm (mkG (A, decide (ε = -1)) w)).1 (mobiusAction p A x) =
        ((if decide (ε = -1) then (-1 : ℤ) else 1 : ℤ) : ℝ) * (ι.symm w).1 x := by
      simp only [mkG, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
      exact steinbergZeroSumOrth_apply p A _ _ (ι.symm w) x
    change (ι.symm (mkG (A, decide (ε = -1)) w)).1 (mobiusAction p A x) =
      (ι.symm (g w)).1 (mobiusAction p A x)
    rw [h2, h1]
    rcases hε with rfl | rfl <;> simp
  have hGfin : (steinbergG p ι : Set (Orth p)).Finite := (Set.finite_range mkG).subset hGsub
  have : Finite (steinbergG p ι) := hGfin.to_subtype
  let _ : Fintype (steinbergG p ι) := Fintype.ofFinite _
  let f : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) × Bool → steinbergG p ι :=
    fun pair => ⟨mkG pair, hmkG_mem pair⟩
  have hfsurj : Function.Surjective f := by
    rintro ⟨g, hg⟩
    rcases hGsub hg with ⟨pair, hpair⟩
    exact ⟨pair, Subtype.ext hpair⟩
  have hneg_eq : ∀ pair : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) × Bool,
      f (-pair.1, pair.2) = f pair := by
    rintro ⟨A, b⟩
    apply Subtype.ext
    apply LinearIsometryEquiv.ext
    intro w
    apply ι.symm.injective
    apply Subtype.ext
    ext y
    obtain ⟨x, rfl⟩ := (mobiusPerm p A).surjective y
    have h1 : (ι.symm (mkG (A, b) w)).1 (mobiusAction p A x) =
        ((if b then (-1 : ℤ) else 1 : ℤ) : ℝ) * (ι.symm w).1 x := by
      simp only [mkG, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
      exact steinbergZeroSumOrth_apply p A _ _ (ι.symm w) x
    have h2 : (ι.symm (mkG (-A, b) w)).1 (mobiusAction p (-A) x) =
        ((if b then (-1 : ℤ) else 1 : ℤ) : ℝ) * (ι.symm w).1 x := by
      simp only [mkG, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
      exact steinbergZeroSumOrth_apply p (-A) _ _ (ι.symm w) x
    rw [mobiusAction_neg] at h2
    exact h2.trans h1.symm
  have hneg_ne : ∀ A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p), -A ≠ A := by
    intro A hEq
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hzero : ∀ i j, A.1 i j = 0 := fun i j => by
      have hij : -(A.1 i j) = A.1 i j := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) => M.1 i j) hEq
      have h2a : (2 : ZMod p) * A.1 i j = 0 := by
        calc (2 : ZMod p) * A.1 i j = A.1 i j + A.1 i j := two_mul _
          _ = -(A.1 i j) + A.1 i j := by nth_rw 1 [← hij]
          _ = 0 := neg_add_cancel _
      exact (mul_eq_zero.mp h2a).resolve_left h2
    have hd := A.2
    rw [Matrix.det_fin_two, hzero 0 0, hzero 0 1] at hd
    simp at hd
  classical
  have hfiber : ∀ g : steinbergG p ι,
      2 ≤ (Finset.univ.filter (fun pair => f pair = g)).card := by
    intro g
    rcases hfsurj g with ⟨⟨A, b⟩, hAb⟩
    have hmem1 : (A, b) ∈ Finset.univ.filter (fun pair => f pair = g) := by
      simp [hAb]
    have hmem2 : (-A, b) ∈ Finset.univ.filter (fun pair => f pair = g) := by
      simp [hneg_eq (A, b), hAb]
    have hne : (-A, b) ≠ (A, b) := fun h => hneg_ne A (congrArg Prod.fst h)
    have hpair_le : ({(A, b), (-A, b)} : Finset _).card ≤
        (Finset.univ.filter (fun pair => f pair = g)).card := by
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [Finset.card_pair hne.symm] at hpair_le
    exact hpair_le
  have h2card : 2 * Fintype.card (steinbergG p ι) ≤
      Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p) × Bool) := by
    calc 2 * Fintype.card (steinbergG p ι)
        = ∑ _g : steinbergG p ι, 2 := by simp [mul_comm]
      _ ≤ ∑ g : steinbergG p ι, (Finset.univ.filter (fun pair => f pair = g)).card :=
          Finset.sum_le_sum (fun g _ => hfiber g)
      _ = (Finset.univ : Finset (Matrix.SpecialLinearGroup (Fin 2) (ZMod p) × Bool)).card :=
          (Finset.card_eq_sum_card_fiberwise (f := f) (fun _ _ => Finset.mem_univ _)).symm
      _ = Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p) × Bool) := rfl
  rw [Fintype.card_prod, Fintype.card_bool] at h2card
  have hSL := card_SL2_zmod_le p
  rw [Nat.card_eq_fintype_card]
  exact ⟨hGfin, by omega⟩

theorem zeroSumSpace_finrank (p : ℕ) [NeZero p] :
    Module.finrank ℝ (zeroSumSpace p) = p := by
  let sumMap : EuclideanSpace ℝ (Option (ZMod p)) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ x : Option (ZMod p), v x
      map_add' := fun u v => by simp [Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← Finset.mul_sum] }
  have hker : LinearMap.ker sumMap = zeroSumSpace p := by
    ext v; rfl
  have hrange : LinearMap.range sumMap = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨EuclideanSpace.single (none : Option (ZMod p)) r, ?_⟩
    change ∑ x : Option (ZMod p), (EuclideanSpace.single (none : Option (ZMod p)) r) x = r
    simp [PiLp.single_apply]
  have hdim := LinearMap.finrank_range_add_finrank_ker sumMap
  rw [hker, hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace,
    Fintype.card_option, ZMod.card] at hdim
  omega

/-- **C33 (Conjecture 4.3 Family 3 — Steinberg Root-Lattice Group `A_p ⋊ (PSL_2(p) × {±I_p})`):**
for every prime `p ≥ 13`, the Steinberg crystallographic group exists, is cocompact
crystallographic, and attains `W ≥ N ≥ 2^{p+1} / (p(p^2 - 1))`. -/
theorem conj_4_3_steinberg_lower_proved (p : ℕ) [Fact p.Prime] (hp : 13 ≤ p) :
    ∃ Γ : Subgroup (EucIsom p),
      IsSteinbergApGroup p Γ ∧
      IsCocompactCryst Γ ∧
      Finite (MaxFiniteClasses Γ) ∧
      2 ^ (p + 1) ≤ p * (p ^ 2 - 1) * N Γ ∧
      N Γ ≤ W Γ := by
  have : NeZero p := ⟨by omega⟩
  have hdim : Module.finrank ℝ (zeroSumSpace p) = p := zeroSumSpace_finrank p
  let bOnb : OrthonormalBasis (Fin p) ℝ (zeroSumSpace p) :=
    (stdOrthonormalBasis ℝ (zeroSumSpace p)).reindex (finCongr hdim)
  let ι : zeroSumSpace p ≃ₗᵢ[ℝ] Euc p := bOnb.repr
  -- Standard ℤ-basis of rootLatticeAp p: e_z = single (some z) 1 - single none 1
  let eZ : ZMod p → zeroSumSpace p := fun z =>
    ⟨(EuclideanSpace.single (some z) (1 : ℝ) -
      EuclideanSpace.single (none : Option (ZMod p)) (1 : ℝ) : EuclideanSpace ℝ (Option (ZMod p))), by
      show ∑ x : Option (ZMod p), (EuclideanSpace.single (some z) (1 : ℝ) -
        EuclideanSpace.single (none : Option (ZMod p)) (1 : ℝ)) x = 0
      simp only [PiLp.sub_apply, Finset.sum_sub_distrib, PiLp.single_apply]
      simp⟩
  let finToZMod : Fin p ≃ ZMod p :=
    { toFun := fun i => (i.1 : ZMod p)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.2)
      right_inv := fun z => ZMod.natCast_zmod_val z }
  let bVec : Fin p → Euc p := fun i => ι (eZ (finToZMod i))
  have hbLI : LinearIndependent ℝ bVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : (∑ j : Fin p, c j • eZ (finToZMod j)) = 0 := by
      apply ι.injective
      rw [map_sum, map_zero]
      simpa [bVec, map_smul] using hc
    have hcoord := congrArg (fun v : zeroSumSpace p => v.1 (some (finToZMod i))) h0
    have hsum : (∑ j : Fin p, c j • eZ (finToZMod j)).1 (some (finToZMod i)) = c i := by
      rw [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply]
      have hterm : ∀ j : Fin p, (c j • eZ (finToZMod j)).1 (some (finToZMod i)) =
          if j = i then c j else 0 := fun j => by
        change c j * ((EuclideanSpace.single (some (finToZMod j)) (1 : ℝ)) (some (finToZMod i)) -
          (EuclideanSpace.single (none : Option (ZMod p)) (1 : ℝ)) (some (finToZMod i))) = _
        simp only [PiLp.single_apply, Option.some.injEq, reduceCtorEq, ↓reduceIte, sub_zero]
        by_cases hji : j = i
        · subst hji; simp
        · have hne : finToZMod j ≠ finToZMod i := fun h => hji (finToZMod.injective h)
          simp [hji, hne.symm]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      simp
    rw [hsum] at hcoord
    exact hcoord
  have hbCard : Fintype.card (Fin p) = Module.finrank ℝ (Euc p) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  let b : Module.Basis (Fin p) ℝ (Euc p) := basisOfLinearIndependentOfCardEqFinrank hbLI hbCard
  have hb_eq : ∀ i : Fin p, b i = ι (eZ (finToZMod i)) := fun i => by simp [b, bVec]
  let L : AddSubgroup (Euc p) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  -- Show L = ι '' rootLatticeAp p
  have hL_eq : (L : Set (Euc p)) = ι '' rootLatticeAp p := by
    ext w
    constructor
    · intro hw
      refine ⟨ι.symm w, ?_, ι.apply_symm_apply w⟩
      have hw' : w ∈ Submodule.span ℤ (Set.range b) := hw
      refine Submodule.span_induction (p := fun u _ => ι.symm u ∈ rootLatticeAp p)
        (fun u hu => by
          rcases hu with ⟨i, rfl⟩
          have hbi : ι.symm (b i) = eZ (finToZMod i) := by
            rw [hb_eq i]; exact ι.symm_apply_apply _
          rw [hbi]
          intro x
          change ∃ k : ℤ, (EuclideanSpace.single (some (finToZMod i)) (1 : ℝ)) x -
            (EuclideanSpace.single (none : Option (ZMod p)) (1 : ℝ)) x = (k : ℝ)
          cases x with
          | none => exact ⟨-1, by simp⟩
          | some z =>
            by_cases hzi : z = finToZMod i
            · subst hzi; exact ⟨1, by simp⟩
            · exact ⟨0, by simp [hzi]⟩)
        (fun x => ⟨0, by simp⟩)
        (fun u₁ u₂ _ _ h₁ h₂ x => by
          rcases h₁ x with ⟨k₁, hk₁⟩
          rcases h₂ x with ⟨k₂, hk₂⟩
          exact ⟨k₁ + k₂, by simp [map_add, hk₁, hk₂]⟩)
        (fun c u _ hu x => by
          rcases hu x with ⟨k, hk⟩
          refine ⟨c * k, ?_⟩
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ c (ι.symm u), Submodule.coe_smul,
            PiLp.smul_apply, smul_eq_mul, hk]
          push_cast; ring)
        hw'
    · rintro ⟨v, hv, rfl⟩
      choose k hk using hv
      have hv_eq : v = ∑ i : Fin p, (k (some (finToZMod i)) : ℤ) • eZ (finToZMod i) := by
        apply Subtype.ext
        ext x
        rw [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply]
        cases x with
        | some z =>
          have hterm : ∀ i : Fin p,
              ((k (some (finToZMod i)) : ℤ) • eZ (finToZMod i)).1 (some z) =
                if i = finToZMod.symm z then (k (some z) : ℝ) else 0 := fun i => by
            rw [← Int.cast_smul_eq_zsmul ℝ, Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul]
            change (k (some (finToZMod i)) : ℝ) *
              ((EuclideanSpace.single (some (finToZMod i)) (1 : ℝ)) (some z) -
               (EuclideanSpace.single (none : Option (ZMod p)) (1 : ℝ)) (some z)) = _
            simp only [PiLp.single_apply, Option.some.injEq, reduceCtorEq, ↓reduceIte, sub_zero]
            by_cases hiz : i = finToZMod.symm z
            · subst hiz; simp
            · have hne : finToZMod i ≠ z := fun h => hiz (by rw [← h, finToZMod.symm_apply_apply])
              simp [hiz, hne.symm]
          simp_rw [hterm]
          rw [Finset.sum_ite_eq']
          simp [hk (some z)]
        | none =>
          have hterm : ∀ i : Fin p,
              ((k (some (finToZMod i)) : ℤ) • eZ (finToZMod i)).1 none =
                -(v.1 (some (finToZMod i))) := fun i => by
            rw [← Int.cast_smul_eq_zsmul ℝ, Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul]
            change (k (some (finToZMod i)) : ℝ) *
              ((EuclideanSpace.single (some (finToZMod i)) (1 : ℝ)) none -
               (EuclideanSpace.single (none : Option (ZMod p)) (1 : ℝ)) none) = _
            simp only [PiLp.single_apply, reduceCtorEq, ↓reduceIte, zero_sub, mul_neg, mul_one]
            rw [← hk (some (finToZMod i))]
          simp_rw [hterm, Finset.sum_neg_distrib]
          have hsum_z : ∑ i : Fin p, v.1 (some (finToZMod i)) = ∑ z : ZMod p, v.1 (some z) :=
            Fintype.sum_equiv finToZMod _ _ (fun _ => rfl)
          rw [hsum_z]
          have hv0 : v.1 none + ∑ z : ZMod p, v.1 (some z) = 0 := by
            have h : ∑ x : Option (ZMod p), v.1 x = 0 := v.2
            rw [Fintype.sum_option] at h
            exact h
          linarith
      have hi_eq : ι v = ∑ i : Fin p, (k (some (finToZMod i)) : ℤ) • b i := by
        rw [hv_eq, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_zsmul, hb_eq i]
      show ι v ∈ Submodule.span ℤ (Set.range b)
      rw [hi_eq]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  -- steinbergG preserves L
  have hGinv : ∀ g ∈ steinbergG p ι, ∀ w ∈ L, g w ∈ L := by
    intro g hg w hw
    change w ∈ (L : Set (Euc p)) at hw
    change g w ∈ (L : Set (Euc p))
    rw [hL_eq] at hw ⊢
    rcases hw with ⟨v, hv, rfl⟩
    rcases hg with ⟨A, ε, _, hgf⟩
    refine ⟨ι.symm (g (ι v)), ?_, ι.apply_symm_apply _⟩
    intro y
    obtain ⟨x, rfl⟩ := (mobiusPerm p A).surjective y
    rcases hv x with ⟨k, hk⟩
    refine ⟨ε * k, ?_⟩
    change (ι.symm (g (ι v))).1 (mobiusAction p A x) = ((ε * k : ℤ) : ℝ)
    rw [hgf v x, hk]
    push_cast; ring
  let Γ : Subgroup (EucIsom p) := splitCrystGroup L (steinbergG p ι) hGinv
  have hGcard := steinbergG_card_le p hp ι
  have hdisc_span := zspan_basis_disc_and_span b
  have hΓ : IsCocompactCryst Γ :=
    isCocompactCryst_splitCrystGroup L (steinbergG p ι) hGinv hdisc_span.1 hdisc_span.2 hGcard.1
  have hfin : Finite (MaxFiniteClasses Γ) := finite_maxFiniteClasses_of_cocompact hΓ
  have hSteinberg : IsSteinbergApGroup p Γ := by
    refine ⟨ι, ?_, ?_, ?_⟩
    · rw [transLattice_splitCrystGroup]; exact hL_eq
    · intro g hg
      rw [pointGroup_splitCrystGroup] at hg
      exact mem_splitCrystGroup_of_mem_G hg
    · rw [pointGroup_splitCrystGroup]; rfl
  have hnegG : negOrth p ∈ steinbergG p ι := by
    refine ⟨1, -1, Or.inr rfl, fun v x => ?_⟩
    rw [mobiusAction_one]
    have hneg_apply : negOrth p (ι v) = -(ι v) := rfl
    rw [hneg_apply, map_neg, ι.symm_apply_apply]
    simp
  have hbound := negOrth_two_torsion_split hΓ (by omega : 1 ≤ p) hnegG
  have hlow : 2 ^ (p + 1) ≤ p * (p ^ 2 - 1) * N Γ := by
    calc 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ']
      _ ≤ Nat.card (steinbergG p ι) * N Γ := hbound
      _ ≤ p * (p ^ 2 - 1) * N Γ := Nat.mul_le_mul_right _ hGcard.2
  exact ⟨Γ, hSteinberg, hΓ, hfin, hlow, N_le_W_of_finite hfin⟩

end LebedevaOrbifolds.Proofs
