module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

@[expose] public section

/-!
# Explicit Crystallographic Constructions for Examples, Obstructions, and Families

This module defines the explicit crystallographic groups appearing in
Section 1 (pure `ℤ^n`), Example 2.7 (`P3_1` over `p3`), Table 2 (`D_∞` in 1D),
Theorem 3.3 (split `8k`-dimensional `C_6` subwreaths), Proposition 3.4
(`C_3 ≀ A_4` nine-grid counterexample), and Conjecture 4.3's three explicit
lower-bound families.
-/

namespace LebedevaOrbifolds

/-! ### 0. Reusable 2D block-rotation constructor -/

private lemma rot2_sq (c s x y : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2
      = (c ^ 2 + s ^ 2) * (x ^ 2 + y ^ 2) := by ring
    _ = 1 * (x ^ 2 + y ^ 2) := by rw [h]
    _ = x ^ 2 + y ^ 2 := one_mul _

private lemma rot2_left_x (c s x y : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    c * (c * x - s * y) + s * (s * x + c * y) = x := by
  calc c * (c * x - s * y) + s * (s * x + c * y)
      = (c ^ 2 + s ^ 2) * x := by ring
    _ = 1 * x := by rw [h]
    _ = x := one_mul _

private lemma rot2_left_y (c s x y : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    -s * (c * x - s * y) + c * (s * x + c * y) = y := by
  calc -s * (c * x - s * y) + c * (s * x + c * y)
      = (c ^ 2 + s ^ 2) * y := by ring
    _ = 1 * y := by rw [h]
    _ = y := one_mul _

private lemma rot2_right_x (c s x y : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    c * (c * x + s * y) - s * (-s * x + c * y) = x := by
  calc c * (c * x + s * y) - s * (-s * x + c * y)
      = (c ^ 2 + s ^ 2) * x := by ring
    _ = 1 * x := by rw [h]
    _ = x := one_mul _

private lemma rot2_right_y (c s x y : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    s * (c * x + s * y) + c * (-s * x + c * y) = y := by
  calc s * (c * x + s * y) + c * (-s * x + c * y)
      = (c ^ 2 + s ^ 2) * y := by ring
    _ = 1 * y := by rw [h]
    _ = y := one_mul _

/-- Block-diagonal 2D rotation in `O(2m)` rotating the `j`-th plane by `(c j, s j)`. -/
noncomputable def blockRot2Orth (m : ℕ) (c s : Fin m → ℝ)
    (hcs : ∀ j : Fin m, (c j) ^ 2 + (s j) ^ 2 = 1) : Orth (2 * m) where
  toFun v := WithLp.toLp 2 (fun idx =>
    let p := (finProdFinEquiv (m := 2) (n := m)).symm idx
    let x := v (finProdFinEquiv (m := 2) (n := m) (0, p.2))
    let y := v (finProdFinEquiv (m := 2) (n := m) (1, p.2))
    if p.1 = 0 then c p.2 * x - s p.2 * y else s p.2 * x + c p.2 * y)
  invFun v := WithLp.toLp 2 (fun idx =>
    let p := (finProdFinEquiv (m := 2) (n := m)).symm idx
    let x := v (finProdFinEquiv (m := 2) (n := m) (0, p.2))
    let y := v (finProdFinEquiv (m := 2) (n := m) (1, p.2))
    if p.1 = 0 then c p.2 * x + s p.2 * y else -(s p.2) * x + c p.2 * y)
  map_add' u v := by
    ext idx
    dsimp only [WithLp.ofLp_toLp, PiLp.add_apply]
    split_ifs <;> ring
  map_smul' r v := by
    ext idx
    dsimp only [WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  left_inv v := by
    ext idx
    let e := finProdFinEquiv (m := 2) (n := m)
    have hidx : e (e.symm idx) = idx := e.apply_symm_apply idx
    dsimp only [WithLp.ofLp_toLp]
    rcases hp : e.symm idx with ⟨a, b⟩
    have h0 : e ((0 : Fin 2), b) = finProdFinEquiv (m := 2) (n := m) (0, b) := rfl
    have h1 : e ((1 : Fin 2), b) = finProdFinEquiv (m := 2) (n := m) (1, b) := rfl
    have hs0 : (finProdFinEquiv (m := 2) (n := m)).symm (finProdFinEquiv (m := 2) (n := m) (0, b)) = (0, b) :=
      Equiv.symm_apply_apply _ _
    have hs1 : (finProdFinEquiv (m := 2) (n := m)).symm (finProdFinEquiv (m := 2) (n := m) (1, b)) = (1, b) :=
      Equiv.symm_apply_apply _ _
    change (if a = 0 then _ else _) = v idx
    rw [hs0, hs1]
    simp only [↓reduceIte, Fin.one_eq_zero_iff]
    fin_cases a
    · simp only [Fin.zero_eta, ↓reduceIte]
      have hbi : finProdFinEquiv (m := 2) (n := m) (0, b) = idx := by simpa [e, hp] using hidx
      rw [← hbi]
      exact rot2_left_x (c b) (s b) _ _ (hcs b)
    · simp only [Fin.mk_one, Fin.one_eq_zero_iff]
      have hbi : finProdFinEquiv (m := 2) (n := m) (1, b) = idx := by simpa [e, hp] using hidx
      rw [← hbi]
      exact rot2_left_y (c b) (s b) _ _ (hcs b)
  right_inv v := by
    ext idx
    let e := finProdFinEquiv (m := 2) (n := m)
    have hidx : e (e.symm idx) = idx := e.apply_symm_apply idx
    dsimp only [WithLp.ofLp_toLp]
    rcases hp : e.symm idx with ⟨a, b⟩
    have hs0 : (finProdFinEquiv (m := 2) (n := m)).symm (finProdFinEquiv (m := 2) (n := m) (0, b)) = (0, b) :=
      Equiv.symm_apply_apply _ _
    have hs1 : (finProdFinEquiv (m := 2) (n := m)).symm (finProdFinEquiv (m := 2) (n := m) (1, b)) = (1, b) :=
      Equiv.symm_apply_apply _ _
    change (if a = 0 then _ else _) = v idx
    rw [hs0, hs1]
    simp only [↓reduceIte, Fin.one_eq_zero_iff]
    fin_cases a
    · simp only [Fin.zero_eta, ↓reduceIte]
      have hbi : finProdFinEquiv (m := 2) (n := m) (0, b) = idx := by simpa [e, hp] using hidx
      rw [← hbi]
      exact rot2_right_x (c b) (s b) _ _ (hcs b)
    · simp only [Fin.mk_one, Fin.one_eq_zero_iff]
      have hbi : finProdFinEquiv (m := 2) (n := m) (1, b) = idx := by simpa [e, hp] using hidx
      rw [← hbi]
      exact rot2_right_y (c b) (s b) _ _ (hcs b)
  norm_map' v := by
    let e := finProdFinEquiv (m := 2) (n := m)
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    congr 1
    rw [← e.sum_comp, ← e.sum_comp]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have hs0 : e.symm (e (0, j)) = (0, j) := e.symm_apply_apply (0, j)
    have hs1 : e.symm (e (1, j)) = (1, j) := e.symm_apply_apply (1, j)
    change (if (e.symm (e (0, j))).1 = 0 then _ else _) ^ 2 +
        (if (e.symm (e (1, j))).1 = 0 then _ else _) ^ 2 = _
    rw [hs0, hs1]
    simp only [↓reduceIte, Fin.one_eq_zero_iff]
    exact rot2_sq (c j) (s j) _ _ (hcs j)

lemma half_sqrt3_sq : (-(1 / 2 : ℝ)) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma pos_half_sqrt3_sq : ((1 / 2 : ℝ)) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

/-! ### 1. Pure integer translation lattice `ℤ^n` and 1D infinite dihedral `D_∞` -/

/-- Standard integer lattice `ℤ^n ⊂ ℝ^n`. -/
def znLattice (n : ℕ) : Set (Euc n) :=
  {v : Euc n | ∀ i : Fin n, ∃ k : ℤ, v i = (k : ℝ)}

/-- Pure translation crystallographic group `ℤ^n ≤ Isom(E^n)`. -/
noncomputable def znGroup (n : ℕ) : Subgroup (EucIsom n) :=
  Subgroup.closure (transIsom '' znLattice n)

/-- Central inversion `-I_n ∈ O(n)`. -/
noncomputable def negOrth (n : ℕ) : Orth n where
  toFun v := -v
  invFun v := -v
  map_add' u v := neg_add u v
  map_smul' c v := by simp
  left_inv v := neg_neg v
  right_inv v := neg_neg v
  norm_map' v := norm_neg v

/-- One-dimensional infinite dihedral group `D_∞ = ℤ ⋊ {±I_1} ≤ Isom(E^1)`. -/
noncomputable def dihedralInf1D : Subgroup (EucIsom 1) :=
  Subgroup.closure ({(negOrth 1).toIsometryEquiv} ∪ transIsom '' znLattice 1)

/-! ### 2. Hexagonal wallpaper `p3` and torsion-free 3D screw group `P3_1` (Example 2.7) -/

/-- Planar `120°` rotation `(x, y) ↦ (-x/2 - (√3/2)y, (√3/2)x - y/2)` in `O(2)`. -/
noncomputable def rot120 : Orth 2 :=
  blockRot2Orth 1 (fun _ => -(1 / 2)) (fun _ => Real.sqrt 3 / 2) (fun _ => half_sqrt3_sq)

/-- Hexagonal lattice `A_2 = ℤ(1,0) + ℤ(-1/2, √3/2)` in `E^2`. -/
def hexLattice2D : Set (Euc 2) :=
  {v : Euc 2 | ∃ a b : ℤ,
    v 0 = (a : ℝ) - (b : ℝ) / 2 ∧
    v 1 = (b : ℝ) * Real.sqrt 3 / 2}

/-- Planar wallpaper group `p3 = A_2 ⋊ C_3 ≤ Isom(E^2)`. -/
noncomputable def p3Group : Subgroup (EucIsom 2) :=
  Subgroup.closure ({rot120.toIsometryEquiv} ∪ transIsom '' hexLattice2D)

/-- Three-dimensional `120°` rotation about the `z`-axis in `O(3)`. -/
noncomputable def rot120_3D : Orth 3 where
  toFun v := WithLp.toLp 2
    ![-(1 / 2 : ℝ) * v 0 - (Real.sqrt 3 / 2) * v 1,
      (Real.sqrt 3 / 2) * v 0 + -(1 / 2 : ℝ) * v 1,
      v 2]
  invFun v := WithLp.toLp 2
    ![-(1 / 2 : ℝ) * v 0 + (Real.sqrt 3 / 2) * v 1,
      -(Real.sqrt 3 / 2) * v 0 + -(1 / 2 : ℝ) * v 1,
      v 2]
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv v := by
    ext i
    fin_cases i
    · exact rot2_left_x (-(1 / 2)) (Real.sqrt 3 / 2) (v 0) (v 1) half_sqrt3_sq
    · exact rot2_left_y (-(1 / 2)) (Real.sqrt 3 / 2) (v 0) (v 1) half_sqrt3_sq
    · rfl
  right_inv v := by
    ext i
    fin_cases i
    · exact rot2_right_x (-(1 / 2)) (Real.sqrt 3 / 2) (v 0) (v 1) half_sqrt3_sq
    · exact rot2_right_y (-(1 / 2)) (Real.sqrt 3 / 2) (v 0) (v 1) half_sqrt3_sq
    · rfl
  norm_map' v := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    congr 1
    have h := rot2_sq (-(1 / 2)) (Real.sqrt 3 / 2) (v 0) (v 1) half_sqrt3_sq
    change (-(1 / 2 : ℝ) * v 0 - Real.sqrt 3 / 2 * v 1) ^ 2 +
      (Real.sqrt 3 / 2 * v 0 + -(1 / 2 : ℝ) * v 1) ^ 2 + (v 2) ^ 2 =
      (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2
    linarith

/-- Hexagonal prism lattice `L = A_2 ⊕ ℤ e_3` in `E^3`. -/
def p31Lattice : Set (Euc 3) :=
  {v : Euc 3 | ∃ a b c : ℤ,
    v 0 = (a : ℝ) - (b : ℝ) / 2 ∧
    v 1 = (b : ℝ) * Real.sqrt 3 / 2 ∧
    v 2 = (c : ℝ)}

/-- Screw motion `(z, t) ↦ (e^{2πi/3} z, t + 1/3)` generating `P3_1`. -/
noncomputable def p31Screw : EucIsom 3 :=
  transIsom (WithLp.toLp 2 ![0, 0, (1 / 3 : ℝ)]) * rot120_3D.toIsometryEquiv

/-- Torsion-free 3D crystallographic screw group `P3_1 ≤ Isom(E^3)`. -/
noncomputable def p31Group : Subgroup (EucIsom 3) :=
  Subgroup.closure ({p31Screw} ∪ transIsom '' p31Lattice)

/-! ### 3. Split `8k`-dimensional `C_6` subwreaths (Theorem 3.3) -/

/-- Canonical index equivalence `Fin 2 × Fin 4 ≃ Fin 8` identifying `ℂ^4 ≅ ℝ^8`. -/
def fin24 : Fin 2 × Fin 4 ≃ Fin 8 :=
  finProdFinEquiv (m := 2) (n := 4)

/-- Eisenstein ring `𝒪 = ℤ[ζ_6]` inside `ℝ × ℝ ≅ ℂ`, where `ζ_6 = 1/2 + (√3/2)i`. -/
def eisensteinO : Set (ℝ × ℝ) :=
  {p | ∃ a b : ℤ, p.1 = (a : ℝ) + (b : ℝ) / 2 ∧ p.2 = (b : ℝ) * Real.sqrt 3 / 2}

/-- Even Eisenstein ideal `2 𝒪 ⊂ ℝ × ℝ`. -/
def twoEisensteinO : Set (ℝ × ℝ) :=
  {p | ∃ q ∈ eisensteinO, p = (2 * q.1, 2 * q.2)}

/-- Extract the `j`-th complex coordinate (`j : Fin 4`) from a vector in `Euc 8`. -/
def pairOfEuc8 (v : Euc 8) (j : Fin 4) : ℝ × ℝ :=
  (v (fin24 (0, j)), v (fin24 (1, j)))

/-- Single-block 8D lattice `L_1 = {x ∈ 𝒪^4 | x_1 + x_2 + x_3 ∈ 2𝒪}` in `Euc 8`. -/
def c6BlockLatticeL1 : Set (Euc 8) :=
  {v : Euc 8 |
    (∀ j : Fin 4, pairOfEuc8 v j ∈ eisensteinO) ∧
    ((pairOfEuc8 v 0).1 + (pairOfEuc8 v 1).1 + (pairOfEuc8 v 2).1,
     (pairOfEuc8 v 0).2 + (pairOfEuc8 v 1).2 + (pairOfEuc8 v 2).2) ∈ twoEisensteinO}

/-- Scalar `ζ_6 I_4` rotation on `ℂ^4 ≅ Euc 8`. -/
noncomputable def c6ScalarZeta6 : Orth 8 :=
  blockRot2Orth 4 (fun _ => (1 / 2)) (fun _ => Real.sqrt 3 / 2) (fun _ => pos_half_sqrt3_sq)

/-- Outer Klein four-group `Q = V_4` of even sign flips on the first three complex coordinates. -/
def c6KleinQ : Subgroup (Orth 8) where
  carrier := {g : Orth 8 | ∃ s : Fin 4 → ℤ,
    (∀ j, s j = 1 ∨ s j = -1) ∧
    s 3 = 1 ∧
    s 0 * s 1 * s 2 = 1 ∧
    ∀ (v : Euc 8) (idx : Fin 8),
      g v idx = (s (fin24.symm idx).2 : ℝ) * v idx}
  one_mem' := ⟨fun _ => 1, fun _ => Or.inl rfl, rfl, rfl, fun v idx => by simp⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    rcases h₁ with ⟨s₁, hs₁, h3₁, hp₁, hg₁⟩
    rcases h₂ with ⟨s₂, hs₂, h3₂, hp₂, hg₂⟩
    refine ⟨fun j => s₁ j * s₂ j, fun j => ?_, ?_, ?_, fun v idx => ?_⟩
    · rcases hs₁ j with h | h <;> rcases hs₂ j with h' | h' <;> simp [h, h']
    · simp [h3₁, h3₂]
    · calc (s₁ 0 * s₂ 0) * (s₁ 1 * s₂ 1) * (s₁ 2 * s₂ 2)
          = (s₁ 0 * s₁ 1 * s₁ 2) * (s₂ 0 * s₂ 1 * s₂ 2) := by ring
        _ = 1 * 1 := by rw [hp₁, hp₂]
        _ = 1 := one_mul 1
    · change g₁ (g₂ v) idx = _
      rw [hg₁, hg₂]
      simp only [Int.cast_mul]
      ring
  inv_mem' {g} hg := by
    rcases hg with ⟨s, hs, h3, hp, hg⟩
    refine ⟨s, hs, h3, hp, fun v idx => ?_⟩
    have h := hg (g⁻¹ v) idx
    have hgv : g (g⁻¹ v) = v := g.apply_symm_apply v
    rw [hgv] at h
    have hsq : ((s (fin24.symm idx).2 : ℝ)) * ((s (fin24.symm idx).2 : ℝ)) = 1 := by
      rcases hs (fin24.symm idx).2 with h' | h' <;> simp [h']
    calc g⁻¹ v idx = 1 * g⁻¹ v idx := (one_mul _).symm
      _ = ((s (fin24.symm idx).2 : ℝ) * (s (fin24.symm idx).2 : ℝ)) * g⁻¹ v idx := by rw [hsq]
      _ = (s (fin24.symm idx).2 : ℝ) * ((s (fin24.symm idx).2 : ℝ) * g⁻¹ v idx) := by ring
      _ = (s (fin24.symm idx).2 : ℝ) * v idx := by rw [← h]

/-- Project a vector in `Euc (8 * k)` onto its `j`-th 8-dimensional block. -/
noncomputable def blockProj8 (k : ℕ) (j : Fin k) (v : Euc (8 * k)) : Euc 8 :=
  WithLp.toLp 2 (fun m : Fin 8 => v (finProdFinEquiv (m := 8) (n := k) (m, j)))

/-- Direct-sum lattice `L_1^k ⊂ Euc (8 * k)`. -/
def c6LatticeK (k : ℕ) : Set (Euc (8 * k)) :=
  {v : Euc (8 * k) | ∀ j : Fin k, blockProj8 k j v ∈ c6BlockLatticeL1}

/-- Pure normal kernel `C_6^k ≤ O(8k)` acting independently by powers of `ζ_6` on each block. -/
def c6PureKernel (k : ℕ) : Subgroup (Orth (8 * k)) where
  carrier := {g : Orth (8 * k) | ∀ j : Fin k, ∃ h : Orth 8,
    h ∈ Subgroup.closure ({c6ScalarZeta6} : Set (Orth 8)) ∧
    ∀ v : Euc (8 * k), blockProj8 k j (g v) = h (blockProj8 k j v)}
  one_mem' := fun _ => ⟨1, Subgroup.one_mem _, fun _ => rfl⟩
  mul_mem' {g₁ g₂} h₁ h₂ j := by
    rcases h₁ j with ⟨a₁, ha₁, eq₁⟩
    rcases h₂ j with ⟨a₂, ha₂, eq₂⟩
    refine ⟨a₁ * a₂, Subgroup.mul_mem _ ha₁ ha₂, fun v => ?_⟩
    change blockProj8 k j (g₁ (g₂ v)) = a₁ (a₂ (blockProj8 k j v))
    rw [eq₁, eq₂]
  inv_mem' {g} hg j := by
    rcases hg j with ⟨a, ha, eq⟩
    refine ⟨a⁻¹, Subgroup.inv_mem _ ha, fun v => ?_⟩
    have h := eq (g⁻¹ v)
    have hgv : g (g⁻¹ v) = v := g.apply_symm_apply v
    rw [hgv] at h
    have h' := congrArg (fun w => a⁻¹ w) h
    have hav : a⁻¹ (a (blockProj8 k j (g⁻¹ v))) = blockProj8 k j (g⁻¹ v) :=
      a.symm_apply_apply _
    rw [hav] at h'
    exact h'.symm

/-- Predicate that `g ∈ O(8k)` belongs to the wreath product `(C_6 × Q) ≀ S_k`. -/
def IsInC6QWreath (k : ℕ) (g : Orth (8 * k)) : Prop :=
  ∃ (σ : Equiv.Perm (Fin k)) (h : Fin k → Orth 8),
    (∀ j : Fin k, h j ∈ Subgroup.closure ({c6ScalarZeta6} : Set (Orth 8)) ⊔ c6KleinQ) ∧
    ∀ (v : Euc (8 * k)) (j : Fin k),
      blockProj8 k (σ j) (g v) = h j (blockProj8 k j v)

/-- Split (symmorphic) coupled `8k`-dimensional `C_6` subwreath `Γ = L_1^k ⋊ G` of Theorem 3.3. -/
def IsSplitC6Subwreath (k : ℕ) (Γ : Subgroup (EucIsom (8 * k))) : Prop :=
  1 ≤ k ∧
  (transLattice Γ : Set (Euc (8 * k))) = c6LatticeK k ∧
  (∀ g ∈ pointGroup Γ, g.toIsometryEquiv ∈ Γ) ∧
  c6PureKernel k ≤ pointGroup Γ ∧
  (∀ g ∈ pointGroup Γ, IsInC6QWreath k g)

/-! ### 4. `C_3 ≀ A_4` Nine-Grid Counterexample (Proposition 3.4) -/

/-- Eisenstein ring `𝒪_3 = ℤ[ω]` inside `ℝ × ℝ ≅ ℂ`, where `ω = -1/2 + (√3/2)i`. -/
def eisensteinO3 : Set (ℝ × ℝ) :=
  {p | ∃ a b : ℤ, p.1 = (a : ℝ) - (b : ℝ) / 2 ∧ p.2 = (b : ℝ) * Real.sqrt 3 / 2}

/-- Complex multiplication on `ℝ × ℝ`. -/
def cMul (z w : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- The Eisenstein prime `ϖ = 1 - ω`, its square `ϖ²`, `w = 1/ϖ`, and `u = 1/ϖ²`. -/
noncomputable def varpi : ℝ × ℝ := (3 / 2, -(Real.sqrt 3 / 2))
noncomputable def varpiSq : ℝ × ℝ := (3 / 2, -(3 * Real.sqrt 3 / 2))
noncomputable def nineGridW : ℝ × ℝ := (1 / 2, Real.sqrt 3 / 6)
noncomputable def nineGridU : ℝ × ℝ := (1 / 6, Real.sqrt 3 / 6)

/-- Nine-point grid `Λ_2 = ϖ^{-2} 𝒪_3` on one complex coordinate (`|Λ_2 / 𝒪_3| = 9`). -/
def lambda2Single : Set (ℝ × ℝ) :=
  {p | cMul varpiSq p ∈ eisensteinO3}

/-- Four-site nine-point grid `Λ_2^4 ⊂ Euc 8`. -/
def lambda2Grid4 : Set (Euc 8) :=
  {v : Euc 8 | ∀ j : Fin 4, pairOfEuc8 v j ∈ lambda2Single}

/-- Ternary repetition lattice `L = 𝒪_3^4 + ℤ · (1,1,1,1) w ⊂ Euc 8`. -/
def nineGridLattice : Set (Euc 8) :=
  {v : Euc 8 | ∃ (m : ℤ), ∀ j : Fin 4,
    ((pairOfEuc8 v j).1 - (m : ℝ) * nineGridW.1,
     (pairOfEuc8 v j).2 - (m : ℝ) * nineGridW.2) ∈ eisensteinO3}

/-- Addition on `𝔽_4` labeled by `Fin 4` (`0=0, 1=1, 2=θ, 3=θ²`). -/
def f4Add (a b : Fin 4) : Fin 4 :=
  match a.1, b.1 with
  | 0, y => ⟨y % 4, Nat.mod_lt _ (Nat.succ_pos 3)⟩
  | x, 0 => ⟨x % 4, Nat.mod_lt _ (Nat.succ_pos 3)⟩
  | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0
  | _, _ => 0

/-- Multiplication by the generator `θ ∈ 𝔽_4^\times` on `Fin 4` (`0↦0, 1↦2↦3↦1`). -/
def f4MulTheta : Equiv.Perm (Fin 4) where
  toFun i := match i.1 with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1
  invFun i := match i.1 with | 0 => 0 | 2 => 1 | 3 => 2 | _ => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Discrete logarithm `ℓ : 𝔽_4^\times → {0, 1, 2}` (`ℓ(1)=0, ℓ(θ)=1, ℓ(θ²)=2`; `0` at `0`). -/
def f4Log (x : Fin 4) : ℕ :=
  match x.1 with | 1 => 0 | 2 => 1 | 3 => 2 | _ => 0

/-- Linear rotation by `ω` at site `i` and identity elsewhere in `O(8)`. -/
noncomputable def nineGridRotLin (i : Fin 4) : Orth 8 :=
  blockRot2Orth 4
    (fun j => if j = i then -(1 / 2) else 1)
    (fun j => if j = i then Real.sqrt 3 / 2 else 0)
    (fun j => by
      by_cases hj : j = i
      · simp only [hj, ↓reduceIte]
        exact half_sqrt3_sq
      · simp [hj])

/-- Spectator shift vector of `R_i` (`0` at site `i`, `ℓ(j - i) w` at site `j ≠ i`). -/
noncomputable def nineGridRShift (i : Fin 4) : Euc 8 :=
  WithLp.toLp 2 (fun idx =>
    let p := fin24.symm idx
    if p.2 = i then 0
    else
      let c : ℝ := (f4Log (f4Add p.2 i) : ℝ)
      if p.1 = 0 then c * nineGridW.1 else c * nineGridW.2)

/-- Generator `R_i ∈ Isom(E^8)` of the nine-grid counterexample. -/
noncomputable def nineGridR (i : Fin 4) : EucIsom 8 :=
  transIsom (nineGridRShift i) * (nineGridRotLin i).toIsometryEquiv

/-- Site-permutation orthogonal map induced by `σ : Equiv.Perm (Fin 4)` on `Euc 8`. -/
noncomputable def sitePermOrth (σ : Equiv.Perm (Fin 4)) : Orth 8 where
  toFun v := WithLp.toLp 2 (fun idx =>
    let p := fin24.symm idx
    v (fin24 (p.1, σ.symm p.2)))
  invFun v := WithLp.toLp 2 (fun idx =>
    let p := fin24.symm idx
    v (fin24 (p.1, σ p.2)))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv v := by
    ext idx
    simp [fin24.apply_symm_apply]
  right_inv v := by
    ext idx
    simp [fin24.apply_symm_apply]
  norm_map' v := by
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    congr 1
    rw [← fin24.sum_comp, ← fin24.sum_comp]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Fintype.sum_equiv σ.symm _ _ (fun j => ?_)
    simp [Fin.sum_univ_two, WithLp.ofLp_toLp, Equiv.symm_apply_apply]

/-- Pure `𝔽_4`-translation permutation `j ↦ j + a` on `Fin 4`. -/
def f4TransPerm (a : Fin 4) : Equiv.Perm (Fin 4) where
  toFun j := f4Add j a
  invFun j := f4Add j a
  left_inv j := by fin_cases a <;> fin_cases j <;> rfl
  right_inv j := by fin_cases a <;> fin_cases j <;> rfl

/-- Pure `𝔽_4`-translation generator `τ_a ∈ Isom(E^8)`. -/
noncomputable def nineGridTau (a : Fin 4) : EucIsom 8 :=
  (sitePermOrth (f4TransPerm a)).toIsometryEquiv

/-- Constant shift `(-u, -u, -u, -u)` of the 3-cycle `σ̃`. -/
noncomputable def nineGridSigmaShift : Euc 8 :=
  WithLp.toLp 2 (fun idx =>
    let p := fin24.symm idx
    if p.1 = 0 then -nineGridU.1 else -nineGridU.2)

/-- Lifted 3-cycle `σ̃ ∈ Isom(E^8)` with permutation `j ↦ θj` and shift `(-u,-u,-u,-u)`. -/
noncomputable def nineGridSigma : EucIsom 8 :=
  transIsom nineGridSigmaShift * (sitePermOrth f4MulTheta).toIsometryEquiv

/-- The 8-dimensional `C_3 ≀ A_4` nine-grid counterexample group `Γ ≤ Isom(E^8)`. -/
noncomputable def nineGridGroup : Subgroup (EucIsom 8) :=
  Subgroup.closure
    ((Set.range nineGridR) ∪ (Set.range nineGridTau) ∪ {nineGridSigma} ∪
      transIsom '' nineGridLattice)

/-! ### 5. Conjecture 4.3 Lower-Bound Families (Section 4) -/

/-- Sign-flip orthogonal group `C_2^n ≤ O(n)`. -/
def signFlipGroup (n : ℕ) : Subgroup (Orth n) where
  carrier := {g : Orth n | ∃ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ∀ (v : Euc n) (i : Fin n), g v i = (ε i : ℝ) * v i}
  one_mem' := ⟨fun _ => 1, fun _ => Or.inl rfl, fun v i => by simp⟩
  mul_mem' {g₁ g₂} h₁ h₂ := by
    rcases h₁ with ⟨ε₁, hε₁, hg₁⟩
    rcases h₂ with ⟨ε₂, hε₂, hg₂⟩
    refine ⟨fun i => ε₁ i * ε₂ i, fun i => ?_, fun v i => ?_⟩
    · rcases hε₁ i with h | h <;> rcases hε₂ i with h' | h' <;> simp [h, h']
    · change g₁ (g₂ v) i = _
      rw [hg₁, hg₂, Int.cast_mul]
      ring
  inv_mem' {g} hg := by
    rcases hg with ⟨ε, hε, hg⟩
    refine ⟨ε, hε, fun v i => ?_⟩
    have h := hg (g⁻¹ v) i
    have hgv : g (g⁻¹ v) = v := g.apply_symm_apply v
    rw [hgv] at h
    have hsq : ((ε i : ℝ)) * ((ε i : ℝ)) = 1 := by
      rcases hε i with h' | h' <;> simp [h']
    calc g⁻¹ v i = 1 * g⁻¹ v i := (one_mul _).symm
      _ = ((ε i : ℝ) * (ε i : ℝ)) * g⁻¹ v i := by rw [hsq]
      _ = (ε i : ℝ) * ((ε i : ℝ) * g⁻¹ v i) := by ring
      _ = (ε i : ℝ) * v i := by rw [← h]

/-- Cyclic coordinate shift on `Fin n`. -/
def cycShiftPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  match n with
  | 0 => Equiv.refl _
  | m + 1 =>
    { toFun := fun i => ⟨(i.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
      invFun := fun i => ⟨(i.1 + m) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
      left_inv := fun i => by
        ext
        change ((i.1 + 1) % (m + 1) + m) % (m + 1) = i.1
        rw [Nat.mod_add_mod]
        have : i.1 + 1 + m = i.1 + (m + 1) := by ring
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      right_inv := fun i => by
        ext
        change ((i.1 + m) % (m + 1) + 1) % (m + 1) = i.1
        rw [Nat.mod_add_mod]
        have : i.1 + m + 1 = i.1 + (m + 1) := by ring
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2] }

/-- Coordinate-permutation orthogonal map `σ ∈ O(n)`. -/
noncomputable def coordPermOrth {n : ℕ} (σ : Equiv.Perm (Fin n)) : Orth n where
  toFun v := WithLp.toLp 2 (fun i => v (σ.symm i))
  invFun v := WithLp.toLp 2 (fun i => v (σ i))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  norm_map' v := by
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    congr 1
    exact Fintype.sum_equiv σ.symm _ _ (fun _ => rfl)

/-- Imprimitive monomial crystallographic family `ℤ^n ⋊ (C_2^n ⋊ C_n)` (Conjecture 4.3). -/
noncomputable def monomialCnGroup (n : ℕ) : Subgroup (EucIsom n) :=
  Subgroup.closure
    ((fun g : Orth n => g.toIsometryEquiv) '' (signFlipGroup n : Set (Orth n)) ∪
     {(coordPermOrth (cycShiftPerm n)).toIsometryEquiv} ∪
     transIsom '' znLattice n)

/-- Cyclotomic rotation `ζ_p` acting on `ℝ^{2m}` (`p = 2m + 1`) by angle `2π(k+1)/p`
on the `k`-th complex plane. -/
noncomputable def cycloZetaOrth (m : ℕ) : Orth (2 * m) :=
  blockRot2Orth m
    (fun j => Real.cos (2 * Real.pi * ((j.1 : ℝ) + 1) / (2 * (m : ℝ) + 1)))
    (fun j => Real.sin (2 * Real.pi * ((j.1 : ℝ) + 1) / (2 * (m : ℝ) + 1)))
    (fun _ => Real.cos_sq_add_sin_sq _)

/-- Complex conjugation `(x_k, y_k) ↦ (x_k, -y_k)` on `ℝ^{2m}`. -/
noncomputable def cycloConjOrth (m : ℕ) : Orth (2 * m) where
  toFun v := WithLp.toLp 2 (fun idx =>
    let p := (finProdFinEquiv (m := 2) (n := m)).symm idx
    if p.1 = 0 then v idx else -v idx)
  invFun v := WithLp.toLp 2 (fun idx =>
    let p := (finProdFinEquiv (m := 2) (n := m)).symm idx
    if p.1 = 0 then v idx else -v idx)
  map_add' u v := by
    ext idx
    dsimp only [WithLp.ofLp_toLp, PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c v := by
    ext idx
    dsimp only [WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  left_inv v := by
    ext idx
    dsimp only [WithLp.ofLp_toLp]
    split_ifs <;> simp
  right_inv v := by
    ext idx
    dsimp only [WithLp.ofLp_toLp]
    split_ifs <;> simp
  norm_map' v := by
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    congr 1
    apply Finset.sum_congr rfl
    intro idx _
    change (if ((finProdFinEquiv (m := 2) (n := m)).symm idx).1 = 0 then v idx else -v idx) ^ 2 =
      (v idx) ^ 2
    split_ifs <;> ring

/-- Minkowski embedding of `1 ∈ ℤ[ζ_p]` in `ℝ^{2m}` (`p = 2m + 1`). -/
noncomputable def cycloOneVec (m : ℕ) : Euc (2 * m) :=
  WithLp.toLp 2 (fun idx =>
    if ((finProdFinEquiv (m := 2) (n := m)).symm idx).1 = 0 then 1 else 0)

/-- Minkowski image of the cyclotomic ring `ℤ[ζ_p]` in `ℝ^{2m}` (`p = 2m + 1`). -/
noncomputable def cycloLattice (m : ℕ) : AddSubgroup (Euc (2 * m)) :=
  AddSubgroup.closure (Set.range (fun j : Fin (2 * m + 1) =>
    ((cycloZetaOrth m) ^ j.1) (cycloOneVec m)))

/-- Cyclotomic family `ℤ[ζ_p] ⋊ D_{2p}` in dimension `n = 2m = p - 1` (Conjecture 4.3). -/
noncomputable def cyclotomicD2pGroup (m : ℕ) : Subgroup (EucIsom (2 * m)) :=
  Subgroup.closure
    ({(cycloZetaOrth m).toIsometryEquiv, (cycloConjOrth m).toIsometryEquiv,
      (negOrth (2 * m)).toIsometryEquiv} ∪
     transIsom '' (cycloLattice m : Set (Euc (2 * m))))

/-- Zero-sum hyperplane `H_p = {v ∈ ℝ^{ℙ¹(𝔽_p)} | ∑ v_x = 0}` carrying the root lattice `A_p`. -/
noncomputable def zeroSumSpace (p : ℕ) [NeZero p] :
    Submodule ℝ (EuclideanSpace ℝ (Option (ZMod p))) where
  carrier := {v | ∑ x : Option (ZMod p), v x = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    show ∑ x : Option (ZMod p), (u + v) x = 0
    simp only [PiLp.add_apply, Finset.sum_add_distrib]
    rw [hu, hv, add_zero]
  smul_mem' c {v} hv := by
    show ∑ x : Option (ZMod p), (c • v) x = 0
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hv, mul_zero]

/-- Root lattice `A_p = {v ∈ H_p | ∀ x, v x ∈ ℤ}` inside `zeroSumSpace p`. -/
def rootLatticeAp (p : ℕ) [NeZero p] : Set (zeroSumSpace p) :=
  {v | ∀ x : Option (ZMod p), ∃ k : ℤ, v.1 x = (k : ℝ)}

/-- Möbius action of `A ∈ SL_2(𝔽_p)` on the projective line `ℙ¹(𝔽_p) = Option (ZMod p)`. -/
noncomputable def mobiusAction (p : ℕ) [Fact p.Prime]
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) (x : Option (ZMod p)) :
    Option (ZMod p) :=
  let a := A.1 0 0
  let b := A.1 0 1
  let c := A.1 1 0
  let d := A.1 1 1
  match x with
  | none => if c = 0 then none else some (a / c)
  | some z => if c * z + d = 0 then none else some ((a * z + b) / (c * z + d))

/-- Steinberg root-lattice crystallographic group `A_p ⋊ (PSL_2(p) × {±I_p})` realized
via a linear isometry `ι : H_p ≃ₗᵢ[ℝ] Euc p` (Conjecture 4.3). -/
def IsSteinbergApGroup (p : ℕ) [Fact p.Prime] (Γ : Subgroup (EucIsom p)) : Prop :=
  ∃ ι : zeroSumSpace p ≃ₗᵢ[ℝ] Euc p,
    (transLattice Γ : Set (Euc p)) = ι '' rootLatticeAp p ∧
    (∀ g ∈ pointGroup Γ, g.toIsometryEquiv ∈ Γ) ∧
    (pointGroup Γ : Set (Orth p)) =
      {g : Orth p | ∃ (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) (ε : ℤ),
        (ε = 1 ∨ ε = -1) ∧
        ∀ (v : zeroSumSpace p) (x : Option (ZMod p)),
          (ι.symm (g (ι v))).1 (mobiusAction p A x) = (ε : ℝ) * v.1 x}

end LebedevaOrbifolds
