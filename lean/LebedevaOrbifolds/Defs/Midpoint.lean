module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Basic
public import LebedevaOrbifolds.Defs.ExternalHyps
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# Midpoint-Packing Sets, Fundamental Parallelotopes, and `I2_1 3`

This module defines the orbit of fixed flats `orbitFlats`, the union `tildeS`,
the midpoint set `tildeW` and its per-flat cells `tildeWFlat`, lattice bases
and fundamental parallelotopes `parallelotope`, the mutual-preservation
condition `MutuallyPreserves`, and the explicit 3D cubic group `I2_1 3`
used in Proposition 2.5.
-/

namespace LebedevaOrbifolds

/-- The `Γ`-orbit of fixed flats `Γ · A_i` associated to a maximal class `c ∈ ℳ(Γ)`. -/
def orbitFlats {n : ℕ} (Γ : Subgroup (EucIsom n)) (c : MaxFiniteClasses Γ) :
    Set (Set (Euc n)) :=
  {B : Set (Euc n) | ∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F),
    Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = c ∧ B = fixSet F}

/-- The union `S̃_c = ⋃_{B ∈ Γ · A_i} B` of all fixed flats in class `c`. -/
def tildeS {n : ℕ} (Γ : Subgroup (EucIsom n)) (c : MaxFiniteClasses Γ) : Set (Euc n) :=
  ⋃₀ orbitFlats Γ c

/-- The lifted midpoint set `W̃_c = {(p + x)/2 | p ∈ S̃_c minimizes dist(x, ·)}`. -/
def tildeW {n : ℕ} (Γ : Subgroup (EucIsom n)) (c : MaxFiniteClasses Γ) : Set (Euc n) :=
  {z : Euc n | ∃ x p : Euc n,
    p ∈ tildeS Γ c ∧
    (∀ q ∈ tildeS Γ c, dist x p ≤ dist x q) ∧
    z = (1 / 2 : ℝ) • (p + x)}

/-- The piece `W̃_c(B)` of the midpoint set whose nearest point lies in flat `B`. -/
def tildeWFlat {n : ℕ} (Γ : Subgroup (EucIsom n)) (c : MaxFiniteClasses Γ)
    (B : Set (Euc n)) : Set (Euc n) :=
  {z : Euc n | ∃ x p : Euc n,
    p ∈ B ∧
    (∀ q ∈ tildeS Γ c, dist x p ≤ dist x q) ∧
    z = (1 / 2 : ℝ) • (p + x)}

/-- A `ℤ`-basis of the translation lattice `L(Γ)` realized as an `ℝ`-basis of `Euc n`. -/
def IsLatticeBasis {n : ℕ} (Γ : Subgroup (EucIsom n))
    (b : Module.Basis (Fin n) ℝ (Euc n)) : Prop :=
  ∀ v : Euc n, v ∈ transLattice Γ ↔ ∀ i : Fin n, ∃ k : ℤ, b.repr v i = (k : ℝ)

/-- Half-open fundamental parallelotope `{∑ t_i b_i | t_i ∈ [0, 1)}` of a basis `b`. -/
def parallelotope {n : ℕ} (b : Module.Basis (Fin n) ℝ (Euc n)) : Set (Euc n) :=
  {x : Euc n | ∀ i : Fin n, 0 ≤ b.repr x i ∧ b.repr x i < 1}

/-- Mutual-preservation hypothesis (eq. (2) of Section 2.2) for a subset `I ⊆ ℳ(Γ)`:
stabilizers of distinct classes in `I` preserve one another's fixed-flat direction subspaces. -/
def MutuallyPreserves {n : ℕ} (Γ : Subgroup (EucIsom n))
    (I : Set (MaxFiniteClasses Γ)) : Prop :=
  ∀ c₁ ∈ I, ∀ c₂ ∈ I, c₁ ≠ c₂ →
    ∀ (F₁ F₂ : Subgroup Γ) (h₁ : IsMaximalFinite Γ F₁) (h₂ : IsMaximalFinite Γ F₂),
      Quotient.mk (conjSetoid Γ) ⟨F₁, h₁⟩ = c₁ →
      Quotient.mk (conjSetoid Γ) ⟨F₂, h₂⟩ = c₂ →
      (∀ g ∈ F₂, ∀ v ∈ fixDir F₁, linearPart g.1 v ∈ fixDir F₁) ∧
      (∀ g ∈ F₁, ∀ v ∈ fixDir F₂, linearPart g.1 v ∈ fixDir F₂)

/-- Body-centered cubic lattice `L_I = ℤ^3 + ℤ(1/2, 1/2, 1/2)`. -/
def bccLattice : Set (Euc 3) :=
  {v : Euc 3 | ∃ a b c w : ℤ,
    v 0 = (a : ℝ) + (w : ℝ) / 2 ∧
    v 1 = (b : ℝ) + (w : ℝ) / 2 ∧
    v 2 = (c : ℝ) + (w : ℝ) / 2}

/-- Two-fold screw-shifted rotation `r_1(x, y, z) = (x, -y, 1/2 - z)` in `I2_1 3`. -/
noncomputable def i213R1 : EucIsom 3 :=
  transIsom (WithLp.toLp 2 ![0, 0, (1 / 2 : ℝ)]) * cubicRx.toIsometryEquiv

/-- Three-fold cyclic shift `s(x, y, z) = (y, z, x)` in `I2_1 3`. -/
noncomputable def i213S : EucIsom 3 :=
  cubicS.toIsometryEquiv

/-- The body-centered cubic space group `I2_1 3 = ⟨L_I, r_1, s⟩ ≤ Isom(E^3)`. -/
noncomputable def i213Group : Subgroup (EucIsom 3) :=
  Subgroup.closure ({i213R1, i213S} ∪ transIsom '' bccLattice)

/-- The `1`-dimensional `C_2`-axis `B_1 = {(t, 0, 1/4) | t ∈ ℝ}` in `I2_1 3`. -/
def i213AxisB1 : Set (Euc 3) :=
  {v : Euc 3 | ∃ t : ℝ, v = WithLp.toLp 2 ![t, 0, (1 / 4 : ℝ)]}

/-- The `1`-dimensional `C_3`-axis `B_2 = {(λ, λ, λ) | λ ∈ ℝ}` in `I2_1 3`. -/
def i213AxisB2 : Set (Euc 3) :=
  {v : Euc 3 | ∃ l : ℝ, v = WithLp.toLp 2 ![l, l, l]}

end LebedevaOrbifolds
