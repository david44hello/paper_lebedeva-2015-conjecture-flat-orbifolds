module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Basic
public import LebedevaOrbifolds.Defs.ExternalHyps
public import LebedevaOrbifolds.Defs.Midpoint
public import LebedevaOrbifolds.Defs.Constructions
public import LebedevaOrbifolds.Defs.TorusAndDescent
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Nat.Prime.Basic
import LebedevaOrbifolds.Proofs.Basics
import LebedevaOrbifolds.Proofs.MidpointCore
import LebedevaOrbifolds.Proofs.BieberbachZassenhaus
import LebedevaOrbifolds.Proofs.CocompactReduction
import LebedevaOrbifolds.Proofs.Fibration
import LebedevaOrbifolds.Proofs.I213Overlap
import LebedevaOrbifolds.Proofs.P31Obstruction
import LebedevaOrbifolds.Proofs.TorusAndCliff
import LebedevaOrbifolds.Proofs.CyclotomicBound
import LebedevaOrbifolds.Proofs.CubicClassification
import LebedevaOrbifolds.Proofs.Dim3Cubic
import LebedevaOrbifolds.Proofs.Projection
import LebedevaOrbifolds.Proofs.NormalizerDescent
import LebedevaOrbifolds.Proofs.SplitReduction
import LebedevaOrbifolds.Proofs.C6SubwreathMain
import LebedevaOrbifolds.Proofs.NineGrid
import LebedevaOrbifolds.Proofs.Conj43Families

@[expose] public section

/-!
# Frozen Statements of All Claims in the Focused Paper

Single-writer leader statement file. Every numbered theorem, lemma,
proposition, corollary, example, and running-text mathematical claim of the
focused paper is stated here cleanly against `Defs/`. External published
inputs and the low-dimensional BBNWZ computational census enter strictly as
explicit named `Prop` hypotheses.
-/

namespace LebedevaOrbifolds.Paper

open LebedevaOrbifolds
open MeasureTheory

/-! ### Section 1: Basic Invariant Inequalities and `ℤ^n` Example -/

/-- Basic decomposition `M(Γ) = N(Γ) + M_+(Γ)` and `M(Γ) ≤ W(Γ)`. -/
theorem basic_M_eq_N_add_Mpos {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hfin : Finite (MaxFiniteClasses Γ)) :
    M Γ = N Γ + Mpos Γ ∧ M Γ ≤ W Γ :=
  Proofs.basic_M_eq_N_add_Mpos_proved Γ hfin

/-- Equality rigidity of the dimension-weighted invariant: `M(Γ) = 2^n` and
`W(Γ) ≤ 2^n` force every maximal finite subgroup class to be 0-dimensional
(and under Lebedeva box rigidity force `G(Γ) ≤ C_2^n`). -/
theorem basic_equality_rigidity {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hfin : Finite (MaxFiniteClasses Γ))
    (hM : M Γ = 2 ^ n) (hW : W Γ ≤ 2 ^ n) :
    (∀ c : MaxFiniteClasses Γ, classDim c = 0) ∧
    (IsCocompactCryst Γ → LebedevaBoxRigidityProp n Γ →
      ∀ g ∈ pointGroup Γ, g * g = 1) :=
  Proofs.basic_equality_rigidity_proved Γ hfin hM hW

/-- Pure translation lattice `Γ = ℤ^n` satisfies `M(ℤ^n) = 1` and `W(ℤ^n) = 2^n`. -/
theorem example_zn_MW (n : ℕ) :
    IsCocompactCryst (znGroup n) ∧
    Finite (MaxFiniteClasses (znGroup n)) ∧
    M (znGroup n) = 1 ∧
    W (znGroup n) = 2 ^ n :=
  Proofs.example_zn_MW_proved n

/-! ### Section 2.1: Cocompact Reduction (Theorem 1.1 / Theorem 2.1) -/

/-- **Theorem 2.1 (Cocompact Reduction):** every discrete isometric subgroup
`Γ ≤ Isom(E^n)` descends modulo a finite normal kernel `K ◁ Γ` to a cocompact
crystallographic group `Γbar ≤ Isom(E^k)` (`0 ≤ k ≤ n`) with `M(Γ) = M(Γbar)`
and `W(Γ) ≤ 2^{n-k} W(Γbar)`; under `IH_M(< n)`, equality `M(Γ) = 2^n` forces
`k = n` and cocompactness. -/
theorem thm_2_1_cocompact {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hdisc : IsDiscreteIsomGroup Γ) :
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
        k = n ∧ IsCocompactCryst Γ) :=
  Proofs.thm_2_1_cocompact_proved Γ hdisc (Proofs.bieberbachZassenhausProp_proved n Γ)

/-- **Theorem 1.1 (`n ≤ 5` cocompact equality rigidity):** unconditionally for
`n ≤ 5` (combining Theorem 2.1 with the `n ≤ 4` census), `M(Γ) = 2^n` forces
`Γ` to be cocompact crystallographic. -/
theorem thm_1_1_cocompact_n_le_5 {n : ℕ} (hn : n ≤ 5) (Γ : Subgroup (EucIsom n))
    (hdisc : IsDiscreteIsomGroup Γ)
    (hBBNWZ : BBNWZCensusDim2to4Prop)
    (hfin : Finite (MaxFiniteClasses Γ))
    (hM : M Γ = 2 ^ n) :
    IsCocompactCryst Γ :=
  Proofs.thm_1_1_cocompact_n_le_5_proved hn Γ hdisc
    (Proofs.bieberbachZassenhausProp_proved n Γ) hBBNWZ hfin hM

/-! ### Section 2.2: Midpoint Packing, Abelian Point Groups, and `I2_1 3` -/

/-- Distinct fixed-flat lifts of maximal finite subgroups are pairwise disjoint. -/
theorem distinct_lifts_disjoint {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hdisc : IsDiscreteIsomGroup Γ)
    {c₁ c₂ : MaxFiniteClasses Γ} {B₁ B₂ : Set (Euc n)}
    (hB₁ : B₁ ∈ orbitFlats Γ c₁) (hB₂ : B₂ ∈ orbitFlats Γ c₂)
    (hne : B₁ ≠ B₂) :
    Disjoint B₁ B₂ :=
  Proofs.distinct_lifts_disjoint_proved Γ hdisc hB₁ hB₂ hne

/-- **Lemma 2.2 (Amplified Midpoint Volume Floor):** every point `z ∈ W̃_c` has
a unique nearest point in `S̃_c`, and the lifted midpoint density satisfies
`2^n * vol(W̃_c ∩ P) ≥ 2^{d_c} * vol(P)`. -/
theorem lem_2_2_midpoint_vol_floor {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ)
    (b : Module.Basis (Fin n) ℝ (Euc n)) (hb : IsLatticeBasis Γ b)
    (c : MaxFiniteClasses Γ) :
    (∀ z ∈ tildeW Γ c, ∃! p : Euc n, p ∈ tildeS Γ c ∧
      ∀ q ∈ tildeS Γ c, dist z p ≤ dist z q) ∧
    ((2 : ENNReal) ^ classDim c) * volume (parallelotope b) ≤
      ((2 : ENNReal) ^ n) * volume (tildeW Γ c ∩ parallelotope b) :=
  Proofs.lem_2_2_midpoint_vol_floor_proved Γ hΓ b hb c

/-- **Theorem 2.3 (Universal Mutual-Preservation Midpoint Disjointness):**
under mutual preservation on `I ⊆ ℳ(Γ)`, distinct midpoint sets have null
intersection and `∑_{c ∈ I} 2^{d_c} ≤ 2^n`. -/
theorem thm_2_3_midpoint_disjoint {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ)
    (b : Module.Basis (Fin n) ℝ (Euc n)) (hb : IsLatticeBasis Γ b)
    (I : Set (MaxFiniteClasses Γ)) (hMP : MutuallyPreserves Γ I) :
    (∀ c₁ ∈ I, ∀ c₂ ∈ I, c₁ ≠ c₂ →
      volume (tildeW Γ c₁ ∩ tildeW Γ c₂ ∩ parallelotope b) = 0) ∧
    I.Finite ∧
    (∑ᶠ c : {x : MaxFiniteClasses Γ // x ∈ I}, (2 : ℕ) ^ classDim c.1) ≤ 2 ^ n :=
  Proofs.thm_2_3_midpoint_disjoint_proved Γ hΓ b hb I hMP

/-- **Unconditional 0-dimensional point bound (`N(Γ) ≤ 2^n`):** follows directly
from Theorem 2.3 because every orthogonal transformation preserves `{0}`. -/
theorem cor_zero_dim_le_two_pow {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ) :
    Finite {c : MaxFiniteClasses Γ // classDim c = 0} ∧ N Γ ≤ 2 ^ n :=
  Proofs.cor_zero_dim_le_two_pow_proved Γ hΓ

/-- **Corollary 2.4 (Normal-Abelian Sectors):** for every normal abelian subgroup
`Nsub ◁ G(Γ)`, the weighted sum over classes with `ρ(F) ≤ Nsub` is at most `2^n`. -/
theorem cor_2_4_normal_abelian {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ)
    (Nsub : Subgroup (Orth n))
    (hNle : Nsub ≤ pointGroup Γ)
    (hNnorm : ∀ g ∈ pointGroup Γ, ∀ h ∈ Nsub, g * h * g⁻¹ ∈ Nsub)
    (hNab : ∀ a ∈ Nsub, ∀ b ∈ Nsub, a * b = b * a) :
    let I : Set (MaxFiniteClasses Γ) :=
      {c | ∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F),
        Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = c ∧
        Subgroup.map linearPart (F.map Γ.subtype) ≤ Nsub}
    I.Finite ∧
    (∑ᶠ c : {x : MaxFiniteClasses Γ // x ∈ I}, (2 : ℕ) ^ classDim c.1) ≤ 2 ^ n :=
  Proofs.cor_2_4_normal_abelian_proved Γ hΓ Nsub hNle hNnorm hNab

/-- **Corollary 2.4 / Theorem 1.2 (All Abelian Point Groups):** every cocompact
crystallographic group with abelian point group satisfies `W(Γ) ≤ 2^n`. -/
theorem cor_2_4_abelian {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ)
    (hab : ∀ g₁ ∈ pointGroup Γ, ∀ g₂ ∈ pointGroup Γ, g₁ * g₂ = g₂ * g₁) :
    Finite (MaxFiniteClasses Γ) ∧ W Γ ≤ 2 ^ n :=
  Proofs.cor_2_4_abelian_proved Γ hΓ hab

/-- **Corollary 2.4 (Signed Monomial Sector):** for every signed monomial point
group (`G ≤ C_2^n ⋊ S_n`), the weighted sum over `C_2^n`-stabilized classes is
at most `2^n`. -/
theorem cor_2_4_signed_monomial {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ)
    (hmon : ∀ g ∈ pointGroup Γ, ∃ (σ : Equiv.Perm (Fin n)) (s : Orth n),
      s ∈ signFlipGroup n ∧ g = s * coordPermOrth σ) :
    let I : Set (MaxFiniteClasses Γ) :=
      {c | ∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F),
        Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = c ∧
        Subgroup.map linearPart (F.map Γ.subtype) ≤ signFlipGroup n}
    I.Finite ∧
    (∑ᶠ c : {x : MaxFiniteClasses Γ // x ∈ I}, (2 : ℕ) ^ classDim c.1) ≤ 2 ^ n :=
  Proofs.cor_2_4_signed_monomial_proved Γ hΓ hmon

/-- **Proposition 2.5 (Sharpness of Mutual Preservation on `I2_1 3`):**
the midpoint cells of the maximal 1D `C_2`-axis `B_1` and `C_3`-axis `B_2`
in `I2_1 3` overlap on a nonempty open subset of `E^3` (hence positive volume). -/
theorem prop_2_5_i213_overlap :
    IsCocompactCryst i213Group ∧
    ∃ (c₁ c₂ : MaxFiniteClasses i213Group),
      c₁ ≠ c₂ ∧
      classDim c₁ = 1 ∧
      classDim c₂ = 1 ∧
      i213AxisB1 ∈ orbitFlats i213Group c₁ ∧
      i213AxisB2 ∈ orbitFlats i213Group c₂ ∧
      ∃ U : Set (Euc 3), IsOpen U ∧ U.Nonempty ∧
        U ⊆ tildeWFlat i213Group c₁ i213AxisB1 ∩ tildeWFlat i213Group c₂ i213AxisB2 :=
  Proofs.prop_2_5_i213_overlap_proved

/-! ### Section 2.3: Unweighted `ℚ`-Reducible Fibration and `P3_1` Obstruction -/

/-- **Theorem 2.6 (Universal Unweighted `ℚ`-Reducible Fibration):**
a proper nonzero `G`-invariant rational subspace `U_1` of dimension `n_1`
(`n_2 = n - n_1`) yields a base crystallographic group `ΓB` on `E^{n_2}` and
fiber crystallographic groups `Γf α` on `E^{n_1}` (whose point groups are
subquotients of `G`) such that `M(Γ) ≤ ∑_α M(Γf α)`. -/
theorem thm_2_6_fibration {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ)
    (U₁ : Submodule ℚ (Euc n))
    (hUinv : IsGInvariantQSubspace Γ U₁)
    (hUneBot : U₁ ≠ ⊥)
    (hUneTop : U₁ ≠ rationalSpace Γ) :
    let n₁ := Module.finrank ℚ U₁
    let n₂ := n - n₁
    ∃ (ΓB : Subgroup (EucIsom n₂))
      (Γf : MaxFiniteClasses ΓB → Subgroup (EucIsom n₁)),
      IsCocompactCryst ΓB ∧
      Finite (MaxFiniteClasses ΓB) ∧
      (∃ (qB : pointGroup Γ →* pointGroup ΓB), Function.Surjective qB) ∧
      (∀ α : MaxFiniteClasses ΓB,
        IsCocompactCryst (Γf α) ∧
        Finite (MaxFiniteClasses (Γf α)) ∧
        ∃ (H : Subgroup (pointGroup Γ)) (qf : H →* pointGroup (Γf α)),
          Function.Surjective qf) ∧
      Finite (MaxFiniteClasses Γ) ∧
      M Γ ≤ ∑ᶠ α : MaxFiniteClasses ΓB, M (Γf α) ∧
      (∀ B : ℕ, (∀ α : MaxFiniteClasses ΓB, M (Γf α) ≤ B) → M Γ ≤ M ΓB * B) :=
  Proofs.thm_2_6_fibration_proved Γ hΓ U₁ hUinv hUneBot hUneTop

/-- **Example 2.7 (Failure of Naive Weighted Fiber-Summing on `P3_1`):**
`P3_1` is torsion-free (`M = 1`, `W = 8`), projects onto `p3` (`M = 3`, all
0-dimensional), and each of the three fibers acts as `ℤ` on `E^1` (`W = 2`),
so the naive fiber sum `2 + 2 + 2 = 6 < 8 = W(P3_1)`. -/
theorem ex_2_7_p31_obstruction :
    IsCocompactCryst p31Group ∧
    IsTorsionFree p31Group ∧
    Finite (MaxFiniteClasses p31Group) ∧
    M p31Group = 1 ∧
    W p31Group = 8 ∧
    IsCocompactCryst p3Group ∧
    Finite (MaxFiniteClasses p3Group) ∧
    M p3Group = 3 ∧
    (∀ c : MaxFiniteClasses p3Group, classDim c = 0) ∧
    (∃ (q : p31Group →* p3Group),
      Function.Surjective q ∧
      (∀ (γ : p31Group) (x : Euc 3),
        (q γ).1 (WithLp.toLp 2 ![x 0, x 1]) = WithLp.toLp 2 ![(γ.1 x) 0, (γ.1 x) 1]) ∧
      ∀ (FB : Subgroup p3Group), IsMaximalFinite p3Group FB →
        ∃ (ΔF : Subgroup (EucIsom 1)) (ψ : Subgroup.comap q FB →* ΔF),
          Function.Surjective ψ ∧
          (ψ.ker : Set (Subgroup.comap q FB)).Finite ∧
          IsCocompactCryst ΔF ∧
          Finite (MaxFiniteClasses ΔF) ∧
          M ΔF = 1 ∧ W ΔF = 2) ∧
    M (znGroup 1) = 1 ∧
    W (znGroup 1) = 2 ∧
    M p3Group * W (znGroup 1) < W p31Group :=
  Proofs.ex_2_7_p31_obstruction_proved

/-! ### Section 2.4: Torus Dictionary, Dimensional Obstructions, and Endomorphism Cliff -/

/-- **Lemma 2.8(1) (Torus Fixed-Subtorus Dictionary):** `F ↦ π_T(Fix(F))`
induces a dimension-preserving bijection between `ℳ(Γ)` and `G`-orbits of
minimal fixed subtori on `T = ℝ^n / L(Γ)`. -/
theorem lem_2_8_torus_bijection {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ) :
    ∃ e : MaxFiniteClasses Γ ≃ Quotient (minSubtorusOrbitSetoid Γ),
      ∀ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F),
        ∃ C : {S : Set (Torus Γ) // IsMinimalFixedSubtorus Γ S},
          e (Quotient.mk (conjSetoid Γ) ⟨F, hF⟩) = Quotient.mk (minSubtorusOrbitSetoid Γ) C ∧
          C.1 = QuotientAddGroup.mk '' fixSet F ∧
          fixDim F = minSubtorusDim Γ C :=
  Proofs.lem_2_8_torus_bijection_proved Γ hΓ

/-- **Lemma 2.8(2) (Cyclotomic Component Bound):** for any `g ∈ G(Γ)` with
`d = dim ker(g - I)` and characteristic polynomial `∏_j Φ_{k_j}(x)` (`k_j ≥ 2`)
on `L_1 = L ∩ im(g - I)`, `c(g) ≤ ∏_j Φ_{k_j}(1) ≤ 2^{n - d}`, with equality
`c(g) = 2^{n - d}` iff `Fix_T(g) ≠ ∅`, `g^2 = 1`, and `(g - I)L = (g - I)L_1`,
and `4 * c(g) ≤ 3 * 2^{n - d}` whenever `ord(g) > 2`. -/
theorem lem_2_8_cyclotomic_bound {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ) (g : pointGroup Γ) :
    let d := Module.finrank ℝ (pointFixSubspace (Subgroup.closure ({g} : Set (pointGroup Γ))))
    let L₁ : Set (Euc n) := {v ∈ transLattice Γ | ∃ w : Euc n, g.1 w - w = v}
    Finite (torusFixComponents Γ (Subgroup.closure {g})) ∧
    (∃ ks : Multiset ℕ,
      (∀ k ∈ ks, 2 ≤ k) ∧
      (ks.map (fun k => Polynomial.cyclotomic k ℚ)).prod = gImCharpoly Γ g ∧
      compCount Γ g ≤ (ks.map (fun k => ((Polynomial.cyclotomic k ℤ).eval 1).natAbs)).prod ∧
      (ks.map (fun k => ((Polynomial.cyclotomic k ℤ).eval 1).natAbs)).prod ≤ 2 ^ (n - d)) ∧
    compCount Γ g ≤ 2 ^ (n - d) ∧
    (compCount Γ g = 2 ^ (n - d) ↔
      (torusFix Γ (Subgroup.closure {g})).Nonempty ∧
      g * g = 1 ∧
      ∀ v ∈ transLattice Γ, ∃ w ∈ L₁, g.1 w - w = g.1 v - v) ∧
    (2 < orderOf g → 4 * compCount Γ g ≤ 3 * 2 ^ (n - d)) :=
  Proofs.lem_2_8_cyclotomic_bound_proved Γ hΓ g

/-- **Lemma 2.8(3) (FPF Normalizer Obstruction):** if `K ⊆ Fix_T(H)` is a
minimal fixed subtorus of dimension `d ≥ 1` with direction `V_0 = V_H`, then
every `g ∈ N_G(H)` with `ker(g|_{V_0} - I) = ⊥` moves `K` off itself (`g(K) ≠ K`). -/
theorem lem_2_8_fpf_normalizer {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ)
    (H : Subgroup (pointGroup Γ)) (t₀ : Torus Γ)
    (ht₀ : t₀ ∈ torusFix Γ H)
    (hmin : ∀ t ∈ {t : Torus Γ | ∃ v ∈ pointFixSubspace H, t = t₀ + QuotientAddGroup.mk v},
      torusStab Γ t = H)
    (hd : 1 ≤ Module.finrank ℝ (pointFixSubspace H))
    (g : pointGroup Γ)
    (hnorm : ∀ h : pointGroup Γ, h ∈ H ↔ g⁻¹ * h * g ∈ H)
    (hfpf : ∀ v ∈ pointFixSubspace H, g.1 v = v → v = 0) :
    torusAct Γ g '' {t : Torus Γ | ∃ v ∈ pointFixSubspace H, t = t₀ + QuotientAddGroup.mk v} ≠
      {t : Torus Γ | ∃ v ∈ pointFixSubspace H, t = t₀ + QuotientAddGroup.mk v} :=
  Proofs.lem_2_8_fpf_normalizer_proved Γ hΓ H t₀ ht₀ hmin hd g hnorm hfpf

/-- **Lemma 2.9 (Dimensional Intersection Obstruction and Half-Dimension Cliff):**
for maximal finite `F ≤ Γ` with `d = fixDim F ≥ 1`, any `γ ∈ Γ` not normalizing
`F` satisfies `dim(U ∩ ρ(γ)U) ≥ 2d - n + 1`; hence `Q`-irreducibility forces
`d ≤ n - 2`, and `U ∩ g U = ⊥` forces `2d ≤ n - 1`. -/
theorem lem_2_9_dim_obs {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ)
    (F : Subgroup Γ) (hF : IsMaximalFinite Γ F) (hd : 1 ≤ fixDim F) :
    (∀ γ : Γ, ¬ (∀ x : Γ, x ∈ F ↔ γ⁻¹ * x * γ ∈ F) →
      2 * fixDim F + 1 ≤
        Module.finrank ℝ (↥(fixDir F ⊓ (fixDir F).map (linearPart γ.1).toLinearMap)) + n) ∧
    (IsQIrreducible Γ → ¬ IsTorsionFree Γ → fixDim F + 2 ≤ n) ∧
    ((∃ g ∈ pointGroup Γ, fixDir F ⊓ (fixDir F).map g.toLinearMap = ⊥) →
      2 * fixDim F + 1 ≤ n) :=
  Proofs.lem_2_9_dim_obs_proved Γ hΓ F hF hd

/-- **Theorem 2.10 (Universal Endomorphism-Algebra Cliff):**
for a `ℚ`-irreducible cocompact crystallographic group with rational commutant
dimension `e = dim_ℚ End_{ℚ[G]}(L ⊗ ℚ)`: `e ∣ n`, every maximal finite subgroup
of a non-torsion-free `Γ` satisfies `e ∣ d_F` and `d_F ≤ max(0, n - 2e)`, and
whenever `e ≥ n/2` either `Γ` is torsion-free (`M = 1`, `W = 2^n`) or
`M_+(Γ) = 0` and `W(Γ) = M(Γ) = N(Γ) ≤ 2^n` (strictly `≤ 2^n - 1` for `n ≥ 2`
under Lebedeva box rigidity). -/
theorem thm_2_10_endo_cliff {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ) (hirr : IsQIrreducible Γ) :
    let e := commutantDim Γ
    1 ≤ e ∧ e ∣ n ∧
    (¬ IsTorsionFree Γ → ∀ F : Subgroup Γ, IsMaximalFinite Γ F →
      e ∣ fixDim F ∧ (fixDim F = 0 ∨ fixDim F + 2 * e ≤ n)) ∧
    (n ≤ 2 * e →
      (IsTorsionFree Γ ∧ Finite (MaxFiniteClasses Γ) ∧ M Γ = 1 ∧ W Γ = 2 ^ n) ∨
      (Finite (MaxFiniteClasses Γ) ∧ Mpos Γ = 0 ∧ W Γ = M Γ ∧ M Γ = N Γ ∧ N Γ ≤ 2 ^ n ∧
        (2 ≤ n → LebedevaBoxRigidityProp n Γ → N Γ + 1 ≤ 2 ^ n))) :=
  Proofs.thm_2_10_endo_cliff_of Γ hΓ hirr (cor_zero_dim_le_two_pow Γ hΓ).2

/-- **Theorem 1.3 Corollary (Minimal-Dimension Counterexample):**
any minimal-dimension counterexample to `M(Γ) ≤ 2^n` must be cocompact
crystallographic with a `ℚ`-irreducible non-abelian point group satisfying
`3 * commutantDim Γ ≤ n` (and `commutantDim Γ = 1` whenever `n` is prime). -/
theorem cor_1_3_minimal_counterexample {n : ℕ} (hn : 1 ≤ n)
    (Γ : Subgroup (EucIsom n))
    (hdisc : IsDiscreteIsomGroup Γ)
    (hIHM : IHM n)
    (hfin : Finite (MaxFiniteClasses Γ))
    (hgt : 2 ^ n < M Γ) :
    IsCocompactCryst Γ ∧
    IsQIrreducible Γ ∧
    (∃ g₁ ∈ pointGroup Γ, ∃ g₂ ∈ pointGroup Γ, g₁ * g₂ ≠ g₂ * g₁) ∧
    3 * commutantDim Γ ≤ n ∧
    (Nat.Prime n → commutantDim Γ = 1) :=
  Proofs.cor_1_3_minimal_counterexample_proved hn Γ hdisc
    (Proofs.bieberbachZassenhausProp_proved n Γ) hIHM hfin hgt

/-! ### Section 2.5 & 2.6: Computer-Free `n ≤ 3` and Complete `n ≤ 4` Resolution -/

/-- **Theorem 2.11 (Computer-Free 3D Cubic Bound, Unconditional):** every `ℚ`-irreducible
3-dimensional cubic crystallographic group satisfies `M(Γ) ≤ 7`. -/
theorem thm_2_11_dim3_cubic (Γ : Subgroup (EucIsom 3))
    (hΓ : IsCocompactCryst Γ) (hirr : IsQIrreducible Γ) :
    Finite (MaxFiniteClasses Γ) ∧ M Γ ≤ 7 :=
  Proofs.thm_2_11_dim3_cubic_of Γ hΓ hirr
    (Proofs.cubicPointGroupClassProp_proved Γ)

/-- **Theorem 2.11 (Computer-Free Proof for `n ≤ 3`, Unconditional):** every discrete
isometric subgroup `Γ ≤ Isom(E^n)` with `n ≤ 3` satisfies `M(Γ) ≤ 2^n`. -/
theorem thm_2_11_dim_le_3 {n : ℕ} (hn : n ≤ 3) (Γ : Subgroup (EucIsom n))
    (hdisc : IsDiscreteIsomGroup Γ) :
    Finite (MaxFiniteClasses Γ) ∧ M Γ ≤ 2 ^ n :=
  Proofs.thm_2_11_dim_le_3_of hn Γ hdisc
    (Proofs.bieberbachZassenhausProp_proved n Γ)
    Proofs.cubicPointGroupClassProp_proved
    (by
      rcases thm_2_1_cocompact Γ hdisc with
        ⟨k, hkn, _, _, Γbar, _, _, _, _, hΓbar, _, _, hfin_iff, hM_eq, _, _⟩
      exact ⟨k, hkn, Γbar, hΓbar, hfin_iff, hM_eq⟩)
    (fun _ _ Δ hΔ => (cor_zero_dim_le_two_pow Δ hΔ).2)
    (fun Δ hΔ => let h := Proofs.thm_1_4_dim1_exact_proved.1 Δ hΔ; ⟨h.1, h.2.1⟩)
    (fun _ _ Δ hΔ U₁ hUinv hUneBot hUneTop => by
      rcases thm_2_6_fibration Δ hΔ U₁ hUinv hUneBot hUneTop with
        ⟨ΓB, Γf, hΓB, _, _, hΓf, _, _, hmul⟩
      exact ⟨ΓB, Γf, hΓB, fun α => (hΓf α).1, hmul⟩)

/-- **Table 2 (`n = 1` row, unconditional):** every 1D cocompact crystallographic
group satisfies `M ≤ 2`, `W ≤ 2`, and `M = 2 → d_F = 0`, realized by `ℤ` and `D_∞`. -/
theorem thm_1_4_dim1_exact :
    (∀ Γ : Subgroup (EucIsom 1), IsCocompactCryst Γ →
      Finite (MaxFiniteClasses Γ) ∧ M Γ ≤ 2 ∧ W Γ ≤ 2 ∧
      (M Γ = 2 → ∀ c : MaxFiniteClasses Γ, classDim c = 0)) ∧
    IsCocompactCryst (znGroup 1) ∧ M (znGroup 1) = 1 ∧ W (znGroup 1) = 2 ∧
    IsCocompactCryst dihedralInf1D ∧ M dihedralInf1D = 2 ∧ W dihedralInf1D = 2 :=
  Proofs.thm_1_4_dim1_exact_proved

/-- **Theorem 1.4 (`n ≤ 4` Resolution via BBNWZ Census):** for every `n ≤ 4`
and every discrete `Γ ≤ Isom(E^n)`, `M(Γ) ≤ 2^n`, `W(Γ) ≤ 2^n`, and equality
`M(Γ) = 2^n` forces every maximal finite subgroup class to be 0-dimensional. -/
theorem thm_1_4_lowdim_n_le_4 {n : ℕ} (hn : n ≤ 4) (Γ : Subgroup (EucIsom n))
    (hdisc : IsDiscreteIsomGroup Γ)
    (hBBNWZ : BBNWZCensusDim2to4Prop) :
    Finite (MaxFiniteClasses Γ) ∧
    M Γ ≤ 2 ^ n ∧
    W Γ ≤ 2 ^ n ∧
    (M Γ = 2 ^ n → ∀ c : MaxFiniteClasses Γ, classDim c = 0) :=
  Proofs.thm_1_4_lowdim_n_le_4_proved hn Γ hdisc
    (Proofs.bieberbachZassenhausProp_proved n Γ) hBBNWZ

/-! ### Section 2.7: Universal `d`-Dimensional Projection (Theorem 1.5 / Theorem 2.12) -/

/-- **Theorem 2.12 (Universal `d`-Dimensional Projection and Bieberbach Obstruction):**
for any rational `d`-subspace `U` (`1 ≤ d ≤ n - 1`), maximal classes with fixed
direction in `G · U` inject into 0-dimensional maximal classes of the projected
`(n - d)`-dimensional group `ΓbarU` avoiding FPF-lift classes, with Bieberbach
quotient acting freely and cocompactly on each fixed flat `A_F`. -/
theorem thm_2_12_projection {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ)
    (Uℚ : Submodule ℚ (Euc n))
    (hUle : Uℚ ≤ rationalSpace Γ)
    (hd1 : 1 ≤ Module.finrank ℚ Uℚ)
    (hd2 : Module.finrank ℚ Uℚ + 1 ≤ n) :
    let d := Module.finrank ℚ Uℚ
    let U : Submodule ℝ (Euc n) := Submodule.span ℝ (Uℚ : Set (Euc n))
    let GU : Subgroup (Orth n) := stabSubgroupU Γ U
    let ΓU : Subgroup (EucIsom n) := Γ ⊓ Subgroup.comap linearPart GU
    let MdU : Set (MaxFiniteClasses Γ) :=
      {c | ∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F) (g : Orth n),
        g ∈ pointGroup Γ ∧
        Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = c ∧
        fixDir F = U.map g.toLinearMap}
    ∃ (ι : Uᗮ ≃ₗᵢ[ℝ] Euc (n - d))
      (ΓbarU : Subgroup (EucIsom (n - d)))
      (projHom : ΓU →* ΓbarU),
      IsCocompactCryst ΓbarU ∧
      Finite (MaxFiniteClasses ΓbarU) ∧
      Function.Surjective projHom ∧
      (∀ (γ : ΓU) (x : Euc n),
        (projHom γ).1 (ι (Uᗮ.orthogonalProjectionOnto x)) =
          ι (Uᗮ.orthogonalProjectionOnto (γ.1 x))) ∧
      let fpfLift : Set {c : MaxFiniteClasses ΓbarU // classDim c = 0} :=
        {c | ∃ (Hbar : Subgroup ΓbarU) (hH : IsMaximalFinite ΓbarU Hbar),
          Quotient.mk (conjSetoid ΓbarU) ⟨Hbar, hH⟩ = c.1 ∧
          ∃ (γ : ΓU), projHom γ ∈ Hbar ∧ ∀ v ∈ U, linearPart γ.1 v = v → v = 0}
      -- (1) Injection into 0-dim classes avoiding FPF lifts and cardinality bound
      (MdU.Finite ∧
        Nat.card MdU + Nat.card fpfLift ≤ N ΓbarU ∧
        N ΓbarU ≤ 2 ^ (n - d)) ∧
      -- (2) Bieberbach quotient: for each F with fixDir F = U, Π⁻¹(Hbar)/F is torsion-free cocompact on E^d
      (∀ (F : Subgroup Γ) (_ : IsMaximalFinite Γ F), fixDir F = U →
        ∃ (Hbar : Subgroup ΓbarU) (_ : IsMaximalFinite ΓbarU Hbar)
          (ΔF : Subgroup (EucIsom d))
          (ψ : Subgroup.comap projHom Hbar →* ΔF),
          fixDim Hbar = 0 ∧
          (∀ x₀ ∈ fixSet F, ∀ h ∈ Hbar,
            h.1 (ι (Uᗮ.orthogonalProjectionOnto x₀)) = ι (Uᗮ.orthogonalProjectionOnto x₀)) ∧
          (∀ f : ΓU, f.1 ∈ F.map Γ.subtype → projHom f ∈ Hbar) ∧
          IsCocompactCryst ΔF ∧
          IsTorsionFree ΔF ∧
          Function.Surjective ψ ∧
          ∀ γ : Subgroup.comap projHom Hbar,
            γ ∈ ψ.ker ↔ (γ.1.1 : EucIsom n) ∈ F.map Γ.subtype) ∧
      -- (3) Central inversion -I_n ∈ G forces ≥ 1 FPF-lift class;
      -- if ker(G_U → O(U^⊥)) = {1}, then M_d(Γ; [U]) ≤ N(ΓbarU) - N_{-I}(ΓbarU)
      (negOrth n ∈ pointGroup Γ → 1 ≤ Nat.card fpfLift) ∧
      (negOrth n ∈ pointGroup Γ →
        (∀ g ∈ GU, (∀ v ∈ Uᗮ, g v = v) → g = 1) →
        let negLift : Set {c : MaxFiniteClasses ΓbarU // classDim c = 0} :=
          {c | ∃ (Hbar : Subgroup ΓbarU) (hH : IsMaximalFinite ΓbarU Hbar),
            Quotient.mk (conjSetoid ΓbarU) ⟨Hbar, hH⟩ = c.1 ∧
            ∃ h ∈ Hbar, linearPart h.1 = negOrth (n - d)}
        Nat.card MdU + Nat.card negLift ≤ N ΓbarU) :=
  Proofs.thm_2_12_projection_of Γ hΓ Uℚ hUle hd1 hd2
    (fun Δ hΔ => (cor_zero_dim_le_two_pow Δ hΔ).2)

/-! ### Section 3.1: Weighted Normalizer Descent (Proposition 3.1 / Theorem 1.6(a)) -/

/-- **Proposition 3.1 (Weighted Normalizer-Descent Inequality):**
under `IH_W(< n)`, a covering family `ℛ` of nontrivial subgroups of `G(Γ)`
bounds `W(Γ) / 2^n` via `|Fix_T(-I)/G|` and `|ℒ_Γ(R)| / 2^{n - d_R}`,
with `|ℒ_Γ(R)| ≤ |H^1(R, L)|` and prime cyclic bound `p^{(n - d_R)/(p - 1)}`. -/
theorem prop_3_1_normalizer_descent {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ) (hIHW : IHW n)
    (hNotTF : ¬ IsTorsionFree Γ)
    (ℛ : Finset (Subgroup (pointGroup Γ)))
    (hRdim : ∀ R ∈ ℛ, Module.finrank ℝ (pointFixSubspace R) < n)
    (hcover : ∀ F : Subgroup Γ, IsMaximalFinite Γ F →
      (negOrth n ∈ pointGroup Γ ∧ ∃ g ∈ F, linearPart g.1 = negOrth n) ∨
      ∃ (J : Subgroup Γ) (R : Subgroup (pointGroup Γ)),
        R ∈ ℛ ∧ J ≤ F ∧ (∀ f ∈ F, ∀ j ∈ J, f * j * f⁻¹ ∈ J) ∧
        ∃ g ∈ pointGroup Γ,
          Subgroup.map linearPart (J.map Γ.subtype) =
            (R.map (pointGroup Γ).subtype).map (MulAut.conj g).toMonoidHom) :
    Finite (MaxFiniteClasses Γ) ∧
    (∀ R ∈ ℛ, Finite (liftClasses Γ R)) ∧
    -- Budget inequality (cleared of denominators in ℕ: multiplied by 2^n)
    (W Γ ≤ negFixOrbitCount Γ +
       ∑ R ∈ ℛ, Nat.card (liftClasses Γ R) * 2 ^ Module.finrank ℝ (pointFixSubspace R)) ∧
    -- H^1 bound whenever ℒ_Γ(R) ≠ ∅
    (∀ R : Subgroup (pointGroup Γ), Nonempty (liftClasses Γ R) →
      Finite (liftClasses Γ R) ∧
      Finite (firstCohomology Γ R) ∧
      Nat.card (liftClasses Γ R) ≤ Nat.card (firstCohomology Γ R)) ∧
    -- Prime cyclic bound
    (∀ (p : ℕ), Nat.Prime p → ∀ g : pointGroup Γ, orderOf g = p →
      let R := Subgroup.closure ({g} : Set (pointGroup Γ))
      let dR := Module.finrank ℝ (pointFixSubspace R)
      Finite (liftClasses Γ R) ∧
      Nat.card (liftClasses Γ R) ≤ p ^ ((n - dR) / (p - 1))) :=
  Proofs.prop_3_1_normalizer_descent_proved Γ hΓ hIHW hNotTF ℛ hRdim hcover

/-! ### Section 3.2: Block-Stabilizer Split Reduction (Theorem 3.2 / Theorem 1.6(b)) -/

/-- **Theorem 3.2 (Block-Stabilizer Split Reduction):**
under the block-stabilizer hypothesis on `E^{dk}`:
(1) each pure block subgroup `B_j` is cocompact crystallographic on `E^d`, the
permutation kernel splits as `∏ B_j`, and `Γ → P` admits a group section `p ↦ p̂`;
(2) if every `B_j` is torsion-free, then `W(Γ) = 2^{dt}` unconditionally
(`t` = number of `P`-orbits on `Fin k`);
(3) if `k ≥ 2`, some `B_j` has torsion, and `IH_W(< dk)` holds, then
`W(Γ) ≤ ∏_j W(B_j) ≤ 2^{dk}`. -/
theorem thm_3_2_split_reduction {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (Γ : Subgroup (EucIsom (d * k)))
    (hΓ : IsCocompactCryst Γ)
    (permHom : Γ →* Equiv.Perm (Fin k))
    (hsplit : IsBlockSplitGroup Γ permHom) :
    let P := permHom.range
    let orbCount := Nat.card (MulAction.orbitRel.Quotient P (Fin k))
    -- (1) Each B_j is cocompact crystallographic, permHom.ker ≃* ∏ B_j, and Γ → P admits a section
    (∀ j : Fin k, IsCocompactCryst (pureBlockSubgroup Γ j)) ∧
    Nonempty (permHom.ker ≃* (∀ j : Fin k, pureBlockSubgroup Γ j)) ∧
    (∃ sec : P →* Γ, ∀ p : P, permHom (sec p) = p.1) ∧
    -- (2) Torsion-free pure blocks => unique maximal class, exact weight 2^{dt}
    ((∀ j : Fin k, IsTorsionFree (pureBlockSubgroup Γ j)) →
      Finite (MaxFiniteClasses Γ) ∧
      M Γ = 1 ∧
      W Γ = 2 ^ (d * orbCount)) ∧
    -- (3) Torsion in some block with k ≥ 2 and IHW(dk) => W(Γ) ≤ ∏ W(B_j) ≤ 2^{dk}
    (2 ≤ k → (∃ j : Fin k, ¬ IsTorsionFree (pureBlockSubgroup Γ j)) → IHW (d * k) →
      Finite (MaxFiniteClasses Γ) ∧
      W Γ ≤ ∏ j : Fin k, W (pureBlockSubgroup Γ j) ∧
      ∏ j : Fin k, W (pureBlockSubgroup Γ j) ≤ 2 ^ (d * k)) :=
  Proofs.thm_3_2_split_reduction_proved hd hk Γ hΓ permHom hsplit

/-! ### Section 3.3: Unconditional `127^k` Bound for Split `8k`-Dim `C_6` Subwreaths -/

/-- **Theorem 3.3 (Unconditional AM--GM Bound for Split `8k`-Dim `C_6` Subwreaths):**
for every `k ≥ 1` and every split coupled subwreath `Γ = L_1^k ⋊ G ≤ Isom(E^{8k})`,
`W(Γ) ≤ 127^k < 256^k = 2^{8k}` unconditionally (and `G` is non-abelian
whenever `G` acts nontrivially by permutations on `k ≥ 2` blocks). -/
theorem thm_3_3_c6_subwreath_127k {k : ℕ} (Γ : Subgroup (EucIsom (8 * k)))
    (hSub : IsSplitC6Subwreath k Γ) :
    IsCocompactCryst Γ ∧
    Finite (MaxFiniteClasses Γ) ∧
    W Γ ≤ 127 ^ k ∧
    127 ^ k < 2 ^ (8 * k) ∧
    (2 ≤ k →
      (∃ g ∈ pointGroup Γ, ∃ (σ : Equiv.Perm (Fin k)) (h : Fin k → Orth 8),
        σ ≠ 1 ∧
        (∀ j, h j ∈ Subgroup.closure ({c6ScalarZeta6} : Set (Orth 8)) ⊔ c6KleinQ) ∧
        ∀ (v : Euc (8 * k)) (j : Fin k), blockProj8 k (σ j) (g v) = h j (blockProj8 k j v)) →
      ∃ g₁ ∈ pointGroup Γ, ∃ g₂ ∈ pointGroup Γ, g₁ * g₂ ≠ g₂ * g₁) :=
  Proofs.thm_3_3_c6_subwreath_127k_proved Γ hSub

/-! ### Section 3.4: Disproof of the Universal Nine-Grid Witness on `C_3 ≀ A_4` -/

/-- **Proposition 3.4 (Disproof of the Universal Nine-Grid Witness):**
`nineGridGroup = L · (C_3 ≀ A_4) ≤ Isom(E^8)` is a valid cocompact
crystallographic extension, preserves `Λ_2^4` bijectively, and contains a
maximal finite subgroup whose unique fixed point (and every `Γ`-conjugate)
misses `Λ_2^4` completely. -/
theorem prop_3_4_nine_grid_disproof :
    IsCocompactCryst nineGridGroup ∧
    (transLattice nineGridGroup : Set (Euc 8)) = nineGridLattice ∧
    Nat.card (pointGroup nineGridGroup) = 972 ∧
    (∀ g ∈ nineGridGroup, Set.BijOn g lambda2Grid4 lambda2Grid4) ∧
    ∃ (F : Subgroup nineGridGroup),
      IsMaximalFinite nineGridGroup F ∧
      ∃ x : Euc 8, fixSet F = {x} ∧ ∀ γ : nineGridGroup, γ.1 x ∉ lambda2Grid4 :=
  Proofs.prop_3_4_nine_grid_disproof_proved

/-! ### Section 4: Conjecture 4.3 Explicit Lower-Bound Families -/

/-- **Conjecture 4.3 Family 1 (Imprimitive Monomial):**
`ℤ^n ⋊ (C_2^n ⋊ C_n)` attains `W ≥ N ≥ 2^n / n` for every `n ≥ 1`. -/
theorem conj_4_3_monomial_lower {n : ℕ} (hn : 1 ≤ n) :
    IsCocompactCryst (monomialCnGroup n) ∧
    Finite (MaxFiniteClasses (monomialCnGroup n)) ∧
    2 ^ n ≤ n * N (monomialCnGroup n) ∧
    N (monomialCnGroup n) ≤ W (monomialCnGroup n) :=
  Proofs.conj_4_3_monomial_lower_proved hn

/-- **Conjecture 4.3 Family 2 (Cyclotomic `ℤ[ζ_p] ⋊ D_{2p}`):**
for prime `p = 2m + 1 ≥ 5` (`n = 2m = p - 1`), `cyclotomicD2pGroup m` attains
`W ≥ N ≥ 2^n / (2n + 2)`. -/
theorem conj_4_3_cyclotomic_lower {m : ℕ} (hp : Nat.Prime (2 * m + 1)) (h5 : 5 ≤ 2 * m + 1) :
    IsCocompactCryst (cyclotomicD2pGroup m) ∧
    Finite (MaxFiniteClasses (cyclotomicD2pGroup m)) ∧
    2 ^ (2 * m) ≤ (4 * m + 2) * N (cyclotomicD2pGroup m) ∧
    N (cyclotomicD2pGroup m) ≤ W (cyclotomicD2pGroup m) :=
  Proofs.conj_4_3_cyclotomic_lower_proved hp h5

/-- **Conjecture 4.3 Family 3 (Steinberg Root Lattice `A_p ⋊ (PSL_2(p) × {±I_p})`):**
for prime `p ≥ 13`, the Steinberg crystallographic group exists and attains
`W ≥ N ≥ 2^{p+1} / (p(p^2 - 1))`. -/
theorem conj_4_3_steinberg_lower (p : ℕ) [Fact p.Prime] (hp : 13 ≤ p) :
    ∃ Γ : Subgroup (EucIsom p),
      IsSteinbergApGroup p Γ ∧
      IsCocompactCryst Γ ∧
      Finite (MaxFiniteClasses Γ) ∧
      2 ^ (p + 1) ≤ p * (p ^ 2 - 1) * N Γ ∧
      N Γ ≤ W Γ :=
  Proofs.conj_4_3_steinberg_lower_proved p hp

end LebedevaOrbifolds.Paper
