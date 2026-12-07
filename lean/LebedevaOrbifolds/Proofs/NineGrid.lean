module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Constructions
public import LebedevaOrbifolds.Proofs.Basics

@[expose] public section

/-!
# Proposition 3.4: Disproof of the Universal Nine-Grid Witness on `C_3 ≀ A_4`

This module proves `prop_3_4_nine_grid_disproof`:
1. `nineGridGroup` has an exact normal form `transIsom v * liftRep e a b` (`v ∈ nineGridLattice`),
   so it is cocompact crystallographic with `transLattice nineGridGroup = nineGridLattice`
   and `Nat.card (pointGroup nineGridGroup) = 972`.
2. Every element of `nineGridGroup` maps `lambda2Grid4` bijectively onto itself.
3. The element `γ₀ = R_0 * R_1 * σ̃ ∈ nineGridGroup` has a unique fixed point `x_*`
   whose site-0 coordinate is `(1/6, √3/18) ∉ lambda2Single`, so `F = pointStab nineGridGroup x_*`
   is maximal finite with `fixSet F = {x_*}` and every `γ x_*` misses `lambda2Grid4`.
-/

namespace LebedevaOrbifolds.Proofs

open LebedevaOrbifolds

/-! ### 1. Eisenstein arithmetic (`O_3`, `ϖ`, `w`, `u`, `Λ_2`) -/

private noncomputable def omega3 : ℝ × ℝ := (-(1 / 2 : ℝ), Real.sqrt 3 / 2)

private lemma sq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma cube_sqrt3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  rw [pow_succ, sq_sqrt3]

private lemma cMul_comm (z w : ℝ × ℝ) : cMul z w = cMul w z := by
  ext <;> simp [cMul] <;> ring

private lemma cMul_assoc (a b c : ℝ × ℝ) : cMul (cMul a b) c = cMul a (cMul b c) := by
  ext <;> simp [cMul] <;> ring

private lemma cMul_add (a : ℝ × ℝ) (x1 y1 x2 y2 : ℝ) :
    cMul a (x1 + x2, y1 + y2) =
      ((cMul a (x1, y1)).1 + (cMul a (x2, y2)).1, (cMul a (x1, y1)).2 + (cMul a (x2, y2)).2) := by
  ext <;> simp [cMul] <;> ring

private lemma cMul_one_left (z : ℝ × ℝ) : cMul (1, 0) z = z := by
  ext <;> simp [cMul]

private lemma cMul_one_right (z : ℝ × ℝ) : cMul z (1, 0) = z := by
  ext <;> simp [cMul]

private lemma cMul_varpi_w : cMul varpi nineGridW = (1, 0) := by
  ext
  · simp only [cMul, varpi, nineGridW]; ring_nf; rw [sq_sqrt3]; ring
  · simp only [cMul, varpi, nineGridW]; ring

private lemma cMul_varpi_u : cMul varpi nineGridU = nineGridW := by
  ext
  · simp only [cMul, varpi, nineGridU, nineGridW]; ring_nf; rw [sq_sqrt3]; ring
  · simp only [cMul, varpi, nineGridU, nineGridW]; ring

private lemma cMul_varpiSq_u : cMul varpiSq nineGridU = (1, 0) := by
  ext
  · simp only [cMul, varpiSq, nineGridU]; ring_nf; rw [sq_sqrt3]; ring
  · simp only [cMul, varpiSq, nineGridU]; ring

private lemma cMul_varpiSq_w : cMul varpiSq nineGridW = varpi := by
  ext
  · simp only [cMul, varpiSq, nineGridW, varpi]; ring_nf; rw [sq_sqrt3]; ring
  · simp only [cMul, varpiSq, nineGridW, varpi]; ring

private lemma cMul_omega3_cube (z : ℝ × ℝ) :
    cMul omega3 (cMul omega3 (cMul omega3 z)) = z := by
  ext
  · simp only [cMul, omega3]; ring_nf; rw [cube_sqrt3, sq_sqrt3]; ring
  · simp only [cMul, omega3]; ring_nf; rw [cube_sqrt3, sq_sqrt3]; ring

private lemma eisensteinO3_zero : (0, 0) ∈ eisensteinO3 :=
  ⟨0, 0, by simp, by simp⟩

private lemma eisensteinO3_add {p q : ℝ × ℝ} (hp : p ∈ eisensteinO3) (hq : q ∈ eisensteinO3) :
    (p.1 + q.1, p.2 + q.2) ∈ eisensteinO3 := by
  rcases hp with ⟨a1, b1, hp1, hp2⟩
  rcases hq with ⟨a2, b2, hq1, hq2⟩
  refine ⟨a1 + a2, b1 + b2, ?_, ?_⟩ <;> (push_cast; linarith)

private lemma eisensteinO3_neg {p : ℝ × ℝ} (hp : p ∈ eisensteinO3) :
    (-p.1, -p.2) ∈ eisensteinO3 := by
  rcases hp with ⟨a, b, hp1, hp2⟩
  refine ⟨-a, -b, ?_, ?_⟩ <;> (push_cast; linarith)

private lemma eisensteinO3_cMul_omega3 {p : ℝ × ℝ} (hp : p ∈ eisensteinO3) :
    cMul omega3 p ∈ eisensteinO3 := by
  rcases hp with ⟨a, b, hp1, hp2⟩
  refine ⟨-b, a - b, ?_, ?_⟩
  · simp only [cMul, omega3, hp1, hp2]; push_cast; ring_nf; rw [sq_sqrt3]; ring
  · simp only [cMul, omega3, hp1, hp2]; push_cast; ring

private lemma eisensteinO3_cMul_varpiSq {p : ℝ × ℝ} (hp : p ∈ eisensteinO3) :
    cMul varpiSq p ∈ eisensteinO3 := by
  rcases hp with ⟨a, b, hp1, hp2⟩
  refine ⟨3 * b, -3 * a + 3 * b, ?_, ?_⟩
  · simp only [cMul, varpiSq, hp1, hp2]; push_cast; ring_nf; rw [sq_sqrt3]; ring
  · simp only [cMul, varpiSq, hp1, hp2]; push_cast; ring

private lemma eisensteinO3_three_w :
    (3 * nineGridW.1, 3 * nineGridW.2) ∈ eisensteinO3 :=
  ⟨2, 1, by simp [nineGridW]; norm_num, by simp [nineGridW]; ring⟩

private lemma eisensteinO3_three_u :
    (3 * nineGridU.1, 3 * nineGridU.2) ∈ eisensteinO3 :=
  ⟨1, 1, by simp [nineGridU]; norm_num, by simp [nineGridU]; ring⟩

private lemma eisensteinO3_varpi : varpi ∈ eisensteinO3 :=
  ⟨1, -1, by simp [varpi]; norm_num, by simp [varpi]; ring⟩

private lemma cMul_omega3_w_sub_w_1 : (cMul omega3 nineGridW).1 - nineGridW.1 = -1 := by
  simp only [cMul, omega3, nineGridW]; ring_nf; rw [sq_sqrt3]; ring

private lemma cMul_omega3_w_sub_w_2 : (cMul omega3 nineGridW).2 - nineGridW.2 = 0 := by
  simp only [cMul, omega3, nineGridW]; ring

private lemma eisensteinO3_int_mul {p : ℝ × ℝ} (k : ℤ) (hp : p ∈ eisensteinO3) :
    ((k : ℝ) * p.1, (k : ℝ) * p.2) ∈ eisensteinO3 := by
  rcases hp with ⟨a, b, hp1, hp2⟩
  refine ⟨k * a, k * b, ?_, ?_⟩
  · push_cast; rw [hp1]; ring
  · push_cast; rw [hp2]; ring

private lemma eisensteinO3_of_int (k : ℤ) : ((k : ℝ), 0) ∈ eisensteinO3 :=
  ⟨k, 0, by simp, by simp⟩

private lemma pairOfEuc8_add (u v : Euc 8) (j : Fin 4) :
    pairOfEuc8 (u + v) j =
      ((pairOfEuc8 u j).1 + (pairOfEuc8 v j).1, (pairOfEuc8 u j).2 + (pairOfEuc8 v j).2) := rfl

private lemma pairOfEuc8_neg (u : Euc 8) (j : Fin 4) :
    pairOfEuc8 (-u) j = (-(pairOfEuc8 u j).1, -(pairOfEuc8 u j).2) := rfl

private lemma pairOfEuc8_zero (j : Fin 4) : pairOfEuc8 0 j = (0, 0) := rfl

private lemma pairOfEuc8_ext {u v : Euc 8} (h : ∀ j : Fin 4, pairOfEuc8 u j = pairOfEuc8 v j) :
    u = v := by
  ext idx
  have hidx : fin24 (fin24.symm idx) = idx := fin24.apply_symm_apply idx
  rcases hp : fin24.symm idx with ⟨a, j⟩
  have hj := h j
  have h1 := congrArg Prod.fst hj
  have h2 := congrArg Prod.snd hj
  fin_cases a
  · have hbi : fin24 (0, j) = idx := by simpa [hp] using hidx
    rw [← hbi]; exact h1
  · have hbi : fin24 (1, j) = idx := by simpa [hp] using hidx
    rw [← hbi]; exact h2

private lemma pairOfEuc8_nineGridRotLin (i : Fin 4) (v : Euc 8) (j : Fin 4) :
    pairOfEuc8 (nineGridRotLin i v) j =
      if j = i then cMul omega3 (pairOfEuc8 v j) else pairOfEuc8 v j := by
  have hs0 : fin24.symm (fin24 (0, j)) = (0, j) := fin24.symm_apply_apply (0, j)
  have hs1 : fin24.symm (fin24 (1, j)) = (1, j) := fin24.symm_apply_apply (1, j)
  by_cases hji : j = i
  · subst hji
    ext
    · change (if (fin24.symm (fin24 (0, j))).1 = 0 then _ else _) = _
      rw [hs0]; simp [cMul, omega3, pairOfEuc8, fin24]
    · change (if (fin24.symm (fin24 (1, j))).1 = 0 then _ else _) = _
      rw [hs1]; simp [cMul, omega3, pairOfEuc8, fin24]; ring
  · ext
    · change (if (fin24.symm (fin24 (0, j))).1 = 0 then _ else _) = _
      rw [hs0]; simp [hji, pairOfEuc8, fin24]
    · change (if (fin24.symm (fin24 (1, j))).1 = 0 then _ else _) = _
      rw [hs1]; simp [hji, pairOfEuc8, fin24]

private lemma pairOfEuc8_nineGridRShift (i j : Fin 4) :
    pairOfEuc8 (nineGridRShift i) j =
      if j = i then (0, 0)
      else ((f4Log (f4Add j i) : ℝ) * nineGridW.1, (f4Log (f4Add j i) : ℝ) * nineGridW.2) := by
  have hs0 : fin24.symm (fin24 (0, j)) = (0, j) := fin24.symm_apply_apply (0, j)
  have hs1 : fin24.symm (fin24 (1, j)) = (1, j) := fin24.symm_apply_apply (1, j)
  by_cases hji : j = i
  · subst hji
    ext
    · change (if (fin24.symm (fin24 (0, j))).2 = j then _ else _) = _
      rw [hs0]; simp
    · change (if (fin24.symm (fin24 (1, j))).2 = j then _ else _) = _
      rw [hs1]; simp
  · ext
    · change (if (fin24.symm (fin24 (0, j))).2 = i then _ else _) = _
      rw [hs0]; simp [hji]
    · change (if (fin24.symm (fin24 (1, j))).2 = i then _ else _) = _
      rw [hs1]; simp [hji]

private lemma pairOfEuc8_nineGridR (i : Fin 4) (v : Euc 8) (j : Fin 4) :
    pairOfEuc8 (nineGridR i v) j =
      if j = i then cMul omega3 (pairOfEuc8 v j)
      else ((pairOfEuc8 v j).1 + (f4Log (f4Add j i) : ℝ) * nineGridW.1,
            (pairOfEuc8 v j).2 + (f4Log (f4Add j i) : ℝ) * nineGridW.2) := by
  change pairOfEuc8 (nineGridRotLin i v + nineGridRShift i) j = _
  rw [pairOfEuc8_add, pairOfEuc8_nineGridRotLin, pairOfEuc8_nineGridRShift]
  split_ifs <;> ext <;> simp

private lemma pairOfEuc8_sitePermOrth (σ : Equiv.Perm (Fin 4)) (v : Euc 8) (j : Fin 4) :
    pairOfEuc8 (sitePermOrth σ v) j = pairOfEuc8 v (σ.symm j) := by
  have hs0 : fin24.symm (fin24 (0, j)) = (0, j) := fin24.symm_apply_apply (0, j)
  have hs1 : fin24.symm (fin24 (1, j)) = (1, j) := fin24.symm_apply_apply (1, j)
  ext
  · change v (fin24 ((fin24.symm (fin24 (0, j))).1, σ.symm (fin24.symm (fin24 (0, j))).2)) = _
    rw [hs0]; rfl
  · change v (fin24 ((fin24.symm (fin24 (1, j))).1, σ.symm (fin24.symm (fin24 (1, j))).2)) = _
    rw [hs1]; rfl

private lemma pairOfEuc8_nineGridTau (a : Fin 4) (v : Euc 8) (j : Fin 4) :
    pairOfEuc8 (nineGridTau a v) j = pairOfEuc8 v (f4Add j a) :=
  pairOfEuc8_sitePermOrth (f4TransPerm a) v j

private lemma pairOfEuc8_nineGridSigmaShift (j : Fin 4) :
    pairOfEuc8 nineGridSigmaShift j = (-nineGridU.1, -nineGridU.2) := by
  have hs0 : fin24.symm (fin24 (0, j)) = (0, j) := fin24.symm_apply_apply (0, j)
  have hs1 : fin24.symm (fin24 (1, j)) = (1, j) := fin24.symm_apply_apply (1, j)
  ext
  · change (if (fin24.symm (fin24 (0, j))).1 = 0 then _ else _) = _
    rw [hs0]; simp
  · change (if (fin24.symm (fin24 (1, j))).1 = 0 then _ else _) = _
    rw [hs1]; simp

private lemma pairOfEuc8_nineGridSigma (v : Euc 8) (j : Fin 4) :
    pairOfEuc8 (nineGridSigma v) j =
      ((pairOfEuc8 v (f4MulTheta.symm j)).1 - nineGridU.1,
       (pairOfEuc8 v (f4MulTheta.symm j)).2 - nineGridU.2) := by
  change pairOfEuc8 (sitePermOrth f4MulTheta v + nineGridSigmaShift) j = _
  rw [pairOfEuc8_add, pairOfEuc8_sitePermOrth, pairOfEuc8_nineGridSigmaShift]
  ext <;> simp [sub_eq_add_neg]

/-! ### 2. Lattice invariance and presenting relations modulo `nineGridLattice` -/

private lemma nineGridLattice_zero : (0 : Euc 8) ∈ nineGridLattice :=
  ⟨0, fun j => by simpa [pairOfEuc8_zero] using eisensteinO3_zero⟩

private lemma nineGridLattice_add {u v : Euc 8} (hu : u ∈ nineGridLattice)
    (hv : v ∈ nineGridLattice) : u + v ∈ nineGridLattice := by
  rcases hu with ⟨m1, hm1⟩
  rcases hv with ⟨m2, hm2⟩
  refine ⟨m1 + m2, fun j => ?_⟩
  have h := eisensteinO3_add (hm1 j) (hm2 j)
  convert h using 1
  ext <;> (simp only [pairOfEuc8_add]; push_cast; ring)

private lemma nineGridLattice_neg {u : Euc 8} (hu : u ∈ nineGridLattice) :
    -u ∈ nineGridLattice := by
  rcases hu with ⟨m, hm⟩
  refine ⟨-m, fun j => ?_⟩
  have h := eisensteinO3_neg (hm j)
  convert h using 1
  ext <;> (simp only [pairOfEuc8_neg]; push_cast; ring)

private lemma nineGridLattice_of_eisenstein {v : Euc 8}
    (hv : ∀ j : Fin 4, pairOfEuc8 v j ∈ eisensteinO3) : v ∈ nineGridLattice :=
  ⟨0, fun j => by simpa using hv j⟩

private lemma nineGridRotLin_preserves_lattice (i : Fin 4) {v : Euc 8}
    (hv : v ∈ nineGridLattice) : nineGridRotLin i v ∈ nineGridLattice := by
  rcases hv with ⟨m, hm⟩
  refine ⟨m, fun j => ?_⟩
  rw [pairOfEuc8_nineGridRotLin]
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte]
    have h1 := eisensteinO3_cMul_omega3 (hm i)
    have h2 : ((m : ℝ) * ((cMul omega3 nineGridW).1 - nineGridW.1),
        (m : ℝ) * ((cMul omega3 nineGridW).2 - nineGridW.2)) ∈ eisensteinO3 := by
      rw [cMul_omega3_w_sub_w_1, cMul_omega3_w_sub_w_2]
      convert eisensteinO3_of_int (-m) using 1
      ext <;> (push_cast; ring)
    have hsum := eisensteinO3_add h1 h2
    convert hsum using 1
    ext <;> (simp only [cMul]; ring)
  · simp only [hji, ↓reduceIte]; exact hm j

private lemma sitePermOrth_preserves_lattice (σ : Equiv.Perm (Fin 4)) {v : Euc 8}
    (hv : v ∈ nineGridLattice) : sitePermOrth σ v ∈ nineGridLattice := by
  rcases hv with ⟨m, hm⟩
  refine ⟨m, fun j => ?_⟩
  rw [pairOfEuc8_sitePermOrth]
  exact hm (σ.symm j)

private lemma linearPart_nineGridR (i : Fin 4) :
    linearPart (nineGridR i) = nineGridRotLin i := by
  simp [nineGridR, map_mul, linearPart_transIsom]
  ext v j
  simp [linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply]

private lemma linearPart_nineGridTau (a : Fin 4) :
    linearPart (nineGridTau a) = sitePermOrth (f4TransPerm a) := by
  ext v j
  simp [nineGridTau, linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply]

private lemma linearPart_nineGridSigma :
    linearPart nineGridSigma = sitePermOrth f4MulTheta := by
  simp [nineGridSigma, map_mul, linearPart_transIsom]
  ext v j
  simp [linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply]

private lemma isom_mul_transIsom_ng (f : EucIsom 8) (v : Euc 8) :
    f * transIsom v = transIsom (linearPart f v) * f := by
  ext x
  simp only [IsometryEquiv.mul_apply, transIsom_apply]
  rw [isom_apply_eq f (x + v), isom_apply_eq f x, map_add]
  abel_nf

private lemma nineGridR_cube (i : Fin 4) :
    ∃ v ∈ nineGridLattice, nineGridR i * nineGridR i * nineGridR i = transIsom v := by
  let v : Euc 8 := (nineGridR i * nineGridR i * nineGridR i) 0
  refine ⟨v, ?_, ?_⟩
  · apply nineGridLattice_of_eisenstein
    intro j
    change pairOfEuc8 (nineGridR i (nineGridR i (nineGridR i 0))) j ∈ eisensteinO3
    rw [pairOfEuc8_nineGridR, pairOfEuc8_nineGridR, pairOfEuc8_nineGridR]
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte, pairOfEuc8_zero, cMul, mul_zero, sub_self, add_zero]
      exact eisensteinO3_zero
    · simp only [hji, ↓reduceIte, pairOfEuc8_zero, zero_add]
      have h3w := eisensteinO3_int_mul (f4Log (f4Add j i) : ℤ) eisensteinO3_three_w
      convert h3w using 1
      ext <;> (push_cast; ring)
  · apply IsometryEquiv.ext; intro x; apply pairOfEuc8_ext; intro j
    change pairOfEuc8 (nineGridR i (nineGridR i (nineGridR i x))) j =
      pairOfEuc8 (x + (nineGridR i (nineGridR i (nineGridR i 0)))) j
    rw [pairOfEuc8_add, pairOfEuc8_nineGridR, pairOfEuc8_nineGridR, pairOfEuc8_nineGridR,
      pairOfEuc8_nineGridR, pairOfEuc8_nineGridR, pairOfEuc8_nineGridR]
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte, pairOfEuc8_zero, cMul_omega3_cube]
      ext <;> simp
    · simp only [hji, ↓reduceIte, pairOfEuc8_zero]
      ext <;> ring

private lemma nineGridR_comm (i k : Fin 4) :
    ∃ v ∈ nineGridLattice, nineGridR i * nineGridR k = transIsom v * nineGridR k * nineGridR i := by
  by_cases hik : i = k
  · subst hik; exact ⟨0, nineGridLattice_zero, by simp⟩
  · let v : Euc 8 := (nineGridR i * nineGridR k) 0 - (nineGridR k * nineGridR i) 0
    refine ⟨v, ?_, ?_⟩
    · apply nineGridLattice_of_eisenstein
      intro j
      change pairOfEuc8 ((nineGridR i (nineGridR k 0)) - (nineGridR k (nineGridR i 0))) j ∈ eisensteinO3
      rw [sub_eq_add_neg, pairOfEuc8_add, pairOfEuc8_neg,
        pairOfEuc8_nineGridR, pairOfEuc8_nineGridR, pairOfEuc8_nineGridR, pairOfEuc8_nineGridR]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, hik, pairOfEuc8_zero, zero_add]
        have h := eisensteinO3_of_int (-(f4Log (f4Add j k) : ℤ))
        convert h using 1
        ext
        · simp only [cMul, omega3, nineGridW]; push_cast; ring_nf; rw [sq_sqrt3]; ring
        · simp only [cMul, omega3, nineGridW]; ring
      · by_cases hjk : j = k
        · subst hjk
          simp only [hji, ↓reduceIte, pairOfEuc8_zero, zero_add]
          have h := eisensteinO3_of_int (f4Log (f4Add j i) : ℤ)
          convert h using 1
          ext
          · simp only [cMul, omega3, nineGridW]; push_cast; ring_nf; rw [sq_sqrt3]; ring
          · simp only [cMul, omega3, nineGridW]; ring
        · simp only [hji, hjk, ↓reduceIte, pairOfEuc8_zero, zero_add]
          convert eisensteinO3_zero using 1
          ext <;> ring
    · apply IsometryEquiv.ext; intro x; apply pairOfEuc8_ext; intro j
      change pairOfEuc8 (nineGridR i (nineGridR k x)) j =
        pairOfEuc8 (nineGridR k (nineGridR i x) +
          (nineGridR i (nineGridR k 0) - nineGridR k (nineGridR i 0))) j
      rw [pairOfEuc8_add, sub_eq_add_neg, pairOfEuc8_add, pairOfEuc8_neg,
        pairOfEuc8_nineGridR, pairOfEuc8_nineGridR, pairOfEuc8_nineGridR, pairOfEuc8_nineGridR,
        pairOfEuc8_nineGridR, pairOfEuc8_nineGridR, pairOfEuc8_nineGridR, pairOfEuc8_nineGridR]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, hik, pairOfEuc8_zero]
        ext <;> (simp only [cMul]; ring)
      · by_cases hjk : j = k
        · subst hjk
          simp only [hji, ↓reduceIte, pairOfEuc8_zero]
          ext <;> (simp only [cMul]; ring)
        · simp only [hji, hjk, ↓reduceIte, pairOfEuc8_zero]
          ext <;> ring

private lemma nineGridTau_mul_R (a i : Fin 4) :
    nineGridTau a * nineGridR i = nineGridR (f4Add i a) * nineGridTau a := by
  apply IsometryEquiv.ext; intro x; apply pairOfEuc8_ext; intro j
  change pairOfEuc8 (nineGridTau a (nineGridR i x)) j =
    pairOfEuc8 (nineGridR (f4Add i a) (nineGridTau a x)) j
  rw [pairOfEuc8_nineGridTau, pairOfEuc8_nineGridR, pairOfEuc8_nineGridR, pairOfEuc8_nineGridTau]
  have h1 : (f4Add j a = i) ↔ (j = f4Add i a) := by fin_cases a <;> fin_cases i <;> fin_cases j <;> decide
  have h2 : f4Add (f4Add j a) i = f4Add j (f4Add i a) := by
    fin_cases a <;> fin_cases i <;> fin_cases j <;> rfl
  by_cases h : j = f4Add i a
  · have h' : f4Add j a = i := h1.mpr h
    rw [ite_eq_left h', ite_eq_left h]
  · have h' : f4Add j a ≠ i := fun hc => h (h1.mp hc)
    rw [ite_eq_right h', ite_eq_right h, h2]

private lemma nineGridTau_mul_tau (a b : Fin 4) :
    nineGridTau a * nineGridTau b = nineGridTau (f4Add a b) := by
  apply IsometryEquiv.ext; intro x; apply pairOfEuc8_ext; intro j
  change pairOfEuc8 (nineGridTau a (nineGridTau b x)) j = pairOfEuc8 (nineGridTau (f4Add a b) x) j
  rw [pairOfEuc8_nineGridTau, pairOfEuc8_nineGridTau, pairOfEuc8_nineGridTau]
  have h : f4Add (f4Add j a) b = f4Add j (f4Add a b) := by
    fin_cases a <;> fin_cases b <;> fin_cases j <;> rfl
  rw [h]

private lemma nineGridTau_zero : nineGridTau 0 = 1 := by
  apply IsometryEquiv.ext; intro x; apply pairOfEuc8_ext; intro j
  rw [pairOfEuc8_nineGridTau]
  have h : f4Add j 0 = j := by fin_cases j <;> rfl
  rw [h]; rfl

private lemma nineGridSigma_mul_tau (a : Fin 4) :
    nineGridSigma * nineGridTau a = nineGridTau (f4MulTheta a) * nineGridSigma := by
  apply IsometryEquiv.ext; intro x; apply pairOfEuc8_ext; intro j
  change pairOfEuc8 (nineGridSigma (nineGridTau a x)) j =
    pairOfEuc8 (nineGridTau (f4MulTheta a) (nineGridSigma x)) j
  rw [pairOfEuc8_nineGridSigma, pairOfEuc8_nineGridTau, pairOfEuc8_nineGridTau,
    pairOfEuc8_nineGridSigma]
  have h : f4Add (f4MulTheta.symm j) a = f4MulTheta.symm (f4Add j (f4MulTheta a)) := by
    fin_cases a <;> fin_cases j <;> rfl
  rw [h]

private lemma nineGridSigma_cube :
    ∃ v ∈ nineGridLattice, nineGridSigma * nineGridSigma * nineGridSigma = transIsom v := by
  let v : Euc 8 := (nineGridSigma * nineGridSigma * nineGridSigma) 0
  refine ⟨v, ?_, ?_⟩
  · apply nineGridLattice_of_eisenstein
    intro j
    change pairOfEuc8 (nineGridSigma (nineGridSigma (nineGridSigma 0))) j ∈ eisensteinO3
    rw [pairOfEuc8_nineGridSigma, pairOfEuc8_nineGridSigma, pairOfEuc8_nineGridSigma,
      pairOfEuc8_zero]
    have h := eisensteinO3_neg eisensteinO3_three_u
    convert h using 1
    ext <;> ring
  · apply IsometryEquiv.ext; intro x; apply pairOfEuc8_ext; intro j
    change pairOfEuc8 (nineGridSigma (nineGridSigma (nineGridSigma x))) j =
      pairOfEuc8 (x + nineGridSigma (nineGridSigma (nineGridSigma 0))) j
    rw [pairOfEuc8_add, pairOfEuc8_nineGridSigma, pairOfEuc8_nineGridSigma,
      pairOfEuc8_nineGridSigma, pairOfEuc8_nineGridSigma, pairOfEuc8_nineGridSigma,
      pairOfEuc8_nineGridSigma, pairOfEuc8_zero]
    have h3 : f4MulTheta.symm (f4MulTheta.symm (f4MulTheta.symm j)) = j := by
      fin_cases j <;> rfl
    rw [h3]
    ext <;> ring

private lemma nineGridSigma_mul_R (i : Fin 4) :
    ∃ v ∈ nineGridLattice,
      nineGridSigma * nineGridR i = transIsom v * nineGridR (f4MulTheta i) * nineGridSigma := by
  let v : Euc 8 := (nineGridSigma * nineGridR i) 0 - (nineGridR (f4MulTheta i) * nineGridSigma) 0
  refine ⟨v, ?_, ?_⟩
  · refine ⟨-1, fun j => ?_⟩
    have hp : pairOfEuc8 v j =
        ((pairOfEuc8 (nineGridSigma (nineGridR i 0)) j).1 -
          (pairOfEuc8 (nineGridR (f4MulTheta i) (nineGridSigma 0)) j).1,
         (pairOfEuc8 (nineGridSigma (nineGridR i 0)) j).2 -
          (pairOfEuc8 (nineGridR (f4MulTheta i) (nineGridSigma 0)) j).2) := by
      change pairOfEuc8 (nineGridSigma (nineGridR i 0) + -(nineGridR (f4MulTheta i) (nineGridSigma 0))) j = _
      rw [pairOfEuc8_add, pairOfEuc8_neg]; ext <;> ring
    rw [hp, pairOfEuc8_nineGridSigma, pairOfEuc8_nineGridR, pairOfEuc8_nineGridR,
      pairOfEuc8_nineGridSigma, pairOfEuc8_zero]
    by_cases hj : j = f4MulTheta i
    · subst hj
      simp only [Equiv.symm_apply_apply, ↓reduceIte]
      convert eisensteinO3_zero using 1
      ext
      · simp only [cMul, omega3, nineGridU, nineGridW]; push_cast; ring_nf; rw [sq_sqrt3]; ring
      · simp only [cMul, omega3, nineGridU, nineGridW]; push_cast; ring
    · have hj' : f4MulTheta.symm j ≠ i := fun hc => hj (by rw [← hc]; simp)
      simp only [hj, hj', ↓reduceIte]
      have hlog : (f4Log (f4Add (f4MulTheta.symm j) i) : ℤ) -
          (f4Log (f4Add j (f4MulTheta i)) : ℤ) + 1 = 0 ∨
          (f4Log (f4Add (f4MulTheta.symm j) i) : ℤ) -
          (f4Log (f4Add j (f4MulTheta i)) : ℤ) + 1 = 3 := by
        fin_cases i <;> fin_cases j <;> simp_all [f4MulTheta, f4Add, f4Log]
      rcases hlog with h0 | h3
      · have h0' : (f4Log (f4Add (f4MulTheta.symm j) i) : ℝ) -
            (f4Log (f4Add j (f4MulTheta i)) : ℝ) + 1 = 0 := by exact_mod_cast h0
        convert eisensteinO3_zero using 1
        ext
        · push_cast; linear_combination nineGridW.1 * h0'
        · push_cast; linear_combination nineGridW.2 * h0'
      · have h3' : (f4Log (f4Add (f4MulTheta.symm j) i) : ℝ) -
            (f4Log (f4Add j (f4MulTheta i)) : ℝ) + 1 = 3 := by exact_mod_cast h3
        convert eisensteinO3_three_w using 1
        ext
        · push_cast; linear_combination nineGridW.1 * h3'
        · push_cast; linear_combination nineGridW.2 * h3'
  · apply IsometryEquiv.ext; intro x; apply pairOfEuc8_ext; intro j
    change pairOfEuc8 (nineGridSigma (nineGridR i x)) j =
      pairOfEuc8 (nineGridR (f4MulTheta i) (nineGridSigma x) +
        (nineGridSigma (nineGridR i 0) - nineGridR (f4MulTheta i) (nineGridSigma 0))) j
    rw [pairOfEuc8_add, sub_eq_add_neg, pairOfEuc8_add, pairOfEuc8_neg,
      pairOfEuc8_nineGridSigma, pairOfEuc8_nineGridR, pairOfEuc8_nineGridR,
      pairOfEuc8_nineGridSigma, pairOfEuc8_nineGridSigma, pairOfEuc8_nineGridR,
      pairOfEuc8_nineGridR, pairOfEuc8_nineGridSigma, pairOfEuc8_zero]
    by_cases hj : j = f4MulTheta i
    · subst hj
      simp only [Equiv.symm_apply_apply, ↓reduceIte]
      ext <;> (simp only [cMul]; ring)
    · have hj' : f4MulTheta.symm j ≠ i := fun hc => hj (by rw [← hc]; simp)
      simp only [hj, hj', ↓reduceIte]
      ext <;> ring

/-! ### 3. Normal form, `transLattice`, `pointGroup` cardinality 972, and `IsCocompactCryst` -/

private noncomputable def rProd (e : Fin 4 → Fin 3) : EucIsom 8 :=
  nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1 * nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ (e 3).1

private noncomputable def liftRep (e : Fin 4 → Fin 3) (a : Fin 4) (b : Fin 3) : EucIsom 8 :=
  rProd e * nineGridTau a * nineGridSigma ^ b.1

private def nineGridNF : Set (EucIsom 8) :=
  {f : EucIsom 8 | ∃ (v : Euc 8) (e : Fin 4 → Fin 3) (a : Fin 4) (b : Fin 3),
    v ∈ nineGridLattice ∧ f = transIsom v * liftRep e a b}

private lemma nineGridR_mul_rProd_pow (i k : Fin 4) (m : ℕ) :
    ∃ v ∈ nineGridLattice,
      nineGridR i * nineGridR k ^ m = transIsom v * nineGridR k ^ m * nineGridR i := by
  induction m with
  | zero => exact ⟨0, nineGridLattice_zero, by simp⟩
  | succ m ih =>
    rcases nineGridR_comm i k with ⟨u1, hu1, h1⟩
    rcases ih with ⟨u2, hu2, h2⟩
    have hu2' : linearPart (nineGridR k) u2 ∈ nineGridLattice := by
      rw [linearPart_nineGridR]; exact nineGridRotLin_preserves_lattice k hu2
    refine ⟨u1 + linearPart (nineGridR k) u2, nineGridLattice_add hu1 hu2', ?_⟩
    rw [pow_succ']
    calc nineGridR i * (nineGridR k * nineGridR k ^ m)
        = (nineGridR i * nineGridR k) * nineGridR k ^ m := by group
      _ = transIsom u1 * nineGridR k * (nineGridR i * nineGridR k ^ m) := by rw [h1]; group
      _ = transIsom u1 * nineGridR k * (transIsom u2 * nineGridR k ^ m * nineGridR i) := by rw [h2]
      _ = transIsom u1 * (nineGridR k * transIsom u2) * nineGridR k ^ m * nineGridR i := by group
      _ = (transIsom u1 * transIsom (linearPart (nineGridR k) u2)) * (nineGridR k * nineGridR k ^ m) *
            nineGridR i := by rw [isom_mul_transIsom_ng]; group
      _ = transIsom (u1 + linearPart (nineGridR k) u2) * (nineGridR k * nineGridR k ^ m) *
            nineGridR i := by rw [← transIsom_add]

private lemma nineGridR_mul_rProd (i : Fin 4) (e : Fin 4 → Fin 3) :
    ∃ (v : Euc 8) (e' : Fin 4 → Fin 3),
      v ∈ nineGridLattice ∧ nineGridR i * rProd e = transIsom v * rProd e' := by
  have hstep : ∀ (j : Fin 4) (m : Fin 3),
      ∃ (u : Euc 8) (m' : Fin 3), u ∈ nineGridLattice ∧
        nineGridR j * nineGridR j ^ m.1 = transIsom u * nineGridR j ^ m'.1 := by
    intro j m
    fin_cases m
    · exact ⟨0, 1, nineGridLattice_zero, by simp⟩
    · exact ⟨0, 2, nineGridLattice_zero, by simp [pow_two]⟩
    · rcases nineGridR_cube j with ⟨u, hu, hcube⟩
      refine ⟨u, 0, hu, ?_⟩
      simpa [pow_two, mul_assoc] using hcube
  have hpow_pres : ∀ (j : Fin 4) (k : ℕ) {w : Euc 8}, w ∈ nineGridLattice →
      linearPart (nineGridR j ^ k) w ∈ nineGridLattice := by
    intro j k w hw
    induction k with
    | zero => simpa using hw
    | succ k ih =>
      rw [pow_succ', map_mul]; change linearPart (nineGridR j) (linearPart (nineGridR j ^ k) w) ∈ _
      rw [linearPart_nineGridR]; exact nineGridRotLin_preserves_lattice j ih
  fin_cases i
  · rcases hstep 0 (e 0) with ⟨u, m', hu, hm⟩
    refine ⟨u, Function.update e 0 m', hu, ?_⟩
    simp only [rProd, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
    calc nineGridR 0 * (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1 * nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ (e 3).1)
        = (nineGridR 0 * nineGridR 0 ^ (e 0).1) * nineGridR 1 ^ (e 1).1 * nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ (e 3).1 := by group
      _ = transIsom u * (nineGridR 0 ^ m'.1 * nineGridR 1 ^ (e 1).1 * nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ (e 3).1) := by
          rw [hm]; group
  · rcases nineGridR_mul_rProd_pow 1 0 (e 0).1 with ⟨u0, hu0, h0⟩
    rcases hstep 1 (e 1) with ⟨u1, m', hu1, hm⟩
    have hu1' := hpow_pres 0 (e 0).1 hu1
    refine ⟨u0 + linearPart (nineGridR 0 ^ (e 0).1) u1, Function.update e 1 m',
      nineGridLattice_add hu0 hu1', ?_⟩
    simp only [rProd, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)]
    calc nineGridR 1 * (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1 * nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ (e 3).1)
        = (nineGridR 1 * nineGridR 0 ^ (e 0).1) * nineGridR 1 ^ (e 1).1 * nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ (e 3).1 := by group
      _ = transIsom u0 * (nineGridR 0 ^ (e 0).1 * transIsom u1) * nineGridR 1 ^ m'.1 * nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ (e 3).1 := by
          rw [h0]; calc _ = transIsom u0 * nineGridR 0 ^ (e 0).1 * (nineGridR 1 * nineGridR 1 ^ (e 1).1) * nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ (e 3).1 := by group
            _ = _ := by rw [hm]; group
      _ = (transIsom u0 * transIsom (linearPart (nineGridR 0 ^ (e 0).1) u1)) *
            (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ m'.1 * nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ (e 3).1) := by
          rw [isom_mul_transIsom_ng]; group
      _ = transIsom (u0 + linearPart (nineGridR 0 ^ (e 0).1) u1) *
            (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ m'.1 * nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ (e 3).1) := by
          rw [← transIsom_add]
  · rcases nineGridR_mul_rProd_pow 2 0 (e 0).1 with ⟨u0, hu0, h0⟩
    rcases nineGridR_mul_rProd_pow 2 1 (e 1).1 with ⟨u1, hu1, h1⟩
    rcases hstep 2 (e 2) with ⟨u2, m', hu2, hm⟩
    have hu1' := hpow_pres 0 (e 0).1 hu1
    have hu2' : linearPart (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1) u2 ∈ nineGridLattice := by
      rw [map_mul]; exact hpow_pres 0 _ (hpow_pres 1 _ hu2)
    refine ⟨u0 + linearPart (nineGridR 0 ^ (e 0).1) u1 +
        linearPart (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1) u2,
      Function.update e 2 m',
      nineGridLattice_add (nineGridLattice_add hu0 hu1') hu2', ?_⟩
    simp only [rProd, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)]
    calc nineGridR 2 * (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1 * nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ (e 3).1)
        = (nineGridR 2 * nineGridR 0 ^ (e 0).1) * nineGridR 1 ^ (e 1).1 * nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ (e 3).1 := by group
      _ = transIsom u0 * nineGridR 0 ^ (e 0).1 * (nineGridR 2 * nineGridR 1 ^ (e 1).1) * nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ (e 3).1 := by
          rw [h0]; group
      _ = transIsom u0 * (nineGridR 0 ^ (e 0).1 * transIsom u1) * nineGridR 1 ^ (e 1).1 * (nineGridR 2 * nineGridR 2 ^ (e 2).1) * nineGridR 3 ^ (e 3).1 := by
          rw [h1]; group
      _ = (transIsom u0 * transIsom (linearPart (nineGridR 0 ^ (e 0).1) u1)) *
            ((nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1) * transIsom u2) * nineGridR 2 ^ m'.1 * nineGridR 3 ^ (e 3).1 := by
          rw [isom_mul_transIsom_ng, hm]; group
      _ = (transIsom (u0 + linearPart (nineGridR 0 ^ (e 0).1) u1) *
            transIsom (linearPart (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1) u2)) *
            (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1 * nineGridR 2 ^ m'.1 * nineGridR 3 ^ (e 3).1) := by
          rw [← transIsom_add, isom_mul_transIsom_ng]; group
      _ = transIsom (u0 + linearPart (nineGridR 0 ^ (e 0).1) u1 +
            linearPart (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1) u2) *
            (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1 * nineGridR 2 ^ m'.1 * nineGridR 3 ^ (e 3).1) := by
          rw [← transIsom_add]
  · rcases nineGridR_mul_rProd_pow 3 0 (e 0).1 with ⟨u0, hu0, h0⟩
    rcases nineGridR_mul_rProd_pow 3 1 (e 1).1 with ⟨u1, hu1, h1⟩
    rcases nineGridR_mul_rProd_pow 3 2 (e 2).1 with ⟨u2, hu2, h2⟩
    rcases hstep 3 (e 3) with ⟨u3, m', hu3, hm⟩
    have hu1' := hpow_pres 0 (e 0).1 hu1
    have hu2' : linearPart (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1) u2 ∈ nineGridLattice := by
      rw [map_mul]; exact hpow_pres 0 _ (hpow_pres 1 _ hu2)
    have hu3' : linearPart (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1 * nineGridR 2 ^ (e 2).1) u3 ∈ nineGridLattice := by
      rw [map_mul, map_mul]; exact hpow_pres 0 _ (hpow_pres 1 _ (hpow_pres 2 _ hu3))
    refine ⟨u0 + linearPart (nineGridR 0 ^ (e 0).1) u1 +
        linearPart (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1) u2 +
        linearPart (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1 * nineGridR 2 ^ (e 2).1) u3,
      Function.update e 3 m',
      nineGridLattice_add (nineGridLattice_add (nineGridLattice_add hu0 hu1') hu2') hu3', ?_⟩
    simp only [rProd, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)]
    calc nineGridR 3 * (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1 * nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ (e 3).1)
        = (nineGridR 3 * nineGridR 0 ^ (e 0).1) * nineGridR 1 ^ (e 1).1 * nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ (e 3).1 := by group
      _ = transIsom u0 * nineGridR 0 ^ (e 0).1 * (nineGridR 3 * nineGridR 1 ^ (e 1).1) * nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ (e 3).1 := by
          rw [h0]; group
      _ = transIsom u0 * (nineGridR 0 ^ (e 0).1 * transIsom u1) * nineGridR 1 ^ (e 1).1 * (nineGridR 3 * nineGridR 2 ^ (e 2).1) * nineGridR 3 ^ (e 3).1 := by
          rw [h1]; group
      _ = (transIsom u0 * transIsom (linearPart (nineGridR 0 ^ (e 0).1) u1)) *
            ((nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1) * transIsom u2) * nineGridR 2 ^ (e 2).1 * (nineGridR 3 * nineGridR 3 ^ (e 3).1) := by
          rw [isom_mul_transIsom_ng, h2]; group
      _ = (transIsom (u0 + linearPart (nineGridR 0 ^ (e 0).1) u1) *
            transIsom (linearPart (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1) u2)) *
            ((nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1 * nineGridR 2 ^ (e 2).1) * transIsom u3) * nineGridR 3 ^ m'.1 := by
          rw [← transIsom_add, isom_mul_transIsom_ng, hm]; group
      _ = (transIsom (u0 + linearPart (nineGridR 0 ^ (e 0).1) u1 +
            linearPart (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1) u2) *
            transIsom (linearPart (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1 * nineGridR 2 ^ (e 2).1) u3)) *
            (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1 * nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ m'.1) := by
          rw [← transIsom_add, isom_mul_transIsom_ng]; group
      _ = transIsom (u0 + linearPart (nineGridR 0 ^ (e 0).1) u1 +
            linearPart (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1) u2 +
            linearPart (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1 * nineGridR 2 ^ (e 2).1) u3) *
            (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1 * nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ m'.1) := by
          rw [← transIsom_add]

private lemma nineGridNF_trans {f : EucIsom 8} {v : Euc 8} (hv : v ∈ nineGridLattice)
    (hf : f ∈ nineGridNF) : transIsom v * f ∈ nineGridNF := by
  rcases hf with ⟨w, e, a, b, hw, rfl⟩
  refine ⟨v + w, e, a, b, nineGridLattice_add hv hw, ?_⟩
  rw [transIsom_add, mul_assoc]

private lemma nineGridNF_mul_R (i : Fin 4) {f : EucIsom 8} (hf : f ∈ nineGridNF) :
    nineGridR i * f ∈ nineGridNF := by
  rcases hf with ⟨w, e, a, b, hw, rfl⟩
  have hw' : linearPart (nineGridR i) w ∈ nineGridLattice := by
    rw [linearPart_nineGridR]; exact nineGridRotLin_preserves_lattice i hw
  rcases nineGridR_mul_rProd i e with ⟨u, e', hu, hprod⟩
  refine ⟨linearPart (nineGridR i) w + u, e', a, b, nineGridLattice_add hw' hu, ?_⟩
  calc nineGridR i * (transIsom w * liftRep e a b)
      = (nineGridR i * transIsom w) * (rProd e * nineGridTau a * nineGridSigma ^ b.1) := by
          simp [liftRep, mul_assoc]
    _ = transIsom (linearPart (nineGridR i) w) * (nineGridR i * rProd e) * nineGridTau a * nineGridSigma ^ b.1 := by
          rw [isom_mul_transIsom_ng]; group
    _ = (transIsom (linearPart (nineGridR i) w) * transIsom u) * (rProd e' * nineGridTau a * nineGridSigma ^ b.1) := by
          rw [hprod]; group
    _ = transIsom (linearPart (nineGridR i) w + u) * liftRep e' a b := by
          rw [← transIsom_add]; rfl

private lemma nineGridNF_mul_R_pow (i : Fin 4) (m : ℕ) {f : EucIsom 8} (hf : f ∈ nineGridNF) :
    nineGridR i ^ m * f ∈ nineGridNF := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    exact nineGridNF_mul_R i ih

private lemma nineGridNF_mul_tau (a0 : Fin 4) {f : EucIsom 8} (hf : f ∈ nineGridNF) :
    nineGridTau a0 * f ∈ nineGridNF := by
  rcases hf with ⟨w, e, a, b, hw, rfl⟩
  have hw' : linearPart (nineGridTau a0) w ∈ nineGridLattice := by
    rw [linearPart_nineGridTau]; exact sitePermOrth_preserves_lattice _ hw
  have htau_pow : ∀ (i : Fin 4) (m : ℕ),
      nineGridTau a0 * nineGridR i ^ m = nineGridR (f4Add i a0) ^ m * nineGridTau a0 := by
    intro i m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', ← mul_assoc, nineGridTau_mul_R, mul_assoc, ih, ← mul_assoc]
  have hbase : nineGridTau (f4Add a0 a) * nineGridSigma ^ b.1 ∈ nineGridNF := by
    refine ⟨0, fun _ => 0, f4Add a0 a, b, nineGridLattice_zero, ?_⟩
    simp [liftRep, rProd]
  have h1 := nineGridNF_mul_R_pow (f4Add 3 a0) (e 3).1 hbase
  have h2 := nineGridNF_mul_R_pow (f4Add 2 a0) (e 2).1 h1
  have h3 := nineGridNF_mul_R_pow (f4Add 1 a0) (e 1).1 h2
  have h4 := nineGridNF_mul_R_pow (f4Add 0 a0) (e 0).1 h3
  have h5 := nineGridNF_trans hw' h4
  convert h5 using 1
  simp only [liftRep, rProd]
  calc nineGridTau a0 * (transIsom w * (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1 *
        nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ (e 3).1 * nineGridTau a * nineGridSigma ^ b.1))
      = (nineGridTau a0 * transIsom w) * nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1 *
        nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ (e 3).1 * nineGridTau a * nineGridSigma ^ b.1 := by group
    _ = transIsom (linearPart (nineGridTau a0) w) * (nineGridTau a0 * nineGridR 0 ^ (e 0).1) *
        nineGridR 1 ^ (e 1).1 * nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ (e 3).1 *
        nineGridTau a * nineGridSigma ^ b.1 := by rw [isom_mul_transIsom_ng]; group
    _ = transIsom (linearPart (nineGridTau a0) w) * nineGridR (f4Add 0 a0) ^ (e 0).1 *
        (nineGridTau a0 * nineGridR 1 ^ (e 1).1) * nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ (e 3).1 *
        nineGridTau a * nineGridSigma ^ b.1 := by rw [htau_pow]; group
    _ = transIsom (linearPart (nineGridTau a0) w) * nineGridR (f4Add 0 a0) ^ (e 0).1 *
        nineGridR (f4Add 1 a0) ^ (e 1).1 * (nineGridTau a0 * nineGridR 2 ^ (e 2).1) *
        nineGridR 3 ^ (e 3).1 * nineGridTau a * nineGridSigma ^ b.1 := by rw [htau_pow]; group
    _ = transIsom (linearPart (nineGridTau a0) w) * nineGridR (f4Add 0 a0) ^ (e 0).1 *
        nineGridR (f4Add 1 a0) ^ (e 1).1 * nineGridR (f4Add 2 a0) ^ (e 2).1 *
        (nineGridTau a0 * nineGridR 3 ^ (e 3).1) * nineGridTau a * nineGridSigma ^ b.1 := by rw [htau_pow]; group
    _ = transIsom (linearPart (nineGridTau a0) w) * nineGridR (f4Add 0 a0) ^ (e 0).1 *
        nineGridR (f4Add 1 a0) ^ (e 1).1 * nineGridR (f4Add 2 a0) ^ (e 2).1 *
        nineGridR (f4Add 3 a0) ^ (e 3).1 * (nineGridTau a0 * nineGridTau a) * nineGridSigma ^ b.1 := by rw [htau_pow]; group
    _ = transIsom (linearPart (nineGridTau a0) w) * (nineGridR (f4Add 0 a0) ^ (e 0).1 *
        (nineGridR (f4Add 1 a0) ^ (e 1).1 * (nineGridR (f4Add 2 a0) ^ (e 2).1 *
        (nineGridR (f4Add 3 a0) ^ (e 3).1 * (nineGridTau (f4Add a0 a) * nineGridSigma ^ b.1))))) := by
        rw [nineGridTau_mul_tau]; group

private lemma nineGridSigma_mul_R_pow (i : Fin 4) (m : ℕ) {f : EucIsom 8}
    (hf : nineGridSigma * f ∈ nineGridNF) :
    nineGridSigma * (nineGridR i ^ m * f) ∈ nineGridNF := by
  induction m generalizing f with
  | zero => simpa using hf
  | succ m ih =>
    rcases nineGridSigma_mul_R i with ⟨u, hu, hsr⟩
    have hstep := ih hf
    have hR := nineGridNF_mul_R (f4MulTheta i) hstep
    have hT := nineGridNF_trans hu hR
    convert hT using 1
    rw [pow_succ']
    calc nineGridSigma * (nineGridR i * nineGridR i ^ m * f)
        = (nineGridSigma * nineGridR i) * (nineGridR i ^ m * f) := by group
      _ = transIsom u * (nineGridR (f4MulTheta i) * (nineGridSigma * (nineGridR i ^ m * f))) := by
          rw [hsr]; group

private lemma nineGridNF_mul_sigma {f : EucIsom 8} (hf : f ∈ nineGridNF) :
    nineGridSigma * f ∈ nineGridNF := by
  rcases hf with ⟨w, e, a, b, hw, rfl⟩
  have hw' : linearPart nineGridSigma w ∈ nineGridLattice := by
    rw [linearPart_nineGridSigma]; exact sitePermOrth_preserves_lattice _ hw
  have hsig_b : nineGridSigma * nineGridSigma ^ b.1 ∈ nineGridNF := by
    fin_cases b
    · exact ⟨0, fun _ => 0, 0, 1, nineGridLattice_zero, by simp [liftRep, rProd, nineGridTau_zero]⟩
    · exact ⟨0, fun _ => 0, 0, 2, nineGridLattice_zero, by simp [liftRep, rProd, nineGridTau_zero, pow_two]⟩
    · rcases nineGridSigma_cube with ⟨u, hu, hcube⟩
      refine ⟨u, fun _ => 0, 0, 0, hu, ?_⟩
      simpa [liftRep, rProd, nineGridTau_zero, pow_two, mul_assoc] using hcube
  have htau : nineGridSigma * (nineGridTau a * nineGridSigma ^ b.1) ∈ nineGridNF := by
    have h := nineGridNF_mul_tau (f4MulTheta a) hsig_b
    convert h using 1
    rw [← mul_assoc, nineGridSigma_mul_tau, mul_assoc]
  have h3 := nineGridSigma_mul_R_pow 3 (e 3).1 htau
  have h2 := nineGridSigma_mul_R_pow 2 (e 2).1 h3
  have h1 := nineGridSigma_mul_R_pow 1 (e 1).1 h2
  have h0 := nineGridSigma_mul_R_pow 0 (e 0).1 h1
  have hT := nineGridNF_trans hw' h0
  convert hT using 1
  simp only [liftRep, rProd]
  calc nineGridSigma * (transIsom w * (nineGridR 0 ^ (e 0).1 * nineGridR 1 ^ (e 1).1 *
        nineGridR 2 ^ (e 2).1 * nineGridR 3 ^ (e 3).1 * nineGridTau a * nineGridSigma ^ b.1))
      = (nineGridSigma * transIsom w) * (nineGridR 0 ^ (e 0).1 * (nineGridR 1 ^ (e 1).1 *
        (nineGridR 2 ^ (e 2).1 * (nineGridR 3 ^ (e 3).1 * (nineGridTau a * nineGridSigma ^ b.1))))) := by group
    _ = transIsom (linearPart nineGridSigma w) * (nineGridSigma * (nineGridR 0 ^ (e 0).1 *
        (nineGridR 1 ^ (e 1).1 * (nineGridR 2 ^ (e 2).1 * (nineGridR 3 ^ (e 3).1 *
        (nineGridTau a * nineGridSigma ^ b.1)))))) := by rw [isom_mul_transIsom_ng]; group

private lemma mem_nineGridGroup_iff (f : EucIsom 8) :
    f ∈ nineGridGroup ↔ f ∈ nineGridNF := by
  constructor
  · intro hf
    let StabL : Subgroup (EucIsom 8) :=
      { carrier := {g | ∀ x, x ∈ nineGridNF ↔ g * x ∈ nineGridNF}
        one_mem' := fun x => by simp
        mul_mem' := fun {g1 g2} h1 h2 x => by rw [h2 x, h1 (g2 * x), mul_assoc]
        inv_mem' := fun {g} hg x => by
          have h := hg (g⁻¹ * x)
          simpa using h.symm }
    have hle : nineGridGroup ≤ StabL := by
      rw [nineGridGroup, Subgroup.closure_le]
      rintro g (((⟨i, rfl⟩ | ⟨a, rfl⟩) | rfl) | ⟨v, hv, rfl⟩)
      · intro x
        constructor
        · exact nineGridNF_mul_R i
        · intro hx
          rcases nineGridR_cube i with ⟨u, hu, hcube⟩
          have h3 := nineGridNF_trans (nineGridLattice_neg hu) (nineGridNF_mul_R i (nineGridNF_mul_R i hx))
          convert h3 using 1
          calc x = 1 * x := (one_mul x).symm
            _ = (transIsom (-u) * transIsom u) * x := by rw [← transIsom_add, neg_add_cancel, transIsom_zero]
            _ = transIsom (-u) * (nineGridR i * (nineGridR i * (nineGridR i * x))) := by
                rw [← hcube]; group
      · intro x
        constructor
        · exact nineGridNF_mul_tau a
        · intro hx
          have h1 := nineGridNF_mul_tau a hx
          have haa : f4Add a a = 0 := by fin_cases a <;> rfl
          convert h1 using 1
          rw [← mul_assoc, nineGridTau_mul_tau, haa, nineGridTau_zero, one_mul]
      · intro x
        constructor
        · exact nineGridNF_mul_sigma
        · intro hx
          rcases nineGridSigma_cube with ⟨u, hu, hcube⟩
          have h3 := nineGridNF_trans (nineGridLattice_neg hu) (nineGridNF_mul_sigma (nineGridNF_mul_sigma hx))
          convert h3 using 1
          calc x = 1 * x := (one_mul x).symm
            _ = (transIsom (-u) * transIsom u) * x := by rw [← transIsom_add, neg_add_cancel, transIsom_zero]
            _ = transIsom (-u) * (nineGridSigma * (nineGridSigma * (nineGridSigma * x))) := by
                rw [← hcube]; group
      · intro x
        constructor
        · exact nineGridNF_trans hv
        · intro hx
          have h1 := nineGridNF_trans (nineGridLattice_neg hv) hx
          convert h1 using 1
          rw [← mul_assoc, ← transIsom_add, neg_add_cancel, transIsom_zero, one_mul]
    have h1 : (1 : EucIsom 8) ∈ nineGridNF :=
      ⟨0, fun _ => 0, 0, 0, nineGridLattice_zero, by simp [liftRep, rProd, nineGridTau_zero]⟩
    simpa using (hle hf 1).mp h1
  · rintro ⟨v, e, a, b, hv, rfl⟩
    have hv_mem : transIsom v ∈ nineGridGroup :=
      Subgroup.subset_closure (Or.inr ⟨v, hv, rfl⟩)
    have hR_mem : ∀ i : Fin 4, nineGridR i ∈ nineGridGroup := fun i =>
      Subgroup.subset_closure (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
    have htau_mem : nineGridTau a ∈ nineGridGroup :=
      Subgroup.subset_closure (Or.inl (Or.inl (Or.inr ⟨a, rfl⟩)))
    have hsig_mem : nineGridSigma ∈ nineGridGroup :=
      Subgroup.subset_closure (Or.inl (Or.inr rfl))
    refine nineGridGroup.mul_mem hv_mem ?_
    refine nineGridGroup.mul_mem (nineGridGroup.mul_mem ?_ htau_mem) (nineGridGroup.pow_mem hsig_mem b.1)
    exact nineGridGroup.mul_mem (nineGridGroup.mul_mem (nineGridGroup.mul_mem
      (nineGridGroup.pow_mem (hR_mem 0) _) (nineGridGroup.pow_mem (hR_mem 1) _))
      (nineGridGroup.pow_mem (hR_mem 2) _)) (nineGridGroup.pow_mem (hR_mem 3) _)

private noncomputable def basisSiteVec (k : Fin 4) : Euc 8 :=
  WithLp.toLp 2 (fun idx =>
    let p := fin24.symm idx
    if p.1 = 0 ∧ p.2 = k then (1 : ℝ) else 0)

private lemma pairOfEuc8_basisSiteVec (k j : Fin 4) :
    pairOfEuc8 (basisSiteVec k) j = if j = k then (1, 0) else (0, 0) := by
  have hs0 : fin24.symm (fin24 (0, j)) = (0, j) := fin24.symm_apply_apply (0, j)
  have hs1 : fin24.symm (fin24 (1, j)) = (1, j) := fin24.symm_apply_apply (1, j)
  by_cases hjk : j = k
  · subst hjk
    ext
    · change (if (fin24.symm (fin24 (0, j))).1 = 0 ∧ (fin24.symm (fin24 (0, j))).2 = j then _ else _) = _
      rw [hs0]; simp
    · change (if (fin24.symm (fin24 (1, j))).1 = 0 ∧ (fin24.symm (fin24 (1, j))).2 = j then _ else _) = _
      rw [hs1]; simp
  · ext
    · change (if (fin24.symm (fin24 (0, j))).1 = 0 ∧ (fin24.symm (fin24 (0, j))).2 = k then _ else _) = _
      rw [hs0]; simp [hjk]
    · change (if (fin24.symm (fin24 (1, j))).1 = 0 ∧ (fin24.symm (fin24 (1, j))).2 = k then _ else _) = _
      rw [hs1]; simp [hjk]

private noncomputable def omegaPow (m : Fin 3) : ℝ × ℝ :=
  match m.1 with
  | 0 => (1, 0)
  | 1 => omega3
  | _ => (-(1 / 2 : ℝ), -(Real.sqrt 3 / 2))

private lemma omegaPow_injective : Function.Injective omegaPow := by
  intro m1 m2 h
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  fin_cases m1 <;> fin_cases m2 <;> simp [omegaPow, omega3] at h1 h2 ⊢ <;> linarith

private lemma pairOfEuc8_linearPart_liftRep (e : Fin 4 → Fin 3) (a : Fin 4) (b : Fin 3)
    (v : Euc 8) (j : Fin 4) :
    pairOfEuc8 (linearPart (liftRep e a b) v) j =
      cMul (omegaPow (e j)) (pairOfEuc8 v ((f4MulTheta.symm ^ b.1) (f4Add j a))) := by
  have hrpow : ∀ (i : Fin 4) (m : Fin 3) (w : Euc 8) (j : Fin 4),
      pairOfEuc8 ((linearPart (nineGridR i) ^ m.1) w) j =
        if j = i then cMul (omegaPow m) (pairOfEuc8 w j) else pairOfEuc8 w j := by
    intro i m w j
    fin_cases m
    · split_ifs <;> simp [omegaPow, cMul_one_left]
    · simp only [pow_one, linearPart_nineGridR, pairOfEuc8_nineGridRotLin, omegaPow]
    · change pairOfEuc8 (linearPart (nineGridR i) (linearPart (nineGridR i) w)) j = _
      rw [linearPart_nineGridR, pairOfEuc8_nineGridRotLin, pairOfEuc8_nineGridRotLin]
      by_cases hji : j = i
      · simp only [hji, ↓reduceIte, omegaPow]
        ext
        · simp only [cMul, omega3]; ring_nf; rw [sq_sqrt3]; ring
        · simp only [cMul, omega3]; ring_nf; rw [sq_sqrt3]; ring
      · simp only [hji, ↓reduceIte]
  have hspow : ∀ (b : Fin 3) (w : Euc 8) (j : Fin 4),
      pairOfEuc8 ((linearPart nineGridSigma ^ b.1) w) j =
        pairOfEuc8 w ((f4MulTheta.symm ^ b.1) j) := by
    intro b w j
    fin_cases b
    · simp
    · simp [linearPart_nineGridSigma, pairOfEuc8_sitePermOrth]
    · change pairOfEuc8 (linearPart nineGridSigma (linearPart nineGridSigma w)) j = _
      rw [linearPart_nineGridSigma, pairOfEuc8_sitePermOrth, pairOfEuc8_sitePermOrth]
      rfl
  simp only [liftRep, rProd, map_mul, map_pow]
  change pairOfEuc8 ((linearPart (nineGridR 0) ^ (e 0).1) ((linearPart (nineGridR 1) ^ (e 1).1)
    ((linearPart (nineGridR 2) ^ (e 2).1) ((linearPart (nineGridR 3) ^ (e 3).1)
    (linearPart (nineGridTau a) ((linearPart nineGridSigma ^ b.1) v)))))) j = _
  rw [hrpow 0 (e 0), hrpow 1 (e 1), hrpow 2 (e 2), hrpow 3 (e 3)]
  have htau : ∀ (w : Euc 8) (j : Fin 4),
      pairOfEuc8 (linearPart (nineGridTau a) w) j = pairOfEuc8 w (f4Add j a) := by
    intro w j; rw [linearPart_nineGridTau, pairOfEuc8_sitePermOrth]; rfl
  fin_cases j
  · change (if (0 : Fin 4) = 0 then _ else _) = _; simp [htau, hspow]
  · change (if (1 : Fin 4) = 0 then _ else _) = _; simp [htau, hspow]
  · change (if (2 : Fin 4) = 0 then _ else _) = _; simp [htau, hspow]
  · change (if (3 : Fin 4) = 0 then _ else _) = _; simp [htau, hspow]

private lemma linearPart_liftRep_injective :
    Function.Injective (fun p : (Fin 4 → Fin 3) × Fin 4 × Fin 3 =>
      linearPart (liftRep p.1 p.2.1 p.2.2)) := by
  rintro ⟨e1, a1, b1⟩ ⟨e2, a2, b2⟩ heq
  have hval : ∀ (k j : Fin 4),
      cMul (omegaPow (e1 j)) (if (f4MulTheta.symm ^ b1.1) (f4Add j a1) = k then (1, 0) else (0, 0)) =
      cMul (omegaPow (e2 j)) (if (f4MulTheta.symm ^ b2.1) (f4Add j a2) = k then (1, 0) else (0, 0)) := by
    intro k j
    have := congrArg (fun g : Orth 8 => pairOfEuc8 (g (basisSiteVec k)) j) heq
    simpa only [pairOfEuc8_linearPart_liftRep, pairOfEuc8_basisSiteVec] using this
  have hne0 : ∀ m : Fin 3, omegaPow m ≠ (0, 0) := by
    intro m hm
    have h1 := congrArg Prod.fst hm
    fin_cases m <;> norm_num [omegaPow, omega3] at h1
  have hperm : ∀ j : Fin 4,
      (f4MulTheta.symm ^ b1.1) (f4Add j a1) = (f4MulTheta.symm ^ b2.1) (f4Add j a2) := by
    intro j
    set k := (f4MulTheta.symm ^ b1.1) (f4Add j a1)
    have h := hval k j
    rw [ite_eq_left rfl, cMul_one_right] at h
    by_contra hne
    have hne' : (f4MulTheta.symm ^ b2.1) (f4Add j a2) ≠ k := Ne.symm hne
    rw [ite_eq_right hne'] at h
    have h0 : cMul (omegaPow (e2 j)) (0, 0) = (0, 0) := by ext <;> simp [cMul]
    rw [h0] at h
    exact hne0 (e1 j) h
  have ha : a1 = a2 := by
    have h0 := hperm a1
    have h0' : f4Add a1 a1 = 0 := by fin_cases a1 <;> rfl
    have hfix0 : ∀ b : Fin 3, (f4MulTheta.symm ^ b.1) 0 = 0 := by
      intro b; fin_cases b <;> rfl
    rw [h0', hfix0 b1] at h0
    have hker : ∀ (b : Fin 3) (x : Fin 4), (f4MulTheta.symm ^ b.1) x = 0 → x = 0 := by
      intro b x hx
      fin_cases b
      · exact hx
      · fin_cases x <;> first | rfl | exact absurd hx (by decide)
      · fin_cases x <;> first | rfl | exact absurd hx (by decide)
    have hadd0 : f4Add a1 a2 = 0 := hker b2 (f4Add a1 a2) h0.symm
    fin_cases a1 <;> fin_cases a2 <;> first | rfl | exact absurd hadd0 (by decide)
  subst ha
  have hb : b1 = b2 := by
    have h1 := hperm (f4Add 1 a1)
    have h1' : f4Add (f4Add 1 a1) a1 = 1 := by fin_cases a1 <;> rfl
    rw [h1'] at h1
    fin_cases b1 <;> fin_cases b2 <;> first | rfl | exact absurd h1 (by decide)
  subst hb
  have he : e1 = e2 := by
    funext j
    have h := hval ((f4MulTheta.symm ^ b1.1) (f4Add j a1)) j
    rw [ite_eq_left rfl, cMul_one_right, cMul_one_right] at h
    exact omegaPow_injective h
  subst he; rfl

private lemma nineGrid_pointGroup_card :
    Nat.card (pointGroup nineGridGroup) = 972 := by
  let φ : (Fin 4 → Fin 3) × Fin 4 × Fin 3 → pointGroup nineGridGroup :=
    fun p => ⟨linearPart (liftRep p.1 p.2.1 p.2.2),
      ⟨liftRep p.1 p.2.1 p.2.2,
        (mem_nineGridGroup_iff _).mpr ⟨0, p.1, p.2.1, p.2.2, nineGridLattice_zero, by simp⟩, rfl⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro p1 p2 h
      exact linearPart_liftRep_injective (congrArg Subtype.val h)
    · rintro ⟨g, ⟨f, hf, rfl⟩⟩
      rcases (mem_nineGridGroup_iff f).mp hf with ⟨v, e, a, b, _, rfl⟩
      refine ⟨(e, a, b), Subtype.ext ?_⟩
      simp [φ, map_mul, linearPart_transIsom]
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  norm_num

private lemma liftRep_zero : liftRep (fun _ => 0) 0 0 = 1 := by
  simp only [liftRep, rProd, Fin.val_zero, pow_zero, mul_one, nineGridTau_zero]

private lemma nineGrid_transLattice_eq :
    (transLattice nineGridGroup : Set (Euc 8)) = nineGridLattice := by
  ext v
  constructor
  · intro hv
    rcases (mem_nineGridGroup_iff (transIsom v)).mp hv with ⟨w, e, a, b, hw, heq⟩
    have hlin : linearPart (liftRep e a b) = linearPart (liftRep (fun _ => 0) 0 0) := by
      have h1 := congrArg linearPart heq
      simp only [linearPart_transIsom, map_mul, one_mul] at h1
      rw [← h1, liftRep_zero, map_one]
    have hp := @linearPart_liftRep_injective (e, a, b) (fun _ => 0, 0, 0) hlin
    have he : e = fun _ => 0 := congrArg Prod.fst hp
    have ha : a = 0 := congrArg (fun p => p.2.1) hp
    have hb : b = 0 := congrArg (fun p => p.2.2) hp
    subst he; subst ha; subst hb
    rw [liftRep_zero, mul_one] at heq
    have hvw : v = w := transIsom_injective heq
    rw [hvw]; exact hw
  · intro hv
    exact (mem_nineGridGroup_iff (transIsom v)).mpr
      ⟨v, fun _ => 0, 0, 0, hv, by rw [liftRep_zero, mul_one]⟩

private lemma nineGrid_isCocompactCryst : IsCocompactCryst nineGridGroup := by
  refine ⟨?_, ?_, ?_⟩
  · -- Discrete
    intro R
    have hfin_norms : ((fun p : (Fin 4 → Fin 3) × Fin 4 × Fin 3 =>
        ‖liftRep p.1 p.2.1 p.2.2 0‖) '' Set.univ).Finite :=
      Set.finite_univ.image _
    rcases hfin_norms.bddAbove with ⟨C, hCmem⟩
    have hC : ∀ p : (Fin 4 → Fin 3) × Fin 4 × Fin 3, ‖liftRep p.1 p.2.1 p.2.2 0‖ ≤ C :=
      fun p => hCmem ⟨p, trivial, rfl⟩
    let M : ℤ := ⌊4 * (R + C) + 4⌋ + 2
    let B : Set ℤ := Set.Icc (-M) M
    have hBfin : B.Finite := Set.finite_Icc _ _
    let vecOf : (Fin 4 → ℤ × ℤ) → Euc 8 := fun c =>
      WithLp.toLp 2 (fun idx =>
        let p := fin24.symm idx
        if p.1 = 0 then ((c p.2).1 : ℝ) / 2 else ((c p.2).2 : ℝ) * (Real.sqrt 3 / 6))
    let S : Set (EucIsom 8) :=
      (fun q : (Fin 4 → ℤ × ℤ) × ((Fin 4 → Fin 3) × Fin 4 × Fin 3) =>
        transIsom (vecOf q.1) * liftRep q.2.1 q.2.2.1 q.2.2.2) ''
        ({c : Fin 4 → ℤ × ℤ | ∀ j, (c j).1 ∈ B ∧ (c j).2 ∈ B} ×ˢ Set.univ)
    have hCfin : {c : Fin 4 → ℤ × ℤ | ∀ j, (c j).1 ∈ B ∧ (c j).2 ∈ B}.Finite := by
      have h1 : (Set.pi Set.univ (fun _ : Fin 4 => B ×ˢ B)).Finite :=
        Set.Finite.pi (fun _ => hBfin.prod hBfin)
      exact h1.subset (fun c hc j _ => hc j)
    have hSfin : S.Finite := (hCfin.prod Set.finite_univ).image _
    have hsub : (Subtype.val '' {γ : nineGridGroup | ‖γ.1 0‖ ≤ R}) ⊆ S := by
      rintro _ ⟨⟨f, hf⟩, hR, rfl⟩
      rcases (mem_nineGridGroup_iff f).mp hf with ⟨v, e, a, b, hv, rfl⟩
      have hv_norm : ‖v‖ ≤ R + C := by
        change ‖(transIsom v * liftRep e a b) 0‖ ≤ R at hR
        have h0 : (transIsom v * liftRep e a b) 0 = liftRep e a b 0 + v := rfl
        have htri : ‖v‖ ≤ ‖liftRep e a b 0 + v‖ + ‖liftRep e a b 0‖ := by
          have := norm_sub_le (liftRep e a b 0 + v) (liftRep e a b 0)
          simpa using this
        rw [← h0] at htri
        have hCe := hC (e, a, b)
        linarith
      rcases hv with ⟨m, hm⟩
      have hcoords : ∀ j : Fin 4, ∃ p0 p1 : ℤ,
          (pairOfEuc8 v j).1 = (p0 : ℝ) / 2 ∧
          (pairOfEuc8 v j).2 = (p1 : ℝ) * (Real.sqrt 3 / 6) ∧
          p0 ∈ B ∧ p1 ∈ B := by
        intro j
        rcases hm j with ⟨aj, bj, h1, h2⟩
        have h0v : (pairOfEuc8 v j).1 = ((2 * aj - bj + m : ℤ) : ℝ) / 2 := by
          simp only [nineGridW] at h1; push_cast; linarith
        have h1v : (pairOfEuc8 v j).2 = ((3 * bj + m : ℤ) : ℝ) * (Real.sqrt 3 / 6) := by
          simp only [nineGridW] at h2; push_cast; linarith
        have hle0 : |(pairOfEuc8 v j).1| ≤ R + C := by
          rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le v (fin24 (0, j))).trans hv_norm
        have hle1 : |(pairOfEuc8 v j).2| ≤ R + C := by
          rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le v (fin24 (1, j))).trans hv_norm
        have hsqrt3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by
          nlinarith [sq_sqrt3, Real.sqrt_nonneg 3]
        have hfl := Int.lt_floor_add_one (4 * (R + C) + 4)
        have hRC : 0 ≤ R + C := (norm_nonneg v).trans hv_norm
        have hM_ge : 4 * (R + C) + 4 < (M : ℝ) := by
          simp only [M]; push_cast; linarith
        refine ⟨2 * aj - bj + m, 3 * bj + m, h0v, h1v, ?_, ?_⟩
        · rw [h0v, abs_le] at hle0
          have hub : ((2 * aj - bj + m : ℤ) : ℝ) ≤ (M : ℝ) := by linarith
          have hlb : ((-M : ℤ) : ℝ) ≤ ((2 * aj - bj + m : ℤ) : ℝ) := by
            rw [Int.cast_neg]; linarith
          exact ⟨by exact_mod_cast hlb, by exact_mod_cast hub⟩
        · rw [h1v, abs_le] at hle1
          have hub : ((3 * bj + m : ℤ) : ℝ) ≤ (M : ℝ) := by nlinarith
          have hlb : ((-M : ℤ) : ℝ) ≤ ((3 * bj + m : ℤ) : ℝ) := by
            rw [Int.cast_neg]; nlinarith
          exact ⟨by exact_mod_cast hlb, by exact_mod_cast hub⟩
      choose p0 p1 hp0 hp1 hp0B hp1B using hcoords
      refine ⟨(fun j => (p0 j, p1 j), (e, a, b)), ⟨fun j => ⟨hp0B j, hp1B j⟩, trivial⟩, ?_⟩
      change transIsom (vecOf fun j => (p0 j, p1 j)) * liftRep e a b = transIsom v * liftRep e a b
      refine congrArg (fun u => transIsom u * liftRep e a b) ?_
      apply pairOfEuc8_ext
      intro j
      have hs0 : fin24.symm (fin24 (0, j)) = (0, j) := fin24.symm_apply_apply (0, j)
      have hs1 : fin24.symm (fin24 (1, j)) = (1, j) := fin24.symm_apply_apply (1, j)
      ext
      · change (if (fin24.symm (fin24 (0, j))).1 = 0 then _ else _) = _
        rw [hs0]; simp [hp0 j]
      · change (if (fin24.symm (fin24 (1, j))).1 = 0 then _ else _) = _
        rw [hs1]; simp [hp1 j]
    exact (hSfin.subset hsub).of_finite_image Subtype.val_injective.injOn
  · -- Full-rank lattice
    rw [eq_top_iff]
    intro v _
    have hlat : ∀ j : Fin 4,
        EuclideanSpace.single (fin24 (0, j)) (1 : ℝ) ∈ Submodule.span ℝ (transLattice nineGridGroup : Set (Euc 8)) ∧
        EuclideanSpace.single (fin24 (1, j)) (1 : ℝ) ∈ Submodule.span ℝ (transLattice nineGridGroup : Set (Euc 8)) := by
      intro j
      have he0 : EuclideanSpace.single (fin24 (0, j)) (1 : ℝ) ∈ transLattice nineGridGroup := by
        rw [show (EuclideanSpace.single (fin24 (0, j)) (1 : ℝ) ∈ transLattice nineGridGroup) ↔
            EuclideanSpace.single (fin24 (0, j)) (1 : ℝ) ∈ (transLattice nineGridGroup : Set (Euc 8)) from Iff.rfl,
          nineGrid_transLattice_eq]
        apply nineGridLattice_of_eisenstein
        intro k
        by_cases hkj : k = j
        · subst hkj
          have h1 : pairOfEuc8 (EuclideanSpace.single (fin24 (0, k)) (1 : ℝ)) k = (1, 0) := by
            ext
            · simp [pairOfEuc8]
            · simp [pairOfEuc8, fin24.injective.ne (by simp : ((1 : Fin 2), k) ≠ (0, k))]
          rw [h1]; simpa using eisensteinO3_of_int 1
        · have h0 : pairOfEuc8 (EuclideanSpace.single (fin24 (0, j)) (1 : ℝ)) k = (0, 0) := by
            ext
            · simp [pairOfEuc8, fin24.injective.ne (by simp [hkj] : ((0 : Fin 2), k) ≠ (0, j))]
            · simp [pairOfEuc8, fin24.injective.ne (by simp : ((1 : Fin 2), k) ≠ (0, j))]
          rw [h0]; exact eisensteinO3_zero
      let wj : Euc 8 := (-(1 / 2 : ℝ)) • EuclideanSpace.single (fin24 (0, j)) (1 : ℝ) +
          (Real.sqrt 3 / 2) • EuclideanSpace.single (fin24 (1, j)) (1 : ℝ)
      have hwj : wj ∈ transLattice nineGridGroup := by
        rw [show (wj ∈ transLattice nineGridGroup) ↔
            wj ∈ (transLattice nineGridGroup : Set (Euc 8)) from Iff.rfl,
          nineGrid_transLattice_eq]
        apply nineGridLattice_of_eisenstein
        intro k
        by_cases hkj : k = j
        · subst hkj
          have h1 : pairOfEuc8 wj k = (-(1 / 2 : ℝ), Real.sqrt 3 / 2) := by
            ext
            · simp [wj, pairOfEuc8, fin24.injective.ne (by simp : ((0 : Fin 2), k) ≠ (1, k))]
            · simp [wj, pairOfEuc8, fin24.injective.ne (by simp : ((1 : Fin 2), k) ≠ (0, k))]
          rw [h1]; exact ⟨0, 1, by norm_num, by ring⟩
        · have h0 : pairOfEuc8 wj k = (0, 0) := by
            ext
            · simp [wj, pairOfEuc8, fin24.injective.ne (by simp [hkj] : ((0 : Fin 2), k) ≠ (0, j)),
                fin24.injective.ne (by simp : ((0 : Fin 2), k) ≠ (1, j))]
            · simp [wj, pairOfEuc8, fin24.injective.ne (by simp : ((1 : Fin 2), k) ≠ (0, j)),
                fin24.injective.ne (by simp [hkj] : ((1 : Fin 2), k) ≠ (1, j))]
          rw [h0]; exact eisensteinO3_zero
      have h0_span : EuclideanSpace.single (fin24 (0, j)) (1 : ℝ) ∈
          Submodule.span ℝ (transLattice nineGridGroup : Set (Euc 8)) := Submodule.subset_span he0
      have hw_span : wj ∈ Submodule.span ℝ (transLattice nineGridGroup : Set (Euc 8)) :=
        Submodule.subset_span hwj
      refine ⟨h0_span, ?_⟩
      have hsqrt_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have he1_eq : EuclideanSpace.single (fin24 (1, j)) (1 : ℝ) =
          (2 / Real.sqrt 3) • (wj + (1 / 2 : ℝ) • EuclideanSpace.single (fin24 (0, j)) (1 : ℝ)) := by
        ext idx
        simp only [wj, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        field_simp [hsqrt_ne]
        ring
      rw [he1_eq]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ hw_span (Submodule.smul_mem _ _ h0_span))
    have hv_eq : v = ∑ idx : Fin 8, v idx • EuclideanSpace.single idx (1 : ℝ) := by
      have hsum : ∀ (s : Finset (Fin 8)) (f : Fin 8 → Euc 8) (i : Fin 8),
          (∑ b ∈ s, f b) i = ∑ b ∈ s, f b i := by
        intro s f i
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp
      ext idx
      rw [hsum, Finset.sum_eq_single idx]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ idx) h
    rw [hv_eq]
    refine Submodule.sum_mem _ (fun idx _ => Submodule.smul_mem _ _ ?_)
    have hidx : fin24 (fin24.symm idx) = idx := fin24.apply_symm_apply idx
    rcases hp : fin24.symm idx with ⟨a, j⟩
    fin_cases a
    · have hbi : fin24 (0, j) = idx := by simpa [hp] using hidx
      rw [← hbi]; exact (hlat j).1
    · have hbi : fin24 (1, j) = idx := by simpa [hp] using hidx
      rw [← hbi]; exact (hlat j).2
  · -- Finite point group
    have hfin : Finite (pointGroup nineGridGroup) :=
      Nat.finite_of_card_ne_zero (by rw [nineGrid_pointGroup_card]; norm_num)
    exact Set.toFinite _

/-! ### 4. Bijective preservation of `lambda2Grid4` -/

private lemma lambda2Single_add {p q : ℝ × ℝ} (hp : p ∈ lambda2Single) (hq : q ∈ lambda2Single) :
    (p.1 + q.1, p.2 + q.2) ∈ lambda2Single := by
  show cMul varpiSq (p.1 + q.1, p.2 + q.2) ∈ eisensteinO3
  rw [cMul_add]
  exact eisensteinO3_add hp hq

private lemma lambda2Single_neg {p : ℝ × ℝ} (hp : p ∈ lambda2Single) :
    (-p.1, -p.2) ∈ lambda2Single := by
  show cMul varpiSq (-p.1, -p.2) ∈ eisensteinO3
  have h := eisensteinO3_neg hp
  convert h using 1
  ext <;> (simp only [cMul]; ring)

private lemma lambda2Single_cMul_omega3 {p : ℝ × ℝ} (hp : p ∈ lambda2Single) :
    cMul omega3 p ∈ lambda2Single := by
  show cMul varpiSq (cMul omega3 p) ∈ eisensteinO3
  rw [← cMul_assoc, cMul_comm varpiSq omega3, cMul_assoc]
  exact eisensteinO3_cMul_omega3 hp

private lemma lambda2Single_of_eisenstein {p : ℝ × ℝ} (hp : p ∈ eisensteinO3) :
    p ∈ lambda2Single :=
  eisensteinO3_cMul_varpiSq hp

private lemma lambda2Single_w : nineGridW ∈ lambda2Single := by
  show cMul varpiSq nineGridW ∈ eisensteinO3
  rw [cMul_varpiSq_w]
  exact eisensteinO3_varpi

private lemma lambda2Single_u : nineGridU ∈ lambda2Single := by
  show cMul varpiSq nineGridU ∈ eisensteinO3
  rw [cMul_varpiSq_u]
  simpa using eisensteinO3_of_int 1

private lemma lambda2Single_int_mul {p : ℝ × ℝ} (k : ℤ) (hp : p ∈ lambda2Single) :
    ((k : ℝ) * p.1, (k : ℝ) * p.2) ∈ lambda2Single := by
  show cMul varpiSq ((k : ℝ) * p.1, (k : ℝ) * p.2) ∈ eisensteinO3
  have h := eisensteinO3_int_mul k hp
  convert h using 1
  ext <;> (simp only [cMul]; ring)

private lemma nineGrid_preserves_lambda2Grid4 (g : EucIsom 8) (hg : g ∈ nineGridGroup) :
    Set.BijOn g lambda2Grid4 lambda2Grid4 := by
  let Pres : Subgroup (EucIsom 8) :=
    { carrier := {h | ∀ x : Euc 8, x ∈ lambda2Grid4 ↔ h x ∈ lambda2Grid4}
      one_mem' := fun _ => Iff.rfl
      mul_mem' := fun {h1 h2} H1 H2 x => (H2 x).trans (H1 (h2 x))
      inv_mem' := fun {h} H x => by simpa using (H (h⁻¹ x)).symm }
  have hle : nineGridGroup ≤ Pres := by
    rw [nineGridGroup, Subgroup.closure_le]
    rintro h (((⟨i, rfl⟩ | ⟨a, rfl⟩) | rfl) | ⟨v, hv, rfl⟩)
    · intro x
      constructor
      · intro hx j
        rw [pairOfEuc8_nineGridR]
        by_cases hji : j = i
        · simp only [hji, ↓reduceIte]; exact lambda2Single_cMul_omega3 (hx i)
        · simp only [hji, ↓reduceIte]
          exact lambda2Single_add (hx j) (by
            simpa using lambda2Single_int_mul (f4Log (f4Add j i) : ℤ) lambda2Single_w)
      · intro hx j
        have hj := hx j
        rw [pairOfEuc8_nineGridR] at hj
        by_cases hji : j = i
        · simp only [hji, ↓reduceIte] at hj
          have h2 := lambda2Single_cMul_omega3 (lambda2Single_cMul_omega3 hj)
          rw [cMul_omega3_cube] at h2
          rwa [hji]
        · simp only [hji, ↓reduceIte] at hj
          have hsub := lambda2Single_add hj
            (lambda2Single_neg (by simpa using lambda2Single_int_mul (f4Log (f4Add j i) : ℤ) lambda2Single_w))
          convert hsub using 1
          ext <;> ring
    · intro x
      constructor
      · intro hx j; rw [pairOfEuc8_nineGridTau]; exact hx _
      · intro hx j
        have := hx (f4Add j a)
        rw [pairOfEuc8_nineGridTau] at this
        have haa : f4Add (f4Add j a) a = j := by fin_cases j <;> fin_cases a <;> rfl
        rw [haa] at this; exact this
    · intro x
      constructor
      · intro hx j
        rw [pairOfEuc8_nineGridSigma]
        have := lambda2Single_add (hx (f4MulTheta.symm j)) (lambda2Single_neg lambda2Single_u)
        convert this using 1
      · intro hx j
        have := hx (f4MulTheta j)
        rw [pairOfEuc8_nineGridSigma, Equiv.symm_apply_apply] at this
        have hadd := lambda2Single_add this lambda2Single_u
        convert hadd using 1
        ext <;> ring
    · intro x
      have hvL2 : ∀ j : Fin 4, pairOfEuc8 v j ∈ lambda2Single := by
        rcases hv with ⟨m, hm⟩
        intro j
        have h1 := lambda2Single_of_eisenstein (hm j)
        have h2 := lambda2Single_int_mul m lambda2Single_w
        have h3 := lambda2Single_add h1 h2
        convert h3 using 1
        ext <;> ring
      constructor
      · intro hx j
        change pairOfEuc8 (x + v) j ∈ lambda2Single
        rw [pairOfEuc8_add]
        exact lambda2Single_add (hx j) (hvL2 j)
      · intro hx j
        have hj := hx j
        change pairOfEuc8 (x + v) j ∈ lambda2Single at hj
        rw [pairOfEuc8_add] at hj
        have hsub := lambda2Single_add hj (lambda2Single_neg (hvL2 j))
        convert hsub using 1
        ext <;> ring
  have hpres := hle hg
  refine ⟨fun x hx => (hpres x).mp hx, g.injective.injOn, ?_⟩
  intro y hy
  refine ⟨g⁻¹ y, (hpres (g⁻¹ y)).mpr (by simpa using hy), by simp⟩

/-! ### 5. Witness `γ₀ = R_0 * R_1 * σ̃` and unique fixed point outside `Λ_2^4` -/

private noncomputable def gamma0 : EucIsom 8 :=
  nineGridR 0 * nineGridR 1 * nineGridSigma

private lemma gamma0_mem : gamma0 ∈ nineGridGroup := by
  have hR0 : nineGridR 0 ∈ nineGridGroup := Subgroup.subset_closure (Or.inl (Or.inl (Or.inl ⟨0, rfl⟩)))
  have hR1 : nineGridR 1 ∈ nineGridGroup := Subgroup.subset_closure (Or.inl (Or.inl (Or.inl ⟨1, rfl⟩)))
  have hS : nineGridSigma ∈ nineGridGroup := Subgroup.subset_closure (Or.inl (Or.inr rfl))
  exact nineGridGroup.mul_mem (nineGridGroup.mul_mem hR0 hR1) hS

private lemma pairOfEuc8_gamma0 (x : Euc 8) :
    pairOfEuc8 (gamma0 x) 0 =
      cMul omega3 ((pairOfEuc8 x 0).1 - nineGridU.1, (pairOfEuc8 x 0).2 - nineGridU.2) ∧
    pairOfEuc8 (gamma0 x) 1 =
      cMul omega3 ((pairOfEuc8 x 3).1 - nineGridU.1, (pairOfEuc8 x 3).2 - nineGridU.2) ∧
    pairOfEuc8 (gamma0 x) 2 =
      ((pairOfEuc8 x 1).1 - nineGridU.1 + 3 * nineGridW.1,
       (pairOfEuc8 x 1).2 - nineGridU.2 + 3 * nineGridW.2) ∧
    pairOfEuc8 (gamma0 x) 3 =
      ((pairOfEuc8 x 2).1 - nineGridU.1 + 3 * nineGridW.1,
       (pairOfEuc8 x 2).2 - nineGridU.2 + 3 * nineGridW.2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change pairOfEuc8 (nineGridR 0 (nineGridR 1 (nineGridSigma x))) 0 = _
    rw [pairOfEuc8_nineGridR, pairOfEuc8_nineGridR, pairOfEuc8_nineGridSigma]
    simp [f4Add, f4Log, f4MulTheta]
  · change pairOfEuc8 (nineGridR 0 (nineGridR 1 (nineGridSigma x))) 1 = _
    rw [pairOfEuc8_nineGridR, pairOfEuc8_nineGridR, pairOfEuc8_nineGridSigma]
    simp [f4Add, f4Log, f4MulTheta]
  · change pairOfEuc8 (nineGridR 0 (nineGridR 1 (nineGridSigma x))) 2 = _
    rw [pairOfEuc8_nineGridR, pairOfEuc8_nineGridR, pairOfEuc8_nineGridSigma]
    simp only [f4Add, f4Log, f4MulTheta, Fin.reduceEq, ↓reduceIte, Equiv.coe_fn_symm_mk]
    ext <;> (norm_num; ring)
  · change pairOfEuc8 (nineGridR 0 (nineGridR 1 (nineGridSigma x))) 3 = _
    rw [pairOfEuc8_nineGridR, pairOfEuc8_nineGridR, pairOfEuc8_nineGridSigma]
    simp only [f4Add, f4Log, f4MulTheta, Fin.reduceEq, ↓reduceIte, Equiv.coe_fn_symm_mk]
    ext <;> (norm_num; ring)

private noncomputable def xStarPair (j : Fin 4) : ℝ × ℝ :=
  match j.1 with
  | 0 => (1 / 6, Real.sqrt 3 / 18)
  | 1 => cMul nineGridW (cMul omega3 (-3 * nineGridU.1 + 6 * nineGridW.1,
           -3 * nineGridU.2 + 6 * nineGridW.2))
  | 2 =>
      let p1 := cMul nineGridW (cMul omega3 (-3 * nineGridU.1 + 6 * nineGridW.1,
                  -3 * nineGridU.2 + 6 * nineGridW.2))
      (p1.1 - nineGridU.1 + 3 * nineGridW.1, p1.2 - nineGridU.2 + 3 * nineGridW.2)
  | _ =>
      let p1 := cMul nineGridW (cMul omega3 (-3 * nineGridU.1 + 6 * nineGridW.1,
                  -3 * nineGridU.2 + 6 * nineGridW.2))
      (p1.1 - 2 * nineGridU.1 + 6 * nineGridW.1, p1.2 - 2 * nineGridU.2 + 6 * nineGridW.2)

private lemma xStarPair_0 : xStarPair 0 = (1 / 6, Real.sqrt 3 / 18) := rfl
private lemma xStarPair_1 : xStarPair 1 = cMul nineGridW (cMul omega3 (-3 * nineGridU.1 + 6 * nineGridW.1,
    -3 * nineGridU.2 + 6 * nineGridW.2)) := rfl
private lemma xStarPair_2 : xStarPair 2 = ((xStarPair 1).1 - nineGridU.1 + 3 * nineGridW.1,
    (xStarPair 1).2 - nineGridU.2 + 3 * nineGridW.2) := rfl
private lemma xStarPair_3 : xStarPair 3 = ((xStarPair 1).1 - 2 * nineGridU.1 + 6 * nineGridW.1,
    (xStarPair 1).2 - 2 * nineGridU.2 + 6 * nineGridW.2) := rfl

private noncomputable def xStar : Euc 8 :=
  WithLp.toLp 2 (fun idx =>
    let p := fin24.symm idx
    if p.1 = 0 then (xStarPair p.2).1 else (xStarPair p.2).2)

private lemma pairOfEuc8_xStar (j : Fin 4) : pairOfEuc8 xStar j = xStarPair j := by
  have hs0 : fin24.symm (fin24 (0, j)) = (0, j) := fin24.symm_apply_apply (0, j)
  have hs1 : fin24.symm (fin24 (1, j)) = (1, j) := fin24.symm_apply_apply (1, j)
  ext
  · change (if (fin24.symm (fin24 (0, j))).1 = 0 then _ else _) = _
    rw [hs0]; simp
  · change (if (fin24.symm (fin24 (1, j))).1 = 0 then _ else _) = _
    rw [hs1]; simp

private lemma one_sub_omega3_eq_varpi (z : ℝ × ℝ) :
    (z.1 - (cMul omega3 z).1, z.2 - (cMul omega3 z).2) = cMul varpi z := by
  ext <;> (simp only [cMul, omega3, varpi]; ring)

private lemma gamma0_fix_iff (x : Euc 8) : gamma0 x = x ↔ x = xStar := by
  constructor
  · intro hfix
    have h := pairOfEuc8_gamma0 x
    have h0 : pairOfEuc8 x 0 =
        cMul omega3 ((pairOfEuc8 x 0).1 - nineGridU.1, (pairOfEuc8 x 0).2 - nineGridU.2) := by
      rw [← h.1, hfix]
    have h1 : pairOfEuc8 x 1 =
        cMul omega3 ((pairOfEuc8 x 3).1 - nineGridU.1, (pairOfEuc8 x 3).2 - nineGridU.2) := by
      rw [← h.2.1, hfix]
    have h2 : pairOfEuc8 x 2 =
        ((pairOfEuc8 x 1).1 - nineGridU.1 + 3 * nineGridW.1,
         (pairOfEuc8 x 1).2 - nineGridU.2 + 3 * nineGridW.2) := by
      rw [← h.2.2.1, hfix]
    have h3eq : pairOfEuc8 x 3 =
        ((pairOfEuc8 x 2).1 - nineGridU.1 + 3 * nineGridW.1,
         (pairOfEuc8 x 2).2 - nineGridU.2 + 3 * nineGridW.2) := by
      rw [← h.2.2.2, hfix]
    have hx0 : pairOfEuc8 x 0 = xStarPair 0 := by
      have h0sub : ((pairOfEuc8 x 0).1 - nineGridU.1, (pairOfEuc8 x 0).2 - nineGridU.2) =
          ((pairOfEuc8 x 0).1 + (-nineGridU.1), (pairOfEuc8 x 0).2 + (-nineGridU.2)) := by
        ext <;> ring
      rw [h0sub, cMul_add] at h0
      have hvarpi : cMul varpi (pairOfEuc8 x 0) = cMul omega3 (-nineGridU.1, -nineGridU.2) := by
        rw [← one_sub_omega3_eq_varpi]
        have ha := congrArg Prod.fst h0
        have hb := congrArg Prod.snd h0
        ext <;> dsimp only at ha hb ⊢ <;> linarith
      have hx0_eq : pairOfEuc8 x 0 = cMul nineGridW (cMul omega3 (-nineGridU.1, -nineGridU.2)) := by
        calc pairOfEuc8 x 0 = cMul (1, 0) (pairOfEuc8 x 0) := (cMul_one_left _).symm
          _ = cMul (cMul nineGridW varpi) (pairOfEuc8 x 0) := by rw [cMul_comm nineGridW varpi, cMul_varpi_w]
          _ = cMul nineGridW (cMul varpi (pairOfEuc8 x 0)) := cMul_assoc _ _ _
          _ = _ := by rw [hvarpi]
      rw [hx0_eq, xStarPair_0]
      ext
      · simp only [cMul, omega3, nineGridW, nineGridU]; ring_nf; rw [sq_sqrt3]; ring
      · simp only [cMul, omega3, nineGridW, nineGridU]; ring_nf; rw [cube_sqrt3]; ring
    have hx1 : pairOfEuc8 x 1 = xStarPair 1 := by
      have h3sub : ((pairOfEuc8 x 3).1 - nineGridU.1, (pairOfEuc8 x 3).2 - nineGridU.2) =
          ((pairOfEuc8 x 1).1 + (-3 * nineGridU.1 + 6 * nineGridW.1),
           (pairOfEuc8 x 1).2 + (-3 * nineGridU.2 + 6 * nineGridW.2)) := by
        rw [h3eq, h2]; ext <;> ring
      rw [h3sub, cMul_add] at h1
      have hvarpi : cMul varpi (pairOfEuc8 x 1) =
          cMul omega3 (-3 * nineGridU.1 + 6 * nineGridW.1, -3 * nineGridU.2 + 6 * nineGridW.2) := by
        rw [← one_sub_omega3_eq_varpi]
        have ha := congrArg Prod.fst h1
        have hb := congrArg Prod.snd h1
        ext <;> dsimp only at ha hb ⊢ <;> linarith
      calc pairOfEuc8 x 1 = cMul (1, 0) (pairOfEuc8 x 1) := (cMul_one_left _).symm
        _ = cMul (cMul nineGridW varpi) (pairOfEuc8 x 1) := by rw [cMul_comm nineGridW varpi, cMul_varpi_w]
        _ = cMul nineGridW (cMul varpi (pairOfEuc8 x 1)) := cMul_assoc _ _ _
        _ = xStarPair 1 := by rw [hvarpi]; rfl
    apply pairOfEuc8_ext
    intro j
    rw [pairOfEuc8_xStar]
    fin_cases j
    · exact hx0
    · exact hx1
    · change pairOfEuc8 x 2 = xStarPair 2; rw [h2, hx1, xStarPair_2]
    · change pairOfEuc8 x 3 = xStarPair 3; rw [h3eq, h2, hx1, xStarPair_3]; ext <;> ring
  · rintro rfl
    apply pairOfEuc8_ext
    intro j
    have h := pairOfEuc8_gamma0 xStar
    rw [pairOfEuc8_xStar]
    fin_cases j
    · change pairOfEuc8 (gamma0 xStar) 0 = xStarPair 0
      rw [h.1, pairOfEuc8_xStar, xStarPair_0]
      ext
      · simp only [cMul, omega3, nineGridU]; ring_nf; rw [sq_sqrt3]; ring
      · simp only [cMul, omega3, nineGridU]; ring
    · change pairOfEuc8 (gamma0 xStar) 1 = xStarPair 1
      rw [h.2.1, pairOfEuc8_xStar]
      set rhs : ℝ × ℝ := (-3 * nineGridU.1 + 6 * nineGridW.1, -3 * nineGridU.2 + 6 * nineGridW.2)
      set p1 : ℝ × ℝ := xStarPair 1
      have hp1_eq : cMul varpi p1 = cMul omega3 rhs := by
        change cMul varpi (cMul nineGridW (cMul omega3 rhs)) = _
        rw [← cMul_assoc, cMul_varpi_w, cMul_one_left]
      have hsub : ((xStarPair 3).1 - nineGridU.1, (xStarPair 3).2 - nineGridU.2) =
          (p1.1 + rhs.1, p1.2 + rhs.2) := by
        rw [xStarPair_3]; ext <;> (dsimp only [p1, rhs]; ring)
      rw [hsub, cMul_add]
      have hv := one_sub_omega3_eq_varpi p1
      rw [hp1_eq] at hv
      have ha := congrArg Prod.fst hv
      have hb := congrArg Prod.snd hv
      change _ = p1
      ext <;> (dsimp only at ha hb ⊢; linarith)
    · change pairOfEuc8 (gamma0 xStar) 2 = xStarPair 2
      rw [h.2.2.1, pairOfEuc8_xStar, xStarPair_2]
    · change pairOfEuc8 (gamma0 xStar) 3 = xStarPair 3
      rw [h.2.2.2, pairOfEuc8_xStar, xStarPair_2, xStarPair_3]; ext <;> ring

private lemma xStar_not_mem_lambda2Grid4 : xStar ∉ lambda2Grid4 := by
  intro hmem
  have h0 : pairOfEuc8 xStar 0 ∈ lambda2Single := hmem 0
  rw [pairOfEuc8_xStar, xStarPair_0] at h0
  rcases h0 with ⟨a, b, _, hb⟩
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  simp only [cMul, varpiSq] at hb
  have hb' : (3 * b : ℤ) = -1 := by
    have hr : ((3 * b : ℤ) : ℝ) * Real.sqrt 3 = (-1 : ℝ) * Real.sqrt 3 := by
      push_cast; linarith
    have hr' : ((3 * b : ℤ) : ℝ) = (-1 : ℤ) := mul_right_cancel₀ (ne_of_gt hsqrt_pos) (by simpa using hr)
    exact_mod_cast hr'
  omega

theorem prop_3_4_nine_grid_disproof_proved :
    IsCocompactCryst nineGridGroup ∧
    (transLattice nineGridGroup : Set (Euc 8)) = nineGridLattice ∧
    Nat.card (pointGroup nineGridGroup) = 972 ∧
    (∀ g ∈ nineGridGroup, Set.BijOn g lambda2Grid4 lambda2Grid4) ∧
    ∃ (F : Subgroup nineGridGroup),
      IsMaximalFinite nineGridGroup F ∧
      ∃ x : Euc 8, fixSet F = {x} ∧ ∀ γ : nineGridGroup, γ.1 x ∉ lambda2Grid4 := by
  refine ⟨nineGrid_isCocompactCryst, nineGrid_transLattice_eq, nineGrid_pointGroup_card,
    nineGrid_preserves_lambda2Grid4, ?_⟩
  let F : Subgroup nineGridGroup := pointStab nineGridGroup xStar
  have hFfix : fixSet F = {xStar} := by
    ext y
    constructor
    · intro hy
      have hg0 : (⟨gamma0, gamma0_mem⟩ : nineGridGroup) ∈ F := (gamma0_fix_iff xStar).mpr rfl
      exact (gamma0_fix_iff y).mp (hy ⟨gamma0, gamma0_mem⟩ hg0)
    · rintro rfl g hg
      exact hg
  have hFmax : IsMaximalFinite nineGridGroup F := by
    refine ⟨pointStab_finite nineGrid_isCocompactCryst.1 xStar, ?_⟩
    intro H hHfin hle
    rcases cartan_fixed_point H hHfin with ⟨p, hp⟩
    have hpF : p ∈ fixSet F := fun g hg => hp g (hle hg)
    rw [hFfix] at hpF
    subst hpF
    exact le_antisymm (fun g hg => hp g hg) hle
  refine ⟨F, hFmax, xStar, hFfix, fun γ hmem => ?_⟩
  have hinv := nineGrid_preserves_lambda2Grid4 γ.1⁻¹ (nineGridGroup.inv_mem γ.2)
  have hx : xStar ∈ lambda2Grid4 := by
    have := hinv.1 hmem
    simpa using this
  exact xStar_not_mem_lambda2Grid4 hx

end LebedevaOrbifolds.Proofs
