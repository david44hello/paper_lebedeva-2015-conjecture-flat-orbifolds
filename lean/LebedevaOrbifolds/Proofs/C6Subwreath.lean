module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Constructions
public import LebedevaOrbifolds.Proofs.Basics
public import LebedevaOrbifolds.Proofs.LaneBHelpers
public import LebedevaOrbifolds.Proofs.C6SubwreathCore

@[expose] public section

/-!
# Theorem 3.3: Unconditional `127^k` Bound for Split `8k`-Dimensional `C_6` Subwreaths

This module completes `thm_3_3_c6_subwreath_127k_proved` on top of `Proofs/C6SubwreathCore.lean`.
-/

namespace LebedevaOrbifolds.Proofs.C6Single

open LebedevaOrbifolds LebedevaOrbifolds.Proofs.C6Core

/-! ### 1. Ternary (`(ζ_6^2 - 1) x ∈ L_1`) and Exceptional `Q`-Plane Classification -/

lemma c6BlockLatticeL1_zeta6_pow (m : ℕ) {u : Euc 8} (hu : u ∈ c6BlockLatticeL1) :
    (c6ScalarZeta6 ^ m) u ∈ c6BlockLatticeL1 := by
  induction m with
  | zero => simpa using hu
  | succ m ih => rw [pow_succ']; exact c6BlockLatticeL1_zeta6 ih

lemma zeta6_sq_sub_one_mul_inv (x : Euc 8) :
    (c6ScalarZeta6 ^ 4) ((c6ScalarZeta6 ^ 2) x - x) - ((c6ScalarZeta6 ^ 2) x - x) = (3 : ℝ) • x := by
  apply c6_pair_ext; intro j
  have h1 : pairOfEuc8 ((c6ScalarZeta6 ^ 4) ((c6ScalarZeta6 ^ 2) x - x) - ((c6ScalarZeta6 ^ 2) x - x)) j =
      ((pairOfEuc8 ((c6ScalarZeta6 ^ 4) ((c6ScalarZeta6 ^ 2) x - x)) j).1 -
        (pairOfEuc8 ((c6ScalarZeta6 ^ 2) x - x) j).1,
       (pairOfEuc8 ((c6ScalarZeta6 ^ 4) ((c6ScalarZeta6 ^ 2) x - x)) j).2 -
        (pairOfEuc8 ((c6ScalarZeta6 ^ 2) x - x) j).2) := rfl
  rw [h1, pairOfEuc8_c6ScalarZeta6_pow]
  have h2 : pairOfEuc8 ((c6ScalarZeta6 ^ 2) x - x) j =
      ((cMul (zeta6Pow 2) (pairOfEuc8 x j)).1 - (pairOfEuc8 x j).1,
       (cMul (zeta6Pow 2) (pairOfEuc8 x j)).2 - (pairOfEuc8 x j).2) := by
    change ((pairOfEuc8 ((c6ScalarZeta6 ^ 2) x) j).1 - (pairOfEuc8 x j).1,
            (pairOfEuc8 ((c6ScalarZeta6 ^ 2) x) j).2 - (pairOfEuc8 x j).2) = _
    rw [pairOfEuc8_c6ScalarZeta6_pow]
  rw [h2]
  ext
  · change _ = 3 * (pairOfEuc8 x j).1
    simp only [cMul, zeta6Pow]; ring_nf; rw [sq_sqrt3_c6]; ring
  · change _ = 3 * (pairOfEuc8 x j).2
    simp only [cMul, zeta6Pow]; ring_nf; rw [sq_sqrt3_c6]; ring

lemma bin_and_tern_imp_mem_L1 {x : Euc 8} (hb : isBinPt x)
    (ht : (c6ScalarZeta6 ^ 2) x - x ∈ c6BlockLatticeL1) : x ∈ c6BlockLatticeL1 := by
  have h3x : (3 : ℝ) • x ∈ c6BlockLatticeL1 := by
    rw [← zeta6_sq_sub_one_mul_inv x]
    exact c6BlockLatticeL1_sub (c6BlockLatticeL1_zeta6_pow 4 ht) ht
  have hx_eq : x = (3 : ℝ) • x - (2 : ℝ) • x := by module
  rw [hx_eq]
  exact c6BlockLatticeL1_sub h3x hb

lemma eisen_div_zeta6SqSub1 {a b : ℤ} (hmod : (a : ZMod 3) + 2 * (b : ZMod 3) = 0) :
    ∃ c d : ℤ,
      ((cMul (zeta6Pow 2) (eisenPair c d)).1 - (eisenPair c d).1,
       (cMul (zeta6Pow 2) (eisenPair c d)).2 - (eisenPair c d).2) = eisenPair a b := by
  have hdvd : (3 : ℤ) ∣ (a - b) := by
    have h1 : ((a - b : ℤ) : ZMod 3) = 0 := by
      push_cast
      have h3 : (3 : ZMod 3) = 0 := by decide
      linear_combination hmod - h3 * (b : ZMod 3)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 3).mp h1
  rcases hdvd with ⟨t, ht⟩
  refine ⟨-t, -t - b, ?_⟩
  have ha : a = b + 3 * t := by omega
  ext
  · simp only [cMul, zeta6Pow, eisenPair, ha]; push_cast; ring_nf; rw [sq_sqrt3_c6]; ring
  · simp only [cMul, zeta6Pow, eisenPair, ha]; push_cast; ring

noncomputable def ternVecOf {x : Euc 8} (hx : (c6ScalarZeta6 ^ 2) x - x ∈ c6BlockLatticeL1) :
    Fin 4 → ZMod 3 :=
  fun j =>
    let a := Classical.choose (hx.1 j)
    let b := Classical.choose (Classical.choose_spec (hx.1 j))
    (a : ZMod 3) + 2 * (b : ZMod 3)

lemma ternVecOf_eq_of_coords {x : Euc 8} (hx : (c6ScalarZeta6 ^ 2) x - x ∈ c6BlockLatticeL1)
    (j : Fin 4) {a b : ℤ} (hj : pairOfEuc8 ((c6ScalarZeta6 ^ 2) x - x) j = eisenPair a b) :
    ternVecOf hx j = (a : ZMod 3) + 2 * (b : ZMod 3) := by
  have hs := Classical.choose_spec (Classical.choose_spec (hx.1 j))
  rcases eisenPair_unique (Prod.ext hs.1.symm hs.2.symm |>.trans hj) with ⟨ha, hb⟩
  dsimp only [ternVecOf]
  exact congrArg₂ (fun u v : ℤ => (u : ZMod 3) + 2 * (v : ZMod 3)) ha hb

lemma ternVecOf_eq_zero_iff {x : Euc 8} (hx : (c6ScalarZeta6 ^ 2) x - x ∈ c6BlockLatticeL1) :
    ternVecOf hx = 0 ↔ x ∈ c6BlockLatticeL1 := by
  constructor
  · intro h0
    have hx_O : ∀ j : Fin 4, pairOfEuc8 x j ∈ eisensteinO := by
      intro j
      rcases hx.1 j with ⟨a, b, ha, hb⟩
      have hmod : (a : ZMod 3) + 2 * (b : ZMod 3) = 0 := by
        rw [← ternVecOf_eq_of_coords hx j (Prod.ext ha hb), h0]; rfl
      rcases eisen_div_zeta6SqSub1 hmod with ⟨c, d, hcd⟩
      have hpair : pairOfEuc8 x j = eisenPair c d := by
        have hdiff : ((cMul (zeta6Pow 2) (pairOfEuc8 x j)).1 - (pairOfEuc8 x j).1,
                      (cMul (zeta6Pow 2) (pairOfEuc8 x j)).2 - (pairOfEuc8 x j).2) =
                     ((cMul (zeta6Pow 2) (eisenPair c d)).1 - (eisenPair c d).1,
                      (cMul (zeta6Pow 2) (eisenPair c d)).2 - (eisenPair c d).2) := by
          rw [hcd]
          have hxj : pairOfEuc8 ((c6ScalarZeta6 ^ 2) x - x) j = eisenPair a b := Prod.ext ha hb
          have hxj' : pairOfEuc8 ((c6ScalarZeta6 ^ 2) x - x) j =
              ((cMul (zeta6Pow 2) (pairOfEuc8 x j)).1 - (pairOfEuc8 x j).1,
               (cMul (zeta6Pow 2) (pairOfEuc8 x j)).2 - (pairOfEuc8 x j).2) := by
            change ((pairOfEuc8 ((c6ScalarZeta6 ^ 2) x) j).1 - (pairOfEuc8 x j).1,
                    (pairOfEuc8 ((c6ScalarZeta6 ^ 2) x) j).2 - (pairOfEuc8 x j).2) = _
            rw [pairOfEuc8_c6ScalarZeta6_pow]
          exact hxj'.symm.trans hxj
        have hf := congrArg Prod.fst hdiff; have hs := congrArg Prod.snd hdiff
        simp only [cMul, zeta6Pow] at hf hs
        have hcomb1 : (-3 / 2 : ℝ) * ((pairOfEuc8 x j).1 - (eisenPair c d).1) -
            (Real.sqrt 3 / 2) * ((pairOfEuc8 x j).2 - (eisenPair c d).2) = 0 := by linarith
        have hcomb2 : (Real.sqrt 3 / 2) * ((pairOfEuc8 x j).1 - (eisenPair c d).1) +
            (-3 / 2 : ℝ) * ((pairOfEuc8 x j).2 - (eisenPair c d).2) = 0 := by linarith
        ext
        · have h3eq : 3 * ((pairOfEuc8 x j).1 - (eisenPair c d).1) = 0 := by
            have := congrArg₂ (fun u v => (-3 / 2 : ℝ) * u + (Real.sqrt 3 / 2) * v) hcomb1 hcomb2
            simp only [mul_zero, add_zero] at this
            have hsimp : (-3 / 2 : ℝ) * ((-3 / 2 : ℝ) * ((pairOfEuc8 x j).1 - (eisenPair c d).1) -
                (Real.sqrt 3 / 2) * ((pairOfEuc8 x j).2 - (eisenPair c d).2)) +
                (Real.sqrt 3 / 2) * ((Real.sqrt 3 / 2) * ((pairOfEuc8 x j).1 - (eisenPair c d).1) +
                (-3 / 2 : ℝ) * ((pairOfEuc8 x j).2 - (eisenPair c d).2)) =
                3 * ((pairOfEuc8 x j).1 - (eisenPair c d).1) := by
              ring_nf; rw [sq_sqrt3_c6]; ring
            linarith
          linarith
        · have h3eq : -3 * ((pairOfEuc8 x j).2 - (eisenPair c d).2) = 0 := by
            have := congrArg₂ (fun u v => (Real.sqrt 3 / 2) * u - (-3 / 2 : ℝ) * v) hcomb1 hcomb2
            simp only [mul_zero, sub_zero] at this
            have hsimp : (Real.sqrt 3 / 2) * ((-3 / 2 : ℝ) * ((pairOfEuc8 x j).1 - (eisenPair c d).1) -
                (Real.sqrt 3 / 2) * ((pairOfEuc8 x j).2 - (eisenPair c d).2)) -
                (-3 / 2 : ℝ) * ((Real.sqrt 3 / 2) * ((pairOfEuc8 x j).1 - (eisenPair c d).1) +
                (-3 / 2 : ℝ) * ((pairOfEuc8 x j).2 - (eisenPair c d).2)) =
                -3 * ((pairOfEuc8 x j).2 - (eisenPair c d).2) := by
              ring_nf; rw [sq_sqrt3_c6]; ring
            linarith
          linarith
      rw [hpair]; exact eisenPair_mem c d
    have h3x : (3 : ℝ) • x ∈ c6BlockLatticeL1 := by
      rw [← zeta6_sq_sub_one_mul_inv x]
      exact c6BlockLatticeL1_sub (c6BlockLatticeL1_zeta6_pow 4 hx) hx
    refine ⟨hx_O, ?_⟩
    rcases hx_O 0 with ⟨a0, b0, h0a, h0b⟩
    rcases hx_O 1 with ⟨a1, b1, h1a, h1b⟩
    rcases hx_O 2 with ⟨a2, b2, h2a, h2b⟩
    have hsum_eq : ((pairOfEuc8 x 0).1 + (pairOfEuc8 x 1).1 + (pairOfEuc8 x 2).1,
                    (pairOfEuc8 x 0).2 + (pairOfEuc8 x 1).2 + (pairOfEuc8 x 2).2) =
                   eisenPair (a0 + a1 + a2) (b0 + b1 + b2) := by
      ext <;> (simp only [eisenPair]; push_cast; linarith)
    have h3sum : eisenPair (3 * (a0 + a1 + a2)) (3 * (b0 + b1 + b2)) ∈ twoEisensteinO := by
      convert h3x.2 using 1
      ext
      · change (3 * (a0 + a1 + a2) : ℤ) + (3 * (b0 + b1 + b2) : ℤ) / 2 =
          3 * (pairOfEuc8 x 0).1 + 3 * (pairOfEuc8 x 1).1 + 3 * (pairOfEuc8 x 2).1
        push_cast; linarith
      · change (3 * (b0 + b1 + b2) : ℤ) * Real.sqrt 3 / 2 =
          3 * (pairOfEuc8 x 0).2 + 3 * (pairOfEuc8 x 1).2 + 3 * (pairOfEuc8 x 2).2
        push_cast; linarith
    rcases (twoEisensteinO_iff _ _).mp h3sum with ⟨ha, hb⟩
    rw [hsum_eq, twoEisensteinO_iff]
    exact ⟨by omega, by omega⟩
  · intro hxL1
    funext j
    rcases hxL1.1 j with ⟨c, d, hc, hd⟩
    have hj : pairOfEuc8 ((c6ScalarZeta6 ^ 2) x - x) j = eisenPair (-2 * c - d) (c - d) := by
      change ((pairOfEuc8 ((c6ScalarZeta6 ^ 2) x) j).1 - (pairOfEuc8 x j).1,
              (pairOfEuc8 ((c6ScalarZeta6 ^ 2) x) j).2 - (pairOfEuc8 x j).2) = _
      rw [pairOfEuc8_c6ScalarZeta6_pow]
      ext
      · simp only [cMul, zeta6Pow, eisenPair, hc, hd]; push_cast; ring_nf; rw [sq_sqrt3_c6]; ring
      · simp only [cMul, zeta6Pow, eisenPair, hc, hd]; push_cast; ring
    rw [ternVecOf_eq_of_coords hx j hj]
    change ((-2 * c - d : ℤ) : ZMod 3) + 2 * ((c - d : ℤ) : ZMod 3) = 0
    push_cast
    have h3 : (3 : ZMod 3) = 0 := by decide
    linear_combination -h3 * (d : ZMod 3)

lemma ternVecOf_sub {x y : Euc 8}
    (hx : (c6ScalarZeta6 ^ 2) x - x ∈ c6BlockLatticeL1)
    (hy : (c6ScalarZeta6 ^ 2) y - y ∈ c6BlockLatticeL1) :
    have hxy : (c6ScalarZeta6 ^ 2) (x - y) - (x - y) ∈ c6BlockLatticeL1 := by
      have : (c6ScalarZeta6 ^ 2) (x - y) - (x - y) =
          ((c6ScalarZeta6 ^ 2) x - x) - ((c6ScalarZeta6 ^ 2) y - y) := by rw [map_sub]; abel
      rw [this]; exact c6BlockLatticeL1_sub hx hy
    ternVecOf hxy = ternVecOf hx - ternVecOf hy := by
  intro hxy
  funext j
  rcases hx.1 j with ⟨a1, b1, ha1, hb1⟩
  rcases hy.1 j with ⟨a2, b2, ha2, hb2⟩
  have h1 := ternVecOf_eq_of_coords hx j (Prod.ext ha1 hb1)
  have h2 := ternVecOf_eq_of_coords hy j (Prod.ext ha2 hb2)
  have h3 : pairOfEuc8 ((c6ScalarZeta6 ^ 2) (x - y) - (x - y)) j = eisenPair (a1 - a2) (b1 - b2) := by
    have : (c6ScalarZeta6 ^ 2) (x - y) - (x - y) =
        ((c6ScalarZeta6 ^ 2) x - x) - ((c6ScalarZeta6 ^ 2) y - y) := by rw [map_sub]; abel
    rw [this]
    ext
    · change (pairOfEuc8 ((c6ScalarZeta6 ^ 2) x - x) j).1 - (pairOfEuc8 ((c6ScalarZeta6 ^ 2) y - y) j).1 = _
      simp only [eisenPair]; push_cast; linarith
    · change (pairOfEuc8 ((c6ScalarZeta6 ^ 2) x - x) j).2 - (pairOfEuc8 ((c6ScalarZeta6 ^ 2) y - y) j).2 = _
      simp only [eisenPair]; push_cast; linarith
  rw [ternVecOf_eq_of_coords hxy j h3, Pi.sub_apply, h1, h2]
  push_cast; ring

lemma ternVecOf_zeta6 {x : Euc 8} (hx : (c6ScalarZeta6 ^ 2) x - x ∈ c6BlockLatticeL1) :
    have hzx : (c6ScalarZeta6 ^ 2) (c6ScalarZeta6 x) - c6ScalarZeta6 x ∈ c6BlockLatticeL1 := by
      have : (c6ScalarZeta6 ^ 2) (c6ScalarZeta6 x) - c6ScalarZeta6 x =
          c6ScalarZeta6 ((c6ScalarZeta6 ^ 2) x - x) := by
        rw [map_sub]; congr 1
      rw [this]; exact c6BlockLatticeL1_zeta6 hx
    ternVecOf hzx = -ternVecOf hx := by
  intro hzx
  funext j
  rcases hx.1 j with ⟨a, b, ha, hb⟩
  have h1 := ternVecOf_eq_of_coords hx j (Prod.ext ha hb)
  have h2 : pairOfEuc8 ((c6ScalarZeta6 ^ 2) (c6ScalarZeta6 x) - c6ScalarZeta6 x) j =
      eisenPair (-b) (a + b) := by
    have : (c6ScalarZeta6 ^ 2) (c6ScalarZeta6 x) - c6ScalarZeta6 x =
        c6ScalarZeta6 ((c6ScalarZeta6 ^ 2) x - x) := by
      rw [map_sub]; congr 1
    rw [this, pairOfEuc8_c6ScalarZeta6, (Prod.ext ha hb : pairOfEuc8 ((c6ScalarZeta6 ^ 2) x - x) j = eisenPair a b),
      cMul_zeta6_eisenPair]
  rw [ternVecOf_eq_of_coords hzx j h2, Pi.neg_apply, h1]
  push_cast
  have h3 : (3 : ZMod 3) = 0 := by decide
  linear_combination h3 * (a : ZMod 3) + h3 * (b : ZMod 3)

lemma ternVecOf_qOrth (q : Q2) {x : Euc 8} (hx : (c6ScalarZeta6 ^ 2) x - x ∈ c6BlockLatticeL1) :
    have hqx : (c6ScalarZeta6 ^ 2) (qOrth q x) - qOrth q x ∈ c6BlockLatticeL1 := by
      have hcomm : (c6ScalarZeta6 ^ 2) * qOrth q = qOrth q * (c6ScalarZeta6 ^ 2) := by
        rw [pow_two, mul_assoc, ← qOrth_comm_zeta6, ← mul_assoc, ← qOrth_comm_zeta6, mul_assoc]
      have : (c6ScalarZeta6 ^ 2) (qOrth q x) - qOrth q x = qOrth q ((c6ScalarZeta6 ^ 2) x - x) := by
        rw [map_sub]; congr 1; exact congrArg (fun g : Orth 8 => g x) hcomm
      rw [this]; exact c6BlockLatticeL1_qOrth q hx
    ternVecOf hqx = fun j => (qSign q j : ZMod 3) * ternVecOf hx j := by
  intro hqx
  funext j
  rcases hx.1 j with ⟨a, b, ha, hb⟩
  have h1 := ternVecOf_eq_of_coords hx j (Prod.ext ha hb)
  have hcomm : (c6ScalarZeta6 ^ 2) * qOrth q = qOrth q * (c6ScalarZeta6 ^ 2) := by
    rw [pow_two, mul_assoc, ← qOrth_comm_zeta6, ← mul_assoc, ← qOrth_comm_zeta6, mul_assoc]
  have heq : (c6ScalarZeta6 ^ 2) (qOrth q x) - qOrth q x = qOrth q ((c6ScalarZeta6 ^ 2) x - x) := by
    rw [map_sub]; congr 1; exact congrArg (fun g : Orth 8 => g x) hcomm
  have h2 : pairOfEuc8 ((c6ScalarZeta6 ^ 2) (qOrth q x) - qOrth q x) j =
      eisenPair (qSign q j * a) (qSign q j * b) := by
    rw [heq, pairOfEuc8_qOrth, (Prod.ext ha hb : pairOfEuc8 ((c6ScalarZeta6 ^ 2) x - x) j = eisenPair a b)]
    ext <;> (simp only [eisenPair]; push_cast; ring)
  rw [ternVecOf_eq_of_coords hqx j h2, h1]
  push_cast; ring

/-! ### 2. Exceptional `Q`-Planes (`12` planes = `2` free `C_6`-orbits) -/

def resLift (r : F4) : ℤ × ℤ :=
  if r = (1, 0) then (1, 0)
  else if r = (0, 1) then (0, 1)
  else (-1, 1)

noncomputable def excPlaneCoord {x : Euc 8} (hx : isExcPt x) : F4 × F4 :=
  let a0 := Classical.choose (hx.1 0)
  let b0 := Classical.choose (Classical.choose_spec (hx.1 0))
  let a1 := Classical.choose (hx.1 1)
  let b1 := Classical.choose (Classical.choose_spec (hx.1 1))
  let a2 := Classical.choose (hx.1 2)
  let b2 := Classical.choose (Classical.choose_spec (hx.1 2))
  let r : F4 := ((a0 : ZMod 2), (b0 : ZMod 2))
  let u := resLift r
  let η1 : ZMod 2 := (((a0 - u.1) / 2 + (a1 - u.1) / 2 + (a2 - u.1) / 2 : ℤ) : ZMod 2)
  let η2 : ZMod 2 := (((b0 - u.2) / 2 + (b1 - u.2) / 2 + (b2 - u.2) / 2 : ℤ) : ZMod 2)
  (r, (η1, η2))

def excOrbOf (p : F4 × F4) : Fin 2 :=
  if p.1 = (1, 0) then (if p.2.2 = 0 then 0 else 1)
  else if p.1 = (0, 1) then (if p.2.1 = 0 then 0 else 1)
  else (if p.2.1 + p.2.2 = 0 then 0 else 1)

def stepExcPlane (p : F4 × F4) : F4 × F4 :=
  if p.1 = (1, 0) then ((0, 1), mulZeta6F4 p.2)
  else if p.1 = (0, 1) then ((1, 1), mulZeta6F4 p.2)
  else ((1, 0), mulZeta6F4 p.2 + (1, 0))

lemma stepExcPlane_orb (p : F4 × F4) (hr : p.1 ≠ 0) :
    excOrbOf (stepExcPlane p) = excOrbOf p := by
  rcases p with ⟨⟨r1, r2⟩, ⟨e1, e2⟩⟩
  fin_cases r1 <;> fin_cases r2 <;> fin_cases e1 <;> fin_cases e2
  · exact absurd rfl hr
  · exact absurd rfl hr
  · exact absurd rfl hr
  · exact absurd rfl hr
  all_goals decide

lemma stepExcPlane_free (p : F4 × F4) (hr : p.1 ≠ 0) (m : Fin 6)
    (hfix : (stepExcPlane^[m.1]) p = p) : m = 0 := by
  rcases p with ⟨⟨r1, r2⟩, ⟨e1, e2⟩⟩
  fin_cases r1 <;> fin_cases r2
  · exact absurd rfl hr
  all_goals
    fin_cases e1 <;> fin_cases e2 <;> fin_cases m <;>
      first | rfl | exact absurd hfix (by decide)

lemma excPlane_same_orb_exists_m (p1 p2 : F4 × F4) (hr1 : p1.1 ≠ 0) (hr2 : p2.1 ≠ 0)
    (horb : excOrbOf p1 = excOrbOf p2) : ∃ m : Fin 6, (stepExcPlane^[m.1]) p1 = p2 := by
  rcases p1 with ⟨⟨r1a, r1b⟩, ⟨e1a, e1b⟩⟩
  rcases p2 with ⟨⟨r2a, r2b⟩, ⟨e2a, e2b⟩⟩
  fin_cases r1a <;> fin_cases r1b
  · exact absurd rfl hr1
  all_goals
    fin_cases r2a <;> fin_cases r2b
    · exact absurd rfl hr2
    all_goals
      fin_cases e1a <;> fin_cases e1b <;> fin_cases e2a <;> fin_cases e2b <;>
        first
        | exact absurd horb (by decide)
        | exact ⟨0, by decide⟩
        | exact ⟨1, by decide⟩
        | exact ⟨2, by decide⟩
        | exact ⟨3, by decide⟩
        | exact ⟨4, by decide⟩
        | exact ⟨5, by decide⟩

lemma excPlaneCoord_eq_of_coords {x : Euc 8} (hx : isExcPt x)
    {a0 b0 a1 b1 a2 b2 : ℤ}
    (h0 : (2 * (pairOfEuc8 x 0).1, 2 * (pairOfEuc8 x 0).2) = eisenPair a0 b0)
    (h1 : (2 * (pairOfEuc8 x 1).1, 2 * (pairOfEuc8 x 1).2) = eisenPair a1 b1)
    (h2 : (2 * (pairOfEuc8 x 2).1, 2 * (pairOfEuc8 x 2).2) = eisenPair a2 b2) :
    excPlaneCoord hx =
      (((a0 : ZMod 2), (b0 : ZMod 2)),
       ((((a0 - (resLift ((a0 : ZMod 2), (b0 : ZMod 2))).1) / 2 +
          (a1 - (resLift ((a0 : ZMod 2), (b0 : ZMod 2))).1) / 2 +
          (a2 - (resLift ((a0 : ZMod 2), (b0 : ZMod 2))).1) / 2 : ℤ) : ZMod 2),
        (((b0 - (resLift ((a0 : ZMod 2), (b0 : ZMod 2))).2) / 2 +
          (b1 - (resLift ((a0 : ZMod 2), (b0 : ZMod 2))).2) / 2 +
          (b2 - (resLift ((a0 : ZMod 2), (b0 : ZMod 2))).2) / 2 : ℤ) : ZMod 2))) := by
  have hc : ∀ (j : Fin 3) (a b : ℤ),
      (2 * (pairOfEuc8 x j.castSucc).1, 2 * (pairOfEuc8 x j.castSucc).2) = eisenPair a b →
      Classical.choose (hx.1 j) = a ∧ Classical.choose (Classical.choose_spec (hx.1 j)) = b := by
    intro j a b heq
    have hs := Classical.choose_spec (Classical.choose_spec (hx.1 j))
    exact eisenPair_unique (Prod.ext hs.1.symm hs.2.symm |>.trans heq)
  rcases hc 0 a0 b0 h0 with ⟨ha0, hb0⟩
  rcases hc 1 a1 b1 h1 with ⟨ha1, hb1⟩
  rcases hc 2 a2 b2 h2 with ⟨ha2, hb2⟩
  have hcong : ∀ (a0' b0' a1' b1' a2' b2' : ℤ),
      a0' = a0 → b0' = b0 → a1' = a1 → b1' = b1 → a2' = a2 → b2' = b2 →
      let r' : F4 := ((a0' : ZMod 2), (b0' : ZMod 2))
      let u' := resLift r'
      let r : F4 := ((a0 : ZMod 2), (b0 : ZMod 2))
      let u := resLift r
      (r', ((((a0' - u'.1) / 2 + (a1' - u'.1) / 2 + (a2' - u'.1) / 2 : ℤ) : ZMod 2),
            (((b0' - u'.2) / 2 + (b1' - u'.2) / 2 + (b2' - u'.2) / 2 : ℤ) : ZMod 2))) =
      (r, ((((a0 - u.1) / 2 + (a1 - u.1) / 2 + (a2 - u.1) / 2 : ℤ) : ZMod 2),
           (((b0 - u.2) / 2 + (b1 - u.2) / 2 + (b2 - u.2) / 2 : ℤ) : ZMod 2))) := by
    rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl; rfl
  exact hcong _ _ _ _ _ _ ha0 hb0 ha1 hb1 ha2 hb2

lemma excPlaneCoord_r_ne_zero {x : Euc 8} (hx : isExcPt x) :
    (excPlaneCoord hx).1 ≠ 0 := by
  rcases hx.1 0 with ⟨a0, b0, h0a, h0b⟩
  rcases hx.1 1 with ⟨a1, b1, h1a, h1b⟩
  rcases hx.1 2 with ⟨a2, b2, h2a, h2b⟩
  rw [excPlaneCoord_eq_of_coords hx (Prod.ext h0a h0b) (Prod.ext h1a h1b) (Prod.ext h2a h2b)]
  intro h0
  have ha : 2 ∣ a0 := by
    have : (a0 : ZMod 2) = 0 := congrArg Prod.fst h0
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd a0 2).mp this; exact_mod_cast this
  have hb : 2 ∣ b0 := by
    have : (b0 : ZMod 2) = 0 := congrArg Prod.snd h0
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd b0 2).mp this; exact_mod_cast this
  apply hx.2.2.2
  rw [(Prod.ext h0a h0b : (2 * (pairOfEuc8 x 0).1, 2 * (pairOfEuc8 x 0).2) = eisenPair a0 b0), twoEisensteinO_iff]
  exact ⟨ha, hb⟩

lemma isExcPt_not_bin {x : Euc 8} (hx : isExcPt x) : ¬ isBinPt x := by
  intro hb
  rcases hx.1 0 with ⟨a0, b0, h0a, h0b⟩
  rcases hx.1 1 with ⟨a1, b1, h1a, h1b⟩
  rcases hx.1 2 with ⟨a2, b2, h2a, h2b⟩
  simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] at h0a h0b h1a h1b h2a h2b
  have hd01 : eisenPair (a0 - a1) (b0 - b1) ∈ twoEisensteinO := by
    convert hx.2.1 using 1; ext <;> (simp only [eisenPair]; push_cast; linarith)
  have hd02 : eisenPair (a0 - a2) (b0 - b2) ∈ twoEisensteinO := by
    convert hx.2.2.1 using 1; ext <;> (simp only [eisenPair]; push_cast; linarith)
  rcases (twoEisensteinO_iff _ _).mp hd01 with ⟨ha01, hb01⟩
  rcases (twoEisensteinO_iff _ _).mp hd02 with ⟨ha02, hb02⟩
  have hsum : eisenPair (a0 + a1 + a2) (b0 + b1 + b2) ∈ twoEisensteinO := by
    convert hb.2 using 1
    ext
    · change _ = 2 * (pairOfEuc8 x 0).1 + 2 * (pairOfEuc8 x 1).1 + 2 * (pairOfEuc8 x 2).1
      simp only [eisenPair]; push_cast; linarith
    · change _ = 2 * (pairOfEuc8 x 0).2 + 2 * (pairOfEuc8 x 1).2 + 2 * (pairOfEuc8 x 2).2
      simp only [eisenPair]; push_cast; linarith
  rcases (twoEisensteinO_iff _ _).mp hsum with ⟨hasum, hbsum⟩
  apply hx.2.2.2
  rw [(Prod.ext h0a h0b : (2 * (pairOfEuc8 x 0).1, 2 * (pairOfEuc8 x 0).2) = eisenPair a0 b0), twoEisensteinO_iff]
  exact ⟨by omega, by omega⟩

lemma isExcPt_not_tern {x : Euc 8} (hx : isExcPt x) : ¬ isTernPt x := by
  intro ht
  rcases hx.1 0 with ⟨a0, b0, h0a, h0b⟩
  dsimp only [Fin.castSucc_zero] at h0a h0b
  have h3x : (3 : ℝ) • x ∈ c6BlockLatticeL1 := by
    rw [← zeta6_sq_sub_one_mul_inv x]
    exact c6BlockLatticeL1_sub (c6BlockLatticeL1_zeta6_pow 4 ht.1) ht.1
  rcases h3x.1 0 with ⟨c, d, hc, hd⟩
  have h6 : eisenPair (3 * a0) (3 * b0) = eisenPair (2 * c) (2 * d) := by
    ext
    · simp only [eisenPair]
      have hc' : 3 * (pairOfEuc8 x 0).1 = (c : ℝ) + (d : ℝ) / 2 := hc
      push_cast; linarith
    · simp only [eisenPair]
      have hd' : 3 * (pairOfEuc8 x 0).2 = (d : ℝ) * Real.sqrt 3 / 2 := hd
      push_cast; linarith
  rcases eisenPair_unique h6 with ⟨hca, hdb⟩
  apply hx.2.2.2
  rw [(Prod.ext h0a h0b : (2 * (pairOfEuc8 x 0).1, 2 * (pairOfEuc8 x 0).2) = eisenPair a0 b0), twoEisensteinO_iff]
  exact ⟨by omega, by omega⟩

set_option maxHeartbeats 400000 in
lemma isExcPt_zeta6_step {x : Euc 8} (hx : isExcPt x) :
    ∃ hzx : isExcPt (c6ScalarZeta6 x), excPlaneCoord hzx = stepExcPlane (excPlaneCoord hx) := by
  rcases hx.1 0 with ⟨a0, b0, h0a, h0b⟩
  rcases hx.1 1 with ⟨a1, b1, h1a, h1b⟩
  rcases hx.1 2 with ⟨a2, b2, h2a, h2b⟩
  simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] at h0a h0b h1a h1b h2a h2b
  have hd01 := (twoEisensteinO_iff (a0 - a1) (b0 - b1)).mp (by
    convert hx.2.1 using 1; ext <;> (simp only [eisenPair]; push_cast; linarith))
  have hd02 := (twoEisensteinO_iff (a0 - a2) (b0 - b2)).mp (by
    convert hx.2.2.1 using 1; ext <;> (simp only [eisenPair]; push_cast; linarith))
  have hz_j : ∀ (j : Fin 3) (a b : ℤ),
      (2 * (pairOfEuc8 x j.castSucc).1, 2 * (pairOfEuc8 x j.castSucc).2) = eisenPair a b →
      (2 * (pairOfEuc8 (c6ScalarZeta6 x) j.castSucc).1, 2 * (pairOfEuc8 (c6ScalarZeta6 x) j.castSucc).2) =
        eisenPair (-b) (a + b) := by
    intro j a b hj
    rw [pairOfEuc8_c6ScalarZeta6]
    have h1 := congrArg Prod.fst hj; have h2 := congrArg Prod.snd hj
    dsimp only at h1 h2
    simp only [eisenPair] at h1 h2
    have hx1 : (pairOfEuc8 x j.castSucc).1 = ((a : ℝ) + (b : ℝ) / 2) / 2 := by linarith
    have hx2 : (pairOfEuc8 x j.castSucc).2 = ((b : ℝ) * Real.sqrt 3 / 2) / 2 := by linarith
    ext
    · simp only [cMul, zeta6, eisenPair, hx1, hx2]; push_cast; ring_nf; rw [sq_sqrt3_c6]; ring
    · simp only [cMul, zeta6, eisenPair, hx1, hx2]; push_cast; ring
  have hz0 := hz_j 0 a0 b0 (Prod.ext h0a h0b)
  have hz1 := hz_j 1 a1 b1 (Prod.ext h1a h1b)
  have hz2 := hz_j 2 a2 b2 (Prod.ext h2a h2b)
  have hzx : isExcPt (c6ScalarZeta6 x) := by
    refine ⟨fun j => ?_, ?_, ?_, ?_⟩
    · fin_cases j
      · exact ⟨-b0, a0 + b0, congrArg Prod.fst hz0, congrArg Prod.snd hz0⟩
      · exact ⟨-b1, a1 + b1, congrArg Prod.fst hz1, congrArg Prod.snd hz1⟩
      · exact ⟨-b2, a2 + b2, congrArg Prod.fst hz2, congrArg Prod.snd hz2⟩
    · have : eisenPair (-b0 - -b1) (a0 + b0 - (a1 + b1)) ∈ twoEisensteinO := by
        rw [twoEisensteinO_iff]; exact ⟨by omega, by omega⟩
      convert this using 1
      have hf0 := congrArg Prod.fst hz0; have hs0 := congrArg Prod.snd hz0
      have hf1 := congrArg Prod.fst hz1; have hs1 := congrArg Prod.snd hz1
      simp only [Fin.castSucc_zero, Fin.castSucc_one, eisenPair] at hf0 hs0 hf1 hs1 ⊢
      ext <;> (push_cast at hf0 hs0 hf1 hs1 ⊢; linarith)
    · have : eisenPair (-b0 - -b2) (a0 + b0 - (a2 + b2)) ∈ twoEisensteinO := by
        rw [twoEisensteinO_iff]; exact ⟨by omega, by omega⟩
      convert this using 1
      have hf0 := congrArg Prod.fst hz0; have hs0 := congrArg Prod.snd hz0
      have hf2 := congrArg Prod.fst hz2; have hs2 := congrArg Prod.snd hz2
      simp only [Fin.castSucc_zero, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl, eisenPair] at hf0 hs0 hf2 hs2 ⊢
      ext <;> (push_cast at hf0 hs0 hf2 hs2 ⊢; linarith)
    · intro h2z
      change (2 * (pairOfEuc8 (c6ScalarZeta6 x) (0 : Fin 3).castSucc).1,
              2 * (pairOfEuc8 (c6ScalarZeta6 x) (0 : Fin 3).castSucc).2) ∈ twoEisensteinO at h2z
      rw [hz0, twoEisensteinO_iff] at h2z
      apply hx.2.2.2
      rw [(Prod.ext h0a h0b : (2 * (pairOfEuc8 x 0).1, 2 * (pairOfEuc8 x 0).2) = eisenPair a0 b0), twoEisensteinO_iff]
      exact ⟨by omega, by omega⟩
  refine ⟨hzx, ?_⟩
  rw [excPlaneCoord_eq_of_coords hzx hz0 hz1 hz2,
    excPlaneCoord_eq_of_coords hx (Prod.ext h0a h0b) (Prod.ext h1a h1b) (Prod.ext h2a h2b)]
  have hnot0 : ¬ (2 ∣ a0 ∧ 2 ∣ b0) := fun h =>
    hx.2.2.2 (by rw [(Prod.ext h0a h0b : (2 * (pairOfEuc8 x 0).1, 2 * (pairOfEuc8 x 0).2) = eisenPair a0 b0), twoEisensteinO_iff]; exact h)
  have hneg2 : ∀ n : ℤ, ((-n : ℤ) : ZMod 2) = (n : ZMod 2) := fun n => by push_cast; exact CharTwo.neg_eq _
  have hpar : (a0 % 2 = 1 ∧ b0 % 2 = 0) ∨ (a0 % 2 = 0 ∧ b0 % 2 = 1) ∨ (a0 % 2 = 1 ∧ b0 % 2 = 1) := by omega
  rcases hpar with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · -- r = (1, 0) -> (0, 1)
    have haZ : (a0 : ZMod 2) = 1 := by
      have : ((a0 - 1 : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
      push_cast at this; linear_combination this
    have hbZ : (b0 : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
    have hr1 : ((a0 : ZMod 2), (b0 : ZMod 2)) = (1, 0) := Prod.ext haZ hbZ
    have hr2 : (((-b0 : ℤ) : ZMod 2), ((a0 + b0 : ℤ) : ZMod 2)) = (0, 1) := by
      ext <;> simp [haZ, hbZ]
    have hne10 : ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) := by decide
    simp only [hr1, hr2, resLift, stepExcPlane, mulZeta6F4, hne10, ↓reduceIte, Prod.mk.injEq, true_and]
    have hdiv1 : ∀ u : ℤ, u % 2 = 0 → (-u - 0) / 2 = -((u - 0) / 2) := by omega
    have hdiv2 : ∀ u v : ℤ, u % 2 = 1 → v % 2 = 0 → (u + v - 1) / 2 = (u - 1) / 2 + (v - 0) / 2 := by omega
    have he1 : (-b0 - 0) / 2 + (-b1 - 0) / 2 + (-b2 - 0) / 2 = -((b0 - 0) / 2 + (b1 - 0) / 2 + (b2 - 0) / 2) := by
      rw [hdiv1 b0 (by omega), hdiv1 b1 (by omega), hdiv1 b2 (by omega)]; ring
    have he2 : (a0 + b0 - 1) / 2 + (a1 + b1 - 1) / 2 + (a2 + b2 - 1) / 2 =
        ((a0 - 1) / 2 + (a1 - 1) / 2 + (a2 - 1) / 2) + ((b0 - 0) / 2 + (b1 - 0) / 2 + (b2 - 0) / 2) := by
      rw [hdiv2 a0 b0 (by omega) (by omega), hdiv2 a1 b1 (by omega) (by omega), hdiv2 a2 b2 (by omega) (by omega)]; ring
    rw [he1, he2, hneg2]; simp
  · -- r = (0, 1) -> (1, 1)
    have haZ : (a0 : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
    have hbZ : (b0 : ZMod 2) = 1 := by
      have : ((b0 - 1 : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
      push_cast at this; linear_combination this
    have hr1 : ((a0 : ZMod 2), (b0 : ZMod 2)) = (0, 1) := Prod.ext haZ hbZ
    have hr2 : (((-b0 : ℤ) : ZMod 2), ((a0 + b0 : ℤ) : ZMod 2)) = (1, 1) := by
      ext <;> simp [haZ, hbZ, hneg2]
    have hne10 : ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) := by decide
    have hne11 : ((1 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) := by decide
    have hne11' : ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 1) := by decide
    simp only [hr1, hr2, resLift, stepExcPlane, mulZeta6F4, hne10, hne11, hne11', ↓reduceIte, Prod.mk.injEq, true_and]
    have hdiv1 : ∀ u : ℤ, u % 2 = 1 → (-u - -1) / 2 = -((u - 1) / 2) := by omega
    have hdiv2 : ∀ u v : ℤ, u % 2 = 0 → v % 2 = 1 → (u + v - 1) / 2 = (u - 0) / 2 + (v - 1) / 2 := by omega
    have he1 : (-b0 - -1) / 2 + (-b1 - -1) / 2 + (-b2 - -1) / 2 = -((b0 - 1) / 2 + (b1 - 1) / 2 + (b2 - 1) / 2) := by
      rw [hdiv1 b0 (by omega), hdiv1 b1 (by omega), hdiv1 b2 (by omega)]; ring
    have he2 : (a0 + b0 - 1) / 2 + (a1 + b1 - 1) / 2 + (a2 + b2 - 1) / 2 =
        ((a0 - 0) / 2 + (a1 - 0) / 2 + (a2 - 0) / 2) + ((b0 - 1) / 2 + (b1 - 1) / 2 + (b2 - 1) / 2) := by
      rw [hdiv2 a0 b0 (by omega) (by omega), hdiv2 a1 b1 (by omega) (by omega), hdiv2 a2 b2 (by omega) (by omega)]; ring
    rw [he1, he2, hneg2]; simp
  · -- r = (1, 1) -> (1, 0)
    have haZ : (a0 : ZMod 2) = 1 := by
      have : ((a0 - 1 : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
      push_cast at this; linear_combination this
    have hbZ : (b0 : ZMod 2) = 1 := by
      have : ((b0 - 1 : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
      push_cast at this; linear_combination this
    have hr1 : ((a0 : ZMod 2), (b0 : ZMod 2)) = (1, 1) := Prod.ext haZ hbZ
    have hr2 : (((-b0 : ℤ) : ZMod 2), ((a0 + b0 : ℤ) : ZMod 2)) = (1, 0) := by
      ext
      · simp [hbZ, hneg2]
      · simp [haZ, hbZ]; decide
    have hne11 : ((1 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) := by decide
    have hne11' : ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 1) := by decide
    simp only [hr1, hr2, resLift, stepExcPlane, mulZeta6F4, hne11, hne11', ↓reduceIte, Prod.mk.injEq, true_and]
    have hdiv1 : ∀ u : ℤ, u % 2 = 1 → (-u - 1) / 2 = -((u - 1) / 2) - 1 := by omega
    have hdiv2 : ∀ u v : ℤ, u % 2 = 1 → v % 2 = 1 → (u + v - 0) / 2 = (u - -1) / 2 + (v - 1) / 2 := by omega
    have he1 : (-b0 - 1) / 2 + (-b1 - 1) / 2 + (-b2 - 1) / 2 = -((b0 - 1) / 2 + (b1 - 1) / 2 + (b2 - 1) / 2) - 3 := by
      rw [hdiv1 b0 (by omega), hdiv1 b1 (by omega), hdiv1 b2 (by omega)]; ring
    have he2 : (a0 + b0 - 0) / 2 + (a1 + b1 - 0) / 2 + (a2 + b2 - 0) / 2 =
        ((a0 - -1) / 2 + (a1 - -1) / 2 + (a2 - -1) / 2) + ((b0 - 1) / 2 + (b1 - 1) / 2 + (b2 - 1) / 2) := by
      rw [hdiv2 a0 b0 (by omega) (by omega), hdiv2 a1 b1 (by omega) (by omega), hdiv2 a2 b2 (by omega) (by omega)]; ring
    rw [he1, he2]
    ext
    · simp only [Prod.fst_add]; push_cast; simp only [CharTwo.neg_eq]; have : (3 : ZMod 2) = 1 := by decide
      rw [this, CharTwo.sub_eq_add]
    · simp only [Prod.snd_add]; push_cast; simp

lemma isExcPt_qOrth_inv (q : Q2) {x : Euc 8} (hx : isExcPt x) :
    ∃ hqx : isExcPt (qOrth q x), excPlaneCoord hqx = excPlaneCoord hx := by
  rcases hx.1 0 with ⟨a0, b0, h0a, h0b⟩
  rcases hx.1 1 with ⟨a1, b1, h1a, h1b⟩
  rcases hx.1 2 with ⟨a2, b2, h2a, h2b⟩
  simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] at h0a h0b h1a h1b h2a h2b
  have hd01 := (twoEisensteinO_iff (a0 - a1) (b0 - b1)).mp (by
    convert hx.2.1 using 1; ext <;> (simp only [eisenPair]; push_cast; linarith))
  have hd02 := (twoEisensteinO_iff (a0 - a2) (b0 - b2)).mp (by
    convert hx.2.2.1 using 1; ext <;> (simp only [eisenPair]; push_cast; linarith))
  have hq_j : ∀ (j : Fin 3) (a b : ℤ),
      (2 * (pairOfEuc8 x j.castSucc).1, 2 * (pairOfEuc8 x j.castSucc).2) = eisenPair a b →
      (2 * (pairOfEuc8 (qOrth q x) j.castSucc).1, 2 * (pairOfEuc8 (qOrth q x) j.castSucc).2) =
        eisenPair (qSign q j.castSucc * a) (qSign q j.castSucc * b) := by
    intro j a b hj
    rw [pairOfEuc8_qOrth]
    have h1 := congrArg Prod.fst hj; have h2 := congrArg Prod.snd hj
    dsimp only at h1 h2
    ext
    · simp only [eisenPair] at h1 ⊢; push_cast
      rcases qSign_sq q j.castSucc with hs | hs <;> simp only [hs, Int.cast_one, Int.cast_neg] <;> linarith
    · simp only [eisenPair] at h2 ⊢; push_cast
      rcases qSign_sq q j.castSucc with hs | hs <;> simp only [hs, Int.cast_one, Int.cast_neg] <;> linarith
  have hq0 := hq_j 0 a0 b0 (Prod.ext h0a h0b)
  have hq1 := hq_j 1 a1 b1 (Prod.ext h1a h1b)
  have hq2 := hq_j 2 a2 b2 (Prod.ext h2a h2b)
  have hs0 := qSign_sq q 0; have hs1 := qSign_sq q 1; have hs2 := qSign_sq q 2
  have hprod := qSign_prod q
  have hqx : isExcPt (qOrth q x) := by
    refine ⟨fun j => ?_, ?_, ?_, ?_⟩
    · fin_cases j
      · exact ⟨qSign q 0 * a0, qSign q 0 * b0, congrArg Prod.fst hq0, congrArg Prod.snd hq0⟩
      · exact ⟨qSign q 1 * a1, qSign q 1 * b1, congrArg Prod.fst hq1, congrArg Prod.snd hq1⟩
      · exact ⟨qSign q 2 * a2, qSign q 2 * b2, congrArg Prod.fst hq2, congrArg Prod.snd hq2⟩
    · have : eisenPair (qSign q 0 * a0 - qSign q 1 * a1) (qSign q 0 * b0 - qSign q 1 * b1) ∈ twoEisensteinO := by
        rw [twoEisensteinO_iff]
        rcases hs0 with h | h <;> rcases hs1 with h' | h' <;> simp only [h, h'] <;> exact ⟨by omega, by omega⟩
      convert this using 1
      have hf0 := congrArg Prod.fst hq0; have hs0' := congrArg Prod.snd hq0
      have hf1 := congrArg Prod.fst hq1; have hs1' := congrArg Prod.snd hq1
      simp only [Fin.castSucc_zero, Fin.castSucc_one, eisenPair] at hf0 hs0' hf1 hs1' ⊢
      ext <;> (push_cast at hf0 hs0' hf1 hs1' ⊢; linarith)
    · have : eisenPair (qSign q 0 * a0 - qSign q 2 * a2) (qSign q 0 * b0 - qSign q 2 * b2) ∈ twoEisensteinO := by
        rw [twoEisensteinO_iff]
        rcases hs0 with h | h <;> rcases hs2 with h' | h' <;> simp only [h, h'] <;> exact ⟨by omega, by omega⟩
      convert this using 1
      have hf0 := congrArg Prod.fst hq0; have hs0' := congrArg Prod.snd hq0
      have hf2 := congrArg Prod.fst hq2; have hs2' := congrArg Prod.snd hq2
      simp only [Fin.castSucc_zero, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl, eisenPair] at hf0 hs0' hf2 hs2' ⊢
      ext <;> (push_cast at hf0 hs0' hf2 hs2' ⊢; linarith)
    · intro h2q
      change (2 * (pairOfEuc8 (qOrth q x) (0 : Fin 3).castSucc).1,
              2 * (pairOfEuc8 (qOrth q x) (0 : Fin 3).castSucc).2) ∈ twoEisensteinO at h2q
      rw [hq0, twoEisensteinO_iff] at h2q
      simp only [Fin.castSucc_zero] at h2q
      apply hx.2.2.2
      rw [(Prod.ext h0a h0b : (2 * (pairOfEuc8 x 0).1, 2 * (pairOfEuc8 x 0).2) = eisenPair a0 b0), twoEisensteinO_iff]
      rcases hs0 with h | h <;> (rw [h] at h2q; exact ⟨by omega, by omega⟩)
  refine ⟨hqx, ?_⟩
  simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] at hq0 hq1 hq2
  rw [excPlaneCoord_eq_of_coords hqx hq0 hq1 hq2,
    excPlaneCoord_eq_of_coords hx (Prod.ext h0a h0b) (Prod.ext h1a h1b) (Prod.ext h2a h2b)]
  have hneg2 : ∀ n : ℤ, ((-n : ℤ) : ZMod 2) = (n : ZMod 2) := fun n => by push_cast; exact CharTwo.neg_eq _
  have hr_eq : (((qSign q 0 * a0 : ℤ) : ZMod 2), ((qSign q 0 * b0 : ℤ) : ZMod 2)) =
      ((a0 : ZMod 2), (b0 : ZMod 2)) := by
    rcases hs0 with h | h <;> simp [h, hneg2]
  rw [hr_eq]
  refine Prod.ext rfl ?_
  set u := resLift ((a0 : ZMod 2), (b0 : ZMod 2))
  have hu_par : 2 ∣ (a0 - u.1) ∧ 2 ∣ (b0 - u.2) := by
    have hnot0 : ¬ (2 ∣ a0 ∧ 2 ∣ b0) := fun h =>
      hx.2.2.2 (by rw [(Prod.ext h0a h0b : (2 * (pairOfEuc8 x 0).1, 2 * (pairOfEuc8 x 0).2) = eisenPair a0 b0), twoEisensteinO_iff]; exact h)
    have hpar : (a0 % 2 = 1 ∧ b0 % 2 = 0) ∨ (a0 % 2 = 0 ∧ b0 % 2 = 1) ∨ (a0 % 2 = 1 ∧ b0 % 2 = 1) := by omega
    rcases hpar with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hr : ((a0 : ZMod 2), (b0 : ZMod 2)) = (1, 0) := Prod.ext
        (by have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a0 - 1) 2).mpr (by omega); push_cast at this; linear_combination this)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd b0 2).mpr (by omega))
      simp only [u, hr, resLift, ↓reduceIte]; omega
    · have hr : ((a0 : ZMod 2), (b0 : ZMod 2)) = (0, 1) := Prod.ext
        ((ZMod.intCast_zmod_eq_zero_iff_dvd a0 2).mpr (by omega))
        (by have := (ZMod.intCast_zmod_eq_zero_iff_dvd (b0 - 1) 2).mpr (by omega); push_cast at this; linear_combination this)
      have hne : ((0 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) := by decide
      simp only [u, hr, resLift, hne, ↓reduceIte]; omega
    · have hr : ((a0 : ZMod 2), (b0 : ZMod 2)) = (1, 1) := Prod.ext
        (by have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a0 - 1) 2).mpr (by omega); push_cast at this; linear_combination this)
        (by have := (ZMod.intCast_zmod_eq_zero_iff_dvd (b0 - 1) 2).mpr (by omega); push_cast at this; linear_combination this)
      have hne1 : ((1 : ZMod 2), (1 : ZMod 2)) ≠ (1, 0) := by decide
      have hne2 : ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 1) := by decide
      simp only [u, hr, resLift, hne1, hne2, ↓reduceIte]; omega
  -- Exactly 0 or 2 of qSign q 0, qSign q 1, qSign q 2 equal -1; each -1 flips (a - u)/2 to (-a - u)/2 = -(a - u)/2 - u
  -- Two -1's shift the sum by -2u ≡ 0 (mod 2)!
  ext
  · have hdiff : (((qSign q 0 * a0 - u.1) / 2 + (qSign q 1 * a1 - u.1) / 2 + (qSign q 2 * a2 - u.1) / 2) -
        ((a0 - u.1) / 2 + (a1 - u.1) / 2 + (a2 - u.1) / 2) : ℤ) % 2 = 0 := by
      rcases hs0 with h0' | h0' <;> rcases hs1 with h1' | h1' <;> rcases hs2 with h2' | h2' <;>
        simp only [h0', h1', h2'] at hprod ⊢ <;> omega
    have h0' : (((qSign q 0 * a0 - u.1) / 2 + (qSign q 1 * a1 - u.1) / 2 + (qSign q 2 * a2 - u.1) / 2 -
        ((a0 - u.1) / 2 + (a1 - u.1) / 2 + (a2 - u.1) / 2) : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
    push_cast at h0' ⊢; linear_combination h0'
  · have hdiff : (((qSign q 0 * b0 - u.2) / 2 + (qSign q 1 * b1 - u.2) / 2 + (qSign q 2 * b2 - u.2) / 2) -
        ((b0 - u.2) / 2 + (b1 - u.2) / 2 + (b2 - u.2) / 2) : ℤ) % 2 = 0 := by
      rcases hs0 with h0' | h0' <;> rcases hs1 with h1' | h1' <;> rcases hs2 with h2' | h2' <;>
        simp only [h0', h1', h2'] at hprod ⊢ <;> omega
    have h0' : (((qSign q 0 * b0 - u.2) / 2 + (qSign q 1 * b1 - u.2) / 2 + (qSign q 2 * b2 - u.2) / 2 -
        ((b0 - u.2) / 2 + (b1 - u.2) / 2 + (b2 - u.2) / 2) : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
    push_cast at h0' ⊢; linear_combination h0'

lemma isExcPt_add_L1 {x w : Euc 8} (hx : isExcPt x) (hw : w ∈ c6BlockLatticeL1) :
    ∃ hxw : isExcPt (x + w), excPlaneCoord hxw = excPlaneCoord hx := by
  rcases hx.1 0 with ⟨a0, b0, h0a, h0b⟩
  rcases hx.1 1 with ⟨a1, b1, h1a, h1b⟩
  rcases hx.1 2 with ⟨a2, b2, h2a, h2b⟩
  rcases hw.1 0 with ⟨c0, d0, hc0, hd0⟩
  rcases hw.1 1 with ⟨c1, d1, hc1, hd1⟩
  rcases hw.1 2 with ⟨c2, d2, hc2, hd2⟩
  simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] at h0a h0b h1a h1b h2a h2b hc0 hd0 hc1 hd1 hc2 hd2
  have hwsum := (twoEisensteinO_iff (c0 + c1 + c2) (d0 + d1 + d2)).mp (by
    convert hw.2 using 1; ext <;> (simp only [eisenPair]; push_cast; linarith))
  have hd01 := (twoEisensteinO_iff (a0 - a1) (b0 - b1)).mp (by
    convert hx.2.1 using 1; ext <;> (simp only [eisenPair]; push_cast; linarith))
  have hd02 := (twoEisensteinO_iff (a0 - a2) (b0 - b2)).mp (by
    convert hx.2.2.1 using 1; ext <;> (simp only [eisenPair]; push_cast; linarith))
  have hxw_j : ∀ (j : Fin 3) (a b c d : ℤ),
      (2 * (pairOfEuc8 x j.castSucc).1, 2 * (pairOfEuc8 x j.castSucc).2) = eisenPair a b →
      pairOfEuc8 w j.castSucc = eisenPair c d →
      (2 * (pairOfEuc8 (x + w) j.castSucc).1, 2 * (pairOfEuc8 (x + w) j.castSucc).2) =
        eisenPair (a + 2 * c) (b + 2 * d) := by
    intro j a b c d hx' hw'
    have h1 := congrArg Prod.fst hx'; have h2 := congrArg Prod.snd hx'
    have h3 := congrArg Prod.fst hw'; have h4 := congrArg Prod.snd hw'
    dsimp only at h1 h2 h3 h4
    ext
    · change 2 * ((pairOfEuc8 x j.castSucc).1 + (pairOfEuc8 w j.castSucc).1) = _
      simp only [eisenPair] at h1 h3 ⊢; push_cast; linarith
    · change 2 * ((pairOfEuc8 x j.castSucc).2 + (pairOfEuc8 w j.castSucc).2) = _
      simp only [eisenPair] at h2 h4 ⊢; push_cast; linarith
  have hp0 := hxw_j 0 a0 b0 c0 d0 (Prod.ext h0a h0b) (Prod.ext hc0 hd0)
  have hp1 := hxw_j 1 a1 b1 c1 d1 (Prod.ext h1a h1b) (Prod.ext hc1 hd1)
  have hp2 := hxw_j 2 a2 b2 c2 d2 (Prod.ext h2a h2b) (Prod.ext hc2 hd2)
  have hxw : isExcPt (x + w) := by
    refine ⟨fun j => ?_, ?_, ?_, ?_⟩
    · fin_cases j
      · exact ⟨a0 + 2 * c0, b0 + 2 * d0, congrArg Prod.fst hp0, congrArg Prod.snd hp0⟩
      · exact ⟨a1 + 2 * c1, b1 + 2 * d1, congrArg Prod.fst hp1, congrArg Prod.snd hp1⟩
      · exact ⟨a2 + 2 * c2, b2 + 2 * d2, congrArg Prod.fst hp2, congrArg Prod.snd hp2⟩
    · have : eisenPair (a0 + 2 * c0 - (a1 + 2 * c1)) (b0 + 2 * d0 - (b1 + 2 * d1)) ∈ twoEisensteinO := by
        rw [twoEisensteinO_iff]; exact ⟨by omega, by omega⟩
      convert this using 1
      have hf0 := congrArg Prod.fst hp0; have hs0 := congrArg Prod.snd hp0
      have hf1 := congrArg Prod.fst hp1; have hs1 := congrArg Prod.snd hp1
      simp only [Fin.castSucc_zero, Fin.castSucc_one, eisenPair] at hf0 hs0 hf1 hs1 ⊢
      ext <;> (push_cast at hf0 hs0 hf1 hs1 ⊢; linarith)
    · have : eisenPair (a0 + 2 * c0 - (a2 + 2 * c2)) (b0 + 2 * d0 - (b2 + 2 * d2)) ∈ twoEisensteinO := by
        rw [twoEisensteinO_iff]; exact ⟨by omega, by omega⟩
      convert this using 1
      have hf0 := congrArg Prod.fst hp0; have hs0 := congrArg Prod.snd hp0
      have hf2 := congrArg Prod.fst hp2; have hs2 := congrArg Prod.snd hp2
      simp only [Fin.castSucc_zero, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl, eisenPair] at hf0 hs0 hf2 hs2 ⊢
      ext <;> (push_cast at hf0 hs0 hf2 hs2 ⊢; linarith)
    · intro h2p
      change (2 * (pairOfEuc8 (x + w) (0 : Fin 3).castSucc).1,
              2 * (pairOfEuc8 (x + w) (0 : Fin 3).castSucc).2) ∈ twoEisensteinO at h2p
      rw [hp0, twoEisensteinO_iff] at h2p
      apply hx.2.2.2
      rw [(Prod.ext h0a h0b : (2 * (pairOfEuc8 x 0).1, 2 * (pairOfEuc8 x 0).2) = eisenPair a0 b0), twoEisensteinO_iff]
      exact ⟨by omega, by omega⟩
  refine ⟨hxw, ?_⟩
  rw [excPlaneCoord_eq_of_coords hxw hp0 hp1 hp2,
    excPlaneCoord_eq_of_coords hx (Prod.ext h0a h0b) (Prod.ext h1a h1b) (Prod.ext h2a h2b)]
  have hr : (((a0 + 2 * c0 : ℤ) : ZMod 2), ((b0 + 2 * d0 : ℤ) : ZMod 2)) =
      ((a0 : ZMod 2), (b0 : ZMod 2)) := by
    ext <;> (push_cast; simp [show (2 : ZMod 2) = 0 from rfl])
  rw [hr]
  refine Prod.ext rfl ?_
  set u := resLift ((a0 : ZMod 2), (b0 : ZMod 2))
  ext
  · have h1 : (a0 + 2 * c0 - u.1) / 2 + (a1 + 2 * c1 - u.1) / 2 + (a2 + 2 * c2 - u.1) / 2 =
        (a0 - u.1) / 2 + (a1 - u.1) / 2 + (a2 - u.1) / 2 + (c0 + c1 + c2) := by omega
    rw [h1]; push_cast
    have hc : ((c0 + c1 + c2 : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by exact_mod_cast hwsum.1)
    push_cast at hc; linear_combination hc
  · have h1 : (b0 + 2 * d0 - u.2) / 2 + (b1 + 2 * d1 - u.2) / 2 + (b2 + 2 * d2 - u.2) / 2 =
        (b0 - u.2) / 2 + (b1 - u.2) / 2 + (b2 - u.2) / 2 + (d0 + d1 + d2) := by omega
    rw [h1]; push_cast
    have hd : ((d0 + d1 + d2 : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by exact_mod_cast hwsum.2)
    push_cast at hd; linear_combination hd

lemma excPlane_diff_mem_L1 {x y : Euc 8} (hx : isExcPt x) (hy : isExcPt y)
    (heq : excPlaneCoord hx = excPlaneCoord hy) :
    ∃ z3 : ℝ × ℝ,
      let w : Euc 8 := WithLp.toLp 2 (fun idx =>
        let p := fin24.symm idx
        if p.2 = 3 then (if p.1 = 0 then z3.1 else z3.2) else (x - y) idx)
      w ∈ c6BlockLatticeL1 ∧ ∀ j : Fin 3, pairOfEuc8 (x - y) j.castSucc = pairOfEuc8 w j.castSucc := by
  rcases hx.1 0 with ⟨a0, b0, h0a, h0b⟩
  rcases hx.1 1 with ⟨a1, b1, h1a, h1b⟩
  rcases hx.1 2 with ⟨a2, b2, h2a, h2b⟩
  rcases hy.1 0 with ⟨c0, d0, hc0, hd0⟩
  rcases hy.1 1 with ⟨c1, d1, hc1, hd1⟩
  rcases hy.1 2 with ⟨c2, d2, hc2, hd2⟩
  simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] at h0a h0b h1a h1b h2a h2b hc0 hd0 hc1 hd1 hc2 hd2
  rw [excPlaneCoord_eq_of_coords hx (Prod.ext h0a h0b) (Prod.ext h1a h1b) (Prod.ext h2a h2b),
      excPlaneCoord_eq_of_coords hy (Prod.ext hc0 hd0) (Prod.ext hc1 hd1) (Prod.ext hc2 hd2)] at heq
  have hr : ((a0 : ZMod 2), (b0 : ZMod 2)) = ((c0 : ZMod 2), (d0 : ZMod 2)) := congrArg Prod.fst heq
  have hη := congrArg Prod.snd heq
  dsimp only at hη
  have hx01 := (twoEisensteinO_iff (a0 - a1) (b0 - b1)).mp (by
    convert hx.2.1 using 1; ext <;> (simp only [eisenPair]; push_cast; linarith))
  have hx02 := (twoEisensteinO_iff (a0 - a2) (b0 - b2)).mp (by
    convert hx.2.2.1 using 1; ext <;> (simp only [eisenPair]; push_cast; linarith))
  have hy01 := (twoEisensteinO_iff (c0 - c1) (d0 - d1)).mp (by
    convert hy.2.1 using 1; ext <;> (simp only [eisenPair]; push_cast; linarith))
  have hy02 := (twoEisensteinO_iff (c0 - c2) (d0 - d2)).mp (by
    convert hy.2.2.1 using 1; ext <;> (simp only [eisenPair]; push_cast; linarith))
  have hr1 : (a0 : ZMod 2) = (c0 : ZMod 2) := congrArg Prod.fst hr
  have hr2 : (b0 : ZMod 2) = (d0 : ZMod 2) := congrArg Prod.snd hr
  have ha0c0 : 2 ∣ (a0 - c0) := by
    have : ((a0 - c0 : ℤ) : ZMod 2) = 0 := by push_cast; rw [hr1, sub_self]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this
  have hb0d0 : 2 ∣ (b0 - d0) := by
    have : ((b0 - d0 : ℤ) : ZMod 2) = 0 := by push_cast; rw [hr2, sub_self]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this
  rw [hr] at hη
  set u := resLift ((c0 : ZMod 2), (d0 : ZMod 2))
  have hη1 : (((a0 - u.1) / 2 + (a1 - u.1) / 2 + (a2 - u.1) / 2 : ℤ) : ZMod 2) =
      (((c0 - u.1) / 2 + (c1 - u.1) / 2 + (c2 - u.1) / 2 : ℤ) : ZMod 2) := congrArg Prod.fst hη
  have hη2 : (((b0 - u.2) / 2 + (b1 - u.2) / 2 + (b2 - u.2) / 2 : ℤ) : ZMod 2) =
      (((d0 - u.2) / 2 + (d1 - u.2) / 2 + (d2 - u.2) / 2 : ℤ) : ZMod 2) := congrArg Prod.snd hη
  have hsumA : 2 ∣ ((a0 - c0) / 2 + (a1 - c1) / 2 + (a2 - c2) / 2) := by
    have h1 : (((a0 - u.1) / 2 + (a1 - u.1) / 2 + (a2 - u.1) / 2 -
        ((c0 - u.1) / 2 + (c1 - u.1) / 2 + (c2 - u.1) / 2) : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_sub, hη1, sub_self]
    have h2 : 2 ∣ ((a0 - u.1) / 2 + (a1 - u.1) / 2 + (a2 - u.1) / 2 -
        ((c0 - u.1) / 2 + (c1 - u.1) / 2 + (c2 - u.1) / 2)) := by
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h1
    omega
  have hsumB : 2 ∣ ((b0 - d0) / 2 + (b1 - d1) / 2 + (b2 - d2) / 2) := by
    have h1 : (((b0 - u.2) / 2 + (b1 - u.2) / 2 + (b2 - u.2) / 2 -
        ((d0 - u.2) / 2 + (d1 - u.2) / 2 + (d2 - u.2) / 2) : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_sub, hη2, sub_self]
    have h2 : 2 ∣ ((b0 - u.2) / 2 + (b1 - u.2) / 2 + (b2 - u.2) / 2 -
        ((d0 - u.2) / 2 + (d1 - u.2) / 2 + (d2 - u.2) / 2)) := by
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h1
    omega
  refine ⟨(0, 0), ?_, ?_⟩
  · have hw_pair : ∀ j : Fin 4, pairOfEuc8 (WithLp.toLp 2 fun idx =>
        let p := fin24.symm idx; if p.2 = 3 then (if p.1 = 0 then (0 : ℝ) else 0) else (x - y) idx) j =
        if j = 3 then (0, 0) else pairOfEuc8 (x - y) j := by
      intro j
      have hs0 := fin24.symm_apply_apply (0, j)
      have hs1 := fin24.symm_apply_apply (1, j)
      by_cases hj3 : j = 3
      · subst hj3; ext
        · simp only [pairOfEuc8, ↓reduceIte, hs0, ite_self]
        · simp only [pairOfEuc8, ↓reduceIte, hs1, ite_self]
      · ext
        · change (if (fin24.symm (fin24 (0, j))).2 = 3 then _ else _) = _; rw [hs0]; simp [hj3, pairOfEuc8]
        · change (if (fin24.symm (fin24 (1, j))).2 = 3 then _ else _) = _; rw [hs1]; simp [hj3, pairOfEuc8]
    have h0_eq : pairOfEuc8 (x - y) 0 = eisenPair ((a0 - c0) / 2) ((b0 - d0) / 2) := by
      have ha : (2 * ((a0 - c0) / 2) : ℤ) = a0 - c0 := by omega
      have hb : (2 * ((b0 - d0) / 2) : ℤ) = b0 - d0 := by omega
      have ha' : (2 : ℝ) * (((a0 - c0) / 2 : ℤ) : ℝ) = (a0 : ℝ) - (c0 : ℝ) := by exact_mod_cast ha
      have hb' : (2 : ℝ) * (((b0 - d0) / 2 : ℤ) : ℝ) = (b0 : ℝ) - (d0 : ℝ) := by exact_mod_cast hb
      ext
      · change (pairOfEuc8 x 0).1 - (pairOfEuc8 y 0).1 = _; simp only [eisenPair]; linarith
      · change (pairOfEuc8 x 0).2 - (pairOfEuc8 y 0).2 = _; simp only [eisenPair]
        have hsub : 2 * ((pairOfEuc8 x 0).2 - (pairOfEuc8 y 0).2) = ((b0 : ℝ) - (d0 : ℝ)) * Real.sqrt 3 / 2 := by linarith
        rw [← hb'] at hsub; linarith
    have h1_eq : pairOfEuc8 (x - y) 1 = eisenPair ((a1 - c1) / 2) ((b1 - d1) / 2) := by
      have ha : (2 * ((a1 - c1) / 2) : ℤ) = a1 - c1 := by omega
      have hb : (2 * ((b1 - d1) / 2) : ℤ) = b1 - d1 := by omega
      have ha' : (2 : ℝ) * (((a1 - c1) / 2 : ℤ) : ℝ) = (a1 : ℝ) - (c1 : ℝ) := by exact_mod_cast ha
      have hb' : (2 : ℝ) * (((b1 - d1) / 2 : ℤ) : ℝ) = (b1 : ℝ) - (d1 : ℝ) := by exact_mod_cast hb
      ext
      · change (pairOfEuc8 x 1).1 - (pairOfEuc8 y 1).1 = _; simp only [eisenPair]; linarith
      · change (pairOfEuc8 x 1).2 - (pairOfEuc8 y 1).2 = _; simp only [eisenPair]
        have hsub : 2 * ((pairOfEuc8 x 1).2 - (pairOfEuc8 y 1).2) = ((b1 : ℝ) - (d1 : ℝ)) * Real.sqrt 3 / 2 := by linarith
        rw [← hb'] at hsub; linarith
    have h2_eq : pairOfEuc8 (x - y) 2 = eisenPair ((a2 - c2) / 2) ((b2 - d2) / 2) := by
      have ha : (2 * ((a2 - c2) / 2) : ℤ) = a2 - c2 := by omega
      have hb : (2 * ((b2 - d2) / 2) : ℤ) = b2 - d2 := by omega
      have ha' : (2 : ℝ) * (((a2 - c2) / 2 : ℤ) : ℝ) = (a2 : ℝ) - (c2 : ℝ) := by exact_mod_cast ha
      have hb' : (2 : ℝ) * (((b2 - d2) / 2 : ℤ) : ℝ) = (b2 : ℝ) - (d2 : ℝ) := by exact_mod_cast hb
      ext
      · change (pairOfEuc8 x 2).1 - (pairOfEuc8 y 2).1 = _; simp only [eisenPair]; linarith
      · change (pairOfEuc8 x 2).2 - (pairOfEuc8 y 2).2 = _; simp only [eisenPair]
        have hsub : 2 * ((pairOfEuc8 x 2).2 - (pairOfEuc8 y 2).2) = ((b2 : ℝ) - (d2 : ℝ)) * Real.sqrt 3 / 2 := by linarith
        rw [← hb'] at hsub; linarith
    refine ⟨fun j => ?_, ?_⟩
    · rw [hw_pair j]
      have hFin4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
      rcases hFin4 j with rfl | rfl | rfl | rfl
      · simp only [Fin.reduceEq, ↓reduceIte, h0_eq]; exact eisenPair_mem _ _
      · simp only [Fin.reduceEq, ↓reduceIte, h1_eq]; exact eisenPair_mem _ _
      · simp only [Fin.reduceEq, ↓reduceIte, h2_eq]; exact eisenPair_mem _ _
      · simp only [↓reduceIte]; exact eisensteinO_zero
    · rw [hw_pair 0, hw_pair 1, hw_pair 2]
      simp only [Fin.reduceEq, ↓reduceIte, h0_eq, h1_eq, h2_eq]
      have : eisenPair ((a0 - c0) / 2 + (a1 - c1) / 2 + (a2 - c2) / 2)
          ((b0 - d0) / 2 + (b1 - d1) / 2 + (b2 - d2) / 2) ∈ twoEisensteinO := by
        rw [twoEisensteinO_iff]; exact ⟨hsumA, hsumB⟩
      convert this using 1
      ext <;> (simp only [eisenPair]; push_cast; ring)
  · intro j
    have hs0 := fin24.symm_apply_apply (0, j.castSucc)
    have hs1 := fin24.symm_apply_apply (1, j.castSucc)
    have hne : j.castSucc ≠ 3 := Fin.ne_of_lt (show j.castSucc < 3 from j.2)
    ext
    · change _ = if (fin24.symm (fin24 (0, j.castSucc))).2 = 3 then _ else _; rw [hs0]; simp [hne, pairOfEuc8]
    · change _ = if (fin24.symm (fin24 (1, j.castSucc))).2 = 3 then _ else _; rw [hs1]; simp [hne, pairOfEuc8]

/-! ### 3. Canonical Representatives `atomBasePt ω` and Local Stabilizer Classification -/

noncomputable def excBasePt (e : Fin 2) : Euc 8 :=
  WithLp.toLp 2 (fun idx =>
    let p := fin24.symm idx
    if p.2 = 3 then 0
    else if e = 1 ∧ p.2 = 0 then (if p.1 = 0 then 1 else Real.sqrt 3 / 2)
    else (if p.1 = 0 then 1 / 2 else 0))

lemma pairOfEuc8_excBasePt (e : Fin 2) (j : Fin 4) :
    pairOfEuc8 (excBasePt e) j =
      if j = 3 then (0, 0)
      else if e = 1 ∧ j = 0 then (1, Real.sqrt 3 / 2)
      else (1 / 2, 0) := by
  have hs0 := fin24.symm_apply_apply (0, j)
  have hs1 := fin24.symm_apply_apply (1, j)
  ext
  · change (if (fin24.symm (fin24 (0, j))).2 = 3 then _ else _) = _
    rw [hs0]; by_cases h3 : j = 3; · simp [h3]
    · by_cases he : e = 1 ∧ j = 0 <;> simp [h3, he]
  · change (if (fin24.symm (fin24 (1, j))).2 = 3 then _ else _) = _
    rw [hs1]; by_cases h3 : j = 3; · simp [h3]
    · by_cases he : e = 1 ∧ j = 0 <;> simp [h3, he]

lemma excBasePt_isExc (e : Fin 2) : isExcPt (excBasePt e) := by
  have hFin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hFin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  refine ⟨fun j => ?_, ?_, ?_, ?_⟩
  · rcases hFin3 j with rfl | rfl | rfl <;> rcases hFin2 e with rfl | rfl <;>
      simp only [pairOfEuc8_excBasePt, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceEq, and_true, and_false, ↓reduceIte]
    · exact ⟨1, 0, by norm_num, by norm_num⟩
    · exact ⟨1, 2, by norm_num, by ring⟩
    · exact ⟨1, 0, by norm_num, by norm_num⟩
    · exact ⟨1, 0, by norm_num, by norm_num⟩
    · exact ⟨1, 0, by norm_num, by norm_num⟩
    · exact ⟨1, 0, by norm_num, by norm_num⟩
  · rcases hFin2 e with rfl | rfl <;> simp only [pairOfEuc8_excBasePt, Fin.reduceEq, and_true, ↓reduceIte]
    · refine ⟨(0, 0), eisensteinO_zero, by ext <;> norm_num⟩
    · refine ⟨eisenPair 0 1, eisenPair_mem 0 1, by ext <;> (simp [eisenPair]; try ring)⟩
  · rcases hFin2 e with rfl | rfl <;> simp only [pairOfEuc8_excBasePt, Fin.reduceEq, and_true, ↓reduceIte]
    · refine ⟨(0, 0), eisensteinO_zero, by ext <;> norm_num⟩
    · refine ⟨eisenPair 0 1, eisenPair_mem 0 1, by ext <;> (simp [eisenPair]; try ring)⟩
  · rcases hFin2 e with rfl | rfl <;> simp only [pairOfEuc8_excBasePt, Fin.reduceEq, and_true, ↓reduceIte]
    · intro h
      have h1 : eisenPair 1 0 ∈ twoEisensteinO := by convert h using 1; ext <;> simp [eisenPair]
      rcases (twoEisensteinO_iff 1 0).mp h1 with ⟨hd, _⟩; omega
    · intro h
      have h1 : eisenPair 1 2 ∈ twoEisensteinO := by convert h using 1; ext <;> (simp [eisenPair]; try ring)
      rcases (twoEisensteinO_iff 1 2).mp h1 with ⟨hd, _⟩; omega

lemma excBasePt_orb (e : Fin 2) :
    excPlaneCoord (excBasePt_isExc e) = ((1, 0), if e = 0 then (0, 0) else (0, 1)) ∧
    excOrbOf (excPlaneCoord (excBasePt_isExc e)) = e := by
  have hFin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases hFin2 e with rfl | rfl
  · have hc := excPlaneCoord_eq_of_coords (excBasePt_isExc 0) (a0 := 1) (b0 := 0) (a1 := 1) (b1 := 0) (a2 := 1) (b2 := 0)
      (by simp [pairOfEuc8_excBasePt, eisenPair])
      (by simp [pairOfEuc8_excBasePt, eisenPair])
      (by simp [pairOfEuc8_excBasePt, eisenPair])
    rw [hc]; exact ⟨by decide, by decide⟩
  · have hc := excPlaneCoord_eq_of_coords (excBasePt_isExc 1) (a0 := 1) (b0 := 2) (a1 := 1) (b1 := 0) (a2 := 1) (b2 := 0)
      (by ext <;> (simp [pairOfEuc8_excBasePt, eisenPair]; try ring))
      (by simp [pairOfEuc8_excBasePt, eisenPair])
      (by simp [pairOfEuc8_excBasePt, eisenPair])
    rw [hc]; exact ⟨by decide, by decide⟩

private lemma q2_span : ∀ a b x : Q2, a ≠ 0 → b ≠ 0 → a ≠ b → x = 0 ∨ x = a ∨ x = b ∨ x = a + b := by
  have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨x1, x2⟩ ha0 hb0 hab
  rcases hZ2 a1 with rfl | rfl <;> rcases hZ2 a2 with rfl | rfl <;>
    rcases hZ2 b1 with rfl | rfl <;> rcases hZ2 b2 with rfl | rfl <;>
    rcases hZ2 x1 with rfl | rfl <;> rcases hZ2 x2 with rfl | rfl <;>
    first | exact absurd rfl ha0 | exact absurd rfl hb0 | exact absurd rfl hab | decide

set_option maxHeartbeats 600000 in
/-- Every single-block point `x` with local stabilizer `H ≤ K_1 × Q` (coming from a maximal finite subgroup
of a split `C_6` subwreath) either lies in `isBinPt`, or `isTernPt`, or `isExcPt` with full `Q`-stabilizer,
OR admits a nonzero-shift `d` fixed by ALL of `H` such that `x + d ∈ (1/2) L_1`! -/
lemma single_block_local_dichotomy (x : Euc 8) (H : Subgroup (Orth 8))
    (hHsub : ∀ h ∈ H, h ∈ Subgroup.closure ({c6ScalarZeta6} : Set (Orth 8)) ⊔ c6KleinQ)
    (hHfix : ∀ h ∈ H, h x - x ∈ c6BlockLatticeL1) :
    isBinPt x ∨ isTernPt x ∨
    (isExcPt x ∧ ∀ q : Q2, qOrth q ∈ H) ∨
    (∃ d : Euc 8, (∀ h ∈ H, h d = d) ∧ isBinPt (x + d)) := by
  -- Helper: check if H contains a nonidentity element of C_6 = closure {c6ScalarZeta6}
  by_cases hK1 : ∃ m : Fin 6, m ≠ 0 ∧ c6ScalarZeta6 ^ m.1 ∈ H
  · rcases hK1 with ⟨m, hmne, hmH⟩
    have hfix := hHfix _ hmH
    -- If m is 3 (-I): -2x ∈ L_1 => 2x ∈ L_1 (isBinPt x)!
    -- If m is 2 or 4: (ζ_6^2 - 1) x ∈ L_1 => either x ∈ L_1 (isBinPt x) or isTernPt x!
    -- If m is 1 or 5: h^3 = -I ∈ H => isBinPt x!
    fin_cases m
    · exact absurd rfl hmne
    · left -- m = 1 => m^3 = 3 ∈ H
      have h3H : c6ScalarZeta6 ^ 3 ∈ H := by
        have := H.pow_mem hmH 3; simpa [← pow_mul] using this
      have h3f := hHfix _ h3H
      have hneg : (c6ScalarZeta6 ^ 3) x = -x := by
        apply c6_pair_ext; intro j; rw [pairOfEuc8_c6ScalarZeta6_pow]; ext <;> simp [cMul, zeta6Pow, pairOfEuc8]
      have h2x : (2 : ℝ) • x = -((c6ScalarZeta6 ^ 3) x - x) := by rw [hneg]; module
      rw [isBinPt, h2x]; exact c6BlockLatticeL1_neg h3f
    · by_cases hxL : x ∈ c6BlockLatticeL1
      · left; show (2 : ℝ) • x ∈ c6BlockLatticeL1; rw [two_smul]; exact c6BlockLatticeL1_add hxL hxL
      · right; left; exact ⟨hfix, hxL⟩
    · left
      have hneg : (c6ScalarZeta6 ^ 3) x = -x := by
        apply c6_pair_ext; intro j; rw [pairOfEuc8_c6ScalarZeta6_pow]; ext <;> simp [cMul, zeta6Pow, pairOfEuc8]
      have h2x : (2 : ℝ) • x = -((c6ScalarZeta6 ^ 3) x - x) := by rw [hneg]; module
      rw [isBinPt, h2x]; exact c6BlockLatticeL1_neg hfix
    · -- m = 4 => h^2 = c6ScalarZeta6 ^ 2 ∈ H!
      have h2H : c6ScalarZeta6 ^ 2 ∈ H := by
        have := H.pow_mem hmH 2
        rw [← pow_mul, c6ScalarZeta6_pow_mod6] at this; exact this
      have h2f := hHfix _ h2H
      by_cases hxL : x ∈ c6BlockLatticeL1
      · left; show (2 : ℝ) • x ∈ c6BlockLatticeL1; rw [two_smul]; exact c6BlockLatticeL1_add hxL hxL
      · right; left; exact ⟨h2f, hxL⟩
    · left -- m = 5 => h^3 = c6ScalarZeta6 ^ 3 ∈ H!
      have h3H : c6ScalarZeta6 ^ 3 ∈ H := by
        have := H.pow_mem hmH 3
        rw [← pow_mul, c6ScalarZeta6_pow_mod6] at this; exact this
      have h3f := hHfix _ h3H
      have hneg : (c6ScalarZeta6 ^ 3) x = -x := by
        apply c6_pair_ext; intro j; rw [pairOfEuc8_c6ScalarZeta6_pow]; ext <;> simp [cMul, zeta6Pow, pairOfEuc8]
      have h2x : (2 : ℝ) • x = -((c6ScalarZeta6 ^ 3) x - x) := by rw [hneg]; module
      rw [isBinPt, h2x]; exact c6BlockLatticeL1_neg h3f
  · -- H ∩ C_6 = {1}! So every h ∈ H has m ∈ {0, 3}, i.e., h = qOrth q or h = (-1) • qOrth q!
    push Not at hK1
    have hH_m03 : ∀ h ∈ H, ∃ q : Q2, h = qOrth q ∨ h = c6ScalarZeta6 ^ 3 * qOrth q := by
      intro h hh
      rcases (mem_c6K1_sup_Q_iff h).mp (hHsub h hh) with ⟨m, q, rfl⟩
      have hsq : c6ScalarZeta6 ^ ((2 * m.1) % 6) ∈ H := by
        have h2 := H.mul_mem hh hh
        have hcomm : qOrth q * c6ScalarZeta6 ^ m.1 = c6ScalarZeta6 ^ m.1 * qOrth q := by
          induction m.1 with
          | zero => simp
          | succ r ih => rw [pow_succ', ← mul_assoc, qOrth_comm_zeta6, mul_assoc, ih, ← mul_assoc]
        have hqq : qOrth q * qOrth q = 1 := by
          rw [← qOrth_add]; have : q + q = 0 := by rcases q with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
          rw [this, qOrth_zero]
        have heq : (c6ScalarZeta6 ^ m.1 * qOrth q) * (c6ScalarZeta6 ^ m.1 * qOrth q) =
            c6ScalarZeta6 ^ ((2 * m.1) % 6) := by
          calc _ = (c6ScalarZeta6 ^ m.1 * c6ScalarZeta6 ^ m.1) * (qOrth q * qOrth q) := by
                rw [mul_assoc, ← mul_assoc (qOrth q), hcomm]; group
            _ = c6ScalarZeta6 ^ (2 * m.1) := by rw [hqq, mul_one, ← pow_add, two_mul]
            _ = _ := c6ScalarZeta6_pow_mod6 _
        rwa [← heq]
      have hm03 : m = 0 ∨ m = 3 := by
        by_contra hnot
        have hne : (⟨(2 * m.1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) ≠ 0 := by
          fin_cases m <;> simp_all
        exact hK1 ⟨(2 * m.1) % 6, Nat.mod_lt _ (by decide)⟩ hne hsq
      rcases hm03 with rfl | rfl
      · exact ⟨q, Or.inl (by simp)⟩
      · exact ⟨q, Or.inr rfl⟩
    -- Helper to build a vector d setting chosen coordinates S ⊆ Fin 4 to -x_j (so x + d vanishes on S)
    let zeroOut : (Fin 4 → Bool) → Euc 8 := fun S =>
      WithLp.toLp 2 (fun idx => if S (fin24.symm idx).2 then -x idx else 0)
    have hzo_pair : ∀ (S : Fin 4 → Bool) (j : Fin 4),
        pairOfEuc8 (zeroOut S) j = if S j then (-(pairOfEuc8 x j).1, -(pairOfEuc8 x j).2) else (0, 0) := by
      intro S j
      have hs0 := fin24.symm_apply_apply (0, j)
      have hs1 := fin24.symm_apply_apply (1, j)
      ext
      · change (if S (fin24.symm (fin24 (0, j))).2 then _ else _) = _; rw [hs0]; split_ifs <;> rfl
      · change (if S (fin24.symm (fin24 (1, j))).2 then _ else _) = _; rw [hs1]; split_ifs <;> rfl
    have hzo_add : ∀ (S : Fin 4 → Bool) (j : Fin 4),
        pairOfEuc8 (x + zeroOut S) j = if S j then (0, 0) else pairOfEuc8 x j := by
      intro S j
      change ((pairOfEuc8 x j).1 + (pairOfEuc8 (zeroOut S) j).1,
              (pairOfEuc8 x j).2 + (pairOfEuc8 (zeroOut S) j).2) = _
      rw [hzo_pair]; split_ifs <;> ext <;> simp
    have hzo_fix : ∀ (S : Fin 4 → Bool) (h : Orth 8) (q : Q2) (eps : ℤ),
        (h = qOrth q ∧ eps = 1 ∨ h = c6ScalarZeta6 ^ 3 * qOrth q ∧ eps = -1) →
        (∀ j : Fin 4, S j = true → eps * qSign q j = 1) →
        h (zeroOut S) = zeroOut S := by
      intro S h q eps hspec hS
      apply c6_pair_ext; intro j
      rcases hspec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [pairOfEuc8_qOrth, hzo_pair]
        by_cases hSj : S j = true
        · have hs1 : qSign q j = 1 := by simpa using hS j hSj
          simp [hSj, hs1]
        · simp [hSj]
      · change pairOfEuc8 ((c6ScalarZeta6 ^ 3) (qOrth q (zeroOut S))) j = _
        rw [pairOfEuc8_c6ScalarZeta6_pow, pairOfEuc8_qOrth, hzo_pair]
        by_cases hSj : S j = true
        · have hs1 : qSign q j = -1 := by have := hS j hSj; omega
          simp [hSj, hs1, cMul, zeta6Pow]
        · simp [hSj, cMul, zeta6Pow]
    -- Case split on whether ALL q ∈ Q2 have qOrth q ∈ H!
    by_cases hallQ : ∀ q : Q2, qOrth q ∈ H
    · -- All 4 elements of Q2 are in H! Notice no twisted (-1)*qOrth q can be in H (else -1 ∈ H)!
      have hno_twist : ∀ q : Q2, c6ScalarZeta6 ^ 3 * qOrth q ∉ H := by
        intro q hmem
        have hqinv : qOrth q ∈ H := hallQ q
        have h3 : c6ScalarZeta6 ^ 3 ∈ H := by
          have := H.mul_mem hmem hqinv
          have hqq : qOrth q * qOrth q = 1 := by
            rw [← qOrth_add]; have : q + q = 0 := by rcases q with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
            rw [this, qOrth_zero]
          simpa [mul_assoc, hqq] using this
        exact hK1 3 (by decide) h3
      have hqfix_L1 : ∀ q : Q2, qOrth q x - x ∈ c6BlockLatticeL1 := fun q => hHfix _ (hallQ q)
      -- From q = (0, 1) [negates 1, 2], q = (1, 0) [negates 0, 2], q = (1, 1) [negates 0, 1]:
      have h2x0 : (2 * (pairOfEuc8 x 0).1, 2 * (pairOfEuc8 x 0).2) ∈ eisensteinO := by
        have h := eisensteinO_neg ((hqfix_L1 (1, 0)).1 0)
        convert h using 1
        symm
        change (-((pairOfEuc8 (qOrth (1, 0) x) 0).1 - (pairOfEuc8 x 0).1),
                -((pairOfEuc8 (qOrth (1, 0) x) 0).2 - (pairOfEuc8 x 0).2)) = _
        rw [pairOfEuc8_qOrth, show qSign ((1 : ZMod 2), (0 : ZMod 2)) 0 = -1 from by decide]
        ext <;> (push_cast; ring)
      have h2x1 : (2 * (pairOfEuc8 x 1).1, 2 * (pairOfEuc8 x 1).2) ∈ eisensteinO := by
        have h := eisensteinO_neg ((hqfix_L1 (0, 1)).1 1)
        convert h using 1
        symm
        change (-((pairOfEuc8 (qOrth (0, 1) x) 1).1 - (pairOfEuc8 x 1).1),
                -((pairOfEuc8 (qOrth (0, 1) x) 1).2 - (pairOfEuc8 x 1).2)) = _
        rw [pairOfEuc8_qOrth, show qSign ((0 : ZMod 2), (1 : ZMod 2)) 1 = -1 from by decide]
        ext <;> (push_cast; ring)
      have h2x2 : (2 * (pairOfEuc8 x 2).1, 2 * (pairOfEuc8 x 2).2) ∈ eisensteinO := by
        have h := eisensteinO_neg ((hqfix_L1 (0, 1)).1 2)
        convert h using 1
        symm
        change (-((pairOfEuc8 (qOrth (0, 1) x) 2).1 - (pairOfEuc8 x 2).1),
                -((pairOfEuc8 (qOrth (0, 1) x) 2).2 - (pairOfEuc8 x 2).2)) = _
        rw [pairOfEuc8_qOrth, show qSign ((0 : ZMod 2), (1 : ZMod 2)) 2 = -1 from by decide]
        ext <;> (push_cast; ring)
      have hdiff01 : (2 * (pairOfEuc8 x 0).1 - 2 * (pairOfEuc8 x 1).1,
                      2 * (pairOfEuc8 x 0).2 - 2 * (pairOfEuc8 x 1).2) ∈ twoEisensteinO := by
        rcases (hqfix_L1 (1, 1)).2 with ⟨p, hp, hpeq⟩
        refine ⟨(-p.1 - 2 * (pairOfEuc8 x 1).1, -p.2 - 2 * (pairOfEuc8 x 1).2),
          eisensteinO_sub (eisensteinO_neg hp) h2x1, ?_⟩
        have hf := congrArg Prod.fst hpeq; have hs := congrArg Prod.snd hpeq
        dsimp only at hf hs
        simp only [pairOfEuc8, PiLp.sub_apply] at hf hs
        have hq0 := congrArg Prod.fst (pairOfEuc8_qOrth (1, 1) x 0)
        have hq0' := congrArg Prod.snd (pairOfEuc8_qOrth (1, 1) x 0)
        have hq1 := congrArg Prod.fst (pairOfEuc8_qOrth (1, 1) x 1)
        have hq1' := congrArg Prod.snd (pairOfEuc8_qOrth (1, 1) x 1)
        have hq2 := congrArg Prod.fst (pairOfEuc8_qOrth (1, 1) x 2)
        have hq2' := congrArg Prod.snd (pairOfEuc8_qOrth (1, 1) x 2)
        dsimp only at hq0 hq0' hq1 hq1' hq2 hq2'
        rw [show qSign ((1 : ZMod 2), (1 : ZMod 2)) 0 = -1 from by decide] at hq0 hq0'
        rw [show qSign ((1 : ZMod 2), (1 : ZMod 2)) 1 = -1 from by decide] at hq1 hq1'
        rw [show qSign ((1 : ZMod 2), (1 : ZMod 2)) 2 = 1 from by decide] at hq2 hq2'
        ext <;> (simp only [pairOfEuc8] at hq0 hq0' hq1 hq1' hq2 hq2' ⊢; push_cast at hq0 hq0' hq1 hq1' hq2 hq2'; linarith)
      have hdiff02 : (2 * (pairOfEuc8 x 0).1 - 2 * (pairOfEuc8 x 2).1,
                      2 * (pairOfEuc8 x 0).2 - 2 * (pairOfEuc8 x 2).2) ∈ twoEisensteinO := by
        rcases (hqfix_L1 (1, 0)).2 with ⟨p, hp, hpeq⟩
        refine ⟨(-p.1 - 2 * (pairOfEuc8 x 2).1, -p.2 - 2 * (pairOfEuc8 x 2).2),
          eisensteinO_sub (eisensteinO_neg hp) h2x2, ?_⟩
        have hf := congrArg Prod.fst hpeq; have hs := congrArg Prod.snd hpeq
        dsimp only at hf hs
        simp only [pairOfEuc8, PiLp.sub_apply] at hf hs
        have hq0 := congrArg Prod.fst (pairOfEuc8_qOrth (1, 0) x 0)
        have hq0' := congrArg Prod.snd (pairOfEuc8_qOrth (1, 0) x 0)
        have hq1 := congrArg Prod.fst (pairOfEuc8_qOrth (1, 0) x 1)
        have hq1' := congrArg Prod.snd (pairOfEuc8_qOrth (1, 0) x 1)
        have hq2 := congrArg Prod.fst (pairOfEuc8_qOrth (1, 0) x 2)
        have hq2' := congrArg Prod.snd (pairOfEuc8_qOrth (1, 0) x 2)
        dsimp only at hq0 hq0' hq1 hq1' hq2 hq2'
        rw [show qSign ((1 : ZMod 2), (0 : ZMod 2)) 0 = -1 from by decide] at hq0 hq0'
        rw [show qSign ((1 : ZMod 2), (0 : ZMod 2)) 1 = 1 from by decide] at hq1 hq1'
        rw [show qSign ((1 : ZMod 2), (0 : ZMod 2)) 2 = -1 from by decide] at hq2 hq2'
        ext <;> (simp only [pairOfEuc8] at hq0 hq0' hq1 hq1' hq2 hq2' ⊢; push_cast at hq0 hq0' hq1 hq1' hq2 hq2'; linarith)
      by_cases hr0 : (2 * (pairOfEuc8 x 0).1, 2 * (pairOfEuc8 x 0).2) ∈ twoEisensteinO
      · -- Shift x_3 to 0: (x_0, x_1, x_2, 0) ∈ (1/2) L_1!
        right; right; right
        let S3 : Fin 4 → Bool := fun i => decide (i = 3)
        refine ⟨zeroOut S3, fun h hh => ?_, ?_⟩
        · rcases hH_m03 h hh with ⟨q, rfl | rfl⟩
          · exact hzo_fix S3 _ q 1 (Or.inl ⟨rfl, rfl⟩) fun j hj => by
              have : j = 3 := of_decide_eq_true hj; subst this; rfl
          · exact absurd hh (hno_twist q)
        · show (2 : ℝ) • (x + zeroOut S3) ∈ c6BlockLatticeL1
          have h20 := hr0
          rcases h20 with ⟨p0, hp0, hp0eq⟩
          rcases hdiff01 with ⟨d01, hd01, hd01eq⟩
          rcases hdiff02 with ⟨d02, hd02, hd02eq⟩
          refine ⟨fun j => ?_, ?_⟩
          · change (2 * (pairOfEuc8 (x + zeroOut S3) j).1,
                    2 * (pairOfEuc8 (x + zeroOut S3) j).2) ∈ eisensteinO
            rw [hzo_add S3 j]
            fin_cases j
            · simpa [S3] using h2x0
            · simpa [S3] using h2x1
            · simpa [S3] using h2x2
            · simp [S3]; exact eisensteinO_zero
          · have h3p : (3 * p0.1 - d01.1 - d02.1, 3 * p0.2 - d01.2 - d02.2) ∈ eisensteinO := by
              convert eisensteinO_sub (eisensteinO_sub (eisensteinO_add (eisensteinO_add hp0 hp0) hp0) hd01) hd02 using 1
              ext <;> ring
            refine ⟨(3 * p0.1 - d01.1 - d02.1, 3 * p0.2 - d01.2 - d02.2), h3p, ?_⟩
            have h00 := congrArg Prod.fst hp0eq; have h01' := congrArg Prod.snd hp0eq
            have h10 := congrArg Prod.fst hd01eq; have h11' := congrArg Prod.snd hd01eq
            have h20' := congrArg Prod.fst hd02eq; have h21' := congrArg Prod.snd hd02eq
            dsimp only at h00 h01' h10 h11' h20' h21'
            change (2 * (pairOfEuc8 (x + zeroOut S3) 0).1 +
                    2 * (pairOfEuc8 (x + zeroOut S3) 1).1 +
                    2 * (pairOfEuc8 (x + zeroOut S3) 2).1,
                    2 * (pairOfEuc8 (x + zeroOut S3) 0).2 +
                    2 * (pairOfEuc8 (x + zeroOut S3) 1).2 +
                    2 * (pairOfEuc8 (x + zeroOut S3) 2).2) = _
            rw [hzo_add S3 0, hzo_add S3 1, hzo_add S3 2]
            simp only [S3, Fin.reduceEq, decide_false, Bool.false_eq_true, ↓reduceIte]
            ext <;> linarith
      · -- Exceptional Q-plane with full Q-stabilizer!
        right; right; left
        refine ⟨⟨fun j => ?_, hdiff01, hdiff02, hr0⟩, hallQ⟩
        fin_cases j
        · exact h2x0
        · exact h2x1
        · exact h2x2
    · -- Not all of Q2 is in H: ALWAYS exists a shift d fixed by all of H landing in (1/2) L_1!
      classical
      right; right; right
      -- Let S(j) = true iff ALL h ∈ H fix coordinate j! Then zeroOut S is fixed by ALL of H!
      -- Check that on the remaining (non-fixed) coordinates, 2*(x + zeroOut S) ∈ L_1!
      let S : Fin 4 → Bool := fun j =>
        decide (∀ h ∈ H, ∀ q : Q2, (h = qOrth q → qSign q j = 1) ∧
          (h = c6ScalarZeta6 ^ 3 * qOrth q → qSign q j = -1))
      refine ⟨zeroOut S, fun h hh => ?_, ?_⟩
      · rcases hH_m03 h hh with ⟨q, rfl | rfl⟩
        · exact hzo_fix S _ q 1 (Or.inl ⟨rfl, rfl⟩) fun j hj => by
            have := (of_decide_eq_true hj) _ hh q
            simpa using this.1 rfl
        · exact hzo_fix S _ q (-1) (Or.inr ⟨rfl, rfl⟩) fun j hj => by
            have := (of_decide_eq_true hj) _ hh q
            have hq1 := this.2 rfl; omega
      · -- Show 2 • (x + zeroOut S) ∈ L_1!
        -- For every j with S j = false, there exists h ∈ H negating coordinate j, forcing 2 * x_j ∈ 𝒪!
        have hneg_coord : ∀ j : Fin 4, S j = false →
            ∃ h ∈ H, ∃ q : Q2,
              (h = qOrth q ∧ qSign q j = -1 ∨ h = c6ScalarZeta6 ^ 3 * qOrth q ∧ qSign q j = 1) ∧
              (pairOfEuc8 (h x) j = (-(pairOfEuc8 x j).1, -(pairOfEuc8 x j).2)) := by
          intro j hj
          have hnot : ¬ (∀ h ∈ H, ∀ q : Q2, (h = qOrth q → qSign q j = 1) ∧
              (h = c6ScalarZeta6 ^ 3 * qOrth q → qSign q j = -1)) := of_decide_eq_false hj
          have hnot' : ∃ h ∈ H, ∃ q : Q2, (h = qOrth q ∧ qSign q j ≠ 1) ∨
              (h = c6ScalarZeta6 ^ 3 * qOrth q ∧ qSign q j ≠ -1) := by
            by_contra hno
            apply hnot; intro h hh q
            refine ⟨fun heq => ?_, fun heq => ?_⟩
            · by_contra hne; exact hno ⟨h, hh, q, Or.inl ⟨heq, hne⟩⟩
            · by_contra hne; exact hno ⟨h, hh, q, Or.inr ⟨heq, hne⟩⟩
          rcases hnot' with ⟨h, hh, q, hq⟩
          refine ⟨h, hh, q, ?_, ?_⟩
          · rcases hq with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
            · exact Or.inl ⟨rfl, (qSign_sq q j).resolve_left hne⟩
            · exact Or.inr ⟨rfl, (qSign_sq q j).resolve_right hne⟩
          · rcases hq with ⟨rfl, hne⟩ | ⟨rfl, hne⟩
            · have hs : qSign q j = -1 := (qSign_sq q j).resolve_left hne
              rw [pairOfEuc8_qOrth, hs]; ext <;> simp
            · have hs : qSign q j = 1 := (qSign_sq q j).resolve_right hne
              change pairOfEuc8 ((c6ScalarZeta6 ^ 3) (qOrth q x)) j = _
              rw [pairOfEuc8_c6ScalarZeta6_pow, pairOfEuc8_qOrth, hs]
              ext <;> simp [cMul, zeta6Pow]
        have h2j_mem : ∀ j : Fin 4,
            (2 * (pairOfEuc8 (x + zeroOut S) j).1, 2 * (pairOfEuc8 (x + zeroOut S) j).2) ∈ eisensteinO := by
          intro j
          rw [hzo_add]
          cases hSj : S j
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rcases hneg_coord j hSj with ⟨h, hh, _, _, hneg⟩
            have hL := eisensteinO_neg ((hHfix h hh).1 j)
            convert hL using 1
            symm
            change (-((pairOfEuc8 (h x) j).1 - (pairOfEuc8 x j).1),
                    -((pairOfEuc8 (h x) j).2 - (pairOfEuc8 x j).2)) = _
            rw [hneg]; ext <;> ring
          · simp only [↓reduceIte, mul_zero]; exact eisensteinO_zero
        refine ⟨h2j_mem, ?_⟩
        -- Check the sum of the first 3 coordinates of 2 • (x + zeroOut S) lies in 2𝒪!
        -- Notice how many of S 0, S 1, S 2 are false (0, 1, 2, or 3):
        -- It CANNOT be 3 (unless some twisted element is in H, in which case EVERY negated coordinate has 2 x_j ∈ 2𝒪?
        -- WAIT: check if S 0 = S 1 = S 2 = false can happen when ¬ hallQ!)
        -- If S 0 = S 1 = S 2 = false:
        -- Since ¬ hallQ, either some twisted (-1)*q_1 ∈ H (which negates 1 of {0,1,2}), or H ≤ Q2 is a proper subgroup!
        -- Proper subgroup of Q2 has size 1 or 2, so at least 1 of {0, 1, 2} is FIXED by all of H (S c = true)!
        -- And if H contains a twisted element (-1)*q_1 (q_1 ≠ 0), and ALSO a distinct untwisted q_2 ≠ 0:
        --   Wait: if q_2 = q_1, then (-1) = ((-1)*q_1)*q_1 ∈ H, contradiction!
        --   If q_2 ≠ q_1, then the unique coord c fixed by q_2 is negated by q_1, so FIXED by (-1)*q_1 -> S c = true!!
        --   And if H has NO untwisted q ≠ 0 (only {1, (-1)*q_1}), then the 2 coords negated by q_1 are FIXED by (-1)*q_1!
        -- THEREFORE AT LEAST ONE OF S 0, S 1, S 2 IS ALWAYS `true`!!
        have hex_true : S 0 = true ∨ S 1 = true ∨ S 2 = true := by
          have hprop : ∀ (t01 t10 t11 f01 f10 f11 : Prop),
              ¬(t01 ∧ t10) → ¬(t01 ∧ t11) → ¬(t10 ∧ t11) →
              ¬(t01 ∧ f01) → ¬(t10 ∧ f10) → ¬(t11 ∧ f11) →
              (f01 → f10 → t11) → (f01 → f11 → t10) → (f10 → f11 → t01) →
              (¬t10 ∧ ¬t11 ∧ ¬f01) ∨ (¬t01 ∧ ¬t11 ∧ ¬f10) ∨ (¬t01 ∧ ¬t10 ∧ ¬f11) := by
            intro t01 t10 t11 f01 f10 f11 h1 h2 h3 h4 h5 h6 h7 _ _
            by_cases ht01 : t01
            · exact Or.inl ⟨fun h => h1 ⟨ht01, h⟩, fun h => h2 ⟨ht01, h⟩, fun h => h4 ⟨ht01, h⟩⟩
            · by_cases ht10 : t10
              · exact Or.inr (Or.inl ⟨ht01, fun h => h3 ⟨ht10, h⟩, fun h => h5 ⟨ht10, h⟩⟩)
              · by_cases ht11 : t11
                · exact Or.inr (Or.inr ⟨ht01, ht10, fun h => h6 ⟨ht11, h⟩⟩)
                · by_cases hf01 : f01
                  · exact Or.inr (Or.inl ⟨ht01, ht11, fun h => ht11 (h7 hf01 h)⟩)
                  · exact Or.inl ⟨ht10, ht11, hf01⟩
          have hcomm3 : ∀ a : Q2, qOrth a * c6ScalarZeta6 ^ 3 = c6ScalarZeta6 ^ 3 * qOrth a := fun a => by
            have h1 := qOrth_comm_zeta6 a
            have h2 : qOrth a * (c6ScalarZeta6 * c6ScalarZeta6) = (c6ScalarZeta6 * c6ScalarZeta6) * qOrth a := by
              rw [← mul_assoc, h1, mul_assoc, h1, ← mul_assoc]
            rw [show c6ScalarZeta6 ^ 3 = c6ScalarZeta6 * (c6ScalarZeta6 * c6ScalarZeta6) by rw [pow_succ', pow_two]]
            rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc]
          have hmul_TT : ∀ a b : Q2, qOrth a ∈ H → qOrth b ∈ H → qOrth (a + b) ∈ H := fun a b ha hb => by
            rw [qOrth_add]; exact H.mul_mem ha hb
          have hmul_FF : ∀ a b : Q2, c6ScalarZeta6 ^ 3 * qOrth a ∈ H → c6ScalarZeta6 ^ 3 * qOrth b ∈ H →
              qOrth (a + b) ∈ H := fun a b ha hb => by
            have h6 : c6ScalarZeta6 ^ 3 * c6ScalarZeta6 ^ 3 = 1 := by rw [← pow_add]; exact c6ScalarZeta6_pow6
            have heq : (c6ScalarZeta6 ^ 3 * qOrth a) * (c6ScalarZeta6 ^ 3 * qOrth b) = qOrth (a + b) := by
              calc _ = (c6ScalarZeta6 ^ 3 * c6ScalarZeta6 ^ 3) * (qOrth a * qOrth b) := by
                    rw [mul_assoc, ← mul_assoc (qOrth a), hcomm3 a]; group
                _ = qOrth (a + b) := by rw [h6, one_mul, qOrth_add]
            exact heq ▸ H.mul_mem ha hb
          have hmul_TF : ∀ a b : Q2, qOrth a ∈ H → c6ScalarZeta6 ^ 3 * qOrth b ∈ H →
              c6ScalarZeta6 ^ 3 * qOrth (a + b) ∈ H := fun a b ha hb => by
            have heq : qOrth a * (c6ScalarZeta6 ^ 3 * qOrth b) = c6ScalarZeta6 ^ 3 * qOrth (a + b) := by
              rw [← mul_assoc, hcomm3 a, mul_assoc, ← qOrth_add]
            exact heq ▸ H.mul_mem ha hb
          have hno0F : c6ScalarZeta6 ^ 3 * qOrth 0 ∉ H := by
            rw [qOrth_zero, mul_one]; exact hK1 3 (by decide)
          have h00 : qOrth 0 ∈ H := by rw [qOrth_zero]; exact H.one_mem
          have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          have hnot_all4 : ∀ a b : Q2, a ≠ 0 → b ≠ 0 → a ≠ b → ¬ (qOrth a ∈ H ∧ qOrth b ∈ H) := by
            intro a b ha0 hb0 hab ⟨ha, hb⟩
            apply hallQ; intro x
            rcases q2_span a b x ha0 hb0 hab with rfl | rfl | rfl | rfl
            · exact h00
            · exact ha
            · exact hb
            · exact hmul_TT a b ha hb
          have hno_TF0 : ∀ a : Q2, ¬ (qOrth a ∈ H ∧ c6ScalarZeta6 ^ 3 * qOrth a ∈ H) := by
            intro a ⟨ha, hfa⟩
            have hsum0 : a + a = 0 := by rcases a with ⟨x, y⟩; rcases hZ2 x with rfl | rfl <;> rcases hZ2 y with rfl | rfl <;> decide
            exact hno0F (hsum0 ▸ hmul_TF a a ha hfa)
          have hres := hprop
            (qOrth ((0 : ZMod 2), (1 : ZMod 2)) ∈ H)
            (qOrth ((1 : ZMod 2), (0 : ZMod 2)) ∈ H)
            (qOrth ((1 : ZMod 2), (1 : ZMod 2)) ∈ H)
            (c6ScalarZeta6 ^ 3 * qOrth ((0 : ZMod 2), (1 : ZMod 2)) ∈ H)
            (c6ScalarZeta6 ^ 3 * qOrth ((1 : ZMod 2), (0 : ZMod 2)) ∈ H)
            (c6ScalarZeta6 ^ 3 * qOrth ((1 : ZMod 2), (1 : ZMod 2)) ∈ H)
            (hnot_all4 (0, 1) (1, 0) (by decide) (by decide) (by decide))
            (hnot_all4 (0, 1) (1, 1) (by decide) (by decide) (by decide))
            (hnot_all4 (1, 0) (1, 1) (by decide) (by decide) (by decide))
            (hno_TF0 (0, 1))
            (hno_TF0 (1, 0))
            (hno_TF0 (1, 1))
            (fun h1 h2 => hmul_FF (0, 1) (1, 0) h1 h2)
            (fun h1 h2 => hmul_FF (0, 1) (1, 1) h1 h2)
            (fun h1 h2 => hmul_FF (1, 0) (1, 1) h1 h2)
          rcases hres with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · left; exact decide_eq_true (fun h hh q => by
              rcases q with ⟨qa, qb⟩; rcases hZ2 qa with rfl | rfl <;> rcases hZ2 qb with rfl | rfl
              · exact ⟨fun _ => rfl, fun heq => absurd (heq ▸ hh) hno0F⟩
              · exact ⟨fun _ => rfl, fun heq => absurd (heq ▸ hh) h3⟩
              · exact ⟨fun heq => absurd (heq ▸ hh) h1, fun _ => by decide⟩
              · exact ⟨fun heq => absurd (heq ▸ hh) h2, fun _ => by decide⟩)
          · right; left; exact decide_eq_true (fun h hh q => by
              rcases q with ⟨qa, qb⟩; rcases hZ2 qa with rfl | rfl <;> rcases hZ2 qb with rfl | rfl
              · exact ⟨fun _ => rfl, fun heq => absurd (heq ▸ hh) hno0F⟩
              · exact ⟨fun heq => absurd (heq ▸ hh) h1, fun _ => by decide⟩
              · exact ⟨fun _ => rfl, fun heq => absurd (heq ▸ hh) h3⟩
              · exact ⟨fun heq => absurd (heq ▸ hh) h2, fun _ => by decide⟩)
          · right; right; exact decide_eq_true (fun h hh q => by
              rcases q with ⟨qa, qb⟩; rcases hZ2 qa with rfl | rfl <;> rcases hZ2 qb with rfl | rfl
              · exact ⟨fun _ => rfl, fun heq => absurd (heq ▸ hh) hno0F⟩
              · exact ⟨fun heq => absurd (heq ▸ hh) h1, fun _ => by decide⟩
              · exact ⟨fun heq => absurd (heq ▸ hh) h2, fun _ => by decide⟩
              · exact ⟨fun _ => rfl, fun heq => absurd (heq ▸ hh) h3⟩)
        have hFin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
        have hq_prod3 : ∀ (q : Q2) (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
            qSign q c.castSucc * qSign q a.castSucc * qSign q b.castSucc = 1 := by decide
        have hFin3_cases : ∀ (a b c i : Fin 3), a ≠ b → a ≠ c → b ≠ c → i ≠ a → i = b ∨ i = c := by decide
        have hsum_pair_L1 : ∀ (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c → S c.castSucc = true →
            ((if S a.castSucc then 0 else 2 * (pairOfEuc8 x a.castSucc).1) +
             (if S b.castSucc then 0 else 2 * (pairOfEuc8 x b.castSucc).1),
             (if S a.castSucc then 0 else 2 * (pairOfEuc8 x a.castSucc).2) +
             (if S b.castSucc then 0 else 2 * (pairOfEuc8 x b.castSucc).2)) ∈ twoEisensteinO := by
          intro a b c hab hac hbc hSc
          have hsingle_2O : ∀ j : Fin 3, S j.castSucc = false →
              (∀ h ∈ H, (pairOfEuc8 (h x) j.castSucc = (-(pairOfEuc8 x j.castSucc).1, -(pairOfEuc8 x j.castSucc).2)) →
                (∀ i : Fin 3, i ≠ j → pairOfEuc8 (h x) i.castSucc = pairOfEuc8 x i.castSucc) →
                (2 * (pairOfEuc8 x j.castSucc).1, 2 * (pairOfEuc8 x j.castSucc).2) ∈ twoEisensteinO) := by
            intro j _ h hh hneg hfix_other
            rcases (hHfix h hh).2 with ⟨p, hp, hpeq⟩
            refine ⟨(-p.1, -p.2), eisensteinO_neg hp, ?_⟩
            have hf := congrArg Prod.fst hpeq; have hs := congrArg Prod.snd hpeq
            dsimp only at hf hs
            have h0' : (pairOfEuc8 (h x - x) 0) = ((pairOfEuc8 (h x) 0).1 - (pairOfEuc8 x 0).1, (pairOfEuc8 (h x) 0).2 - (pairOfEuc8 x 0).2) := rfl
            have h1' : (pairOfEuc8 (h x - x) 1) = ((pairOfEuc8 (h x) 1).1 - (pairOfEuc8 x 1).1, (pairOfEuc8 (h x) 1).2 - (pairOfEuc8 x 1).2) := rfl
            have h2' : (pairOfEuc8 (h x - x) 2) = ((pairOfEuc8 (h x) 2).1 - (pairOfEuc8 x 2).1, (pairOfEuc8 (h x) 2).2 - (pairOfEuc8 x 2).2) := rfl
            rcases hFin3 j with rfl | rfl | rfl
            · have hf1 := hfix_other 1 (by decide); have hf2 := hfix_other 2 (by decide)
              simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] at hneg hf1 hf2 ⊢
              rw [h0', h1', h2', hneg, hf1, hf2] at hf hs
              ext <;> linarith
            · have hf0 := hfix_other 0 (by decide); have hf2 := hfix_other 2 (by decide)
              simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] at hneg hf0 hf2 ⊢
              rw [h0', h1', h2', hneg, hf0, hf2] at hf hs
              ext <;> linarith
            · have hf0 := hfix_other 0 (by decide); have hf1 := hfix_other 1 (by decide)
              simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] at hneg hf0 hf1 ⊢
              rw [h0', h1', h2', hneg, hf0, hf1] at hf hs
              ext <;> linarith
          have hpair_2O : ∀ (q : Q2), qOrth q ∈ H → qSign q c.castSucc = 1 →
              qSign q a.castSucc = -1 → qSign q b.castSucc = -1 →
              (2 * (pairOfEuc8 x a.castSucc).1 + 2 * (pairOfEuc8 x b.castSucc).1,
               2 * (pairOfEuc8 x a.castSucc).2 + 2 * (pairOfEuc8 x b.castSucc).2) ∈ twoEisensteinO := by
            intro q hqH hsc hsa hsb
            rcases (hHfix _ hqH).2 with ⟨p, hp, hpeq⟩
            refine ⟨(-p.1, -p.2), eisensteinO_neg hp, ?_⟩
            have hf := congrArg Prod.fst hpeq; have hs := congrArg Prod.snd hpeq
            dsimp only at hf hs
            have h0' : pairOfEuc8 (qOrth q x - x) 0 =
                (((qSign q 0 : ℝ) - 1) * (pairOfEuc8 x 0).1, ((qSign q 0 : ℝ) - 1) * (pairOfEuc8 x 0).2) := by
              change ((pairOfEuc8 (qOrth q x) 0).1 - (pairOfEuc8 x 0).1, (pairOfEuc8 (qOrth q x) 0).2 - (pairOfEuc8 x 0).2) = _
              rw [pairOfEuc8_qOrth]; ext <;> ring
            have h1' : pairOfEuc8 (qOrth q x - x) 1 =
                (((qSign q 1 : ℝ) - 1) * (pairOfEuc8 x 1).1, ((qSign q 1 : ℝ) - 1) * (pairOfEuc8 x 1).2) := by
              change ((pairOfEuc8 (qOrth q x) 1).1 - (pairOfEuc8 x 1).1, (pairOfEuc8 (qOrth q x) 1).2 - (pairOfEuc8 x 1).2) = _
              rw [pairOfEuc8_qOrth]; ext <;> ring
            have h2' : pairOfEuc8 (qOrth q x - x) 2 =
                (((qSign q 2 : ℝ) - 1) * (pairOfEuc8 x 2).1, ((qSign q 2 : ℝ) - 1) * (pairOfEuc8 x 2).2) := by
              change ((pairOfEuc8 (qOrth q x) 2).1 - (pairOfEuc8 x 2).1, (pairOfEuc8 (qOrth q x) 2).2 - (pairOfEuc8 x 2).2) = _
              rw [pairOfEuc8_qOrth]; ext <;> ring
            rw [h0', h1', h2'] at hf hs
            rcases hFin3 a with rfl | rfl | rfl <;> rcases hFin3 b with rfl | rfl | rfl <;> rcases hFin3 c with rfl | rfl | rfl <;>
              first
              | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
              | (simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] at hsc hsa hsb ⊢;
                 rw [hsc, hsa, hsb] at hf hs; norm_num at hf hs; ext <;> linarith)
          cases hSa : S a.castSucc <;> cases hSb : S b.castSucc
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rcases hneg_coord a.castSucc hSa with ⟨ha, hha, qa, ⟨rfl, hsa⟩ | ⟨rfl, hsa⟩, hnega⟩
            · have hsc : qSign qa c.castSucc = 1 := ((of_decide_eq_true hSc) _ hha qa).1 rfl
              have hsb : qSign qa b.castSucc = -1 := by
                have hp := hq_prod3 qa a b c hab hac hbc
                rcases qSign_sq qa b.castSucc with h | h <;> rw [hsc, hsa, h] at hp
                · norm_num at hp
                · exact h
              exact hpair_2O qa hha hsc hsa hsb
            · have hsc : qSign qa c.castSucc = -1 := ((of_decide_eq_true hSc) _ hha qa).2 rfl
              have hsb : qSign qa b.castSucc = -1 := by
                have hp := hq_prod3 qa a b c hab hac hbc
                rcases qSign_sq qa b.castSucc with h | h <;> rw [hsc, hsa, h] at hp
                · norm_num at hp
                · exact h
              have ha2O : (2 * (pairOfEuc8 x a.castSucc).1, 2 * (pairOfEuc8 x a.castSucc).2) ∈ twoEisensteinO := by
                refine hsingle_2O a hSa _ hha hnega fun i hi => ?_
                have hsi : qSign qa i.castSucc = -1 := by
                  rcases hFin3_cases a b c i hab hac hbc hi with rfl | rfl
                  · exact hsb
                  · exact hsc
                change pairOfEuc8 ((c6ScalarZeta6 ^ 3) (qOrth qa x)) i.castSucc = _
                rw [pairOfEuc8_c6ScalarZeta6_pow, pairOfEuc8_qOrth, hsi]; ext <;> simp [cMul, zeta6Pow]
              rcases hneg_coord b.castSucc hSb with ⟨hb, hhb, qb, ⟨rfl, hsb'⟩ | ⟨rfl, hsb'⟩, hnegb⟩
              · have hsc' : qSign qb c.castSucc = 1 := ((of_decide_eq_true hSc) _ hhb qb).1 rfl
                have hsa' : qSign qb a.castSucc = -1 := by
                  have hp := hq_prod3 qb a b c hab hac hbc
                  rcases qSign_sq qb a.castSucc with h | h <;> rw [hsc', hsb', h] at hp
                  · norm_num at hp
                  · exact h
                exact hpair_2O qb hhb hsc' hsa' hsb'
              · have hsc' : qSign qb c.castSucc = -1 := ((of_decide_eq_true hSc) _ hhb qb).2 rfl
                have hsa' : qSign qb a.castSucc = -1 := by
                  have hp := hq_prod3 qb a b c hab hac hbc
                  rcases qSign_sq qb a.castSucc with h | h <;> rw [hsc', hsb', h] at hp
                  · norm_num at hp
                  · exact h
                have hb2O : (2 * (pairOfEuc8 x b.castSucc).1, 2 * (pairOfEuc8 x b.castSucc).2) ∈ twoEisensteinO := by
                  refine hsingle_2O b hSb _ hhb hnegb fun i hi => ?_
                  have hsi : qSign qb i.castSucc = -1 := by
                    rcases hFin3_cases b a c i hab.symm hbc hac hi with rfl | rfl
                    · exact hsa'
                    · exact hsc'
                  change pairOfEuc8 ((c6ScalarZeta6 ^ 3) (qOrth qb x)) i.castSucc = _
                  rw [pairOfEuc8_c6ScalarZeta6_pow, pairOfEuc8_qOrth, hsi]; ext <;> simp [cMul, zeta6Pow]
                rcases ha2O with ⟨pa, hpa, hpae⟩; rcases hb2O with ⟨pb, hpb, hpbe⟩
                refine ⟨(pa.1 + pb.1, pa.2 + pb.2), eisensteinO_add hpa hpb, ?_⟩
                have hf1 := congrArg Prod.fst hpae; have hs1 := congrArg Prod.snd hpae
                have hf2 := congrArg Prod.fst hpbe; have hs2 := congrArg Prod.snd hpbe
                dsimp only at hf1 hs1 hf2 hs2
                ext <;> linarith
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            rcases hneg_coord a.castSucc hSa with ⟨ha, hha, _, _, hnega⟩
            refine hsingle_2O a hSa ha hha hnega fun i hi => ?_
            have hSi : S i.castSucc = true := by
              rcases hFin3_cases a b c i hab hac hbc hi with rfl | rfl
              · exact hSb
              · exact hSc
            rcases hH_m03 ha hha with ⟨qa, rfl | rfl⟩
            · have hs := ((of_decide_eq_true hSi) _ hha qa).1 rfl
              rw [pairOfEuc8_qOrth, hs]; ext <;> simp
            · have hs := ((of_decide_eq_true hSi) _ hha qa).2 rfl
              change pairOfEuc8 ((c6ScalarZeta6 ^ 3) (qOrth qa x)) i.castSucc = _
              rw [pairOfEuc8_c6ScalarZeta6_pow, pairOfEuc8_qOrth, hs]; ext <;> simp [cMul, zeta6Pow]
          · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
            rcases hneg_coord b.castSucc hSb with ⟨hb, hhb, _, _, hnegb⟩
            refine hsingle_2O b hSb hb hhb hnegb fun i hi => ?_
            have hSi : S i.castSucc = true := by
              rcases hFin3_cases b a c i hab.symm hbc hac hi with rfl | rfl
              · exact hSa
              · exact hSc
            rcases hH_m03 hb hhb with ⟨qb, rfl | rfl⟩
            · have hs := ((of_decide_eq_true hSi) _ hhb qb).1 rfl
              rw [pairOfEuc8_qOrth, hs]; ext <;> simp
            · have hs := ((of_decide_eq_true hSi) _ hhb qb).2 rfl
              change pairOfEuc8 ((c6ScalarZeta6 ^ 3) (qOrth qb x)) i.castSucc = _
              rw [pairOfEuc8_c6ScalarZeta6_pow, pairOfEuc8_qOrth, hs]; ext <;> simp [cMul, zeta6Pow]
          · simp only [↓reduceIte, add_zero]; exact ⟨(0, 0), eisensteinO_zero, by ext <;> norm_num⟩
        -- Apply hsum_pair_L1 using hex_true!
        change (2 * (pairOfEuc8 (x + zeroOut S) 0).1 + 2 * (pairOfEuc8 (x + zeroOut S) 1).1 +
                2 * (pairOfEuc8 (x + zeroOut S) 2).1,
                2 * (pairOfEuc8 (x + zeroOut S) 0).2 + 2 * (pairOfEuc8 (x + zeroOut S) 1).2 +
                2 * (pairOfEuc8 (x + zeroOut S) 2).2) ∈ twoEisensteinO
        rw [hzo_add, hzo_add, hzo_add]
        rcases hex_true with h0 | h1 | h2
        · have h := hsum_pair_L1 1 2 0 (by decide) (by decide) (by decide) h0
          convert h using 1
          simp only [h0, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl,
            ↓reduceIte, mul_zero, zero_add]
          ext <;> split_ifs <;> ring
        · have h := hsum_pair_L1 0 2 1 (by decide) (by decide) (by decide) h1
          convert h using 1
          simp only [h1, Fin.castSucc_zero, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl,
            ↓reduceIte, mul_zero, add_zero]
          ext <;> split_ifs <;> ring
        · have h := hsum_pair_L1 0 1 2 (by decide) (by decide) (by decide) h2
          convert h using 1
          simp only [h2, Fin.castSucc_zero, Fin.castSucc_one,
            ↓reduceIte, mul_zero, add_zero]
          ext <;> split_ifs <;> ring

end LebedevaOrbifolds.Proofs.C6Single
