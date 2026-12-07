module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Constructions
public import LebedevaOrbifolds.Proofs.Basics

@[expose] public section

/-!
# Example 2.7: Failure of Naive Weighted Fiber-Summing on `P3_1`

This module proves `ex_2_7_p31_obstruction`:
- `p31Group` is cocompact crystallographic and torsion-free (`M = 1`, `W = 8`).
- `p3Group` is cocompact crystallographic with `M = 3` and every maximal class 0-dimensional.
- Dropping the `z`-coordinate gives a surjection `q : p31Group →* p3Group` whose preimage
  above every maximal finite subgroup `FB ≤ p3Group` projects faithfully to a 1D cocompact
  crystallographic group `ΔF` with `M ΔF = 1` and `W ΔF = 2`.
- Hence `M p3Group * W (znGroup 1) = 3 * 2 = 6 < 8 = W p31Group`.
-/

namespace LebedevaOrbifolds.Proofs

open LebedevaOrbifolds

private lemma sq_sqrt3_p31 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma cube_sqrt3_p31 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  rw [pow_succ, sq_sqrt3_p31]

/-! ### 1. Normal form and properties of `p3Group = A_2 ⋊ C_3` -/

private lemma rot120_apply (x : Euc 2) :
    rot120 x = WithLp.toLp 2
      ![-(1 / 2 : ℝ) * x 0 - (Real.sqrt 3 / 2) * x 1,
        (Real.sqrt 3 / 2) * x 0 + -(1 / 2 : ℝ) * x 1] := by
  have hs0 : (finProdFinEquiv (m := 2) (n := 1)).symm 0 = (0, 0) := by decide
  have hs1 : (finProdFinEquiv (m := 2) (n := 1)).symm 1 = (1, 0) := by decide
  have he0 : finProdFinEquiv (m := 2) (n := 1) (0, 0) = 0 := by decide
  have he1 : finProdFinEquiv (m := 2) (n := 1) (1, 0) = 1 := by decide
  ext i
  fin_cases i
  · change (if ((finProdFinEquiv (m := 2) (n := 1)).symm 0).1 = 0 then
        -(1 / 2 : ℝ) * x (finProdFinEquiv (m := 2) (n := 1) (0, ((finProdFinEquiv (m := 2) (n := 1)).symm 0).2)) -
          Real.sqrt 3 / 2 * x (finProdFinEquiv (m := 2) (n := 1) (1, ((finProdFinEquiv (m := 2) (n := 1)).symm 0).2))
      else Real.sqrt 3 / 2 * x (finProdFinEquiv (m := 2) (n := 1) (0, ((finProdFinEquiv (m := 2) (n := 1)).symm 0).2)) +
        -(1 / 2 : ℝ) * x (finProdFinEquiv (m := 2) (n := 1) (1, ((finProdFinEquiv (m := 2) (n := 1)).symm 0).2))) = _
    rw [hs0]; simp [he0, he1]
  · change (if ((finProdFinEquiv (m := 2) (n := 1)).symm 1).1 = 0 then
        -(1 / 2 : ℝ) * x (finProdFinEquiv (m := 2) (n := 1) (0, ((finProdFinEquiv (m := 2) (n := 1)).symm 1).2)) -
          Real.sqrt 3 / 2 * x (finProdFinEquiv (m := 2) (n := 1) (1, ((finProdFinEquiv (m := 2) (n := 1)).symm 1).2))
      else Real.sqrt 3 / 2 * x (finProdFinEquiv (m := 2) (n := 1) (0, ((finProdFinEquiv (m := 2) (n := 1)).symm 1).2)) +
        -(1 / 2 : ℝ) * x (finProdFinEquiv (m := 2) (n := 1) (1, ((finProdFinEquiv (m := 2) (n := 1)).symm 1).2))) = _
    rw [hs1]; simp [he0, he1]

private lemma rot120_cube : rot120 * rot120 * rot120 = 1 := by
  ext x i
  change (rot120 (rot120 (rot120 x))) i = x i
  rw [rot120_apply, rot120_apply, rot120_apply]
  fin_cases i <;> (simp; ring_nf; rw [cube_sqrt3_p31, sq_sqrt3_p31]; ring)

private lemma hexLattice2D_zero : (0 : Euc 2) ∈ hexLattice2D :=
  ⟨0, 0, by simp, by simp⟩

private lemma hexLattice2D_add {u v : Euc 2} (hu : u ∈ hexLattice2D) (hv : v ∈ hexLattice2D) :
    u + v ∈ hexLattice2D := by
  rcases hu with ⟨a1, b1, hu0, hu1⟩
  rcases hv with ⟨a2, b2, hv0, hv1⟩
  refine ⟨a1 + a2, b1 + b2, ?_, ?_⟩ <;> (simp only [PiLp.add_apply]; push_cast; linarith)

private lemma hexLattice2D_neg {u : Euc 2} (hu : u ∈ hexLattice2D) : -u ∈ hexLattice2D := by
  rcases hu with ⟨a, b, hu0, hu1⟩
  refine ⟨-a, -b, ?_, ?_⟩ <;> (simp only [PiLp.neg_apply]; push_cast; linarith)

private lemma rot120_preserves_hex {u : Euc 2} (hu : u ∈ hexLattice2D) :
    rot120 u ∈ hexLattice2D := by
  rcases hu with ⟨a, b, hu0, hu1⟩
  refine ⟨-b, a - b, ?_, ?_⟩
  · rw [rot120_apply]; simp [hu0, hu1]; ring_nf; rw [sq_sqrt3_p31]; ring
  · rw [rot120_apply]; simp [hu0, hu1]; ring

private lemma hexCoords_unique {a1 b1 a2 b2 : ℤ}
    (h0 : (a1 : ℝ) - (b1 : ℝ) / 2 = (a2 : ℝ) - (b2 : ℝ) / 2)
    (h1 : (b1 : ℝ) * Real.sqrt 3 / 2 = (b2 : ℝ) * Real.sqrt 3 / 2) :
    a1 = a2 ∧ b1 = b2 := by
  have hsqrt : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hb : (b1 : ℝ) = (b2 : ℝ) := by
    have : (b1 : ℝ) * Real.sqrt 3 = (b2 : ℝ) * Real.sqrt 3 := by linarith
    exact mul_right_cancel₀ hsqrt this
  have hbZ : b1 = b2 := Int.cast_injective hb
  subst hbZ
  have ha : (a1 : ℝ) = (a2 : ℝ) := by linarith
  exact ⟨Int.cast_injective ha, rfl⟩

private noncomputable def p3Rep (k : Fin 3) : EucIsom 2 :=
  (rot120 ^ k.1).toIsometryEquiv

private lemma p3Rep_zero : p3Rep 0 = 1 := by
  apply IsometryEquiv.ext; intro x; simp [p3Rep]

private lemma linearPart_toIsom {n : ℕ} (g : Orth n) : linearPart g.toIsometryEquiv = g := by
  ext x; simp [linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply]

private lemma isom_mul_trans {n : ℕ} (f : EucIsom n) (v : Euc n) :
    f * transIsom v = transIsom (linearPart f v) * f := by
  ext x
  simp only [IsometryEquiv.mul_apply, transIsom_apply]
  rw [isom_apply_eq f (x + v), isom_apply_eq f x, map_add]
  abel_nf

private lemma rot120_pow_preserves_hex (k : ℕ) {v : Euc 2} (hv : v ∈ hexLattice2D) :
    (rot120 ^ k) v ∈ hexLattice2D := by
  induction k with
  | zero => simpa using hv
  | succ k ih => rw [pow_succ']; exact rot120_preserves_hex ih

private lemma rot120_pow_mod3 (m : ℕ) : rot120 ^ m = rot120 ^ (m % 3) := by
  have h3 : rot120 ^ 3 = 1 := by simpa [pow_succ, pow_zero, one_mul, mul_assoc] using rot120_cube
  conv_lhs => rw [← Nat.div_add_mod m 3]
  rw [pow_add, pow_mul, h3, one_pow, one_mul]

private lemma p3Rep_mul (k1 k2 : Fin 3) :
    p3Rep k1 * p3Rep k2 = p3Rep ⟨(k1.1 + k2.1) % 3, Nat.mod_lt _ (by decide)⟩ := by
  apply IsometryEquiv.ext; intro x
  change (rot120 ^ k1.1) ((rot120 ^ k2.1) x) = (rot120 ^ ((k1.1 + k2.1) % 3)) x
  change ((rot120 ^ k1.1) * (rot120 ^ k2.1)) x = _
  rw [← pow_add, rot120_pow_mod3]

private lemma p3Rep_inv (k : Fin 3) :
    (p3Rep k)⁻¹ = p3Rep ⟨(3 - k.1) % 3, Nat.mod_lt _ (by decide)⟩ := by
  apply inv_eq_of_mul_eq_one_right
  rw [p3Rep_mul]
  have h0 : (k.1 + (3 - k.1) % 3) % 3 = 0 := by fin_cases k <;> decide
  have : (⟨(k.1 + (3 - k.1) % 3) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0 := Fin.ext h0
  rw [this, p3Rep_zero]

private noncomputable def p3NFSubgroup : Subgroup (EucIsom 2) where
  carrier := {f | ∃ (v : Euc 2) (k : Fin 3), v ∈ hexLattice2D ∧ f = transIsom v * p3Rep k}
  one_mem' := ⟨0, 0, hexLattice2D_zero, by rw [transIsom_zero, p3Rep_zero, mul_one]⟩
  mul_mem' := by
    rintro _ _ ⟨v1, k1, hv1, rfl⟩ ⟨v2, k2, hv2, rfl⟩
    have hv2' : linearPart (p3Rep k1) v2 ∈ hexLattice2D := by
      rw [p3Rep, linearPart_toIsom]; exact rot120_pow_preserves_hex k1.1 hv2
    refine ⟨v1 + linearPart (p3Rep k1) v2, ⟨(k1.1 + k2.1) % 3, Nat.mod_lt _ (by decide)⟩,
      hexLattice2D_add hv1 hv2', ?_⟩
    calc (transIsom v1 * p3Rep k1) * (transIsom v2 * p3Rep k2)
        = transIsom v1 * (p3Rep k1 * transIsom v2) * p3Rep k2 := by group
      _ = (transIsom v1 * transIsom (linearPart (p3Rep k1) v2)) * (p3Rep k1 * p3Rep k2) := by
            rw [isom_mul_trans]; group
      _ = transIsom (v1 + linearPart (p3Rep k1) v2) *
            p3Rep ⟨(k1.1 + k2.1) % 3, Nat.mod_lt _ (by decide)⟩ := by
            rw [← transIsom_add, p3Rep_mul]
  inv_mem' := by
    rintro _ ⟨v, k, hv, rfl⟩
    let k' : Fin 3 := ⟨(3 - k.1) % 3, Nat.mod_lt _ (by decide)⟩
    have hv' : linearPart (p3Rep k') (-v) ∈ hexLattice2D := by
      rw [p3Rep, linearPart_toIsom]; exact rot120_pow_preserves_hex k'.1 (hexLattice2D_neg hv)
    refine ⟨linearPart (p3Rep k') (-v), k', hv', ?_⟩
    calc (transIsom v * p3Rep k)⁻¹ = (p3Rep k)⁻¹ * (transIsom v)⁻¹ := by group
      _ = p3Rep k' * transIsom (-v) := by rw [p3Rep_inv, ← transIsom_neg]
      _ = transIsom (linearPart (p3Rep k') (-v)) * p3Rep k' := isom_mul_trans _ _

private lemma mem_p3Group_iff (f : EucIsom 2) :
    f ∈ p3Group ↔ ∃ (v : Euc 2) (k : Fin 3), v ∈ hexLattice2D ∧ f = transIsom v * p3Rep k := by
  constructor
  · intro hf
    have hle : p3Group ≤ p3NFSubgroup := by
      rw [p3Group, Subgroup.closure_le]
      rintro g (rfl | ⟨v, hv, rfl⟩)
      · exact ⟨0, 1, hexLattice2D_zero, by apply IsometryEquiv.ext; intro x; simp [p3Rep]⟩
      · exact ⟨v, 0, hv, by rw [p3Rep_zero, mul_one]⟩
    exact hle hf
  · rintro ⟨v, k, hv, rfl⟩
    have hv_mem : transIsom v ∈ p3Group := Subgroup.subset_closure (Or.inr ⟨v, hv, rfl⟩)
    have hr_mem : rot120.toIsometryEquiv ∈ p3Group := Subgroup.subset_closure (Or.inl rfl)
    have hk_mem : p3Rep k ∈ p3Group := by
      fin_cases k
      · change p3Rep 0 ∈ p3Group; rw [p3Rep_zero]; exact p3Group.one_mem
      · exact hr_mem
      · have heq : p3Rep 2 = rot120.toIsometryEquiv * rot120.toIsometryEquiv := by
          apply IsometryEquiv.ext; intro x; rfl
        change p3Rep 2 ∈ p3Group; rw [heq]; exact p3Group.mul_mem hr_mem hr_mem
    exact p3Group.mul_mem hv_mem hk_mem

private lemma rot120_pow_injective : Function.Injective (fun k : Fin 3 => rot120 ^ k.1) := by
  intro k1 k2 h
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have h0 := congrArg (fun g : Orth 2 => g e0 0) h
  have h1 := congrArg (fun g : Orth 2 => g e0 1) h
  have hr2 : (rot120 ^ 2) e0 = rot120 (rot120 e0) := by rfl
  fin_cases k1 <;> fin_cases k2 <;>
    simp only [pow_zero, pow_one, hr2] at h0 h1 <;>
    first
    | rfl
    | (simp only [rot120_apply, e0, LinearIsometryEquiv.coe_one, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1;
       try norm_num at h0 h1
       linarith)

private lemma p3_nf_unique {v1 v2 : Euc 2} {k1 k2 : Fin 3}
    (h : transIsom v1 * p3Rep k1 = transIsom v2 * p3Rep k2) : v1 = v2 ∧ k1 = k2 := by
  have hlin : rot120 ^ k1.1 = rot120 ^ k2.1 := by
    have := congrArg linearPart h
    simpa [p3Rep, map_mul, linearPart_transIsom, linearPart_toIsom] using this
  have hk : k1 = k2 := rot120_pow_injective hlin
  subst hk
  have hv : transIsom v1 = transIsom v2 := mul_right_cancel h
  exact ⟨transIsom_injective hv, rfl⟩

private lemma p3_isCocompactCryst : IsCocompactCryst p3Group := by
  refine ⟨?_, ?_, ?_⟩
  · intro R
    let M : ℤ := ⌊4 * R + 4⌋ + 2
    let B : Set ℤ := Set.Icc (-M) M
    have hBfin : B.Finite := Set.finite_Icc _ _
    let S : Set (EucIsom 2) :=
      (fun p : (ℤ × ℤ) × Fin 3 =>
        transIsom (WithLp.toLp 2 ![(p.1.1 : ℝ) - (p.1.2 : ℝ) / 2, (p.1.2 : ℝ) * Real.sqrt 3 / 2]) *
          p3Rep p.2) '' ((B ×ˢ B) ×ˢ Set.univ)
    have hSfin : S.Finite := ((hBfin.prod hBfin).prod Set.finite_univ).image _
    have hsub : (Subtype.val '' {γ : p3Group | ‖γ.1 0‖ ≤ R}) ⊆ S := by
      rintro _ ⟨⟨f, hf⟩, hR, rfl⟩
      rcases (mem_p3Group_iff f).mp hf with ⟨v, k, ⟨a, b, hv0, hv1⟩, rfl⟩
      change ‖(transIsom v * p3Rep k) 0‖ ≤ R at hR
      have hv_norm : ‖v‖ ≤ R := by
        have h0 : (transIsom v * p3Rep k) 0 = v := by
          change (rot120 ^ k.1) 0 + v = v; simp
        rwa [h0] at hR
      have hle0 : |v 0| ≤ R := by
        rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le v 0).trans hv_norm
      have hle1 : |v 1| ≤ R := by
        rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le v 1).trans hv_norm
      have hR0 : 0 ≤ R := (norm_nonneg v).trans hv_norm
      have hsqrt3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by
        nlinarith [sq_sqrt3_p31, Real.sqrt_nonneg 3]
      have hfl := Int.lt_floor_add_one (4 * R + 4)
      have hM_ge : 4 * R + 4 < (M : ℝ) := by simp only [M]; push_cast; linarith
      rw [hv0, abs_le] at hle0
      rw [hv1, abs_le] at hle1
      have hb_mem : b ∈ B := by
        have hub : (b : ℝ) ≤ (M : ℝ) := by nlinarith
        have hlb : ((-M : ℤ) : ℝ) ≤ (b : ℝ) := by rw [Int.cast_neg]; nlinarith
        exact ⟨by exact_mod_cast hlb, by exact_mod_cast hub⟩
      have ha_mem : a ∈ B := by
        have hub : (a : ℝ) ≤ (M : ℝ) := by nlinarith
        have hlb : ((-M : ℤ) : ℝ) ≤ (a : ℝ) := by rw [Int.cast_neg]; nlinarith
        exact ⟨by exact_mod_cast hlb, by exact_mod_cast hub⟩
      refine ⟨((a, b), k), ⟨⟨ha_mem, hb_mem⟩, trivial⟩, ?_⟩
      refine congrArg (fun u => transIsom u * p3Rep k) ?_
      ext i; fin_cases i <;> simp [hv0, hv1]
    exact (hSfin.subset hsub).of_finite_image Subtype.val_injective.injOn
  · rw [eq_top_iff]
    intro v _
    have he0 : WithLp.toLp 2 ![(1 : ℝ), 0] ∈ transLattice p3Group :=
      (mem_p3Group_iff _).mpr ⟨WithLp.toLp 2 ![(1 : ℝ), 0], 0, ⟨1, 0, by norm_num, by norm_num⟩, by rw [p3Rep_zero, mul_one]⟩
    have hw : WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt 3 / 2] ∈ transLattice p3Group :=
      (mem_p3Group_iff _).mpr ⟨WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt 3 / 2], 0, ⟨0, 1, by norm_num, by norm_num⟩, by rw [p3Rep_zero, mul_one]⟩
    have hsqrt_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hv_eq : v = (v 0 + v 1 / Real.sqrt 3) • WithLp.toLp 2 ![(1 : ℝ), 0] +
        (2 * v 1 / Real.sqrt 3) • WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt 3 / 2] := by
      ext i; fin_cases i
      · simp; field_simp [hsqrt_ne]; ring
      · simp; field_simp [hsqrt_ne]
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span he0))
      (Submodule.smul_mem _ _ (Submodule.subset_span hw))
  · refine (Set.finite_univ.image (fun k : Fin 3 => rot120 ^ k.1)).subset ?_
    rintro g ⟨f, hf, rfl⟩
    rcases (mem_p3Group_iff f).mp hf with ⟨v, k, _, rfl⟩
    exact ⟨k, trivial, by simp [p3Rep, map_mul, linearPart_transIsom, linearPart_toIsom]⟩

private noncomputable def hexVec (a b : ℤ) : Euc 2 :=
  WithLp.toLp 2 ![(a : ℝ) - (b : ℝ) / 2, (b : ℝ) * Real.sqrt 3 / 2]

private lemma hexVec_mem (a b : ℤ) : hexVec a b ∈ hexLattice2D := ⟨a, b, rfl, rfl⟩

private lemma p3_elem_of_ab (a b : ℤ) (k : Fin 3) :
    transIsom (hexVec a b) * p3Rep k ∈ p3Group :=
  (mem_p3Group_iff _).mpr ⟨hexVec a b, k, hexVec_mem a b, rfl⟩

private noncomputable def p3Gen (r : Fin 3) : p3Group :=
  match r.1 with
  | 0 => ⟨transIsom (hexVec 0 0) * p3Rep 1, p3_elem_of_ab 0 0 1⟩
  | 1 => ⟨transIsom (hexVec 1 0) * p3Rep 1, p3_elem_of_ab 1 0 1⟩
  | _ => ⟨transIsom (hexVec 1 1) * p3Rep 1, p3_elem_of_ab 1 1 1⟩

private noncomputable def p3ClassSub (r : Fin 3) : Subgroup p3Group :=
  Subgroup.closure ({p3Gen r} : Set p3Group)

private lemma p3_nonid_order3 (v : Euc 2) (k : Fin 3) (hk : k ≠ 0) :
    (transIsom v * p3Rep k) * (transIsom v * p3Rep k) * (transIsom v * p3Rep k) = 1 := by
  apply IsometryEquiv.ext; intro x
  ext i
  fin_cases k
  · exact absurd rfl hk
  · change (rot120 (rot120 (rot120 x + v) + v) + v) i = x i
    rw [rot120_apply, rot120_apply, rot120_apply]
    fin_cases i <;> (simp; ring_nf; rw [cube_sqrt3_p31, sq_sqrt3_p31]; ring)
  · change (rot120 (rot120 (rot120 (rot120 (rot120 (rot120 x) + v)) + v)) + v) i = x i
    rw [rot120_apply, rot120_apply, rot120_apply, rot120_apply, rot120_apply, rot120_apply]
    fin_cases i
    · simp; ring_nf
      have h4 : Real.sqrt 3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_sqrt3_p31]; norm_num
      have h5 : Real.sqrt 3 ^ 5 = 9 * Real.sqrt 3 := by rw [pow_succ, h4]
      have h6 : Real.sqrt 3 ^ 6 = 27 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_sqrt3_p31]; norm_num
      rw [h6, h5, h4, cube_sqrt3_p31, sq_sqrt3_p31]; ring
    · simp; ring_nf
      have h4 : Real.sqrt 3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_sqrt3_p31]; norm_num
      have h5 : Real.sqrt 3 ^ 5 = 9 * Real.sqrt 3 := by rw [pow_succ, h4]
      have h6 : Real.sqrt 3 ^ 6 = 27 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_sqrt3_p31]; norm_num
      rw [h6, h5, h4, cube_sqrt3_p31, sq_sqrt3_p31]; ring

private lemma p3_rot_fixDir_bot {F : Subgroup p3Group} (g : p3Group) (hg : g ∈ F)
    (hlin : linearPart g.1 = rot120) :
    fixDir F = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hgv := hv g hg
  rw [hlin, rot120_apply] at hgv
  have h0 := congrArg (fun u : Euc 2 => u 0) hgv
  have h1 := congrArg (fun u : Euc 2 => u 1) hgv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hv0 : v 0 = 0 := by
    have hcomb : (3 / 2 : ℝ) * (-(1 / 2 : ℝ) * v 0 - Real.sqrt 3 / 2 * v 1 - v 0) -
        (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2 * v 0 + -(1 / 2 : ℝ) * v 1 - v 1) = 0 := by
      linear_combination (3 / 2 : ℝ) * h0 - (Real.sqrt 3 / 2) * h1
    have heq : (3 / 2 : ℝ) * (-(1 / 2 : ℝ) * v 0 - Real.sqrt 3 / 2 * v 1 - v 0) -
        (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2 * v 0 + -(1 / 2 : ℝ) * v 1 - v 1) = -3 * v 0 := by
      ring_nf; rw [sq_sqrt3_p31]; ring
    linarith
  have hv1 : v 1 = 0 := by
    have hsqrt_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have : (Real.sqrt 3 / 2) * v 1 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  ext i; fin_cases i <;> simp [hv0, hv1]

private lemma p3_cyclic_maximal (g : p3Group) (hg1 : linearPart g.1 = rot120) :
    IsMaximalFinite p3Group (Subgroup.closure ({g} : Set p3Group)) ∧
    fixDim (Subgroup.closure ({g} : Set p3Group)) = 0 := by
  rcases (mem_p3Group_iff g.1).mp g.2 with ⟨v, k, _, hge⟩
  have hk1 : k = 1 := by
    have hl : rot120 ^ k.1 = rot120 ^ (1 : Fin 3).1 := by
      have := congrArg linearPart hge
      simpa [hg1, p3Rep, map_mul, linearPart_transIsom, linearPart_toIsom] using this.symm
    exact rot120_pow_injective hl
  subst hk1
  have hg3 : g * g * g = 1 := Subtype.ext (by
    change g.1 * g.1 * g.1 = 1; rw [hge]; exact p3_nonid_order3 v 1 (by decide))
  have hfin : ((Subgroup.closure ({g} : Set p3Group) : Subgroup p3Group) : Set p3Group).Finite := by
    let S : Subgroup p3Group :=
      { carrier := {x | x = 1 ∨ x = g ∨ x = g * g}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro x y (rfl | rfl | rfl) (rfl | rfl | rfl)
          · exact Or.inl (one_mul _)
          · exact Or.inr (Or.inl (one_mul _))
          · exact Or.inr (Or.inr (one_mul _))
          · exact Or.inr (Or.inl (mul_one _))
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl (by rw [← mul_assoc, hg3])
          · exact Or.inr (Or.inr (mul_one _))
          · exact Or.inl hg3
          · exact Or.inr (Or.inl (by calc (g * g) * (g * g) = (g * g * g) * g := by group
              _ = g := by rw [hg3, one_mul]))
        inv_mem' := by
          rintro x (rfl | rfl | rfl)
          · exact Or.inl inv_one
          · exact Or.inr (Or.inr (inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, hg3])))
          · exact Or.inr (Or.inl (inv_eq_of_mul_eq_one_right hg3)) }
    have hle : Subgroup.closure ({g} : Set p3Group) ≤ S := by
      rw [Subgroup.closure_le]; rintro x rfl; exact Or.inr (Or.inl rfl)
    exact (Set.toFinite ({1, g, g * g} : Set p3Group)).subset (fun x hx => hle hx)
  have hdim : fixDim (Subgroup.closure ({g} : Set p3Group)) = 0 := by
    rw [fixDim, p3_rot_fixDir_bot g (Subgroup.subset_closure (Set.mem_singleton g)) hg1, finrank_bot]
  refine ⟨⟨hfin, fun H hHfin hle => ?_⟩, hdim⟩
  rcases cartan_fixed_point H hHfin with ⟨x₀, hx₀⟩
  apply le_antisymm _ hle
  intro h hh
  have hlin_inj : ∀ a b : p3Group, a ∈ H → b ∈ H → linearPart a.1 = linearPart b.1 → a = b := by
    intro a b ha hb hl
    apply Subtype.ext; apply IsometryEquiv.ext; intro x
    have h1 := isom_apply_eq a.1 x; have h10 := isom_apply_eq a.1 x₀
    have h2 := isom_apply_eq b.1 x; have h20 := isom_apply_eq b.1 x₀
    have ha0 : a.1 x₀ = x₀ := hx₀ a ha
    have hb0 : b.1 x₀ = x₀ := hx₀ b hb
    rw [ha0] at h10; rw [hb0] at h20
    have ha_0 : a.1 0 = x₀ - linearPart a.1 x₀ := eq_sub_of_add_eq' h10.symm
    have hb_0 : b.1 0 = x₀ - linearPart b.1 x₀ := eq_sub_of_add_eq' h20.symm
    rw [h1, h2, ha_0, hb_0, hl]
  rcases (mem_p3Group_iff h.1).mp h.2 with ⟨vh, kh, _, hhe⟩
  have hhl : linearPart h.1 = rot120 ^ kh.1 := by
    rw [hhe, map_mul, linearPart_transIsom, one_mul, p3Rep, linearPart_toIsom]
  fin_cases kh
  · have : h = 1 := hlin_inj h 1 hh H.one_mem (by simp [hhl])
    rw [this]; exact Subgroup.one_mem _
  · have : h = g := hlin_inj h g hh (hle (Subgroup.subset_closure rfl)) (by simp [hhl, hg1])
    rw [this]; exact Subgroup.subset_closure rfl
  · have hg2_mem : g * g ∈ Subgroup.closure ({g} : Set p3Group) :=
      Subgroup.mul_mem _ (Subgroup.subset_closure rfl) (Subgroup.subset_closure rfl)
    have : h = g * g := hlin_inj h (g * g) hh (hle hg2_mem) (by
      simp [hhl, map_mul, hg1, pow_two])
    rw [this]; exact hg2_mem

private lemma rot120_hexVec (x y : ℤ) : rot120 (hexVec x y) = hexVec (-y) (x - y) := by
  ext i; rw [rot120_apply]; fin_cases i
  · simp [hexVec]; ring_nf; rw [sq_sqrt3_p31]; ring
  · simp [hexVec]; ring

private lemma p3_conj_ab_mod3 (a b c d : ℤ) (k : Fin 3) :
    let γ : EucIsom 2 := transIsom (hexVec c d) * p3Rep k
    let f : EucIsom 2 := transIsom (hexVec a b) * p3Rep 1
    ∃ a' b' : ℤ, γ * f * γ⁻¹ = transIsom (hexVec a' b') * p3Rep 1 ∧ (a' + b') % 3 = (a + b) % 3 := by
  intro γ f
  have hrot_pow : ∀ (m : Fin 3) (x y : ℤ), ∃ x' y' : ℤ,
      (rot120 ^ m.1) (hexVec x y) = hexVec x' y' ∧ (x' + y') % 3 = (x + y) % 3 := by
    intro m x y
    fin_cases m
    · exact ⟨x, y, by simp, rfl⟩
    · exact ⟨-y, x - y, by simpa using rot120_hexVec x y, by omega⟩
    · refine ⟨-(x - y), -y - (x - y), ?_, by omega⟩
      change rot120 (rot120 (hexVec x y)) = _
      rw [rot120_hexVec, rot120_hexVec]
  rcases hrot_pow k a b with ⟨a1, b1, h1, hmod1⟩
  have h1sub : hexVec c d - rot120 (hexVec c d) = hexVec (c + d) (-c + 2 * d) := by
    rw [rot120_hexVec]; ext i; fin_cases i <;> (simp [hexVec]; ring)
  have hadd : ∀ x1 y1 x2 y2 : ℤ, hexVec x1 y1 + hexVec x2 y2 = hexVec (x1 + x2) (y1 + y2) := by
    intro x1 y1 x2 y2; ext i; fin_cases i <;> (simp [hexVec]; ring)
  refine ⟨c + d + a1, -c + 2 * d + b1, ?_, by omega⟩
  have hp3_comm : p3Rep k * p3Rep 1 * (p3Rep k)⁻¹ = p3Rep 1 := by
    rw [p3Rep_inv, p3Rep_mul, p3Rep_mul]
    congr 1; ext; fin_cases k <;> decide
  have hv_eq : linearPart (p3Rep k) (hexVec a b) = hexVec a1 b1 := by
    rw [p3Rep, linearPart_toIsom]; exact h1
  have hneg_rot : linearPart (p3Rep 1) (-(hexVec c d)) = -(rot120 (hexVec c d)) := by
    rw [p3Rep, linearPart_toIsom, map_neg]; simp
  calc γ * f * γ⁻¹
      = transIsom (hexVec c d) * (p3Rep k * transIsom (hexVec a b)) * p3Rep 1 *
          ((p3Rep k)⁻¹ * transIsom (-(hexVec c d))) := by
            simp only [γ, f, mul_inv_rev, transIsom_neg]; group
    _ = transIsom (hexVec c d) * transIsom (hexVec a1 b1) * (p3Rep k * p3Rep 1 * (p3Rep k)⁻¹) *
          transIsom (-(hexVec c d)) := by rw [isom_mul_trans, hv_eq]; group
    _ = transIsom (hexVec c d) * transIsom (hexVec a1 b1) * (p3Rep 1 * transIsom (-(hexVec c d))) := by
          rw [hp3_comm]; group
    _ = (transIsom (hexVec c d) * transIsom (hexVec a1 b1) *
          transIsom (-(rot120 (hexVec c d)))) * p3Rep 1 := by
          rw [isom_mul_trans (p3Rep 1), hneg_rot]; group
    _ = transIsom (hexVec c d + hexVec a1 b1 + -(rot120 (hexVec c d))) * p3Rep 1 := by
          rw [← transIsom_add, ← transIsom_add]
    _ = transIsom ((hexVec c d - rot120 (hexVec c d)) + hexVec a1 b1) * p3Rep 1 := by
          congr 2; abel
    _ = transIsom (hexVec (c + d + a1) (-c + 2 * d + b1)) * p3Rep 1 := by
          rw [h1sub, hadd]

private lemma p3_M_and_dim :
    Finite (MaxFiniteClasses p3Group) ∧
    M p3Group = 3 ∧
    (∀ c : MaxFiniteClasses p3Group, classDim c = 0) := by
  have hgen_lin : ∀ r : Fin 3, linearPart (p3Gen r).1 = rot120 := fun r => by
    fin_cases r <;> simp [p3Gen, p3Rep, map_mul, linearPart_transIsom, linearPart_toIsom]
  have hgen_max : ∀ r : Fin 3, IsMaximalFinite p3Group (p3ClassSub r) :=
    fun r => (p3_cyclic_maximal (p3Gen r) (hgen_lin r)).1
  have hgen_dim : ∀ r : Fin 3, fixDim (p3ClassSub r) = 0 :=
    fun r => (p3_cyclic_maximal (p3Gen r) (hgen_lin r)).2
  let cls : Fin 3 → MaxFiniteClasses p3Group :=
    fun r => Quotient.mk (conjSetoid p3Group) ⟨p3ClassSub r, hgen_max r⟩
  have hbij : Function.Bijective cls := by
    refine ⟨?_, ?_⟩
    · intro r1 r2 heq
      have hconj : IsConjSubgroup (p3ClassSub r1) (p3ClassSub r2) := Quotient.exact heq
      rcases hconj with ⟨γ, hγ⟩
      have hmem : γ⁻¹ * p3Gen r2 * γ ∈ p3ClassSub r1 :=
        (hγ (p3Gen r2)).mp (Subgroup.subset_closure rfl)
      have hlin_conj : linearPart (γ⁻¹ * p3Gen r2 * γ).1 = rot120 := by
        rcases (mem_p3Group_iff γ.1).mp γ.2 with ⟨v, k, _, hγe⟩
        change linearPart (γ.1⁻¹ * (p3Gen r2).1 * γ.1) = rot120
        rw [map_mul, map_mul, map_inv, hgen_lin r2, hγe, map_mul, linearPart_transIsom, one_mul,
          p3Rep, linearPart_toIsom]
        have hcomm : (rot120 ^ k.1)⁻¹ * rot120 * (rot120 ^ k.1) = rot120 := by
          have : rot120 * rot120 ^ k.1 = rot120 ^ k.1 * rot120 := (Commute.pow_right rfl k.1).eq
          rw [mul_assoc, this, ← mul_assoc, inv_mul_cancel, one_mul]
        exact hcomm
      have huniq : γ⁻¹ * p3Gen r2 * γ = p3Gen r1 := by
        rcases cartan_fixed_point (p3ClassSub r1) (hgen_max r1).1 with ⟨x₀, hx₀⟩
        apply Subtype.ext; apply IsometryEquiv.ext; intro x
        have ha0 := hx₀ _ hmem
        have hb0 := hx₀ (p3Gen r1) (Subgroup.subset_closure rfl)
        have h1 := isom_apply_eq (γ⁻¹ * p3Gen r2 * γ).1 x
        have h10 := isom_apply_eq (γ⁻¹ * p3Gen r2 * γ).1 x₀
        have h2 := isom_apply_eq (p3Gen r1).1 x
        have h20 := isom_apply_eq (p3Gen r1).1 x₀
        rw [ha0] at h10; rw [hb0] at h20
        have ha_0 : (γ⁻¹ * p3Gen r2 * γ).1 0 = x₀ - linearPart (γ⁻¹ * p3Gen r2 * γ).1 x₀ := eq_sub_of_add_eq' h10.symm
        have hb_0 : (p3Gen r1).1 0 = x₀ - linearPart (p3Gen r1).1 x₀ := eq_sub_of_add_eq' h20.symm
        rw [h1, h2, ha_0, hb_0, hlin_conj, hgen_lin r1]
      rcases (mem_p3Group_iff γ⁻¹.1).mp γ⁻¹.2 with ⟨vc, k, ⟨c, d, hvc0, hvc1⟩, hγinv⟩
      have hvc_eq : vc = hexVec c d := by ext i; fin_cases i <;> simp [hexVec, hvc0, hvc1]
      rw [hvc_eq] at hγinv
      have hγ_eq : (γ⁻¹.1)⁻¹ = γ.1 := inv_inv γ.1
      have hmod_r : ∀ r : Fin 3, ∃ a b : ℤ, (p3Gen r).1 = transIsom (hexVec a b) * p3Rep 1 ∧
          (a + b) % 3 = (r.1 : ℤ) := by
        intro r; fin_cases r
        · exact ⟨0, 0, rfl, by decide⟩
        · exact ⟨1, 0, rfl, by decide⟩
        · exact ⟨1, 1, rfl, by decide⟩
      rcases hmod_r r1 with ⟨a1, b1, hr1, hm1⟩
      rcases hmod_r r2 with ⟨a2, b2, hr2, hm2⟩
      rcases p3_conj_ab_mod3 a2 b2 c d k with ⟨a', b', hconj_eq, hmod_eq⟩
      have heq_isom : transIsom (hexVec a' b') * p3Rep 1 = transIsom (hexVec a1 b1) * p3Rep 1 := by
        calc transIsom (hexVec a' b') * p3Rep 1
            = (transIsom (hexVec c d) * p3Rep k) * (transIsom (hexVec a2 b2) * p3Rep 1) *
                (transIsom (hexVec c d) * p3Rep k)⁻¹ := hconj_eq.symm
          _ = γ⁻¹.1 * (p3Gen r2).1 * γ.1 := by rw [← hγinv, ← hr2, hγ_eq]
          _ = (γ⁻¹ * p3Gen r2 * γ).1 := rfl
          _ = (p3Gen r1).1 := congrArg Subtype.val huniq
          _ = transIsom (hexVec a1 b1) * p3Rep 1 := hr1
      have hv_eq := (p3_nf_unique heq_isom).1
      have hab := hexCoords_unique (congrArg (fun u : Euc 2 => u 0) hv_eq)
        (congrArg (fun u : Euc 2 => u 1) hv_eq)
      have : (r1.1 : ℤ) = (r2.1 : ℤ) := by rw [← hm1, ← hm2, ← hmod_eq, hab.1, hab.2]
      exact Fin.ext (by omega)
    · intro c
      induction c using Quotient.inductionOn' with
      | h F =>
        have hFne : ∃ g ∈ F.1, g ≠ 1 := by
          by_contra hall
          push Not at hall
          have hbot : F.1 ≤ p3ClassSub 0 := fun g hg => by rw [hall g hg]; exact Subgroup.one_mem _
          have heq := F.2.2 (p3ClassSub 0) (hgen_max 0).1 hbot
          have hp0 := hall (p3Gen 0) (by rw [← heq]; exact Subgroup.subset_closure rfl)
          have hlin := congrArg (fun x : p3Group => linearPart x.1) hp0
          rw [hgen_lin 0] at hlin
          have h0 := rot120_pow_injective (by simpa using hlin : rot120 ^ (1 : Fin 3).1 = rot120 ^ (0 : Fin 3).1)
          exact absurd h0 (by decide)
        have hex_rot : ∃ g ∈ F.1, linearPart g.1 = rot120 := by
          rcases hFne with ⟨g, hgF, hgne⟩
          rcases (mem_p3Group_iff g.1).mp g.2 with ⟨v, k, _, hge⟩
          have hgl : linearPart g.1 = rot120 ^ k.1 := by
            rw [hge, map_mul, linearPart_transIsom, one_mul, p3Rep, linearPart_toIsom]
          fin_cases k
          · rcases cartan_fixed_point F.1 F.2.1 with ⟨x₀, hx₀⟩
            have hfix := hx₀ g hgF
            have hv0 : v = 0 := by
              have h1 : x₀ + v = x₀ := by simpa [hge, p3Rep_zero] using hfix
              have h2 : v = (x₀ + v) - x₀ := by abel
              rw [h2, h1, sub_self]
            exact absurd (Subtype.ext (by
              change g.1 = 1; rw [hge, hv0, transIsom_zero, one_mul]; exact p3Rep_zero)) hgne
          · exact ⟨g, hgF, by simpa using hgl⟩
          · refine ⟨g * g, F.1.mul_mem hgF hgF, ?_⟩
            change linearPart (g.1 * g.1) = rot120
            rw [map_mul, hgl]
            have h4 : (rot120 ^ 2) * (rot120 ^ 2) = rot120 := by
              rw [← pow_add, rot120_pow_mod3]; simp
            exact h4
        rcases hex_rot with ⟨g, hgF, hgl⟩
        have hF_eq : F.1 = Subgroup.closure ({g} : Set p3Group) :=
          ((p3_cyclic_maximal g hgl).1.2 F.1 F.2.1 (by rw [Subgroup.closure_le]; rintro x rfl; exact hgF))
        rcases (mem_p3Group_iff g.1).mp g.2 with ⟨v, k, ⟨a, b, hv0, hv1⟩, hge⟩
        have hk1 : k = 1 := rot120_pow_injective (by
          have := congrArg linearPart hge
          simpa [hgl, p3Rep, map_mul, linearPart_transIsom, linearPart_toIsom] using this.symm)
        subst hk1
        have hv_eq : v = hexVec a b := by ext i; fin_cases i <;> simp [hexVec, hv0, hv1]
        rw [hv_eq] at hge
        have hrem_ab : ∃ (rem : Fin 3) (a0 b0 : ℤ),
            (p3Gen rem).1 = transIsom (hexVec a0 b0) * p3Rep 1 ∧ (a0 + b0) % 3 = (a + b) % 3 := by
          have hm : (a + b) % 3 = 0 ∨ (a + b) % 3 = 1 ∨ (a + b) % 3 = 2 := by omega
          rcases hm with h0 | h1 | h2
          · exact ⟨0, 0, 0, rfl, by omega⟩
          · exact ⟨1, 1, 0, rfl, by omega⟩
          · exact ⟨2, 1, 1, rfl, by omega⟩
        rcases hrem_ab with ⟨rem, a0, b0, hgen_eq, hmod_eq⟩
        let d : ℤ := ((a - a0) + (b - b0)) / 3
        let c : ℤ := (a - a0) - d
        have hcd1 : c + d + a0 = a := by omega
        have hcd2 : -c + 2 * d + b0 = b := by omega
        let γ : p3Group := ⟨transIsom (hexVec c d) * p3Rep 0, p3_elem_of_ab c d 0⟩
        have hneg_rot : linearPart (p3Rep 1) (-(hexVec c d)) = -(rot120 (hexVec c d)) := by
          rw [p3Rep, linearPart_toIsom, map_neg]; simp
        have hconj_g : γ * p3Gen rem * γ⁻¹ = g := by
          apply Subtype.ext
          change (transIsom (hexVec c d) * p3Rep 0) * (p3Gen rem).1 *
            (transIsom (hexVec c d) * p3Rep 0)⁻¹ = g.1
          rw [hgen_eq, hge, p3Rep_zero, mul_one]
          calc transIsom (hexVec c d) * (transIsom (hexVec a0 b0) * p3Rep 1) * (transIsom (hexVec c d))⁻¹
              = transIsom (hexVec c d) * transIsom (hexVec a0 b0) *
                  (p3Rep 1 * transIsom (-(hexVec c d))) := by rw [← transIsom_neg]; group
            _ = (transIsom (hexVec c d) * transIsom (hexVec a0 b0) *
                  transIsom (-(rot120 (hexVec c d)))) * p3Rep 1 := by
                  rw [isom_mul_trans (p3Rep 1), hneg_rot]; group
            _ = transIsom (hexVec c d + hexVec a0 b0 + -(rot120 (hexVec c d))) * p3Rep 1 := by
                  rw [← transIsom_add, ← transIsom_add]
            _ = transIsom (hexVec a b) * p3Rep 1 := by
                  congr 2; rw [rot120_hexVec]; ext i; fin_cases i
                  · simp [hexVec]
                    have h1 : (c : ℝ) + (d : ℝ) + (a0 : ℝ) = (a : ℝ) := by exact_mod_cast hcd1
                    have h2 : -(c : ℝ) + 2 * (d : ℝ) + (b0 : ℝ) = (b : ℝ) := by exact_mod_cast hcd2
                    linarith
                  · simp [hexVec]
                    have h2 : -(c : ℝ) + 2 * (d : ℝ) + (b0 : ℝ) = (b : ℝ) := by exact_mod_cast hcd2
                    linear_combination (Real.sqrt 3 / 2) * h2
        refine ⟨rem, Quotient.sound ⟨γ, fun x => ?_⟩⟩
        rw [hF_eq]
        constructor
        · intro hx
          have hle : Subgroup.closure ({g} : Set p3Group) ≤
              (p3ClassSub rem).map (MulAut.conj γ).toMonoidHom := by
            rw [Subgroup.closure_le]
            rintro y rfl
            exact ⟨p3Gen rem, Subgroup.subset_closure rfl, hconj_g⟩
          rcases hle hx with ⟨z, hz, rfl⟩
          simpa [MulAut.conj_apply, mul_assoc] using hz
        · intro hx
          have hle : p3ClassSub rem ≤
              (Subgroup.closure ({g} : Set p3Group)).map (MulAut.conj γ⁻¹).toMonoidHom := by
            rw [p3ClassSub, Subgroup.closure_le]
            rintro y rfl
            refine ⟨g, Subgroup.subset_closure rfl, ?_⟩
            change γ⁻¹ * g * γ = p3Gen rem
            rw [← hconj_g]; group
          rcases hle hx with ⟨z, hz, hz_eq⟩
          have hx_eq : x = z := by
            have := congrArg (fun u => γ * u * γ⁻¹) hz_eq
            simpa [MulAut.conj_apply, mul_assoc] using this.symm
          rwa [hx_eq]
  have hfin : Finite (MaxFiniteClasses p3Group) := Finite.of_surjective cls hbij.2
  refine ⟨hfin, ?_, ?_⟩
  · rw [M, ← Nat.card_congr (Equiv.ofBijective cls hbij)]
    simp [Nat.card_eq_fintype_card]
  · intro c
    rcases hbij.2 c with ⟨r, rfl⟩
    exact hgen_dim r

/-! ### 2. Normal form and properties of `p31Group` (`P3_1`) -/

private lemma rot120_3D_apply (x : Euc 3) :
    rot120_3D x = WithLp.toLp 2
      ![-(1 / 2 : ℝ) * x 0 - (Real.sqrt 3 / 2) * x 1,
        (Real.sqrt 3 / 2) * x 0 + -(1 / 2 : ℝ) * x 1,
        x 2] := rfl

private lemma p31Screw_apply (x : Euc 3) :
    p31Screw x = WithLp.toLp 2
      ![-(1 / 2 : ℝ) * x 0 - (Real.sqrt 3 / 2) * x 1,
        (Real.sqrt 3 / 2) * x 0 + -(1 / 2 : ℝ) * x 1,
        x 2 + 1 / 3] := by
  ext i
  fin_cases i <;> simp [p31Screw, rot120_3D, transIsom]

private lemma p31Screw_cube :
    p31Screw * p31Screw * p31Screw = transIsom (WithLp.toLp 2 ![0, 0, (1 : ℝ)]) := by
  ext x i
  change p31Screw (p31Screw (p31Screw x)) i = (x + WithLp.toLp 2 ![0, 0, (1 : ℝ)]) i
  rw [p31Screw_apply, p31Screw_apply, p31Screw_apply]
  fin_cases i
  · simp; ring_nf; rw [cube_sqrt3_p31, sq_sqrt3_p31]; ring
  · simp; ring_nf; rw [cube_sqrt3_p31, sq_sqrt3_p31]; ring
  · simp; ring

private lemma p31Lattice_zero : (0 : Euc 3) ∈ p31Lattice :=
  ⟨0, 0, 0, by simp, by simp, by simp⟩

private lemma p31Lattice_add {u v : Euc 3} (hu : u ∈ p31Lattice) (hv : v ∈ p31Lattice) :
    u + v ∈ p31Lattice := by
  rcases hu with ⟨a1, b1, c1, hu0, hu1, hu2⟩
  rcases hv with ⟨a2, b2, c2, hv0, hv1, hv2⟩
  refine ⟨a1 + a2, b1 + b2, c1 + c2, ?_, ?_, ?_⟩ <;> (simp only [PiLp.add_apply]; push_cast; linarith)

private lemma p31Lattice_neg {u : Euc 3} (hu : u ∈ p31Lattice) : -u ∈ p31Lattice := by
  rcases hu with ⟨a, b, c, hu0, hu1, hu2⟩
  refine ⟨-a, -b, -c, ?_, ?_, ?_⟩ <;> (simp only [PiLp.neg_apply]; push_cast; linarith)

private lemma linearPart_p31Screw : linearPart p31Screw = rot120_3D := by
  simp [p31Screw, map_mul, linearPart_transIsom, linearPart_toIsom]

private lemma rot120_3D_preserves_p31Lattice {u : Euc 3} (hu : u ∈ p31Lattice) :
    rot120_3D u ∈ p31Lattice := by
  rcases hu with ⟨a, b, c, hu0, hu1, hu2⟩
  refine ⟨-b, a - b, c, ?_, ?_, ?_⟩
  · simp [rot120_3D_apply, hu0, hu1]; ring_nf; rw [sq_sqrt3_p31]; ring
  · simp [rot120_3D_apply, hu0, hu1]; ring
  · simp [rot120_3D_apply, hu2]

private lemma linearPart_p31Screw_pow_preserves (m : ℕ) {u : Euc 3} (hu : u ∈ p31Lattice) :
    linearPart (p31Screw ^ m) u ∈ p31Lattice := by
  induction m with
  | zero => simpa using hu
  | succ m ih =>
    rw [pow_succ', map_mul]; change linearPart p31Screw (linearPart (p31Screw ^ m) u) ∈ _
    rw [linearPart_p31Screw]; exact rot120_3D_preserves_p31Lattice ih

private noncomputable def p31NFSubgroup : Subgroup (EucIsom 3) where
  carrier := {f | ∃ (v : Euc 3) (k : Fin 3), v ∈ p31Lattice ∧ f = transIsom v * p31Screw ^ k.1}
  one_mem' := ⟨0, 0, p31Lattice_zero, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨v1, k1, hv1, rfl⟩ ⟨v2, k2, hv2, rfl⟩
    have hv2' : linearPart (p31Screw ^ k1.1) v2 ∈ p31Lattice :=
      linearPart_p31Screw_pow_preserves k1.1 hv2
    have hpow : ∃ (w : Euc 3) (k3 : Fin 3), w ∈ p31Lattice ∧
        p31Screw ^ k1.1 * p31Screw ^ k2.1 = transIsom w * p31Screw ^ k3.1 := by
      have he3 : WithLp.toLp 2 ![0, 0, (1 : ℝ)] ∈ p31Lattice := ⟨0, 0, 1, by simp, by simp, by simp⟩
      fin_cases k1 <;> fin_cases k2
      · exact ⟨0, 0, p31Lattice_zero, by simp⟩
      · exact ⟨0, 1, p31Lattice_zero, by simp⟩
      · exact ⟨0, 2, p31Lattice_zero, by simp⟩
      · exact ⟨0, 1, p31Lattice_zero, by simp⟩
      · exact ⟨0, 2, p31Lattice_zero, by simp [pow_two]⟩
      · exact ⟨WithLp.toLp 2 ![0, 0, (1 : ℝ)], 0, he3, by
          simpa [pow_two, mul_assoc] using p31Screw_cube⟩
      · exact ⟨0, 2, p31Lattice_zero, by simp⟩
      · exact ⟨WithLp.toLp 2 ![0, 0, (1 : ℝ)], 0, he3, by
          simpa [pow_two, mul_assoc] using p31Screw_cube⟩
      · refine ⟨WithLp.toLp 2 ![0, 0, (1 : ℝ)], 1, he3, ?_⟩
        calc p31Screw ^ 2 * p31Screw ^ 2 = (p31Screw * p31Screw * p31Screw) * p31Screw := by
              simp only [pow_two]; group
          _ = transIsom (WithLp.toLp 2 ![0, 0, (1 : ℝ)]) * p31Screw ^ 1 := by
              rw [p31Screw_cube, pow_one]
    rcases hpow with ⟨w, k3, hw, hpow_eq⟩
    refine ⟨v1 + linearPart (p31Screw ^ k1.1) v2 + w, k3,
      p31Lattice_add (p31Lattice_add hv1 hv2') hw, ?_⟩
    calc (transIsom v1 * p31Screw ^ k1.1) * (transIsom v2 * p31Screw ^ k2.1)
        = transIsom v1 * (p31Screw ^ k1.1 * transIsom v2) * p31Screw ^ k2.1 := by group
      _ = (transIsom v1 * transIsom (linearPart (p31Screw ^ k1.1) v2)) *
            (p31Screw ^ k1.1 * p31Screw ^ k2.1) := by rw [isom_mul_trans]; group
      _ = transIsom (v1 + linearPart (p31Screw ^ k1.1) v2) * (transIsom w * p31Screw ^ k3.1) := by
            rw [← transIsom_add, hpow_eq]
      _ = transIsom (v1 + linearPart (p31Screw ^ k1.1) v2 + w) * p31Screw ^ k3.1 := by
            rw [← mul_assoc, ← transIsom_add]
  inv_mem' := by
    rintro _ ⟨v, k, hv, rfl⟩
    have hinv_k : ∃ (w : Euc 3) (k' : Fin 3), w ∈ p31Lattice ∧
        (p31Screw ^ k.1)⁻¹ = transIsom w * p31Screw ^ k'.1 := by
      have he3m : WithLp.toLp 2 ![0, 0, (-1 : ℝ)] ∈ p31Lattice := ⟨0, 0, -1, by simp, by simp, by simp⟩
      have hcube_inv : transIsom (WithLp.toLp 2 ![0, 0, (-1 : ℝ)]) * (p31Screw * p31Screw * p31Screw) = 1 := by
        rw [p31Screw_cube, ← transIsom_add]
        have : WithLp.toLp 2 ![0, 0, (-1 : ℝ)] + WithLp.toLp 2 ![0, 0, (1 : ℝ)] = 0 := by
          ext i; fin_cases i <;> simp
        rw [this, transIsom_zero]
      fin_cases k
      · exact ⟨0, 0, p31Lattice_zero, by simp⟩
      · refine ⟨WithLp.toLp 2 ![0, 0, (-1 : ℝ)], 2, he3m, ?_⟩
        apply inv_eq_of_mul_eq_one_left
        simpa [pow_two, mul_assoc] using hcube_inv
      · refine ⟨WithLp.toLp 2 ![0, 0, (-1 : ℝ)], 1, he3m, ?_⟩
        apply inv_eq_of_mul_eq_one_left
        simpa [pow_two, mul_assoc] using hcube_inv
    rcases hinv_k with ⟨w, k', hw, hkinv⟩
    have hv' : linearPart (p31Screw ^ k'.1) (-v) ∈ p31Lattice :=
      linearPart_p31Screw_pow_preserves k'.1 (p31Lattice_neg hv)
    refine ⟨w + linearPart (p31Screw ^ k'.1) (-v), k', p31Lattice_add hw hv', ?_⟩
    calc (transIsom v * p31Screw ^ k.1)⁻¹
        = (p31Screw ^ k.1)⁻¹ * (transIsom v)⁻¹ := by group
      _ = transIsom w * (p31Screw ^ k'.1 * transIsom (-v)) := by
            rw [hkinv, ← transIsom_neg, mul_assoc]
      _ = transIsom (w + linearPart (p31Screw ^ k'.1) (-v)) * p31Screw ^ k'.1 := by
            rw [isom_mul_trans, ← mul_assoc, ← transIsom_add]

private lemma mem_p31Group_iff (f : EucIsom 3) :
    f ∈ p31Group ↔ ∃ (v : Euc 3) (k : Fin 3), v ∈ p31Lattice ∧ f = transIsom v * p31Screw ^ k.1 := by
  constructor
  · intro hf
    have hle : p31Group ≤ p31NFSubgroup := by
      rw [p31Group, Subgroup.closure_le]
      rintro g (rfl | ⟨v, hv, rfl⟩)
      · exact ⟨0, 1, p31Lattice_zero, by simp⟩
      · exact ⟨v, 0, hv, by simp⟩
    exact hle hf
  · rintro ⟨v, k, hv, rfl⟩
    exact p31Group.mul_mem (Subgroup.subset_closure (Or.inr ⟨v, hv, rfl⟩))
      (p31Group.pow_mem (Subgroup.subset_closure (Or.inl rfl)) k.1)

private lemma p31_z_shift (v : Euc 3) (k : Fin 3) (x : Euc 3) :
    ((transIsom v * p31Screw ^ k.1) x) 2 = x 2 + v 2 + (k.1 : ℝ) / 3 := by
  fin_cases k
  · simp [transIsom_apply]
  · simp [IsometryEquiv.mul_apply, transIsom_apply, p31Screw_apply]; ring
  · change ((p31Screw (p31Screw x)) + v) 2 = _
    rw [p31Screw_apply, p31Screw_apply]; simp; ring

private lemma p31_isTorsionFree : IsTorsionFree p31Group := by
  intro γ hfin
  rcases isOfFinOrder_pow_eq_one hfin with ⟨m, hmpos, hm1⟩
  rcases (mem_p31Group_iff γ.1).mp γ.2 with ⟨v, k, ⟨a, b, c, hv0, hv1, hv2⟩, hγ⟩
  have hz_pow : ∀ r : ℕ, ((γ.1 ^ r) 0) 2 = (r : ℝ) * ((c : ℝ) + (k.1 : ℝ) / 3) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ']
      change (γ.1 ((γ.1 ^ r) 0)) 2 = _
      have hstep := p31_z_shift v k ((γ.1 ^ r) 0)
      rw [← hγ] at hstep
      rw [hstep, ih, hv2]
      push_cast; ring
  have hm0 : ((γ.1 ^ m) 0) 2 = 0 := by
    have hpow1 : γ.1 ^ m = 1 := by
      have := congrArg Subtype.val hm1; simpa using this
    simp [hpow1]
  rw [hz_pow m] at hm0
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmpos)
  have hck : (c : ℝ) + (k.1 : ℝ) / 3 = 0 := (mul_eq_zero.mp hm0).resolve_left hm_ne
  have hk0 : k = 0 := by
    have h3c : (3 * c + (k.1 : ℤ) : ℤ) = 0 := by
      have : ((3 * c + (k.1 : ℤ) : ℤ) : ℝ) = 0 := by push_cast; linarith
      exact_mod_cast this
    fin_cases k <;> omega
  subst hk0
  have hpow_v : γ.1 ^ m = transIsom ((m : ℝ) • v) := by
    rw [hγ]; simp only [Fin.val_zero, pow_zero, mul_one]; exact transIsom_pow v m
  have hmv : (m : ℝ) • v = 0 := transIsom_injective (by
    have hpow1 : γ.1 ^ m = 1 := by have := congrArg Subtype.val hm1; simpa using this
    rw [← hpow_v, transIsom_zero, hpow1])
  have hv0' : v = 0 := (smul_eq_zero.mp hmv).resolve_left hm_ne
  exact Subtype.ext (by simp [hγ, hv0'])

private lemma p31_isCocompactCryst : IsCocompactCryst p31Group := by
  refine ⟨?_, ?_, ?_⟩
  · intro R
    let M : ℤ := ⌊4 * R + 8⌋ + 2
    let B : Set ℤ := Set.Icc (-M) M
    have hBfin : B.Finite := Set.finite_Icc _ _
    let S : Set (EucIsom 3) :=
      (fun p : (ℤ × ℤ × ℤ) × Fin 3 =>
        transIsom (WithLp.toLp 2 ![(p.1.1 : ℝ) - (p.1.2.1 : ℝ) / 2,
          (p.1.2.1 : ℝ) * Real.sqrt 3 / 2, (p.1.2.2 : ℝ)]) * p31Screw ^ p.2.1) ''
        ((B ×ˢ (B ×ˢ B)) ×ˢ Set.univ)
    have hSfin : S.Finite := ((hBfin.prod (hBfin.prod hBfin)).prod Set.finite_univ).image _
    have hsub : (Subtype.val '' {γ : p31Group | ‖γ.1 0‖ ≤ R}) ⊆ S := by
      rintro _ ⟨⟨f, hf⟩, hR, rfl⟩
      rcases (mem_p31Group_iff f).mp hf with ⟨v, k, ⟨a, b, c, hv0, hv1, hv2⟩, rfl⟩
      change ‖(transIsom v * p31Screw ^ k.1) 0‖ ≤ R at hR
      have h0x : ((transIsom v * p31Screw ^ k.1) 0) 0 = v 0 := by
        fin_cases k <;> simp [IsometryEquiv.mul_apply, transIsom_apply, p31Screw_apply, pow_two]
      have h0y : ((transIsom v * p31Screw ^ k.1) 0) 1 = v 1 := by
        fin_cases k <;> simp [IsometryEquiv.mul_apply, transIsom_apply, p31Screw_apply, pow_two]
      have h0z : ((transIsom v * p31Screw ^ k.1) 0) 2 = v 2 + (k.1 : ℝ) / 3 := by
        simpa using p31_z_shift v k 0
      have hle0 : |v 0| ≤ R := by
        rw [← h0x, ← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ 0).trans hR
      have hle1 : |v 1| ≤ R := by
        rw [← h0y, ← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ 1).trans hR
      have hle2 : |v 2 + (k.1 : ℝ) / 3| ≤ R := by
        rw [← h0z, ← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ 2).trans hR
      have hR0 : 0 ≤ R := (abs_nonneg _).trans hle0
      have hsqrt3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by
        nlinarith [sq_sqrt3_p31, Real.sqrt_nonneg 3]
      have hfl := Int.lt_floor_add_one (4 * R + 8)
      have hM_ge : 4 * R + 8 < (M : ℝ) := by simp only [M]; push_cast; linarith
      have hk_le : (0 : ℝ) ≤ (k.1 : ℝ) / 3 ∧ (k.1 : ℝ) / 3 ≤ 1 := by
        fin_cases k <;> norm_num
      rw [hv0, abs_le] at hle0
      rw [hv1, abs_le] at hle1
      rw [hv2, abs_le] at hle2
      have hb_mem : b ∈ B := by
        have hub : (b : ℝ) ≤ (M : ℝ) := by nlinarith
        have hlb : ((-M : ℤ) : ℝ) ≤ (b : ℝ) := by rw [Int.cast_neg]; nlinarith
        exact ⟨by exact_mod_cast hlb, by exact_mod_cast hub⟩
      have ha_mem : a ∈ B := by
        have hub : (a : ℝ) ≤ (M : ℝ) := by nlinarith
        have hlb : ((-M : ℤ) : ℝ) ≤ (a : ℝ) := by rw [Int.cast_neg]; nlinarith
        exact ⟨by exact_mod_cast hlb, by exact_mod_cast hub⟩
      have hc_mem : c ∈ B := by
        have hub : (c : ℝ) ≤ (M : ℝ) := by linarith
        have hlb : ((-M : ℤ) : ℝ) ≤ (c : ℝ) := by rw [Int.cast_neg]; linarith
        exact ⟨by exact_mod_cast hlb, by exact_mod_cast hub⟩
      refine ⟨((a, b, c), k), ⟨⟨ha_mem, hb_mem, hc_mem⟩, trivial⟩, ?_⟩
      refine congrArg (fun u => transIsom u * p31Screw ^ k.1) ?_
      ext i; fin_cases i <;> simp [hv0, hv1, hv2]
    exact (hSfin.subset hsub).of_finite_image Subtype.val_injective.injOn
  · rw [eq_top_iff]
    intro v _
    have he0 : WithLp.toLp 2 ![(1 : ℝ), 0, 0] ∈ transLattice p31Group :=
      (mem_p31Group_iff _).mpr ⟨WithLp.toLp 2 ![(1 : ℝ), 0, 0], 0, ⟨1, 0, 0, by norm_num, by norm_num, by norm_num⟩, by simp⟩
    have hw : WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt 3 / 2, 0] ∈ transLattice p31Group :=
      (mem_p31Group_iff _).mpr ⟨WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt 3 / 2, 0], 0, ⟨0, 1, 0, by norm_num, by norm_num, by norm_num⟩, by simp⟩
    have he2 : WithLp.toLp 2 ![0, 0, (1 : ℝ)] ∈ transLattice p31Group :=
      (mem_p31Group_iff _).mpr ⟨WithLp.toLp 2 ![0, 0, (1 : ℝ)], 0, ⟨0, 0, 1, by norm_num, by norm_num, by norm_num⟩, by simp⟩
    have hsqrt_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hv_eq : v = (v 0 + v 1 / Real.sqrt 3) • WithLp.toLp 2 ![(1 : ℝ), 0, 0] +
        (2 * v 1 / Real.sqrt 3) • WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt 3 / 2, 0] +
        (v 2) • WithLp.toLp 2 ![0, 0, (1 : ℝ)] := by
      ext i; fin_cases i
      · simp; field_simp [hsqrt_ne]; ring
      · simp; field_simp [hsqrt_ne]
      · simp
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span he0))
      (Submodule.smul_mem _ _ (Submodule.subset_span hw)))
      (Submodule.smul_mem _ _ (Submodule.subset_span he2))
  · refine (Set.finite_univ.image (fun k : Fin 3 => rot120_3D ^ k.1)).subset ?_
    rintro g ⟨f, hf, rfl⟩
    rcases (mem_p31Group_iff f).mp hf with ⟨v, k, _, rfl⟩
    exact ⟨k, trivial, by simp [map_mul, map_pow, linearPart_transIsom, linearPart_p31Screw]⟩

/-! ### 3. Surjection `q : p31Group →* p3Group` and 1D fibers `ΔF ≅ ℤ` -/

private noncomputable def projXY (x : Euc 3) : Euc 2 :=
  WithLp.toLp 2 ![x 0, x 1]

private lemma p31_proj_apply (v : Euc 3) (k : Fin 3) (x : Euc 3) :
    projXY ((transIsom v * p31Screw ^ k.1) x) =
      (transIsom (projXY v) * p3Rep k) (projXY x) := by
  fin_cases k
  · ext i; fin_cases i <;> simp [projXY, p3Rep_zero]
  · ext i; fin_cases i <;> simp [projXY, p3Rep, rot120_apply, p31Screw_apply]
  · ext i
    have hlhs : (transIsom v * p31Screw ^ 2) x = p31Screw (p31Screw x) + v := by
      simp [IsometryEquiv.mul_apply, transIsom_apply, pow_two]
    have hrhs : (transIsom (projXY v) * p3Rep 2) (projXY x) = rot120 (rot120 (projXY x)) + projXY v := by
      simp [IsometryEquiv.mul_apply, transIsom_apply, p3Rep, pow_two]
    change projXY ((transIsom v * p31Screw ^ 2) x) i = (transIsom (projXY v) * p3Rep 2) (projXY x) i
    rw [hlhs, hrhs, p31Screw_apply, p31Screw_apply, rot120_apply, rot120_apply]
    fin_cases i <;> simp [projXY]

private lemma p31_proj_unique (γ : p31Group) :
    ∃! g : p3Group, ∀ x : Euc 3, g.1 (projXY x) = projXY (γ.1 x) := by
  rcases (mem_p31Group_iff γ.1).mp γ.2 with ⟨v, k, ⟨a, b, c, hv0, hv1, _⟩, hγ⟩
  have hmem : transIsom (projXY v) * p3Rep k ∈ p3Group :=
    (mem_p3Group_iff _).mpr ⟨projXY v, k, ⟨a, b, hv0, hv1⟩, rfl⟩
  refine ⟨⟨transIsom (projXY v) * p3Rep k, hmem⟩, fun x => ?_, fun g' hg' => ?_⟩
  · rw [hγ]; exact (p31_proj_apply v k x).symm
  · apply Subtype.ext; apply IsometryEquiv.ext; intro y
    let x : Euc 3 := WithLp.toLp 2 ![y 0, y 1, 0]
    have hxy : projXY x = y := by ext i; fin_cases i <;> rfl
    rw [← hxy, hg' x, hγ, p31_proj_apply]

private noncomputable def p31ToP3 : p31Group →* p3Group where
  toFun γ := Classical.choose (p31_proj_unique γ)
  map_one' := ((Classical.choose_spec (p31_proj_unique 1)).2 1 (fun _ => rfl)).symm
  map_mul' γ₁ γ₂ := by
    have h1 := (Classical.choose_spec (p31_proj_unique γ₁)).1
    have h2 := (Classical.choose_spec (p31_proj_unique γ₂)).1
    exact ((Classical.choose_spec (p31_proj_unique (γ₁ * γ₂))).2
      (Classical.choose (p31_proj_unique γ₁) * Classical.choose (p31_proj_unique γ₂))
      (fun x => by
        change (Classical.choose (p31_proj_unique γ₁)).1
          ((Classical.choose (p31_proj_unique γ₂)).1 (projXY x)) = projXY (γ₁.1 (γ₂.1 x))
        rw [h2 x, h1 (γ₂.1 x)])).symm

private lemma p31ToP3_spec (γ : p31Group) (x : Euc 3) :
    (p31ToP3 γ).1 (projXY x) = projXY (γ.1 x) :=
  (Classical.choose_spec (p31_proj_unique γ)).1 x

private lemma p31ToP3_surjective : Function.Surjective p31ToP3 := by
  intro g
  rcases (mem_p3Group_iff g.1).mp g.2 with ⟨v, k, ⟨a, b, hv0, hv1⟩, hg⟩
  let v3 : Euc 3 := WithLp.toLp 2 ![v 0, v 1, 0]
  have hv3 : v3 ∈ p31Lattice := ⟨a, b, 0, hv0, hv1, by simp [v3]⟩
  let γ : p31Group := ⟨transIsom v3 * p31Screw ^ k.1, (mem_p31Group_iff _).mpr ⟨v3, k, hv3, rfl⟩⟩
  refine ⟨γ, ?_⟩
  apply Subtype.ext; apply IsometryEquiv.ext; intro y
  let x : Euc 3 := WithLp.toLp 2 ![y 0, y 1, 0]
  have hxy : projXY x = y := by ext i; fin_cases i <;> rfl
  rw [← hxy, p31ToP3_spec, show γ.1 = transIsom v3 * p31Screw ^ k.1 from rfl, p31_proj_apply]
  have hpv : projXY v3 = v := by ext i; fin_cases i <;> rfl
  rw [hpv, hg]

theorem ex_2_7_p31_obstruction_proved :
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
    M p3Group * W (znGroup 1) < W p31Group := by
  have htf := p31_isTorsionFree
  have hp31_mw := torsionFree_MW p31Group htf
  have hp3_md := p3_M_and_dim
  have hzn := example_zn_MW_proved 1
  refine ⟨p31_isCocompactCryst, htf, hp31_mw.1, hp31_mw.2.1, hp31_mw.2.2,
    p3_isCocompactCryst, hp3_md.1, hp3_md.2.1, hp3_md.2.2, ?_,
    hzn.2.2.1, hzn.2.2.2, by rw [hp3_md.2.1, hzn.2.2.2, hp31_mw.2.2]; norm_num⟩
  refine ⟨p31ToP3, p31ToP3_surjective, p31ToP3_spec, ?_⟩
  intro FB hFB
  let zShift : p31Group → ℝ := fun γ => (γ.1 0) 2
  have hz_add : ∀ γ₁ γ₂ : p31Group, zShift (γ₁ * γ₂) = zShift γ₁ + zShift γ₂ := by
    intro γ₁ γ₂
    rcases (mem_p31Group_iff γ₁.1).mp γ₁.2 with ⟨v1, k1, _, h1⟩
    rcases (mem_p31Group_iff γ₂.1).mp γ₂.2 with ⟨v2, k2, _, h2⟩
    change (γ₁.1 (γ₂.1 0)) 2 = (γ₁.1 0) 2 + (γ₂.1 0) 2
    rw [h1, p31_z_shift, p31_z_shift]
    simp; ring
  have hz_int : ∀ γ : p31Group, ∃ m : ℤ, 3 * zShift γ = (m : ℝ) := by
    intro γ
    rcases (mem_p31Group_iff γ.1).mp γ.2 with ⟨v, k, ⟨_, _, c, _, _, hv2⟩, hγ⟩
    refine ⟨3 * c + k.1, ?_⟩
    change 3 * (γ.1 0) 2 = _
    rw [hγ, p31_z_shift, hv2]
    simp; ring
  let ψ0 : Subgroup.comap p31ToP3 FB →* EucIsom 1 :=
    { toFun := fun γ => transIsom (WithLp.toLp 2 ![zShift γ.1])
      map_one' := by
        change transIsom (WithLp.toLp 2 ![zShift 1]) = 1
        have h0 : zShift 1 = 0 := rfl
        rw [h0, transIsom_vec1_zero]
      map_mul' := fun a b => by
        rw [← transIsom_add]; congr 1; ext i; fin_cases i; exact hz_add a.1 b.1 }
  let ΔF : Subgroup (EucIsom 1) := ψ0.range
  let ψ : Subgroup.comap p31ToP3 FB →* ΔF := ψ0.rangeRestrict
  have hψ_surj : Function.Surjective ψ := ψ0.rangeRestrict_surjective
  have hΔF_tf : IsTorsionFree ΔF := by
    intro d hd
    rcases isOfFinOrder_pow_eq_one hd with ⟨m, hmpos, hm1⟩
    rcases d.2 with ⟨γ, hγ⟩
    have hpow : d.1 ^ m = transIsom (WithLp.toLp 2 ![(m : ℝ) * zShift γ.1]) := by
      rw [← hγ]; change (transIsom (WithLp.toLp 2 ![zShift γ.1])) ^ m = _
      rw [transIsom_pow]; congr 1; ext i; fin_cases i; simp
    have h0 : WithLp.toLp 2 ![(m : ℝ) * zShift γ.1] = 0 :=
      transIsom_injective (by
        have hpow1 : d.1 ^ m = 1 := by have := congrArg Subtype.val hm1; simpa using this
        rw [← hpow, transIsom_zero, hpow1])
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmpos)
    have hz0 : zShift γ.1 = 0 := (mul_eq_zero.mp (congrArg (fun u : Euc 1 => u 0) h0)).resolve_left hm_ne
    exact Subtype.ext (by rw [← hγ]; change transIsom (WithLp.toLp 2 ![zShift γ.1]) = 1; rw [hz0, transIsom_vec1_zero])
  have hΔF_mw := torsionFree_MW ΔF hΔF_tf
  have hker_fin : (ψ.ker : Set (Subgroup.comap p31ToP3 FB)).Finite := by
    have hker_sub : (ψ.ker : Set (Subgroup.comap p31ToP3 FB)) ⊆ {1} := by
      intro γ hγ
      have hz0 : zShift γ.1 = 0 := by
        have h1 : transIsom (WithLp.toLp 2 ![zShift γ.1]) = 1 := congrArg Subtype.val hγ
        have h2 : WithLp.toLp 2 ![zShift γ.1] = 0 := transIsom_injective (by rwa [transIsom_zero])
        exact congrArg (fun u : Euc 1 => u 0) h2
      rcases (mem_p31Group_iff γ.1.1).mp γ.1.2 with ⟨v, k, ⟨a, b, c, hv0, hv1, hv2⟩, hγe⟩
      have hck : (c : ℝ) + (k.1 : ℝ) / 3 = 0 := by
        have hshift := p31_z_shift v k 0
        rw [← hγe, hv2] at hshift
        change (γ.1.1 0) 2 = 0 at hz0
        simp only [PiLp.zero_apply, zero_add] at hshift
        linarith
      have hk0 : k = 0 := by
        have h3c : (3 * c + (k.1 : ℤ) : ℤ) = 0 := by
          have : ((3 * c + (k.1 : ℤ) : ℤ) : ℝ) = 0 := by push_cast; linarith
          exact_mod_cast this
        fin_cases k <;> omega
      subst hk0
      have hc0 : c = 0 := by simpa using hck
      have hq_mem : p31ToP3 γ.1 ∈ FB := γ.2
      have hq_eq : (p31ToP3 γ.1).1 = transIsom (projXY v) := by
        apply IsometryEquiv.ext; intro y
        let x : Euc 3 := WithLp.toLp 2 ![y 0, y 1, 0]
        have hxy : projXY x = y := by ext i; fin_cases i <;> rfl
        rw [← hxy, p31ToP3_spec, hγe, p31_proj_apply, p3Rep_zero, mul_one]
      rcases cartan_fixed_point FB hFB.1 with ⟨x0, hx0⟩
      have hfix := hx0 (p31ToP3 γ.1) hq_mem
      rw [hq_eq, transIsom_apply] at hfix
      have hpv0 : projXY v = 0 := by
        have h2 : projXY v = (x0 + projXY v) - x0 := by abel
        rw [h2, hfix, sub_self]
      have hv0' : v = 0 := by
        ext i; fin_cases i
        · exact congrArg (fun u : Euc 2 => u 0) hpv0
        · exact congrArg (fun u : Euc 2 => u 1) hpv0
        · change v 2 = 0; rw [hv2, hc0]; simp
      exact Subtype.ext (Subtype.ext (by simp [hγe, hv0']))
    exact (Set.toFinite ({1} : Set _)).subset hker_sub
  refine ⟨ΔF, ψ, hψ_surj, hker_fin, ?_, hΔF_mw.1, hΔF_mw.2.1, hΔF_mw.2.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro R
    let M : ℤ := ⌊3 * R + 2⌋ + 1
    let B : Set ℤ := Set.Icc (-M) M
    let S : Set (EucIsom 1) :=
      (fun m : ℤ => transIsom (WithLp.toLp 2 ![(m : ℝ) / 3])) '' B
    have hSfin : S.Finite := (Set.finite_Icc _ _).image _
    have hsub : (Subtype.val '' {d : ΔF | ‖d.1 0‖ ≤ R}) ⊆ S := by
      rintro _ ⟨⟨f, ⟨γ, rfl⟩⟩, hR, rfl⟩
      rcases hz_int γ.1 with ⟨m, hm⟩
      change ‖(transIsom (WithLp.toLp 2 ![zShift γ.1])) 0‖ ≤ R at hR
      have hnorm : |zShift γ.1| ≤ R := by simpa [norm_euc1] using hR
      have hfl := Int.lt_floor_add_one (3 * R + 2)
      have hM_ge : 3 * R + 2 < (M : ℝ) := by simp only [M]; push_cast; linarith
      rw [abs_le] at hnorm
      have hm_mem : m ∈ B := by
        have hub : (m : ℝ) ≤ (M : ℝ) := by linarith
        have hlb : ((-M : ℤ) : ℝ) ≤ (m : ℝ) := by rw [Int.cast_neg]; linarith
        exact ⟨by exact_mod_cast hlb, by exact_mod_cast hub⟩
      refine ⟨m, hm_mem, ?_⟩
      apply congrArg transIsom
      ext i; fin_cases i; simp; linarith
    exact (hSfin.subset hsub).of_finite_image Subtype.val_injective.injOn
  · rw [eq_top_iff]
    intro v _
    let e3 : p31Group := ⟨transIsom (WithLp.toLp 2 ![0, 0, (1 : ℝ)]),
      (mem_p31Group_iff _).mpr ⟨WithLp.toLp 2 ![0, 0, (1 : ℝ)], 0, ⟨0, 0, 1, by simp, by simp, by simp⟩, by simp⟩⟩
    have he3_ker : p31ToP3 e3 = 1 := by
      apply Subtype.ext; apply IsometryEquiv.ext; intro y
      let x : Euc 3 := WithLp.toLp 2 ![y 0, y 1, 0]
      have hxy : projXY x = y := by ext i; fin_cases i <;> rfl
      rw [← hxy, p31ToP3_spec]
      ext i; fin_cases i <;> simp [e3, projXY]
    have he3_mem : e3 ∈ Subgroup.comap p31ToP3 FB := by
      show p31ToP3 e3 ∈ FB; rw [he3_ker]; exact FB.one_mem
    have h1_lat : WithLp.toLp 2 ![(1 : ℝ)] ∈ transLattice ΔF := by
      exact ⟨⟨e3, he3_mem⟩, by
        change transIsom (WithLp.toLp 2 ![zShift e3]) = transIsom (WithLp.toLp 2 ![(1 : ℝ)])
        apply congrArg transIsom; ext i; fin_cases i; simp [zShift, e3]⟩
    have hv_eq : v = v 0 • WithLp.toLp 2 ![(1 : ℝ)] := by ext i; fin_cases i; simp
    rw [hv_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h1_lat)
  · refine (Set.toFinite ({1} : Set (Orth 1))).subset ?_
    rintro g ⟨f, ⟨γ, rfl⟩, rfl⟩
    simp [ψ0, linearPart_transIsom]

end LebedevaOrbifolds.Proofs
