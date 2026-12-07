module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Midpoint
public import LebedevaOrbifolds.Proofs.Basics
public import LebedevaOrbifolds.Proofs.MidpointCore

@[expose] public section

/-!
# Proposition 2.5: Sharpness of Mutual Preservation on `I2_1 3`

This module proves `prop_2_5_i213_overlap`: the body-centered cubic space group
`I2_1 3` is cocompact crystallographic, its 1-dimensional `C_2`-axis `B_1` and
`C_3`-axis `B_2` are maximal fixed flats in distinct conjugacy classes `c_1 ≠ c_2`,
and the intersection `tildeWFlat i213Group c_1 B_1 ∩ tildeWFlat i213Group c_2 B_2`
contains an explicit nonempty open cube around `z(1/100, 1/10000)`.
-/

namespace LebedevaOrbifolds.Proofs

open LebedevaOrbifolds

/-! ### 0. Clean coordinate accessors for `Euc 3` -/

private lemma vec3_0 (a b c : ℝ) : (WithLp.toLp 2 ![a, b, c] : Euc 3) 0 = a := rfl
private lemma vec3_1 (a b c : ℝ) : (WithLp.toLp 2 ![a, b, c] : Euc 3) 1 = b := rfl
private lemma vec3_2 (a b c : ℝ) : (WithLp.toLp 2 ![a, b, c] : Euc 3) 2 = c := rfl

/-! ### 1. Explicit normal form for `I2_1 3` -/

private lemma bccLattice_iff (v : Euc 3) :
    v ∈ bccLattice ↔
      ∃ k0 k1 k2 : ℤ,
        v 0 = (k0 : ℝ) / 2 ∧ v 1 = (k1 : ℝ) / 2 ∧ v 2 = (k2 : ℝ) / 2 ∧
        k0 % 2 = k1 % 2 ∧ k1 % 2 = k2 % 2 := by
  constructor
  · rintro ⟨a, b, c, w, h0, h1, h2⟩
    refine ⟨2 * a + w, 2 * b + w, 2 * c + w, ?_, ?_, ?_, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
    · push_cast; linarith
    · omega
    · omega
  · rintro ⟨k0, k1, k2, h0, h1, h2, h01, h12⟩
    refine ⟨k0 / 2, k1 / 2, k2 / 2, k0 % 2, ?_, ?_, ?_⟩
    · have hk0 : (2 * (k0 / 2) + k0 % 2 : ℤ) = k0 := by omega
      have hk0' : (2 : ℝ) * (k0 / 2 : ℤ) + (k0 % 2 : ℤ) = (k0 : ℝ) := by exact_mod_cast hk0
      linarith
    · have hk1 : (2 * (k1 / 2) + k0 % 2 : ℤ) = k1 := by omega
      have hk1' : (2 : ℝ) * (k1 / 2 : ℤ) + (k0 % 2 : ℤ) = (k1 : ℝ) := by exact_mod_cast hk1
      linarith
    · have hk2 : (2 * (k2 / 2) + k0 % 2 : ℤ) = k2 := by omega
      have hk2' : (2 : ℝ) * (k2 / 2 : ℤ) + (k0 % 2 : ℤ) = (k2 : ℝ) := by exact_mod_cast hk2
      linarith

private lemma bccLattice_zero : (0 : Euc 3) ∈ bccLattice :=
  ⟨0, 0, 0, 0, by simp, by simp, by simp⟩

private lemma bccLattice_add {u v : Euc 3} (hu : u ∈ bccLattice) (hv : v ∈ bccLattice) :
    u + v ∈ bccLattice := by
  rcases hu with ⟨a1, b1, c1, w1, h01, h11, h21⟩
  rcases hv with ⟨a2, b2, c2, w2, h02, h12, h22⟩
  refine ⟨a1 + a2, b1 + b2, c1 + c2, w1 + w2, ?_, ?_, ?_⟩ <;>
    · simp only [PiLp.add_apply]; push_cast; linarith

private lemma bccLattice_neg {u : Euc 3} (hu : u ∈ bccLattice) : -u ∈ bccLattice := by
  rcases hu with ⟨a, b, c, w, h0, h1, h2⟩
  refine ⟨-a, -b, -c, -w, ?_, ?_, ?_⟩ <;>
    · simp only [PiLp.neg_apply]; push_cast; linarith

private noncomputable def i213R2 : EucIsom 3 :=
  i213S * i213R1 * i213S⁻¹

private noncomputable def i213R3 : EucIsom 3 :=
  i213S⁻¹ * i213R1 * i213S

private lemma i213R1_apply (x : Euc 3) :
    i213R1 x = WithLp.toLp 2 ![x 0, -x 1, (1 / 2 : ℝ) - x 2] := by
  ext i
  fin_cases i
  · simp [i213R1, cubicRx, transIsom]
  · simp [i213R1, cubicRx, transIsom]
  · simp [i213R1, cubicRx, transIsom]; ring

private lemma i213S_apply (x : Euc 3) :
    i213S x = WithLp.toLp 2 ![x 1, x 2, x 0] := by
  ext i
  fin_cases i <;> simp [i213S, cubicS]

private lemma i213S_inv_apply (x : Euc 3) :
    i213S⁻¹ x = WithLp.toLp 2 ![x 2, x 0, x 1] := by
  ext i
  fin_cases i <;> rfl

private lemma i213S_pow2_apply (x : Euc 3) :
    (i213S * i213S) x = WithLp.toLp 2 ![x 2, x 0, x 1] := by
  ext i
  fin_cases i <;> simp [IsometryEquiv.mul_apply, i213S_apply]

private lemma i213S_pow3 : i213S * i213S * i213S = 1 := by
  ext x i
  fin_cases i <;> simp [IsometryEquiv.mul_apply, i213S_apply]

private lemma i213S_inv_eq : i213S⁻¹ = i213S * i213S := by
  apply inv_eq_of_mul_eq_one_right
  simpa [mul_assoc] using i213S_pow3

private lemma i213R2_apply (x : Euc 3) :
    i213R2 x = WithLp.toLp 2 ![-x 0, (1 / 2 : ℝ) - x 1, x 2] := by
  ext i
  fin_cases i <;>
    simp [i213R2, IsometryEquiv.mul_apply, i213S_apply, i213R1_apply, i213S_inv_apply]

private lemma i213R3_apply (x : Euc 3) :
    i213R3 x = WithLp.toLp 2 ![(1 / 2 : ℝ) - x 0, x 1, -x 2] := by
  ext i
  fin_cases i <;>
    simp [i213R3, IsometryEquiv.mul_apply, i213S_apply, i213R1_apply, i213S_inv_apply]

private noncomputable def v4Rep (a : Fin 4) : EucIsom 3 :=
  match a.1 with
  | 0 => 1
  | 1 => i213R1
  | 2 => i213R2
  | _ => i213R3

private noncomputable def sRep (b : Fin 3) : EucIsom 3 :=
  match b.1 with
  | 0 => 1
  | 1 => i213S
  | _ => i213S * i213S

private lemma linearPart_v4Rep_preserves_bcc (a : Fin 4) {v : Euc 3} (hv : v ∈ bccLattice) :
    linearPart (v4Rep a) v ∈ bccLattice := by
  rw [bccLattice_iff] at hv ⊢
  rcases hv with ⟨k0, k1, k2, h0, h1, h2, h01, h12⟩
  have heq : ∀ x : Euc 3, linearPart (v4Rep a) x = v4Rep a x - v4Rep a 0 := fun x =>
    eq_sub_of_add_eq (isom_apply_eq (v4Rep a) x).symm
  rw [heq]
  fin_cases a
  · refine ⟨k0, k1, k2, ?_, ?_, ?_, h01, h12⟩ <;> simp [v4Rep, h0, h1, h2]
  · refine ⟨k0, -k1, -k2, ?_, ?_, ?_, by omega, by omega⟩
    · simp [v4Rep, i213R1_apply, h0]
    · simp [v4Rep, i213R1_apply, h1]; ring
    · simp [v4Rep, i213R1_apply, h2]; ring
  · refine ⟨-k0, -k1, k2, ?_, ?_, ?_, by omega, by omega⟩
    · simp [v4Rep, i213R2_apply, h0]; ring
    · simp [v4Rep, i213R2_apply, h1]; ring
    · simp [v4Rep, i213R2_apply, h2]
  · refine ⟨-k0, k1, -k2, ?_, ?_, ?_, by omega, by omega⟩
    · simp [v4Rep, i213R3_apply, h0]; ring
    · simp [v4Rep, i213R3_apply, h1]
    · simp [v4Rep, i213R3_apply, h2]; ring

private lemma linearPart_sRep_preserves_bcc (b : Fin 3) {v : Euc 3} (hv : v ∈ bccLattice) :
    linearPart (sRep b) v ∈ bccLattice := by
  rw [bccLattice_iff] at hv ⊢
  rcases hv with ⟨k0, k1, k2, h0, h1, h2, h01, h12⟩
  have heq : ∀ x : Euc 3, linearPart (sRep b) x = sRep b x - sRep b 0 := fun x =>
    eq_sub_of_add_eq (isom_apply_eq (sRep b) x).symm
  rw [heq]
  fin_cases b
  · refine ⟨k0, k1, k2, ?_, ?_, ?_, h01, h12⟩ <;> simp [sRep, h0, h1, h2]
  · refine ⟨k1, k2, k0, ?_, ?_, ?_, h12, by omega⟩ <;> simp [sRep, i213S_apply, h0, h1, h2]
  · refine ⟨k2, k0, k1, ?_, ?_, ?_, by omega, h01⟩ <;> simp [sRep, i213S_pow2_apply, h0, h1, h2]

private lemma isom_mul_transIsom {n : ℕ} (f : EucIsom n) (v : Euc n) :
    f * transIsom v = transIsom (linearPart f v) * f := by
  ext x
  simp only [IsometryEquiv.mul_apply, transIsom_apply]
  rw [isom_apply_eq f (x + v), isom_apply_eq f x, map_add]
  abel_nf

private lemma sRep_conj_v4Rep (b : Fin 3) (a : Fin 4) :
    ∃ a' : Fin 4, sRep b * v4Rep a = v4Rep a' * sRep b := by
  fin_cases b <;> fin_cases a
  · exact ⟨0, by simp [sRep, v4Rep]⟩
  · exact ⟨1, by simp [sRep, v4Rep]⟩
  · exact ⟨2, by simp [sRep, v4Rep]⟩
  · exact ⟨3, by simp [sRep, v4Rep]⟩
  · exact ⟨0, by simp [sRep, v4Rep]⟩
  · refine ⟨2, ?_⟩
    ext x i; fin_cases i <;> simp [sRep, v4Rep, IsometryEquiv.mul_apply, i213S_apply, i213R1_apply, i213R2_apply]
  · refine ⟨3, ?_⟩
    ext x i; fin_cases i <;> simp [sRep, v4Rep, IsometryEquiv.mul_apply, i213S_apply, i213R2_apply, i213R3_apply]
  · refine ⟨1, ?_⟩
    ext x i; fin_cases i <;> simp [sRep, v4Rep, IsometryEquiv.mul_apply, i213S_apply, i213R3_apply, i213R1_apply]
  · exact ⟨0, by simp [sRep, v4Rep]⟩
  · refine ⟨3, ?_⟩
    ext x i; fin_cases i <;> simp [sRep, v4Rep, IsometryEquiv.mul_apply, i213S_apply, i213R1_apply, i213R3_apply]
  · refine ⟨1, ?_⟩
    ext x i; fin_cases i <;> simp [sRep, v4Rep, IsometryEquiv.mul_apply, i213S_apply, i213R2_apply, i213R1_apply]
  · refine ⟨2, ?_⟩
    ext x i; fin_cases i <;> simp [sRep, v4Rep, IsometryEquiv.mul_apply, i213S_apply, i213R3_apply, i213R2_apply]

private lemma v4Rep_mul_v4Rep (a1 a2 : Fin 4) :
    ∃ (u : Euc 3) (a3 : Fin 4), u ∈ bccLattice ∧ v4Rep a1 * v4Rep a2 = transIsom u * v4Rep a3 := by
  fin_cases a1 <;> fin_cases a2
  · exact ⟨0, 0, bccLattice_zero, by simp [v4Rep]⟩
  · exact ⟨0, 1, bccLattice_zero, by simp [v4Rep]⟩
  · exact ⟨0, 2, bccLattice_zero, by simp [v4Rep]⟩
  · exact ⟨0, 3, bccLattice_zero, by simp [v4Rep]⟩
  · exact ⟨0, 1, bccLattice_zero, by simp [v4Rep]⟩
  · refine ⟨0, 0, bccLattice_zero, ?_⟩
    ext x i; fin_cases i <;> simp [v4Rep, IsometryEquiv.mul_apply, i213R1_apply]
  · refine ⟨WithLp.toLp 2 ![-(1 / 2 : ℝ), -(1 / 2 : ℝ), (1 / 2 : ℝ)], 3,
      ⟨-1, -1, 0, 1, by norm_num, by norm_num, by norm_num⟩, ?_⟩
    ext x i; fin_cases i <;> (simp [v4Rep, IsometryEquiv.mul_apply, i213R1_apply, i213R2_apply, i213R3_apply]; try ring)
  · refine ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), -(1 / 2 : ℝ), (1 / 2 : ℝ)], 2,
      ⟨0, -1, 0, 1, by norm_num, by norm_num, by norm_num⟩, ?_⟩
    ext x i; fin_cases i <;> (simp [v4Rep, IsometryEquiv.mul_apply, i213R1_apply, i213R2_apply, i213R3_apply]; try ring)
  · exact ⟨0, 2, bccLattice_zero, by simp [v4Rep]⟩
  · refine ⟨WithLp.toLp 2 ![-(1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)], 3,
      ⟨-1, 0, 0, 1, by norm_num, by norm_num, by norm_num⟩, ?_⟩
    ext x i; fin_cases i <;> (simp [v4Rep, IsometryEquiv.mul_apply, i213R1_apply, i213R2_apply, i213R3_apply]; try ring)
  · refine ⟨0, 0, bccLattice_zero, ?_⟩
    ext x i; fin_cases i <;> simp [v4Rep, IsometryEquiv.mul_apply, i213R2_apply]
  · refine ⟨WithLp.toLp 2 ![-(1 / 2 : ℝ), (1 / 2 : ℝ), -(1 / 2 : ℝ)], 1,
      ⟨-1, 0, -1, 1, by norm_num, by norm_num, by norm_num⟩, ?_⟩
    ext x i; fin_cases i <;> (simp [v4Rep, IsometryEquiv.mul_apply, i213R1_apply, i213R2_apply, i213R3_apply]; try ring)
  · exact ⟨0, 3, bccLattice_zero, by simp [v4Rep]⟩
  · refine ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), -(1 / 2 : ℝ), -(1 / 2 : ℝ)], 2,
      ⟨0, -1, -1, 1, by norm_num, by norm_num, by norm_num⟩, ?_⟩
    ext x i; fin_cases i <;> (simp [v4Rep, IsometryEquiv.mul_apply, i213R1_apply, i213R2_apply, i213R3_apply]; try ring)
  · refine ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), (1 / 2 : ℝ), -(1 / 2 : ℝ)], 1,
      ⟨0, 0, -1, 1, by norm_num, by norm_num, by norm_num⟩, ?_⟩
    ext x i; fin_cases i <;> (simp [v4Rep, IsometryEquiv.mul_apply, i213R1_apply, i213R2_apply, i213R3_apply]; try ring)
  · refine ⟨0, 0, bccLattice_zero, ?_⟩
    ext x i; fin_cases i <;> simp [v4Rep, IsometryEquiv.mul_apply, i213R3_apply]

private lemma sRep_mul_sRep (b1 b2 : Fin 3) :
    ∃ b3 : Fin 3, sRep b1 * sRep b2 = sRep b3 := by
  fin_cases b1 <;> fin_cases b2
  · exact ⟨0, by simp [sRep]⟩
  · exact ⟨1, by simp [sRep]⟩
  · exact ⟨2, by simp [sRep]⟩
  · exact ⟨1, by simp [sRep]⟩
  · exact ⟨2, by simp [sRep]⟩
  · exact ⟨0, by simp [sRep, ← mul_assoc, i213S_pow3]⟩
  · exact ⟨2, by simp [sRep]⟩
  · exact ⟨0, by simp [sRep, i213S_pow3]⟩
  · exact ⟨1, by
      calc (i213S * i213S) * (i213S * i213S) = (i213S * i213S * i213S) * i213S := by group
        _ = 1 * i213S := by rw [i213S_pow3]
        _ = i213S := one_mul _⟩

private lemma v4Rep_inv (a : Fin 4) : (v4Rep a)⁻¹ = v4Rep a := by
  apply inv_eq_of_mul_eq_one_right
  fin_cases a
  · simp [v4Rep]
  · ext x i; fin_cases i <;> simp [v4Rep, IsometryEquiv.mul_apply, i213R1_apply]
  · ext x i; fin_cases i <;> simp [v4Rep, IsometryEquiv.mul_apply, i213R2_apply]
  · ext x i; fin_cases i <;> simp [v4Rep, IsometryEquiv.mul_apply, i213R3_apply]

private lemma sRep_inv (b : Fin 3) : ∃ b' : Fin 3, (sRep b)⁻¹ = sRep b' := by
  fin_cases b
  · exact ⟨0, by simp [sRep]⟩
  · exact ⟨2, i213S_inv_eq⟩
  · refine ⟨1, ?_⟩
    apply inv_eq_of_mul_eq_one_right
    exact i213S_pow3

private noncomputable def i213NormalFormSubgroup : Subgroup (EucIsom 3) where
  carrier := {f : EucIsom 3 | ∃ (v : Euc 3) (a : Fin 4) (b : Fin 3),
    v ∈ bccLattice ∧ f = transIsom v * v4Rep a * sRep b}
  one_mem' := ⟨0, 0, 0, bccLattice_zero, by simp [v4Rep, sRep]⟩
  mul_mem' := by
    rintro _ _ ⟨v1, a1, b1, hv1, rfl⟩ ⟨v2, a2, b2, hv2, rfl⟩
    have hv2' : linearPart (v4Rep a1 * sRep b1) v2 ∈ bccLattice := by
      rw [map_mul]
      exact linearPart_v4Rep_preserves_bcc a1 (linearPart_sRep_preserves_bcc b1 hv2)
    rcases sRep_conj_v4Rep b1 a2 with ⟨a2', ha2'⟩
    rcases v4Rep_mul_v4Rep a1 a2' with ⟨u, a3, hu, ha3⟩
    rcases sRep_mul_sRep b1 b2 with ⟨b3, hb3⟩
    refine ⟨v1 + linearPart (v4Rep a1 * sRep b1) v2 + u, a3, b3,
      bccLattice_add (bccLattice_add hv1 hv2') hu, ?_⟩
    calc (transIsom v1 * v4Rep a1 * sRep b1) * (transIsom v2 * v4Rep a2 * sRep b2)
        = transIsom v1 * ((v4Rep a1 * sRep b1) * transIsom v2) * v4Rep a2 * sRep b2 := by group
      _ = transIsom v1 * (transIsom (linearPart (v4Rep a1 * sRep b1) v2) * (v4Rep a1 * sRep b1)) *
            v4Rep a2 * sRep b2 := by rw [isom_mul_transIsom]
      _ = (transIsom v1 * transIsom (linearPart (v4Rep a1 * sRep b1) v2)) * v4Rep a1 *
            (sRep b1 * v4Rep a2) * sRep b2 := by group
      _ = transIsom (v1 + linearPart (v4Rep a1 * sRep b1) v2) * v4Rep a1 *
            (v4Rep a2' * sRep b1) * sRep b2 := by rw [← transIsom_add, ha2']
      _ = transIsom (v1 + linearPart (v4Rep a1 * sRep b1) v2) * (v4Rep a1 * v4Rep a2') *
            (sRep b1 * sRep b2) := by group
      _ = transIsom (v1 + linearPart (v4Rep a1 * sRep b1) v2) * (transIsom u * v4Rep a3) *
            sRep b3 := by rw [ha3, hb3]
      _ = (transIsom (v1 + linearPart (v4Rep a1 * sRep b1) v2) * transIsom u) *
            v4Rep a3 * sRep b3 := by group
      _ = transIsom (v1 + linearPart (v4Rep a1 * sRep b1) v2 + u) * v4Rep a3 * sRep b3 := by
            rw [← transIsom_add]
  inv_mem' := by
    rintro _ ⟨v, a, b, hv, rfl⟩
    rcases sRep_inv b with ⟨b', hb'⟩
    rcases sRep_conj_v4Rep b' a with ⟨a', ha'⟩
    have hv' : linearPart (v4Rep a' * sRep b') (-v) ∈ bccLattice := by
      rw [map_mul]
      exact linearPart_v4Rep_preserves_bcc a' (linearPart_sRep_preserves_bcc b' (bccLattice_neg hv))
    refine ⟨linearPart (v4Rep a' * sRep b') (-v), a', b', hv', ?_⟩
    calc (transIsom v * v4Rep a * sRep b)⁻¹
        = (sRep b)⁻¹ * (v4Rep a)⁻¹ * (transIsom v)⁻¹ := by group
      _ = sRep b' * v4Rep a * transIsom (-v) := by rw [hb', v4Rep_inv, ← transIsom_neg]
      _ = (v4Rep a' * sRep b') * transIsom (-v) := by rw [ha']
      _ = transIsom (linearPart (v4Rep a' * sRep b') (-v)) * v4Rep a' * sRep b' := by
            rw [isom_mul_transIsom, mul_assoc]

private lemma mem_i213Group_iff (f : EucIsom 3) :
    f ∈ i213Group ↔ ∃ (v : Euc 3) (a : Fin 4) (b : Fin 3),
      v ∈ bccLattice ∧ f = transIsom v * v4Rep a * sRep b := by
  constructor
  · intro hf
    have hle : i213Group ≤ i213NormalFormSubgroup := by
      rw [i213Group, Subgroup.closure_le]
      rintro g (hg | ⟨v, hv, rfl⟩)
      · rcases hg with rfl | rfl
        · exact ⟨0, 1, 0, bccLattice_zero, by simp [v4Rep, sRep]⟩
        · exact ⟨0, 0, 1, bccLattice_zero, by simp [v4Rep, sRep]⟩
      · exact ⟨v, 0, 0, hv, by simp [v4Rep, sRep]⟩
    exact hle hf
  · rintro ⟨v, a, b, hv, rfl⟩
    have hv_mem : transIsom v ∈ i213Group :=
      Subgroup.subset_closure (Or.inr ⟨v, hv, rfl⟩)
    have hr1_mem : i213R1 ∈ i213Group :=
      Subgroup.subset_closure (Or.inl (Or.inl rfl))
    have hs_mem : i213S ∈ i213Group :=
      Subgroup.subset_closure (Or.inl (Or.inr rfl))
    have ha_mem : v4Rep a ∈ i213Group := by
      fin_cases a
      · exact i213Group.one_mem
      · exact hr1_mem
      · exact i213Group.mul_mem (i213Group.mul_mem hs_mem hr1_mem) (i213Group.inv_mem hs_mem)
      · exact i213Group.mul_mem (i213Group.mul_mem (i213Group.inv_mem hs_mem) hr1_mem) hs_mem
    have hb_mem : sRep b ∈ i213Group := by
      fin_cases b
      · exact i213Group.one_mem
      · exact hs_mem
      · exact i213Group.mul_mem hs_mem hs_mem
    exact i213Group.mul_mem (i213Group.mul_mem hv_mem ha_mem) hb_mem

/-! ### 2. `I2_1 3` is cocompact crystallographic -/

private lemma i213_isCocompactCryst : IsCocompactCryst i213Group := by
  refine ⟨?_, ?_, ?_⟩
  · -- Discrete
    intro R
    have hfin_box : (Set.Icc (-⌊2 * R + 2⌋ - 1) (⌊2 * R + 2⌋ + 1) : Set ℤ).Finite :=
      Set.finite_Icc _ _
    let B : Set ℤ := Set.Icc (-⌊2 * R + 2⌋ - 1) (⌊2 * R + 2⌋ + 1)
    let S : Set (EucIsom 3) :=
      (fun p : ((ℤ × ℤ × ℤ) × (Fin 4 × Fin 3)) =>
        transIsom (WithLp.toLp 2 ![(p.1.1 : ℝ) / 2, (p.1.2.1 : ℝ) / 2, (p.1.2.2 : ℝ) / 2]) *
          v4Rep p.2.1 * sRep p.2.2) '' ((B ×ˢ (B ×ˢ B)) ×ˢ (Set.univ : Set (Fin 4 × Fin 3)))
    have hSfin : S.Finite :=
      ((hfin_box.prod (hfin_box.prod hfin_box)).prod Set.finite_univ).image _
    have hsub : (Subtype.val '' {γ : i213Group | ‖γ.1 0‖ ≤ R}) ⊆ S := by
      rintro _ ⟨⟨f, hf⟩, hR, rfl⟩
      rcases (mem_i213Group_iff f).mp hf with ⟨v, a, b, hv, rfl⟩
      rcases (bccLattice_iff v).mp hv with ⟨k0, k1, k2, hv0, hv1, hv2, _, _⟩
      have hv_eq : v = WithLp.toLp 2 ![(k0 : ℝ) / 2, (k1 : ℝ) / 2, (k2 : ℝ) / 2] := by
        ext i; fin_cases i <;> simp [hv0, hv1, hv2]
      have h0norm : ∀ i : Fin 3, |(v4Rep a (sRep b 0)) i| ≤ 1 / 2 := by
        intro i
        have hs0 : sRep b 0 = 0 := by
          fin_cases b <;> ext j <;> fin_cases j <;> simp [sRep, i213S_apply, i213S_pow2_apply]
        rw [hs0]
        fin_cases a <;> fin_cases i <;>
          simp [v4Rep, i213R1_apply, i213R2_apply, i213R3_apply]
      have hcoord : ∀ i : Fin 3, |v i| ≤ R + 1 / 2 := by
        intro i
        have h1 : |((transIsom v * v4Rep a * sRep b) 0) i| ≤ R := by
          calc |((transIsom v * v4Rep a * sRep b) 0) i|
              = ‖((transIsom v * v4Rep a * sRep b) 0) i‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖(transIsom v * v4Rep a * sRep b) 0‖ := PiLp.norm_apply_le _ i
            _ ≤ R := hR
        have h2 : ((transIsom v * v4Rep a * sRep b) 0) i = (v4Rep a (sRep b 0)) i + v i := by
          simp [IsometryEquiv.mul_apply, transIsom_apply]
        rw [h2] at h1
        have h3 := h0norm i
        rw [abs_le] at h1 h3 ⊢
        constructor <;> linarith
      have hk_mem : ∀ (k : ℤ) (i : Fin 3), v i = (k : ℝ) / 2 → k ∈ B := by
        intro k i hvi
        have hci := hcoord i
        rw [hvi, abs_le] at hci
        have hfl := Int.lt_floor_add_one (2 * R + 2)
        have hk_ub : (k : ℝ) ≤ (⌊2 * R + 2⌋ + 1 : ℤ) := by push_cast; linarith
        have hk_lb : (-⌊2 * R + 2⌋ - 1 : ℤ) ≤ (k : ℝ) := by push_cast; linarith
        exact ⟨by exact_mod_cast hk_lb, by exact_mod_cast hk_ub⟩
      refine ⟨((k0, k1, k2), (a, b)),
        ⟨⟨hk_mem k0 0 hv0, hk_mem k1 1 hv1, hk_mem k2 2 hv2⟩, trivial⟩, ?_⟩
      simp [hv_eq]
    exact (hSfin.subset hsub).of_finite_image Subtype.val_injective.injOn
  · -- Full-rank lattice
    rw [eq_top_iff]
    intro v _
    have he : ∀ i : Fin 3, EuclideanSpace.single i (1 : ℝ) ∈ transLattice i213Group := by
      intro i
      change transIsom (EuclideanSpace.single i (1 : ℝ)) ∈ i213Group
      apply Subgroup.subset_closure
      refine Or.inr ⟨EuclideanSpace.single i (1 : ℝ), ?_, rfl⟩
      fin_cases i
      · exact ⟨1, 0, 0, 0, by simp, by simp, by simp⟩
      · exact ⟨0, 1, 0, 0, by simp, by simp, by simp⟩
      · exact ⟨0, 0, 1, 0, by simp, by simp, by simp⟩
    have hv_eq : v = ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Fin.sum_univ_three]
      fin_cases j <;> simp
    rw [hv_eq]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (he i)))
  · -- Finite point group
    let P : Set (Orth 3) :=
      (fun p : Fin 4 × Fin 3 => linearPart (v4Rep p.1 * sRep p.2)) '' Set.univ
    have hPfin : P.Finite := Set.finite_univ.image _
    refine hPfin.subset ?_
    rintro g ⟨f, hf, rfl⟩
    rcases (mem_i213Group_iff f).mp hf with ⟨v, a, b, _, rfl⟩
    refine ⟨(a, b), trivial, ?_⟩
    simp [mul_assoc]

/-! ### 3. Maximality of `B_1` (`C_2`-axis) and `B_2` (`C_3`-axis) -/

private lemma i213R1_mem : i213R1 ∈ i213Group :=
  Subgroup.subset_closure (Or.inl (Or.inl rfl))

private lemma i213S_mem : i213S ∈ i213Group :=
  Subgroup.subset_closure (Or.inl (Or.inr rfl))

private noncomputable def i213F1 : Subgroup i213Group :=
  Subgroup.closure ({⟨i213R1, i213R1_mem⟩} : Set i213Group)

private noncomputable def i213F2 : Subgroup i213Group :=
  Subgroup.closure ({⟨i213S, i213S_mem⟩} : Set i213Group)

private lemma mem_i213F1_iff (g : i213Group) :
    g ∈ i213F1 ↔ g.1 = 1 ∨ g.1 = i213R1 := by
  have hr1_sq : (⟨i213R1, i213R1_mem⟩ : i213Group) * ⟨i213R1, i213R1_mem⟩ = 1 := by
    ext x i; fin_cases i <;> simp [IsometryEquiv.mul_apply, i213R1_apply]
  constructor
  · intro hg
    let S : Subgroup i213Group :=
      { carrier := {x | x.1 = 1 ∨ x.1 = i213R1}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro x y (hx | hx) (hy | hy)
          · left; change x.1 * y.1 = 1; simp [hx, hy]
          · right; change x.1 * y.1 = i213R1; simp [hx, hy]
          · right; change x.1 * y.1 = i213R1; simp [hx, hy]
          · left; change x.1 * y.1 = 1
            rw [hx, hy]
            exact congrArg Subtype.val hr1_sq
        inv_mem' := by
          rintro x (hx | hx)
          · left; change x.1⁻¹ = 1; simp [hx]
          · right; change x.1⁻¹ = i213R1; rw [hx]; exact v4Rep_inv 1 }
    have hle : i213F1 ≤ S := by rw [i213F1, Subgroup.closure_le]; rintro x rfl; exact Or.inr rfl
    exact hle hg
  · rintro (h | h)
    · have : g = 1 := Subtype.ext h
      rw [this]; exact i213F1.one_mem
    · have : g = ⟨i213R1, i213R1_mem⟩ := Subtype.ext h
      rw [this]; exact Subgroup.subset_closure rfl

private lemma mem_i213F2_iff (g : i213Group) :
    g ∈ i213F2 ↔ g.1 = 1 ∨ g.1 = i213S ∨ g.1 = i213S * i213S := by
  constructor
  · intro hg
    let S : Subgroup i213Group :=
      { carrier := {x | x.1 = 1 ∨ x.1 = i213S ∨ x.1 = i213S * i213S}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro x y (hx | hx | hx) (hy | hy | hy)
          · left; change x.1 * y.1 = 1; simp [hx, hy]
          · right; left; change x.1 * y.1 = i213S; simp [hx, hy]
          · right; right; change x.1 * y.1 = i213S * i213S; simp [hx, hy]
          · right; left; change x.1 * y.1 = i213S; simp [hx, hy]
          · right; right; change x.1 * y.1 = i213S * i213S; simp [hx, hy]
          · left; change x.1 * y.1 = 1; rw [hx, hy, ← mul_assoc, i213S_pow3]
          · right; right; change x.1 * y.1 = i213S * i213S; simp [hx, hy]
          · left; change x.1 * y.1 = 1; rw [hx, hy, i213S_pow3]
          · right; left; change x.1 * y.1 = i213S; rw [hx, hy]
            calc (i213S * i213S) * (i213S * i213S) = (i213S * i213S * i213S) * i213S := by group
              _ = 1 * i213S := by rw [i213S_pow3]
              _ = i213S := one_mul _
        inv_mem' := by
          rintro x (hx | hx | hx)
          · left; change x.1⁻¹ = 1; simp [hx]
          · right; right; change x.1⁻¹ = i213S * i213S; rw [hx, i213S_inv_eq]
          · right; left; change x.1⁻¹ = i213S; rw [hx]
            exact inv_eq_of_mul_eq_one_right i213S_pow3 }
    have hle : i213F2 ≤ S := by rw [i213F2, Subgroup.closure_le]; rintro x rfl; exact Or.inr (Or.inl rfl)
    exact hle hg
  · rintro (h | h | h)
    · have : g = 1 := Subtype.ext h
      rw [this]; exact i213F2.one_mem
    · have : g = ⟨i213S, i213S_mem⟩ := Subtype.ext h
      rw [this]; exact Subgroup.subset_closure rfl
    · have : g = ⟨i213S, i213S_mem⟩ * ⟨i213S, i213S_mem⟩ := Subtype.ext h
      rw [this]; exact i213F2.mul_mem (Subgroup.subset_closure rfl) (Subgroup.subset_closure rfl)

private lemma i213F1_fixSet : fixSet i213F1 = i213AxisB1 := by
  ext x
  constructor
  · intro hx
    have h1 := hx ⟨i213R1, i213R1_mem⟩ (Subgroup.subset_closure rfl)
    have h1y := congrArg (fun u : Euc 3 => u 1) h1
    have h1z := congrArg (fun u : Euc 3 => u 2) h1
    simp [i213R1_apply] at h1y h1z
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i
    · rfl
    · simp; linarith
    · simp; linarith
  · rintro ⟨t, rfl⟩ g hg
    rcases (mem_i213F1_iff g).mp hg with h | h
    · rw [h]; rfl
    · rw [h]; ext i; fin_cases i <;> (simp [i213R1_apply]; try norm_num)

private lemma i213F2_fixSet : fixSet i213F2 = i213AxisB2 := by
  ext x
  constructor
  · intro hx
    have hs := hx ⟨i213S, i213S_mem⟩ (Subgroup.subset_closure rfl)
    have h0 := congrArg (fun u : Euc 3 => u 0) hs
    have h1 := congrArg (fun u : Euc 3 => u 1) hs
    simp [i213S_apply] at h0 h1
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i
    · rfl
    · simp; linarith
    · simp; linarith
  · rintro ⟨l, rfl⟩ g hg
    rcases (mem_i213F2_iff g).mp hg with h | h | h
    · rw [h]; rfl
    · rw [h]; ext i; fin_cases i <;> simp [i213S_apply]
    · rw [h]; ext i; fin_cases i <;> simp [i213S_pow2_apply]

private lemma int_eq_of_real_eq {a b : ℤ} (h : (a : ℝ) = (b : ℝ)) : a = b :=
  Int.cast_injective h

private lemma pointStab_B1 (t : ℝ) :
    pointStab i213Group (WithLp.toLp 2 ![t, 0, (1 / 4 : ℝ)]) = i213F1 := by
  ext g
  constructor
  · intro hg
    rcases (mem_i213Group_iff g.1).mp g.2 with ⟨v, a, b, hv, hfg⟩
    rcases (bccLattice_iff v).mp hv with ⟨k0, k1, k2, hv0, hv1, hv2, h01, h12⟩
    have hfix : (transIsom v * v4Rep a * sRep b) (WithLp.toLp 2 ![t, 0, (1 / 4 : ℝ)]) =
        WithLp.toLp 2 ![t, 0, (1 / 4 : ℝ)] := by
      rw [← hfg]; exact hg
    have hc0 := congrArg (fun u : Euc 3 => u 0) hfix
    have hc1 := congrArg (fun u : Euc 3 => u 1) hfix
    have hc2 := congrArg (fun u : Euc 3 => u 2) hfix
    fin_cases b
    · fin_cases a
      · simp [sRep, v4Rep, hv0, hv1, hv2] at hc0 hc1 hc2
        have hvz : v = 0 := by ext i; fin_cases i <;> simp [hv0, hv1, hv2, hc0, hc1, hc2]
        rw [mem_i213F1_iff]; left; rw [hfg, hvz]; simp [v4Rep, sRep]
      · simp [sRep, v4Rep, i213R1_apply, hv0, hv1, hv2] at hc0 hc1 hc2
        have hk2 : (k2 : ℝ) = 0 := by linarith
        have hvz : v = 0 := by ext i; fin_cases i <;> simp [hv0, hv1, hv2, hc0, hc1, hk2]
        rw [mem_i213F1_iff]; right; rw [hfg, hvz]; simp [v4Rep, sRep]
      · simp [sRep, v4Rep, i213R2_apply, hv1, hv2] at hc1 hc2
        have hk1 : k1 = -1 := int_eq_of_real_eq (by push_cast; linarith)
        omega
      · simp [sRep, v4Rep, i213R3_apply, hv1, hv2] at hc1 hc2
        have hk2 : k2 = 1 := int_eq_of_real_eq (by push_cast; linarith)
        omega
    · fin_cases a
      · simp [sRep, v4Rep, i213S_apply, hv1] at hc1
        have : (2 * k1 : ℤ) = -1 := int_eq_of_real_eq (by push_cast; linarith)
        omega
      · simp [sRep, v4Rep, i213S_apply, i213R1_apply, hv1] at hc1
        have : (2 * k1 : ℤ) = 1 := int_eq_of_real_eq (by push_cast; linarith)
        omega
      · simp [sRep, v4Rep, i213S_apply, i213R2_apply, hv1] at hc1
        have : (2 * k1 : ℤ) = -1 := int_eq_of_real_eq (by push_cast; linarith)
        omega
      · simp [sRep, v4Rep, i213S_apply, i213R3_apply, hv1] at hc1
        have : (2 * k1 : ℤ) = -1 := int_eq_of_real_eq (by push_cast; linarith)
        omega
    · fin_cases a
      · simp [sRep, v4Rep, i213S_apply, hv2] at hc2
        have : (2 * k2 : ℤ) = 1 := int_eq_of_real_eq (by push_cast; linarith)
        omega
      · simp [sRep, v4Rep, i213S_apply, i213R1_apply, hv2] at hc2
        have : (2 * k2 : ℤ) = -1 := int_eq_of_real_eq (by push_cast; linarith)
        omega
      · simp [sRep, v4Rep, i213S_apply, i213R2_apply, hv2] at hc2
        have : (2 * k2 : ℤ) = 1 := int_eq_of_real_eq (by push_cast; linarith)
        omega
      · simp [sRep, v4Rep, i213S_apply, i213R3_apply, hv2] at hc2
        have : (2 * k2 : ℤ) = 1 := int_eq_of_real_eq (by push_cast; linarith)
        omega
  · intro hg
    have hmem : WithLp.toLp 2 ![t, 0, (1 / 4 : ℝ)] ∈ fixSet i213F1 := by
      rw [i213F1_fixSet]; exact ⟨t, rfl⟩
    exact hmem g hg

private lemma pointStab_B2 (l : ℝ) :
    pointStab i213Group (WithLp.toLp 2 ![l, l, l]) = i213F2 := by
  ext g
  constructor
  · intro hg
    rcases (mem_i213Group_iff g.1).mp g.2 with ⟨v, a, b, hv, hfg⟩
    rcases (bccLattice_iff v).mp hv with ⟨k0, k1, k2, hv0, hv1, hv2, h01, h12⟩
    have hsfix : sRep b (WithLp.toLp 2 ![l, l, l]) = WithLp.toLp 2 ![l, l, l] := by
      fin_cases b <;> ext i <;> fin_cases i <;> simp [sRep, i213S_apply, i213S_pow2_apply]
    have hfix : (transIsom v * v4Rep a) (WithLp.toLp 2 ![l, l, l]) =
        WithLp.toLp 2 ![l, l, l] := by
      have h' : (transIsom v * v4Rep a * sRep b) (WithLp.toLp 2 ![l, l, l]) =
          WithLp.toLp 2 ![l, l, l] := by
        rw [← hfg]; exact hg
      simpa [IsometryEquiv.mul_apply, hsfix] using h'
    have hc0 := congrArg (fun u : Euc 3 => u 0) hfix
    have hc1 := congrArg (fun u : Euc 3 => u 1) hfix
    have hc2 := congrArg (fun u : Euc 3 => u 2) hfix
    fin_cases a
    · simp [v4Rep, hv0, hv1, hv2] at hc0 hc1 hc2
      have hvz : v = 0 := by ext i; fin_cases i <;> simp [hv0, hv1, hv2, hc0, hc1, hc2]
      rw [mem_i213F2_iff, hfg, hvz]
      fin_cases b
      · left; simp [v4Rep, sRep]
      · right; left; simp [v4Rep, sRep]
      · right; right; simp [v4Rep, sRep]
    · simp [v4Rep, i213R1_apply, hv0, hv1, hv2] at hc0 hc1 hc2
      have hkdiff : k1 - k2 = 1 := int_eq_of_real_eq (by push_cast; linarith)
      omega
    · simp [v4Rep, i213R2_apply, hv0, hv1, hv2] at hc0 hc1 hc2
      have hkdiff : k0 - k1 = 1 := int_eq_of_real_eq (by push_cast; linarith)
      omega
    · simp [v4Rep, i213R3_apply, hv0, hv1, hv2] at hc0 hc1 hc2
      have hkdiff : k2 - k0 = 1 := int_eq_of_real_eq (by push_cast; linarith)
      omega
  · intro hg
    have hmem : WithLp.toLp 2 ![l, l, l] ∈ fixSet i213F2 := by
      rw [i213F2_fixSet]; exact ⟨l, rfl⟩
    exact hmem g hg

private lemma i213F1_isMaximalFinite : IsMaximalFinite i213Group i213F1 := by
  refine ⟨?_, ?_⟩
  · have hsub : (i213F1 : Set i213Group) ⊆ {1, ⟨i213R1, i213R1_mem⟩} := by
      intro g hg
      rcases (mem_i213F1_iff g).mp hg with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    exact (Set.toFinite ({1, ⟨i213R1, i213R1_mem⟩} : Set i213Group)).subset hsub
  · intro H hHfin hle
    rcases cartan_fixed_point H hHfin with ⟨p, hp⟩
    have hpB1 : p ∈ i213AxisB1 := by
      rw [← i213F1_fixSet]
      exact fun g hg => hp g (hle hg)
    rcases hpB1 with ⟨t, rfl⟩
    apply le_antisymm _ hle
    intro g hg
    rw [← pointStab_B1 t]
    exact hp g hg

private lemma i213F2_isMaximalFinite : IsMaximalFinite i213Group i213F2 := by
  refine ⟨?_, ?_⟩
  · have hsub : (i213F2 : Set i213Group) ⊆
        {1, ⟨i213S, i213S_mem⟩, ⟨i213S, i213S_mem⟩ * ⟨i213S, i213S_mem⟩} := by
      intro g hg
      rcases (mem_i213F2_iff g).mp hg with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h))
    exact (Set.toFinite _).subset hsub
  · intro H hHfin hle
    rcases cartan_fixed_point H hHfin with ⟨p, hp⟩
    have hpB2 : p ∈ i213AxisB2 := by
      rw [← i213F2_fixSet]
      exact fun g hg => hp g (hle hg)
    rcases hpB2 with ⟨l, rfl⟩
    apply le_antisymm _ hle
    intro g hg
    rw [← pointStab_B2 l]
    exact hp g hg

private lemma i213F1_fixDim : fixDim i213F1 = 1 := by
  have heq : fixDir i213F1 = Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 0, 0]} := by
    ext v
    constructor
    · intro hv
      have h1 := hv ⟨i213R1, i213R1_mem⟩ (Subgroup.subset_closure rfl)
      have hlin : linearPart i213R1 v = WithLp.toLp 2 ![v 0, -v 1, -v 2] := by
        ext i; fin_cases i <;> simp [i213R1, cubicRx, linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply, transIsom]
      rw [hlin] at h1
      have hy := congrArg (fun u : Euc 3 => u 1) h1
      have hz := congrArg (fun u : Euc 3 => u 2) h1
      simp at hy hz
      rw [Submodule.mem_span_singleton]
      refine ⟨v 0, ?_⟩
      ext i; fin_cases i <;> simp <;> linarith
    · intro hv
      rw [Submodule.mem_span_singleton] at hv
      rcases hv with ⟨t, rfl⟩
      intro g hg
      rcases (mem_i213F1_iff g).mp hg with h | h
      · rw [h]; simp
      · rw [h]
        ext i
        fin_cases i <;>
          simp [i213R1, cubicRx, linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply, transIsom]
  rw [fixDim, heq, finrank_span_singleton]
  intro h0
  have := congrArg (fun u : Euc 3 => u 0) h0
  norm_num at this

private lemma i213F2_fixDim : fixDim i213F2 = 1 := by
  have heq : fixDir i213F2 = Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 1, 1]} := by
    ext v
    constructor
    · intro hv
      have hs := hv ⟨i213S, i213S_mem⟩ (Subgroup.subset_closure rfl)
      have hlin : linearPart i213S v = WithLp.toLp 2 ![v 1, v 2, v 0] := by
        ext i; fin_cases i <;> simp [i213S, cubicS, linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply]
      rw [hlin] at hs
      have h0 := congrArg (fun u : Euc 3 => u 0) hs
      have h1 := congrArg (fun u : Euc 3 => u 1) hs
      simp at h0 h1
      rw [Submodule.mem_span_singleton]
      refine ⟨v 0, ?_⟩
      ext i; fin_cases i <;> simp <;> linarith
    · intro hv
      rw [Submodule.mem_span_singleton] at hv
      rcases hv with ⟨l, rfl⟩
      intro g hg
      have hs_lin : linearPart i213S (l • WithLp.toLp 2 ![(1 : ℝ), 1, 1]) =
          l • WithLp.toLp 2 ![(1 : ℝ), 1, 1] := by
        ext i; fin_cases i <;>
          simp [i213S, cubicS, linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply]
      rcases (mem_i213F2_iff g).mp hg with h | h | h
      · rw [h]; simp
      · rw [h]; exact hs_lin
      · rw [h, map_mul]; change linearPart i213S (linearPart i213S _) = _
        rw [hs_lin, hs_lin]
  rw [fixDim, heq, finrank_span_singleton]
  intro h0
  have := congrArg (fun u : Euc 3 => u 0) h0
  norm_num at this

private lemma i213_classes_ne :
    Quotient.mk (conjSetoid i213Group) ⟨i213F1, i213F1_isMaximalFinite⟩ ≠
    Quotient.mk (conjSetoid i213Group) ⟨i213F2, i213F2_isMaximalFinite⟩ := by
  intro heq
  have hconj : IsConjSubgroup i213F1 i213F2 := Quotient.exact heq
  rcases hconj with ⟨γ, hγ⟩
  have hmem : γ⁻¹ * ⟨i213S, i213S_mem⟩ * γ ∈ i213F1 :=
    (hγ ⟨i213S, i213S_mem⟩).mp (Subgroup.subset_closure rfl)
  have hsq : (γ⁻¹ * ⟨i213S, i213S_mem⟩ * γ) * (γ⁻¹ * ⟨i213S, i213S_mem⟩ * γ) = 1 := by
    apply Subtype.ext
    change (γ⁻¹ * ⟨i213S, i213S_mem⟩ * γ).1 * (γ⁻¹ * ⟨i213S, i213S_mem⟩ * γ).1 = 1
    rcases (mem_i213F1_iff _).mp hmem with h | h
    · rw [h, one_mul]
    · rw [h]
      ext x i; fin_cases i <;> simp [IsometryEquiv.mul_apply, i213R1_apply]
  have hs2 : (⟨i213S, i213S_mem⟩ : i213Group) * ⟨i213S, i213S_mem⟩ = 1 := by
    have h' : γ * ((γ⁻¹ * ⟨i213S, i213S_mem⟩ * γ) * (γ⁻¹ * ⟨i213S, i213S_mem⟩ * γ)) * γ⁻¹ = 1 := by
      rw [hsq]; simp
    simpa [mul_assoc] using h'
  have hs2' : (i213S * i213S) (WithLp.toLp 2 ![(1 : ℝ), 0, 0]) =
      WithLp.toLp 2 ![(1 : ℝ), 0, 0] :=
    congrArg (fun g : i213Group => g.1 (WithLp.toLp 2 ![(1 : ℝ), 0, 0])) hs2
  have hc := congrArg (fun u : Euc 3 => u 0) hs2'
  simp [i213S_pow2_apply] at hc

/-! ### 4. Explicit open overlap cube in `tildeWFlat c₁ B₁ ∩ tildeWFlat c₂ B₂` -/

private lemma dist_sq_euc3 (x y : Euc 3) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma orbitFlats_eq_image {Γ : Subgroup (EucIsom 3)}
    {F : Subgroup Γ} (hF : IsMaximalFinite Γ F)
    {q : Euc 3} (hq : q ∈ tildeS Γ (Quotient.mk (conjSetoid Γ) ⟨F, hF⟩)) :
    ∃ (γ : Γ) (p : Euc 3), p ∈ fixSet F ∧ q = γ.1 p := by
  rcases hq with ⟨B, ⟨F', hF', hc, rfl⟩, hqB⟩
  have hconj : IsConjSubgroup F' F := Quotient.exact hc
  rcases hconj with ⟨γ, hγ⟩
  refine ⟨γ⁻¹, γ.1 q, ?_, by simp⟩
  intro g hg
  have hg' : γ⁻¹ * g * γ ∈ F' := (hγ g).mp hg
  have hfix := hqB (γ⁻¹ * g * γ) hg'
  change (γ.1⁻¹ * g.1 * γ.1) q = q at hfix
  have := congrArg γ.1 hfix
  simpa [IsometryEquiv.mul_apply] using this

private lemma dist_sq_lower_diag3 (y0 y1 y2 l : ℝ) :
    (y0 - l) ^ 2 + (y1 - l) ^ 2 + (y2 - l) ^ 2 ≥
      ((y0 - y1) ^ 2 + (y1 - y2) ^ 2 + (y2 - y0) ^ 2) / 3 := by
  nlinarith [sq_nonneg (y0 + y1 + y2 - 3 * l)]

private lemma sq_ge_of_abs_ge {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ |b|) : a ^ 2 ≤ b ^ 2 := by
  have := sq_abs b
  nlinarith [abs_nonneg b]

private lemma abs_sub_int_ge_of_near (x c : ℝ) (k : ℤ) (h1 : |x - c| < 1 / 10)
    (h2 : c = 5 / 8 ∨ c = 3 / 8 ∨ c = -3 / 8 ∨ c = -5 / 8) :
    (11 / 40 : ℝ) ≤ |x - (k : ℝ)| := by
  rw [abs_lt] at h1
  rcases h2 with rfl | rfl | rfl | rfl
  · by_cases hk : k ≤ 0
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
      rw [abs_of_nonpos (by linarith)]; linarith
  · by_cases hk : k ≤ 0
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
      rw [abs_of_nonpos (by linarith)]; linarith
  · by_cases hk : k ≤ -1
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ k)
      rw [abs_of_nonpos (by linarith)]; linarith
  · by_cases hk : k ≤ -1
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ k)
      rw [abs_of_nonpos (by linarith)]; linarith

private lemma abs_sub_int_ge_quarter (x c : ℝ) (k : ℤ) (h1 : |x - c| < 1 / 10)
    (h2 : c = 1 / 4 ∨ c = -1 / 4) :
    (6 / 40 : ℝ) ≤ |x - (k : ℝ)| := by
  rw [abs_lt] at h1
  rcases h2 with rfl | rfl
  · by_cases hk : k ≤ 0
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
      rw [abs_of_nonpos (by linarith)]; linarith
  · by_cases hk : k ≤ -1
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ k)
      rw [abs_of_nonpos (by linarith)]; linarith

private lemma sq_add_sq_ge_of_ne_zero_pair (u w : ℝ) (k m : ℤ)
    (hu : |u - 1 / 8| < 1 / 20) (hw : |w - 1 / 8| < 1 / 20)
    (hne : k ≠ 0 ∨ m ≠ 0) :
    (1 / 10 : ℝ) ≤ (u - (k : ℝ) / 2) ^ 2 + (w - (1 / 4 : ℝ) - (m : ℝ) / 2) ^ 2 := by
  rw [abs_lt] at hu hw
  rcases hne with hk | hm
  · have hku : (13 / 40 : ℝ) ≤ |u - (k : ℝ) / 2| := by
      rcases lt_or_gt_of_ne hk with hk' | hk'
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
        rw [abs_of_nonpos (by linarith)]; linarith
    have hsq := sq_ge_of_abs_ge (by norm_num) hku
    nlinarith [sq_nonneg (w - 1 / 4 - (m : ℝ) / 2)]
  · have hmw : (13 / 40 : ℝ) ≤ |w - 1 / 4 - (m : ℝ) / 2| := by
      rcases lt_or_gt_of_ne hm with hm' | hm'
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ m)
        rw [abs_of_nonpos (by linarith)]; linarith
    have hsq := sq_ge_of_abs_ge (by norm_num) hmw
    nlinarith [sq_nonneg (u - (k : ℝ) / 2)]

private noncomputable def z0_i213 : Euc 3 :=
  WithLp.toLp 2 ![(1 / 8 : ℝ) + 2 / 100, (1 / 16 : ℝ) + 1 / 100 - 1 / 10000,
    (3 / 16 : ℝ) + 1 / 100 + 1 / 10000]

private def openCube_i213 : Set (Euc 3) :=
  {z : Euc 3 | ∀ i : Fin 3, |z i - z0_i213 i| < 1 / 1000000}

private lemma isOpen_openCube_i213 : IsOpen openCube_i213 := by
  have heq : openCube_i213 =
      ⋂ i : Fin 3, (fun z : Euc 3 => |z i - z0_i213 i|) ⁻¹' Set.Iio (1 / 1000000) := by
    ext z; simp [openCube_i213]
  rw [heq]
  refine isOpen_iInter_of_finite (fun i => isOpen_Iio.preimage ?_)
  exact continuous_abs.comp ((EuclideanSpace.proj i).continuous.sub continuous_const)

private lemma z0_mem_openCube_i213 : z0_i213 ∈ openCube_i213 := by
  intro i; simp

private lemma i213_B1_translate_coords (v : Euc 3) (a : Fin 4) (b : Fin 3)
    (k0 k1 k2 : ℤ) (hv0 : v 0 = (k0 : ℝ) / 2) (hv1 : v 1 = (k1 : ℝ) / 2)
    (hv2 : v 2 = (k2 : ℝ) / 2) (t : ℝ) :
    let q := (transIsom v * v4Rep a * sRep b) (WithLp.toLp 2 ![t, 0, (1 / 4 : ℝ)])
    (∃ k m : ℤ, q 1 = (k : ℝ) / 2 ∧ q 2 = 1 / 4 + (m : ℝ) / 2) ∨
    (∃ k m : ℤ, q 0 = (k : ℝ) / 2 ∧ q 1 = 1 / 4 + (m : ℝ) / 2) ∨
    (∃ k m : ℤ, q 2 = (k : ℝ) / 2 ∧ q 0 = 1 / 4 + (m : ℝ) / 2) := by
  intro q
  fin_cases b
  · left
    fin_cases a
    · refine ⟨k1, k2, ?_, ?_⟩
      · simp [q, sRep, v4Rep, hv1]
      · simp [q, sRep, v4Rep, hv2]
    · refine ⟨k1, k2, ?_, ?_⟩
      · simp [q, sRep, v4Rep, i213R1_apply, hv1]
      · simp [q, sRep, v4Rep, i213R1_apply, hv2]; ring
    · refine ⟨k1 + 1, k2, ?_, ?_⟩
      · simp [q, sRep, v4Rep, i213R2_apply, hv1]; ring
      · simp [q, sRep, v4Rep, i213R2_apply, hv2]
    · refine ⟨k1, k2 - 1, ?_, ?_⟩
      · simp [q, sRep, v4Rep, i213R3_apply, hv1]
      · simp [q, sRep, v4Rep, i213R3_apply, hv2]; ring
  · right; left
    fin_cases a
    · refine ⟨k0, k1, ?_, ?_⟩
      · simp [q, sRep, v4Rep, i213S_apply, hv0]
      · simp [q, sRep, v4Rep, i213S_apply, hv1]
    · refine ⟨k0, k1 - 1, ?_, ?_⟩
      · simp [q, sRep, v4Rep, i213S_apply, i213R1_apply, hv0]
      · simp [q, sRep, v4Rep, i213S_apply, i213R1_apply, hv1]; ring
    · refine ⟨k0, k1, ?_, ?_⟩
      · simp [q, sRep, v4Rep, i213S_apply, i213R2_apply, hv0]
      · simp [q, sRep, v4Rep, i213S_apply, i213R2_apply, hv1]; ring
    · refine ⟨k0 + 1, k1, ?_, ?_⟩
      · simp [q, sRep, v4Rep, i213S_apply, i213R3_apply, hv0]; ring
      · simp [q, sRep, v4Rep, i213S_apply, i213R3_apply, hv1]
  · right; right
    fin_cases a
    · refine ⟨k2, k0, ?_, ?_⟩
      · simp [q, sRep, v4Rep, i213S_apply, hv2]
      · simp [q, sRep, v4Rep, i213S_apply, hv0]
    · refine ⟨k2 + 1, k0, ?_, ?_⟩
      · simp [q, sRep, v4Rep, i213S_apply, i213R1_apply, hv2]; ring
      · simp [q, sRep, v4Rep, i213S_apply, i213R1_apply, hv0]
    · refine ⟨k2, k0 - 1, ?_, ?_⟩
      · simp [q, sRep, v4Rep, i213S_apply, i213R2_apply, hv2]
      · simp [q, sRep, v4Rep, i213S_apply, i213R2_apply, hv0]; ring
    · refine ⟨k2, k0, ?_, ?_⟩
      · simp [q, sRep, v4Rep, i213S_apply, i213R3_apply, hv2]
      · simp [q, sRep, v4Rep, i213S_apply, i213R3_apply, hv0]; ring

private lemma openCube_sub_tildeWFlat_B1 :
    openCube_i213 ⊆
      tildeWFlat i213Group
        (Quotient.mk (conjSetoid i213Group) ⟨i213F1, i213F1_isMaximalFinite⟩)
        i213AxisB1 := by
  intro z hz
  have hz0 := hz 0
  have hz1 := hz 1
  have hz2 := hz 2
  simp [z0_i213, abs_lt] at hz0 hz1 hz2
  let p1 : Euc 3 := WithLp.toLp 2 ![z 0, 0, (1 / 4 : ℝ)]
  let x1 : Euc 3 := WithLp.toLp 2 ![z 0, 2 * z 1, 2 * z 2 - 1 / 4]
  refine ⟨x1, p1, ⟨z 0, rfl⟩, ?_, ?_⟩
  · intro q hq
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_euc3, dist_sq_euc3]
    change (z 0 - z 0) ^ 2 + (2 * z 1 - 0) ^ 2 + (2 * z 2 - 1 / 4 - 1 / 4) ^ 2 ≤
      (z 0 - q 0) ^ 2 + (2 * z 1 - q 1) ^ 2 + (2 * z 2 - 1 / 4 - q 2) ^ 2
    have hd1 : (z 0 - z 0) ^ 2 + (2 * z 1 - 0) ^ 2 + (2 * z 2 - 1 / 4 - 1 / 4) ^ 2 =
        4 * z 1 ^ 2 + (2 * z 2 - 1 / 2) ^ 2 := by ring
    rw [hd1]
    have hd1_lt : 4 * z 1 ^ 2 + (2 * z 2 - 1 / 2) ^ 2 < 1 / 20 := by nlinarith
    have hx1_near0 : |z 0 - 1 / 8| < 1 / 20 := by rw [abs_lt]; constructor <;> linarith
    have hx1_near1 : |2 * z 1 - 1 / 8| < 1 / 20 := by rw [abs_lt]; constructor <;> linarith
    have hx1_near2 : |(2 * z 2 - 1 / 4) - 1 / 8| < 1 / 20 := by rw [abs_lt]; constructor <;> linarith
    rcases orbitFlats_eq_image i213F1_isMaximalFinite hq with ⟨γ, p, hp, rfl⟩
    rw [i213F1_fixSet] at hp
    rcases hp with ⟨t, rfl⟩
    rcases (mem_i213Group_iff γ.1).mp γ.2 with ⟨v, a, b, hv, hγ⟩
    rcases (bccLattice_iff v).mp hv with ⟨k0, k1, k2, hv0, hv1, hv2, _, _⟩
    rw [hγ]
    rcases i213_B1_translate_coords v a b k0 k1 k2 hv0 hv1 hv2 t with
      ⟨k, m, hq1, hq2⟩ | ⟨k, m, hq0, hq1⟩ | ⟨k, m, hq2, hq0⟩
    · rw [hq1, hq2]
      by_cases hkm : k = 0 ∧ m = 0
      · rcases hkm with ⟨rfl, rfl⟩; nlinarith [sq_nonneg (z 0 - ((transIsom v * v4Rep a * sRep b) !₂[t, 0, 1 / 4]) 0)]
      · have hge := sq_add_sq_ge_of_ne_zero_pair (2 * z 1) (2 * z 2 - 1 / 4) k m
          hx1_near1 hx1_near2 (by tauto)
        nlinarith [sq_nonneg (z 0 - ((transIsom v * v4Rep a * sRep b) !₂[t, 0, 1 / 4]) 0)]
    · rw [hq0, hq1]
      by_cases hkm : k = 0 ∧ m = 0
      · rcases hkm with ⟨rfl, rfl⟩; nlinarith [sq_nonneg (2 * z 2 - 1 / 4 - ((transIsom v * v4Rep a * sRep b) !₂[t, 0, 1 / 4]) 2)]
      · have hge := sq_add_sq_ge_of_ne_zero_pair (z 0) (2 * z 1) k m
          hx1_near0 hx1_near1 (by tauto)
        nlinarith [sq_nonneg (2 * z 2 - 1 / 4 - ((transIsom v * v4Rep a * sRep b) !₂[t, 0, 1 / 4]) 2)]
    · rw [hq2, hq0]
      by_cases hkm : k = 0 ∧ m = 0
      · rcases hkm with ⟨rfl, rfl⟩; nlinarith [sq_nonneg (2 * z 1 - ((transIsom v * v4Rep a * sRep b) !₂[t, 0, 1 / 4]) 1)]
      · have hge := sq_add_sq_ge_of_ne_zero_pair (2 * z 2 - 1 / 4) (z 0) k m
          hx1_near2 hx1_near0 (by tauto)
        nlinarith [sq_nonneg (2 * z 1 - ((transIsom v * v4Rep a * sRep b) !₂[t, 0, 1 / 4]) 1)]
  · ext i; fin_cases i <;> (simp [p1, x1]; try ring)

private lemma b2_case0 (X0 X1 X2 l : ℝ) (va vb vc vw : ℤ)
    (hd2_lt : ((X0 - X1) ^ 2 + (X1 - X2) ^ 2 + (X2 - X0) ^ 2) / 3 < 1 / 25)
    (hX0 : -(1 / 20 : ℝ) < X0 - 1 / 8 ∧ X0 - 1 / 8 < 1 / 20)
    (hX1 : -(1 / 20 : ℝ) < X1 - 0 ∧ X1 - 0 < 1 / 20)
    (hX2 : -(1 / 20 : ℝ) < X2 - 1 / 4 ∧ X2 - 1 / 4 < 1 / 20) :
    ((X0 - X1) ^ 2 + (X1 - X2) ^ 2 + (X2 - X0) ^ 2) / 3 ≤
      (X0 - (l + ((va : ℝ) + (vw : ℝ) / 2))) ^ 2 +
      (X1 - (l + ((vb : ℝ) + (vw : ℝ) / 2))) ^ 2 +
      (X2 - (l + ((vc : ℝ) + (vw : ℝ) / 2))) ^ 2 := by
  have hlb := dist_sq_lower_diag3 (X0 - (va : ℝ) - (vw : ℝ) / 2)
    (X1 - (vb : ℝ) - (vw : ℝ) / 2) (X2 - (vc : ℝ) - (vw : ℝ) / 2) l
  have hrew : (X0 - (l + ((va : ℝ) + (vw : ℝ) / 2))) ^ 2 +
      (X1 - (l + ((vb : ℝ) + (vw : ℝ) / 2))) ^ 2 +
      (X2 - (l + ((vc : ℝ) + (vw : ℝ) / 2))) ^ 2 =
      (X0 - (va : ℝ) - (vw : ℝ) / 2 - l) ^ 2 +
      (X1 - (vb : ℝ) - (vw : ℝ) / 2 - l) ^ 2 +
      (X2 - (vc : ℝ) - (vw : ℝ) / 2 - l) ^ 2 := by ring
  rw [hrew]
  by_cases habc : va = vb ∧ vb = vc
  · rcases habc with ⟨rfl, rfl⟩
    have hlin : ((X0 - (va : ℝ) - (vw : ℝ) / 2 - (X1 - (va : ℝ) - (vw : ℝ) / 2)) ^ 2 +
        (X1 - (va : ℝ) - (vw : ℝ) / 2 - (X2 - (va : ℝ) - (vw : ℝ) / 2)) ^ 2 +
        (X2 - (va : ℝ) - (vw : ℝ) / 2 - (X0 - (va : ℝ) - (vw : ℝ) / 2)) ^ 2) / 3 =
        ((X0 - X1) ^ 2 + (X1 - X2) ^ 2 + (X2 - X0) ^ 2) / 3 := by ring
    linarith
  · have hne : va - vb ≠ 0 ∨ vb - vc ≠ 0 := by omega
    rcases hne with h1 | h2
    · have hge : (1 / 2 : ℝ) ≤ |(X0 - X1) - ((va - vb : ℤ) : ℝ)| := by
        rcases lt_or_gt_of_ne h1 with hlt | hgt
        · have : ((va - vb : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : va - vb ≤ -1)
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : (1 : ℝ) ≤ ((va - vb : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ va - vb)
          rw [abs_of_nonpos (by linarith)]; linarith
      have hsq : (1 / 4 : ℝ) ≤ ((X0 - (va : ℝ) - (vw : ℝ) / 2) - (X1 - (vb : ℝ) - (vw : ℝ) / 2)) ^ 2 := by
        have heq : (X0 - (va : ℝ) - (vw : ℝ) / 2) - (X1 - (vb : ℝ) - (vw : ℝ) / 2) =
            (X0 - X1) - ((va - vb : ℤ) : ℝ) := by push_cast; ring
        rw [heq]; linarith [sq_ge_of_abs_ge (by norm_num) hge]
      nlinarith [sq_nonneg ((X1 - (vb : ℝ) - (vw : ℝ) / 2) - (X2 - (vc : ℝ) - (vw : ℝ) / 2)),
        sq_nonneg ((X2 - (vc : ℝ) - (vw : ℝ) / 2) - (X0 - (va : ℝ) - (vw : ℝ) / 2))]
    · have hge : (1 / 2 : ℝ) ≤ |(X1 - X2) - ((vb - vc : ℤ) : ℝ)| := by
        rcases lt_or_gt_of_ne h2 with hlt | hgt
        · have : ((vb - vc : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : vb - vc ≤ -1)
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : (1 : ℝ) ≤ ((vb - vc : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ vb - vc)
          rw [abs_of_nonpos (by linarith)]; linarith
      have hsq : (1 / 4 : ℝ) ≤ ((X1 - (vb : ℝ) - (vw : ℝ) / 2) - (X2 - (vc : ℝ) - (vw : ℝ) / 2)) ^ 2 := by
        have heq : (X1 - (vb : ℝ) - (vw : ℝ) / 2) - (X2 - (vc : ℝ) - (vw : ℝ) / 2) =
            (X1 - X2) - ((vb - vc : ℤ) : ℝ) := by push_cast; ring
        rw [heq]; linarith [sq_ge_of_abs_ge (by norm_num) hge]
      nlinarith [sq_nonneg ((X0 - (va : ℝ) - (vw : ℝ) / 2) - (X1 - (vb : ℝ) - (vw : ℝ) / 2)),
        sq_nonneg ((X2 - (vc : ℝ) - (vw : ℝ) / 2) - (X0 - (va : ℝ) - (vw : ℝ) / 2))]

private lemma b2_case1 (X0 X1 X2 l : ℝ) (va vb vc vw : ℤ)
    (hd2_lt : ((X0 - X1) ^ 2 + (X1 - X2) ^ 2 + (X2 - X0) ^ 2) / 3 < 1 / 25)
    (hgap : ((X0 - X1) ^ 2 + (X1 - X2) ^ 2 + (X2 - X0) ^ 2) / 3 <
      ((X0 + X1) ^ 2 + (X2 - X1 - 1 / 2) ^ 2 + (X0 + X2 - 1 / 2) ^ 2) / 3)
    (hX0 : -(1 / 20 : ℝ) < X0 - 1 / 8 ∧ X0 - 1 / 8 < 1 / 20)
    (hX1 : -(1 / 20 : ℝ) < X1 - 0 ∧ X1 - 0 < 1 / 20)
    (hX2 : -(1 / 20 : ℝ) < X2 - 1 / 4 ∧ X2 - 1 / 4 < 1 / 20) :
    ((X0 - X1) ^ 2 + (X1 - X2) ^ 2 + (X2 - X0) ^ 2) / 3 ≤
      (X0 - (l + ((va : ℝ) + (vw : ℝ) / 2))) ^ 2 +
      (X1 - (-l + ((vb : ℝ) + (vw : ℝ) / 2))) ^ 2 +
      (X2 - (1 / 2 - l + ((vc : ℝ) + (vw : ℝ) / 2))) ^ 2 := by
  have hlb := dist_sq_lower_diag3 (X0 - (va : ℝ) - (vw : ℝ) / 2)
    (-(X1 - (vb : ℝ) - (vw : ℝ) / 2)) (-(X2 - (1 / 2 : ℝ) - (vc : ℝ) - (vw : ℝ) / 2)) l
  have hrew : (X0 - (l + ((va : ℝ) + (vw : ℝ) / 2))) ^ 2 +
      (X1 - (-l + ((vb : ℝ) + (vw : ℝ) / 2))) ^ 2 +
      (X2 - (1 / 2 - l + ((vc : ℝ) + (vw : ℝ) / 2))) ^ 2 =
      (X0 - (va : ℝ) - (vw : ℝ) / 2 - l) ^ 2 +
      (-(X1 - (vb : ℝ) - (vw : ℝ) / 2) - l) ^ 2 +
      (-(X2 - (1 / 2 : ℝ) - (vc : ℝ) - (vw : ℝ) / 2) - l) ^ 2 := by ring
  rw [hrew]
  by_cases hk : va + vb + vw = 0 ∧ va + vc + vw = 0
  · rcases hk with ⟨hk1, hk2⟩
    have hk1' : (va : ℝ) + (vb : ℝ) + (vw : ℝ) = 0 := by exact_mod_cast hk1
    have hk2' : (va : ℝ) + (vc : ℝ) + (vw : ℝ) = 0 := by exact_mod_cast hk2
    have hlin : ((X0 - (va : ℝ) - (vw : ℝ) / 2 - -(X1 - (vb : ℝ) - (vw : ℝ) / 2)) ^ 2 +
        (-(X1 - (vb : ℝ) - (vw : ℝ) / 2) - -(X2 - 1 / 2 - (vc : ℝ) - (vw : ℝ) / 2)) ^ 2 +
        (-(X2 - 1 / 2 - (vc : ℝ) - (vw : ℝ) / 2) - (X0 - (va : ℝ) - (vw : ℝ) / 2)) ^ 2) / 3 =
        ((X0 + X1) ^ 2 + (X2 - X1 - 1 / 2) ^ 2 + (X0 + X2 - 1 / 2) ^ 2) / 3 := by
      have hvb : (vb : ℝ) = -(va : ℝ) - (vw : ℝ) := by linarith
      have hvc : (vc : ℝ) = -(va : ℝ) - (vw : ℝ) := by linarith
      rw [hvb, hvc]; ring
    linarith
  · have hne : va + vb + vw ≠ 0 ∨ va + vc + vw ≠ 0 := by tauto
    rcases hne with h1 | h2
    · have hge : (1 / 2 : ℝ) ≤ |(X0 + X1) - ((va + vb + vw : ℤ) : ℝ)| := by
        rcases lt_or_gt_of_ne h1 with hlt | hgt
        · have : ((va + vb + vw : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : va + vb + vw ≤ -1)
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : (1 : ℝ) ≤ ((va + vb + vw : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ va + vb + vw)
          rw [abs_of_nonpos (by linarith)]; linarith
      have hsq : (1 / 4 : ℝ) ≤ ((X0 - (va : ℝ) - (vw : ℝ) / 2) - -(X1 - (vb : ℝ) - (vw : ℝ) / 2)) ^ 2 := by
        have heq : (X0 - (va : ℝ) - (vw : ℝ) / 2) - -(X1 - (vb : ℝ) - (vw : ℝ) / 2) =
            (X0 + X1) - ((va + vb + vw : ℤ) : ℝ) := by push_cast; ring
        rw [heq]; linarith [sq_ge_of_abs_ge (by norm_num) hge]
      nlinarith [sq_nonneg (-(X1 - (vb : ℝ) - (vw : ℝ) / 2) - -(X2 - 1 / 2 - (vc : ℝ) - (vw : ℝ) / 2)),
        sq_nonneg (-(X2 - 1 / 2 - (vc : ℝ) - (vw : ℝ) / 2) - (X0 - (va : ℝ) - (vw : ℝ) / 2))]
    · have hge : (1 / 2 : ℝ) ≤ |(X0 + X2 - 1 / 2) - ((va + vc + vw : ℤ) : ℝ)| := by
        rcases lt_or_gt_of_ne h2 with hlt | hgt
        · have : ((va + vc + vw : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : va + vc + vw ≤ -1)
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : (1 : ℝ) ≤ ((va + vc + vw : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ va + vc + vw)
          rw [abs_of_nonpos (by linarith)]; linarith
      have hsq : (1 / 4 : ℝ) ≤ (-(X2 - 1 / 2 - (vc : ℝ) - (vw : ℝ) / 2) - (X0 - (va : ℝ) - (vw : ℝ) / 2)) ^ 2 := by
        have heq : -(X2 - 1 / 2 - (vc : ℝ) - (vw : ℝ) / 2) - (X0 - (va : ℝ) - (vw : ℝ) / 2) =
            -((X0 + X2 - 1 / 2) - ((va + vc + vw : ℤ) : ℝ)) := by push_cast; ring
        rw [heq, neg_sq]; linarith [sq_ge_of_abs_ge (by norm_num) hge]
      linarith [sq_nonneg ((X0 - (va : ℝ) - (vw : ℝ) / 2) - -(X1 - (vb : ℝ) - (vw : ℝ) / 2)),
        sq_nonneg (-(X1 - (vb : ℝ) - (vw : ℝ) / 2) - -(X2 - 1 / 2 - (vc : ℝ) - (vw : ℝ) / 2))]

private lemma b2_case2 (X0 X1 X2 l : ℝ) (va vb vc vw : ℤ)
    (hd2_lt : ((X0 - X1) ^ 2 + (X1 - X2) ^ 2 + (X2 - X0) ^ 2) / 3 < 1 / 25)
    (hX0 : -(1 / 20 : ℝ) < X0 - 1 / 8 ∧ X0 - 1 / 8 < 1 / 20)
    (hX1 : -(1 / 20 : ℝ) < X1 - 0 ∧ X1 - 0 < 1 / 20)
    (hX2 : -(1 / 20 : ℝ) < X2 - 1 / 4 ∧ X2 - 1 / 4 < 1 / 20) :
    ((X0 - X1) ^ 2 + (X1 - X2) ^ 2 + (X2 - X0) ^ 2) / 3 ≤
      (X0 - (-l + ((va : ℝ) + (vw : ℝ) / 2))) ^ 2 +
      (X1 - (1 / 2 - l + ((vb : ℝ) + (vw : ℝ) / 2))) ^ 2 +
      (X2 - (l + ((vc : ℝ) + (vw : ℝ) / 2))) ^ 2 := by
  have hlb := dist_sq_lower_diag3 (-(X0 - (va : ℝ) - (vw : ℝ) / 2))
    (-(X1 - (1 / 2 : ℝ) - (vb : ℝ) - (vw : ℝ) / 2)) (X2 - (vc : ℝ) - (vw : ℝ) / 2) l
  have hrew : (X0 - (-l + ((va : ℝ) + (vw : ℝ) / 2))) ^ 2 +
      (X1 - (1 / 2 - l + ((vb : ℝ) + (vw : ℝ) / 2))) ^ 2 +
      (X2 - (l + ((vc : ℝ) + (vw : ℝ) / 2))) ^ 2 =
      (-(X0 - (va : ℝ) - (vw : ℝ) / 2) - l) ^ 2 +
      (-(X1 - (1 / 2 : ℝ) - (vb : ℝ) - (vw : ℝ) / 2) - l) ^ 2 +
      (X2 - (vc : ℝ) - (vw : ℝ) / 2 - l) ^ 2 := by ring
  rw [hrew]
  have h1 := abs_sub_int_ge_of_near (X0 - X1 + 1 / 2) (5 / 8) (va - vb)
    (by rw [abs_lt]; constructor <;> linarith) (Or.inl rfl)
  have h2 := abs_sub_int_ge_of_near (X0 + X2) (3 / 8) (va + vc + vw)
    (by rw [abs_lt]; constructor <;> linarith) (Or.inr (Or.inl rfl))
  have h3 := abs_sub_int_ge_quarter (X1 + X2 - 1 / 2) (-1 / 4) (vb + vc + vw)
    (by rw [abs_lt]; constructor <;> linarith) (Or.inr rfl)
  have hs1 : (11 / 40 : ℝ) ^ 2 ≤ (-(X0 - (va : ℝ) - (vw : ℝ) / 2) - -(X1 - 1 / 2 - (vb : ℝ) - (vw : ℝ) / 2)) ^ 2 := by
    have heq : -(X0 - (va : ℝ) - (vw : ℝ) / 2) - -(X1 - 1 / 2 - (vb : ℝ) - (vw : ℝ) / 2) =
        -((X0 - X1 + 1 / 2) - ((va - vb : ℤ) : ℝ)) := by push_cast; ring
    rw [heq, neg_sq]; exact sq_ge_of_abs_ge (by norm_num) h1
  have hs2 : (11 / 40 : ℝ) ^ 2 ≤ ((X2 - (vc : ℝ) - (vw : ℝ) / 2) - -(X0 - (va : ℝ) - (vw : ℝ) / 2)) ^ 2 := by
    have heq : (X2 - (vc : ℝ) - (vw : ℝ) / 2) - -(X0 - (va : ℝ) - (vw : ℝ) / 2) =
        (X0 + X2) - ((va + vc + vw : ℤ) : ℝ) := by push_cast; ring
    rw [heq]; exact sq_ge_of_abs_ge (by norm_num) h2
  have hs3 : (6 / 40 : ℝ) ^ 2 ≤ (-(X1 - 1 / 2 - (vb : ℝ) - (vw : ℝ) / 2) - (X2 - (vc : ℝ) - (vw : ℝ) / 2)) ^ 2 := by
    have heq : -(X1 - 1 / 2 - (vb : ℝ) - (vw : ℝ) / 2) - (X2 - (vc : ℝ) - (vw : ℝ) / 2) =
        -((X1 + X2 - 1 / 2) - ((vb + vc + vw : ℤ) : ℝ)) := by push_cast; ring
    rw [heq, neg_sq]; exact sq_ge_of_abs_ge (by norm_num) h3
  linarith

private lemma b2_case3 (X0 X1 X2 l : ℝ) (va vb vc vw : ℤ)
    (hd2_lt : ((X0 - X1) ^ 2 + (X1 - X2) ^ 2 + (X2 - X0) ^ 2) / 3 < 1 / 25)
    (hX0 : -(1 / 20 : ℝ) < X0 - 1 / 8 ∧ X0 - 1 / 8 < 1 / 20)
    (hX1 : -(1 / 20 : ℝ) < X1 - 0 ∧ X1 - 0 < 1 / 20)
    (hX2 : -(1 / 20 : ℝ) < X2 - 1 / 4 ∧ X2 - 1 / 4 < 1 / 20) :
    ((X0 - X1) ^ 2 + (X1 - X2) ^ 2 + (X2 - X0) ^ 2) / 3 ≤
      (X0 - (1 / 2 - l + ((va : ℝ) + (vw : ℝ) / 2))) ^ 2 +
      (X1 - (l + ((vb : ℝ) + (vw : ℝ) / 2))) ^ 2 +
      (X2 - (-l + ((vc : ℝ) + (vw : ℝ) / 2))) ^ 2 := by
  have hlb := dist_sq_lower_diag3 (-(X0 - (1 / 2 : ℝ) - (va : ℝ) - (vw : ℝ) / 2))
    (X1 - (vb : ℝ) - (vw : ℝ) / 2) (-(X2 - (vc : ℝ) - (vw : ℝ) / 2)) l
  have hrew : (X0 - (1 / 2 - l + ((va : ℝ) + (vw : ℝ) / 2))) ^ 2 +
      (X1 - (l + ((vb : ℝ) + (vw : ℝ) / 2))) ^ 2 +
      (X2 - (-l + ((vc : ℝ) + (vw : ℝ) / 2))) ^ 2 =
      (-(X0 - (1 / 2 : ℝ) - (va : ℝ) - (vw : ℝ) / 2) - l) ^ 2 +
      (X1 - (vb : ℝ) - (vw : ℝ) / 2 - l) ^ 2 +
      (-(X2 - (vc : ℝ) - (vw : ℝ) / 2) - l) ^ 2 := by ring
  rw [hrew]
  have h1 := abs_sub_int_ge_of_near (X0 + X1 - 1 / 2) (-3 / 8) (va + vb + vw)
    (by rw [abs_lt]; constructor <;> linarith) (Or.inr (Or.inr (Or.inl rfl)))
  have h2 := abs_sub_int_ge_of_near (X0 - X2 - 1 / 2) (-5 / 8) (va - vc)
    (by rw [abs_lt]; constructor <;> linarith) (Or.inr (Or.inr (Or.inr rfl)))
  have h3 := abs_sub_int_ge_quarter (X1 + X2) (1 / 4) (vb + vc + vw)
    (by rw [abs_lt]; constructor <;> linarith) (Or.inl rfl)
  have hs1 : (11 / 40 : ℝ) ^ 2 ≤ (-(X0 - 1 / 2 - (va : ℝ) - (vw : ℝ) / 2) - (X1 - (vb : ℝ) - (vw : ℝ) / 2)) ^ 2 := by
    have heq : -(X0 - 1 / 2 - (va : ℝ) - (vw : ℝ) / 2) - (X1 - (vb : ℝ) - (vw : ℝ) / 2) =
        -((X0 + X1 - 1 / 2) - ((va + vb + vw : ℤ) : ℝ)) := by push_cast; ring
    rw [heq, neg_sq]; exact sq_ge_of_abs_ge (by norm_num) h1
  have hs2 : (11 / 40 : ℝ) ^ 2 ≤ (-(X2 - (vc : ℝ) - (vw : ℝ) / 2) - -(X0 - 1 / 2 - (va : ℝ) - (vw : ℝ) / 2)) ^ 2 := by
    have heq : -(X2 - (vc : ℝ) - (vw : ℝ) / 2) - -(X0 - 1 / 2 - (va : ℝ) - (vw : ℝ) / 2) =
        (X0 - X2 - 1 / 2) - ((va - vc : ℤ) : ℝ) := by push_cast; ring
    rw [heq]; exact sq_ge_of_abs_ge (by norm_num) h2
  have hs3 : (6 / 40 : ℝ) ^ 2 ≤ ((X1 - (vb : ℝ) - (vw : ℝ) / 2) - -(X2 - (vc : ℝ) - (vw : ℝ) / 2)) ^ 2 := by
    have heq : (X1 - (vb : ℝ) - (vw : ℝ) / 2) - -(X2 - (vc : ℝ) - (vw : ℝ) / 2) =
        (X1 + X2) - ((vb + vc + vw : ℤ) : ℝ) := by push_cast; ring
    rw [heq]; exact sq_ge_of_abs_ge (by norm_num) h3
  linarith

private lemma openCube_sub_tildeWFlat_B2 :
    openCube_i213 ⊆
      tildeWFlat i213Group
        (Quotient.mk (conjSetoid i213Group) ⟨i213F2, i213F2_isMaximalFinite⟩)
        i213AxisB2 := by
  intro z hz
  have hz0 := hz 0
  have hz1 := hz 1
  have hz2 := hz 2
  simp [z0_i213, abs_lt] at hz0 hz1 hz2
  let avg : ℝ := (z 0 + z 1 + z 2) / 3
  let p2 : Euc 3 := WithLp.toLp 2 ![avg, avg, avg]
  let x2 : Euc 3 := WithLp.toLp 2 ![2 * z 0 - avg, 2 * z 1 - avg, 2 * z 2 - avg]
  refine ⟨x2, p2, ⟨avg, rfl⟩, ?_, ?_⟩
  · intro q hq
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_euc3, dist_sq_euc3]
    set X0 : ℝ := x2 0
    set X1 : ℝ := x2 1
    set X2 : ℝ := x2 2
    have hX0 : X0 = 2 * z 0 - (z 0 + z 1 + z 2) / 3 := rfl
    have hX1 : X1 = 2 * z 1 - (z 0 + z 1 + z 2) / 3 := rfl
    have hX2 : X2 = 2 * z 2 - (z 0 + z 1 + z 2) / 3 := rfl
    have hd2_eq : (X0 - p2 0) ^ 2 + (X1 - p2 1) ^ 2 + (X2 - p2 2) ^ 2 =
        ((X0 - X1) ^ 2 + (X1 - X2) ^ 2 + (X2 - X0) ^ 2) / 3 := by
      have hp0 : p2 0 = (z 0 + z 1 + z 2) / 3 := rfl
      have hp1 : p2 1 = (z 0 + z 1 + z 2) / 3 := rfl
      have hp2 : p2 2 = (z 0 + z 1 + z 2) / 3 := rfl
      rw [hp0, hp1, hp2, hX0, hX1, hX2]; ring
    rw [hd2_eq]
    have hd2_lt : ((X0 - X1) ^ 2 + (X1 - X2) ^ 2 + (X2 - X0) ^ 2) / 3 < 1 / 25 := by
      rw [hX0, hX1, hX2]; nlinarith
    have hgap : ((X0 - X1) ^ 2 + (X1 - X2) ^ 2 + (X2 - X0) ^ 2) / 3 <
        ((X0 + X1) ^ 2 + (X2 - X1 - 1 / 2) ^ 2 + (X0 + X2 - 1 / 2) ^ 2) / 3 := by
      have hdiff : ((X0 + X1) ^ 2 + (X2 - X1 - 1 / 2) ^ 2 + (X0 + X2 - 1 / 2) ^ 2) -
          ((X0 - X1) ^ 2 + (X1 - X2) ^ 2 + (X2 - X0) ^ 2) =
          4 * X0 * (X1 + X2) - X0 + X1 - 2 * X2 + 1 / 2 := by ring
      have hA : (1516 / 10000 : ℝ) < X0 ∧ X0 < (1517 / 10000 : ℝ) := by
        rw [hX0]; constructor <;> linarith
      have hB : (2633 / 10000 : ℝ) < X1 + X2 ∧ X1 + X2 < (2634 / 10000 : ℝ) := by
        rw [hX1, hX2]; constructor <;> linarith
      have hprod : (1516 / 10000 : ℝ) * (2633 / 10000) < X0 * (X1 + X2) := by
        nlinarith only [hA.1, hB.1]
      have hX1_lb : (64 / 10000 : ℝ) < X1 := by rw [hX1]; linarith
      have hX2_ub : X2 < (2569 / 10000 : ℝ) := by rw [hX2]; linarith
      linarith
    have hX_near0 : -(1 / 20 : ℝ) < X0 - 1 / 8 ∧ X0 - 1 / 8 < 1 / 20 := by
      rw [hX0]; constructor <;> linarith
    have hX_near1 : -(1 / 20 : ℝ) < X1 - 0 ∧ X1 - 0 < 1 / 20 := by
      rw [hX1]; constructor <;> linarith
    have hX_near2 : -(1 / 20 : ℝ) < X2 - 1 / 4 ∧ X2 - 1 / 4 < 1 / 20 := by
      rw [hX2]; constructor <;> linarith
    rcases orbitFlats_eq_image i213F2_isMaximalFinite hq with ⟨γ, p, hp, rfl⟩
    rw [i213F2_fixSet] at hp
    rcases hp with ⟨l, rfl⟩
    rcases (mem_i213Group_iff γ.1).mp γ.2 with ⟨v, a, b, hv, hγ⟩
    rcases hv with ⟨va, vb, vc, vw, hv0, hv1, hv2⟩
    have hsfix : sRep b (WithLp.toLp 2 ![l, l, l]) = WithLp.toLp 2 ![l, l, l] := by
      fin_cases b <;> ext i <;> fin_cases i <;> simp [sRep, i213S_apply, i213S_pow2_apply]
    rw [hγ]
    change _ ≤ (X0 - (transIsom v (v4Rep a (sRep b (WithLp.toLp 2 ![l, l, l])))) 0) ^ 2 +
      (X1 - (transIsom v (v4Rep a (sRep b (WithLp.toLp 2 ![l, l, l])))) 1) ^ 2 +
      (X2 - (transIsom v (v4Rep a (sRep b (WithLp.toLp 2 ![l, l, l])))) 2) ^ 2
    rw [hsfix]
    fin_cases a
    · have hq0 : (transIsom v (v4Rep 0 !₂[l, l, l])) 0 = l + ((va : ℝ) + (vw : ℝ) / 2) := by simp [v4Rep, hv0]
      have hq1 : (transIsom v (v4Rep 0 !₂[l, l, l])) 1 = l + ((vb : ℝ) + (vw : ℝ) / 2) := by simp [v4Rep, hv1]
      have hq2 : (transIsom v (v4Rep 0 !₂[l, l, l])) 2 = l + ((vc : ℝ) + (vw : ℝ) / 2) := by simp [v4Rep, hv2]
      change _ ≤ (X0 - (transIsom v (v4Rep 0 !₂[l, l, l])) 0) ^ 2 +
        (X1 - (transIsom v (v4Rep 0 !₂[l, l, l])) 1) ^ 2 +
        (X2 - (transIsom v (v4Rep 0 !₂[l, l, l])) 2) ^ 2
      rw [hq0, hq1, hq2]; exact b2_case0 X0 X1 X2 l va vb vc vw hd2_lt hX_near0 hX_near1 hX_near2
    · have hq0 : (transIsom v (v4Rep 1 !₂[l, l, l])) 0 = l + ((va : ℝ) + (vw : ℝ) / 2) := by simp [v4Rep, i213R1_apply, hv0]
      have hq1 : (transIsom v (v4Rep 1 !₂[l, l, l])) 1 = -l + ((vb : ℝ) + (vw : ℝ) / 2) := by simp [v4Rep, i213R1_apply, hv1]
      have hq2 : (transIsom v (v4Rep 1 !₂[l, l, l])) 2 = 1 / 2 - l + ((vc : ℝ) + (vw : ℝ) / 2) := by simp [v4Rep, i213R1_apply, hv2]
      change _ ≤ (X0 - (transIsom v (v4Rep 1 !₂[l, l, l])) 0) ^ 2 +
        (X1 - (transIsom v (v4Rep 1 !₂[l, l, l])) 1) ^ 2 +
        (X2 - (transIsom v (v4Rep 1 !₂[l, l, l])) 2) ^ 2
      rw [hq0, hq1, hq2]; exact b2_case1 X0 X1 X2 l va vb vc vw hd2_lt hgap hX_near0 hX_near1 hX_near2
    · have hq0 : (transIsom v (v4Rep 2 !₂[l, l, l])) 0 = -l + ((va : ℝ) + (vw : ℝ) / 2) := by simp [v4Rep, i213R2_apply, hv0]
      have hq1 : (transIsom v (v4Rep 2 !₂[l, l, l])) 1 = 1 / 2 - l + ((vb : ℝ) + (vw : ℝ) / 2) := by simp [v4Rep, i213R2_apply, hv1]
      have hq2 : (transIsom v (v4Rep 2 !₂[l, l, l])) 2 = l + ((vc : ℝ) + (vw : ℝ) / 2) := by simp [v4Rep, i213R2_apply, hv2]
      change _ ≤ (X0 - (transIsom v (v4Rep 2 !₂[l, l, l])) 0) ^ 2 +
        (X1 - (transIsom v (v4Rep 2 !₂[l, l, l])) 1) ^ 2 +
        (X2 - (transIsom v (v4Rep 2 !₂[l, l, l])) 2) ^ 2
      rw [hq0, hq1, hq2]; exact b2_case2 X0 X1 X2 l va vb vc vw hd2_lt hX_near0 hX_near1 hX_near2
    · have hq0 : (transIsom v (v4Rep 3 !₂[l, l, l])) 0 = 1 / 2 - l + ((va : ℝ) + (vw : ℝ) / 2) := by simp [v4Rep, i213R3_apply, hv0]
      have hq1 : (transIsom v (v4Rep 3 !₂[l, l, l])) 1 = l + ((vb : ℝ) + (vw : ℝ) / 2) := by simp [v4Rep, i213R3_apply, hv1]
      have hq2 : (transIsom v (v4Rep 3 !₂[l, l, l])) 2 = -l + ((vc : ℝ) + (vw : ℝ) / 2) := by simp [v4Rep, i213R3_apply, hv2]
      change _ ≤ (X0 - (transIsom v (v4Rep 3 !₂[l, l, l])) 0) ^ 2 +
        (X1 - (transIsom v (v4Rep 3 !₂[l, l, l])) 1) ^ 2 +
        (X2 - (transIsom v (v4Rep 3 !₂[l, l, l])) 2) ^ 2
      rw [hq0, hq1, hq2]; exact b2_case3 X0 X1 X2 l va vb vc vw hd2_lt hX_near0 hX_near1 hX_near2
  · ext i; fin_cases i <;> (simp [p2, x2, avg]; try ring)

theorem prop_2_5_i213_overlap_proved :
    IsCocompactCryst i213Group ∧
    ∃ (c₁ c₂ : MaxFiniteClasses i213Group),
      c₁ ≠ c₂ ∧
      classDim c₁ = 1 ∧
      classDim c₂ = 1 ∧
      i213AxisB1 ∈ orbitFlats i213Group c₁ ∧
      i213AxisB2 ∈ orbitFlats i213Group c₂ ∧
      ∃ U : Set (Euc 3), IsOpen U ∧ U.Nonempty ∧
        U ⊆ tildeWFlat i213Group c₁ i213AxisB1 ∩ tildeWFlat i213Group c₂ i213AxisB2 := by
  refine ⟨i213_isCocompactCryst,
    Quotient.mk (conjSetoid i213Group) ⟨i213F1, i213F1_isMaximalFinite⟩,
    Quotient.mk (conjSetoid i213Group) ⟨i213F2, i213F2_isMaximalFinite⟩,
    i213_classes_ne, i213F1_fixDim, i213F2_fixDim,
    ⟨i213F1, i213F1_isMaximalFinite, rfl, i213F1_fixSet.symm⟩,
    ⟨i213F2, i213F2_isMaximalFinite, rfl, i213F2_fixSet.symm⟩,
    openCube_i213, isOpen_openCube_i213, ⟨z0_i213, z0_mem_openCube_i213⟩,
    Set.subset_inter openCube_sub_tildeWFlat_B1 openCube_sub_tildeWFlat_B2⟩

end LebedevaOrbifolds.Proofs
