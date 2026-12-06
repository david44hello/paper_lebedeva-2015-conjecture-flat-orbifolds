module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Basic
public import LebedevaOrbifolds.Defs.ExternalHyps
public import LebedevaOrbifolds.Defs.TorusAndDescent
public import LebedevaOrbifolds.Proofs.CubicLattice

@[expose] public section

/-!
# Finite `OhCode` Subgroup Classifications for 3D Cubic Point Groups

This module machine-checks the finite point-group geometry of `O_h` via the
48-element `OhCode` representation from `CubicLattice.lean`:
1. `cubicOh_five_groups`: every subgroup `cubicA4 ≤ G ≤ cubicOh` is one of the
   five cubic point groups `A_4, T_h, T_d, O, O_h`, determined completely by
   `(negOrth 3 ∈ G, cubicG110 ∈ G, cubicBar4z ∈ G)`.
2. `cubicOh_dim1_axis_of_sub`: every subgroup `H ≤ G` with 1-dimensional fixed
   subspace is `cubicA4`-conjugate to one containing `cubicS`, `cubicRx`, or
   (when `cubicG110 ∈ G`) `cubicG110` with the same 1D fixed line.
3. `cubicOh_dim0_minimal_of_sub`: every subgroup `H ≤ G` with 0-dimensional
   fixed subspace is `cubicA4`-conjugate to one containing `negOrth 3`,
   `cubicV4`, `cubicBar4z`, `cubicD2p`, or `cubicD3`.
-/

namespace LebedevaOrbifolds.Proofs

open LebedevaOrbifolds
open LebedevaOrbifolds.Proofs.LaneB

/-! ### 1. Standard Cubic Subgroups `D_2'`, `D_3`, Mirrors, and Conjugation Laws -/

/-- Mirror `m_x(x, y, z) = (-x, y, z) = r_x * (-I)`. -/
noncomputable def cubicMx : Orth 3 := cubicRx * negOrth 3

/-- Mirror `m_y(x, y, z) = (x, -y, z) = r_y * (-I)`. -/
noncomputable def cubicMy : Orth 3 := cubicRy * negOrth 3

/-- Mirror `m_z(x, y, z) = (x, y, -z) = r_z * (-I)`. -/
noncomputable def cubicMz : Orth 3 := cubicRz * negOrth 3

/-- Minimal 0D subgroup `D_2' = ⟨r_z, g_{110}⟩ ≤ O`. -/
noncomputable def cubicD2p : Subgroup (Orth 3) := Subgroup.closure {cubicRz, cubicG110}

/-- Minimal 0D subgroup `D_3 = ⟨s, g_{1\bar 1 0}⟩ ≤ O`. -/
noncomputable def cubicD3 : Subgroup (Orth 3) := Subgroup.closure {cubicS, cubicG1m10}

theorem cubicMx_apply (v : Euc 3) :
    cubicMx v 0 = -v 0 ∧ cubicMx v 1 = v 1 ∧ cubicMx v 2 = v 2 := by
  refine ⟨?_, ?_, ?_⟩
  · change cubicRx (-v) 0 = -v 0; rw [(cubicRx_apply (-v)).1]; rfl
  · change cubicRx (-v) 1 = v 1; rw [(cubicRx_apply (-v)).2.1]; simp
  · change cubicRx (-v) 2 = v 2; rw [(cubicRx_apply (-v)).2.2]; simp

theorem cubicMy_apply (v : Euc 3) :
    cubicMy v 0 = v 0 ∧ cubicMy v 1 = -v 1 ∧ cubicMy v 2 = v 2 := by
  refine ⟨?_, ?_, ?_⟩
  · change cubicRy (-v) 0 = v 0; rw [(cubicRy_apply (-v)).1]; simp
  · change cubicRy (-v) 1 = -v 1; rw [(cubicRy_apply (-v)).2.1]; rfl
  · change cubicRy (-v) 2 = v 2; rw [(cubicRy_apply (-v)).2.2]; simp

theorem cubicMz_apply (v : Euc 3) :
    cubicMz v 0 = v 0 ∧ cubicMz v 1 = v 1 ∧ cubicMz v 2 = -v 2 := by
  refine ⟨?_, ?_, ?_⟩
  · change cubicRz (-v) 0 = v 0; rw [(cubicRz_apply (-v)).1]; simp
  · change cubicRz (-v) 1 = v 1; rw [(cubicRz_apply (-v)).2.1]; simp
  · change cubicRz (-v) 2 = -v 2; rw [(cubicRz_apply (-v)).2.2]; rfl

theorem cubicRx_sq : cubicRx * cubicRx = 1 := by
  rw [← ohOfCode_codeRx, ← ohOfCode_mul, ← ohOfCode_one]; congr 1; decide

theorem cubicRy_sq : cubicRy * cubicRy = 1 := by
  rw [← ohOfCode_codeRy, ← ohOfCode_mul, ← ohOfCode_one]; congr 1; decide

theorem cubicRz_sq : cubicRz * cubicRz = 1 := by
  rw [← ohOfCode_codeRz, ← ohOfCode_mul, ← ohOfCode_one]; congr 1; decide

theorem cubicRx_mul_cubicRy : cubicRx * cubicRy = cubicRz := by
  rw [← ohOfCode_codeRx, ← ohOfCode_codeRy, ← ohOfCode_codeRz, ← ohOfCode_mul]; congr 1; decide

theorem cubicRy_mul_cubicRx : cubicRy * cubicRx = cubicRz := by
  rw [← ohOfCode_codeRx, ← ohOfCode_codeRy, ← ohOfCode_codeRz, ← ohOfCode_mul]; congr 1; decide

theorem cubicRx_mul_cubicRz : cubicRx * cubicRz = cubicRy := by
  rw [← ohOfCode_codeRx, ← ohOfCode_codeRy, ← ohOfCode_codeRz, ← ohOfCode_mul]; congr 1; decide

theorem cubicS_cube : cubicS * cubicS * cubicS = 1 := by
  rw [← ohOfCode_codeS, ← ohOfCode_mul, ← ohOfCode_mul, ← ohOfCode_one]; congr 1; decide

theorem cubicS_sq_ne_one : cubicS * cubicS ≠ 1 := by
  intro h
  rw [← ohOfCode_codeS, ← ohOfCode_mul, ← ohOfCode_one] at h
  exact (by decide : ohMul codeS codeS ≠ ohOne) (ohOfCode_inj h)

theorem cubicG110_sq : cubicG110 * cubicG110 = 1 := by
  rw [← ohOfCode_codeG110, ← ohOfCode_mul, ← ohOfCode_one]; congr 1; decide

theorem cubicG1m10_sq : cubicG1m10 * cubicG1m10 = 1 := by
  rw [← ohOfCode_codeG1m10, ← ohOfCode_mul, ← ohOfCode_one]; congr 1; decide

theorem cubicBar4z_sq : cubicBar4z * cubicBar4z = cubicRz := by
  rw [← ohOfCode_codeBar4z, ← ohOfCode_codeRz, ← ohOfCode_mul]; congr 1; decide

theorem cubicRx_conj_cubicBar4z : cubicRx * cubicBar4z * cubicRx⁻¹ = cubicBar4z⁻¹ := by
  rw [← ohOfCode_codeRx, ← ohOfCode_codeBar4z, ← ohOfCode_inv, ← ohOfCode_inv,
    ← ohOfCode_mul, ← ohOfCode_mul]
  congr 1; decide

theorem cubicRx_conj_cubicG110 : cubicRx * cubicG110 * cubicRx⁻¹ = cubicG1m10 := by
  rw [← ohOfCode_codeRx, ← ohOfCode_codeG110, ← ohOfCode_codeG1m10, ← ohOfCode_inv,
    ← ohOfCode_mul, ← ohOfCode_mul]
  congr 1; decide

theorem cubicRx_conj_cubicG1m10 : cubicRx * cubicG1m10 * cubicRx⁻¹ = cubicG110 := by
  rw [← ohOfCode_codeRx, ← ohOfCode_codeG110, ← ohOfCode_codeG1m10, ← ohOfCode_inv,
    ← ohOfCode_mul, ← ohOfCode_mul]
  congr 1; decide

theorem cubicG1m10_conj_cubicS : cubicG1m10 * cubicS * cubicG1m10⁻¹ = cubicS⁻¹ := by
  rw [← ohOfCode_codeG1m10, ← ohOfCode_codeS, ← ohOfCode_inv, ← ohOfCode_inv,
    ← ohOfCode_mul, ← ohOfCode_mul]
  congr 1; decide

theorem cubicG1m10_comm_cubicG110 : cubicG1m10 * cubicG110 = cubicG110 * cubicG1m10 := by
  rw [← ohOfCode_codeG1m10, ← ohOfCode_codeG110, ← ohOfCode_mul, ← ohOfCode_mul]
  congr 1; decide

theorem negOrth_comm_cubic (g : Orth 3) : negOrth 3 * g = g * negOrth 3 := by
  apply LinearIsometryEquiv.ext; intro v; change -(g v) = g (-v); rw [map_neg]

theorem cubicS_conj_cubicMx : cubicS⁻¹ * cubicMx * cubicS = cubicMy := by
  simp only [cubicMx, cubicMy, cubicRy]
  rw [← mul_assoc, mul_assoc (cubicS⁻¹ * cubicRx), negOrth_comm_cubic, ← mul_assoc]

theorem cubicS_conj_cubicMx' : cubicS * cubicMx * cubicS⁻¹ = cubicMz := by
  simp only [cubicMx, cubicMz, cubicRz]
  rw [← mul_assoc, mul_assoc (cubicS * cubicRx), negOrth_comm_cubic, ← mul_assoc]

theorem cubicMy_mul_cubicMz : cubicMy * cubicMz = cubicRx := by
  simp only [cubicMy, cubicMz]
  rw [← ohOfCode_codeRy, ← ohOfCode_codeRz, ← ohOfCode_codeRx, ← ohOfCode_codeNeg,
    ← ohOfCode_mul, ← ohOfCode_mul, ← ohOfCode_mul]
  congr 1; decide

theorem cubicMx_mul_cubicMz : cubicMx * cubicMz = cubicRy := by
  simp only [cubicMx, cubicMz]
  rw [← ohOfCode_codeRx, ← ohOfCode_codeRz, ← ohOfCode_codeRy, ← ohOfCode_codeNeg,
    ← ohOfCode_mul, ← ohOfCode_mul, ← ohOfCode_mul]
  congr 1; decide

theorem cubicV4_le_cubicA4 : cubicV4 ≤ cubicA4 := by
  rw [cubicV4, Subgroup.closure_le]
  intro g hg
  rcases hg with rfl | rfl
  · exact Subgroup.subset_closure (Or.inl rfl)
  · have hrx : cubicRx ∈ cubicA4 := Subgroup.subset_closure (Or.inl rfl)
    have hs : cubicS ∈ cubicA4 := Subgroup.subset_closure (Or.inr rfl)
    exact cubicA4.mul_mem (cubicA4.mul_mem (cubicA4.inv_mem hs) hrx) hs

theorem cubicRz_mem_cubicV4 : cubicRz ∈ cubicV4 := by
  rw [← cubicRx_mul_cubicRy]
  exact cubicV4.mul_mem (Subgroup.subset_closure (Or.inl rfl))
    (Subgroup.subset_closure (Or.inr rfl))

theorem cubicV4_eq_fin4 (g : Orth 3) :
    g ∈ cubicV4 ↔ g = 1 ∨ g = cubicRx ∨ g = cubicRy ∨ g = cubicRz := by
  constructor
  · intro hg
    refine Subgroup.closure_induction
      (p := fun x _ => x = 1 ∨ x = cubicRx ∨ x = cubicRy ∨ x = cubicRz)
      (fun x hx => by rcases hx with rfl | rfl <;> simp)
      (Or.inl rfl)
      (fun a b _ _ ha hb => by
        have hzy : cubicRz * cubicRy = cubicRx := by
          rw [← cubicRx_mul_cubicRy, mul_assoc, cubicRy_sq, mul_one]
        have hyz : cubicRy * cubicRz = cubicRx := by
          rw [← cubicRy_mul_cubicRx, ← mul_assoc, cubicRy_sq, one_mul]
        have hzx : cubicRz * cubicRx = cubicRy := by
          rw [← cubicRy_mul_cubicRx, mul_assoc, cubicRx_sq, mul_one]
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        all_goals simp [cubicRx_sq, cubicRy_sq, cubicRz_sq, cubicRx_mul_cubicRy,
          cubicRy_mul_cubicRx, cubicRx_mul_cubicRz, hzy, hyz, hzx])
      (fun a _ ha => by
        rcases ha with rfl | rfl | rfl | rfl
        · exact Or.inl inv_one
        · exact Or.inr (Or.inl (inv_eq_of_mul_eq_one_right cubicRx_sq))
        · exact Or.inr (Or.inr (Or.inl (inv_eq_of_mul_eq_one_right cubicRy_sq)))
        · exact Or.inr (Or.inr (Or.inr (inv_eq_of_mul_eq_one_right cubicRz_sq))))
      hg
  · rintro (rfl | rfl | rfl | rfl)
    · exact cubicV4.one_mem
    · exact Subgroup.subset_closure (Or.inl rfl)
    · exact Subgroup.subset_closure (Or.inr rfl)
    · exact cubicRz_mem_cubicV4

/-- Fast Boolean equality on `OhCode`. -/
def ohBeq (a b : OhCode) : Bool :=
  (a.1 0 == b.1 0) && (a.1 1 == b.1 1) && (a.1 2 == b.1 2) &&
  (a.2 0 == b.2 0) && (a.2 1 == b.2 1) && (a.2 2 == b.2 2)

theorem ohBeq_eq_true_iff (a b : OhCode) : ohBeq a b = true ↔ a = b := by
  simp only [ohBeq, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, s0⟩, s1⟩, s2⟩
    apply Prod.ext
    · apply Equiv.ext; intro i; fin_cases i; exact h0; exact h1; exact h2
    · funext i; fin_cases i; exact s0; exact s1; exact s2
  · rintro rfl; exact ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- Fast Boolean membership in `List OhCode`. -/
def ohMem (x : OhCode) (L : List OhCode) : Bool :=
  L.any (ohBeq x)

theorem ohMem_eq_true_iff (x : OhCode) (L : List OhCode) : ohMem x L = true ↔ x ∈ L := by
  simp only [ohMem, List.any_eq_true, ohBeq_eq_true_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨x, hx, rfl⟩

/-- Decidable `OhCode` conjugation `a * c * a⁻¹`. -/
def ohConj (a c : OhCode) : OhCode := ohMul a (ohMul c (ohInv a))

theorem ohOfCode_conj (a c : OhCode) :
    ohOfCode (ohConj a c) = ohOfCode a * ohOfCode c * (ohOfCode a)⁻¹ := by
  simp [ohConj, ohOfCode_mul, ohOfCode_inv, mul_assoc]

/-- The 12 explicit codes of `cubicA4`. -/
def listA4 : List OhCode :=
  [ohOne, codeRx, codeRy, codeRz,
   codeS, ohMul codeS codeS,
   ohMul codeRx codeS, ohMul codeRy codeS, ohMul codeRz codeS,
   ohMul codeRx (ohMul codeS codeS), ohMul codeRy (ohMul codeS codeS),
   ohMul codeRz (ohMul codeS codeS)]

/-- All 48 elements of `OhCode` listed explicitly (`4` cosets of `listA4`). -/
def allOhCodes : List OhCode :=
  listA4 ++ listA4.map (ohMul codeNeg) ++ listA4.map (ohMul codeG110) ++ listA4.map (ohMul codeBar4z)

theorem mem_allOhCodes (c : OhCode) : c ∈ allOhCodes := by
  rcases c with ⟨σ, ε⟩
  have hε : ε = ![ε 0, ε 1, ε 2] := by funext i; fin_cases i <;> rfl
  rw [hε, ← ohMem_eq_true_iff]
  have hfin : ∀ (p : Equiv.Perm (Fin 3)) (b0 b1 b2 : Bool),
      ohMem (p, ![b0, b1, b2]) allOhCodes = true := by decide
  exact hfin σ (ε 0) (ε 1) (ε 2)

theorem mem_listA4_iff (c : OhCode) : c ∈ listA4 ↔ isCodeA4 c = true := by
  rw [← ohMem_eq_true_iff]
  have h : allOhCodes.all (fun x => ohMem x listA4 == isCodeA4 x) = true := by decide
  have hc := List.all_eq_true.mp h c (mem_allOhCodes c)
  rw [beq_iff_eq] at hc
  rw [hc]

theorem ohOfCode_mem_cubicA4_of_mem_listA4 {c : OhCode} (hc : c ∈ listA4) :
    ohOfCode c ∈ cubicA4 :=
  (ohOfCode_mem_cubicA4_iff c).mpr ((mem_listA4_iff c).mp hc)

theorem cubicA4_le_cubicOh : cubicA4 ≤ cubicOh := by
  rw [cubicA4, Subgroup.closure_le]
  rintro g (rfl | rfl)
  · exact (mem_cubicOh_iff _).mpr ⟨codeRx, ohOfCode_codeRx⟩
  · exact (mem_cubicOh_iff _).mpr ⟨codeS, ohOfCode_codeS⟩

theorem cubicA4_norm_cubicV4 (a : Orth 3) (ha : a ∈ cubicA4) (g : Orth 3) :
    g ∈ cubicV4 ↔ a⁻¹ * g * a ∈ cubicV4 := by
  have hconj : ∀ x ∈ cubicA4, ∀ v ∈ cubicV4, x * v * x⁻¹ ∈ cubicV4 := by
    intro x hx v hv
    rcases (mem_cubicOh_iff x).mp (cubicA4_le_cubicOh hx) with ⟨cx, rfl⟩
    have hcx : cx ∈ listA4 := (mem_listA4_iff cx).mpr ((ohOfCode_mem_cubicA4_iff cx).mp hx)
    have hv4 : ∃ cv ∈ ([ohOne, codeRx, codeRy, codeRz] : List OhCode), ohOfCode cv = v := by
      rcases (cubicV4_eq_fin4 v).mp hv with rfl | rfl | rfl | rfl
      · exact ⟨ohOne, by simp, ohOfCode_one⟩
      · exact ⟨codeRx, by simp, ohOfCode_codeRx⟩
      · exact ⟨codeRy, by simp, ohOfCode_codeRy⟩
      · exact ⟨codeRz, by simp, ohOfCode_codeRz⟩
    rcases hv4 with ⟨cv, hcv, rfl⟩
    rw [← ohOfCode_conj]
    have hfin : listA4.all (fun a0 =>
        ([ohOne, codeRx, codeRy, codeRz] : List OhCode).all (fun v0 =>
          ohMem (ohConj a0 v0) [ohOne, codeRx, codeRy, codeRz])) = true := by decide
    have hmem : ohConj cx cv ∈ ([ohOne, codeRx, codeRy, codeRz] : List OhCode) :=
      (ohMem_eq_true_iff _ _).mp
        (List.all_eq_true.mp (List.all_eq_true.mp hfin cx hcx) cv hcv)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h
    · rw [h, ohOfCode_one]; exact cubicV4.one_mem
    · rw [h, ohOfCode_codeRx]; exact Subgroup.subset_closure (Or.inl rfl)
    · rw [h, ohOfCode_codeRy]; exact Subgroup.subset_closure (Or.inr rfl)
    · rw [h, ohOfCode_codeRz]; exact cubicRz_mem_cubicV4
  constructor
  · intro hg; simpa [inv_inv] using hconj a⁻¹ (cubicA4.inv_mem ha) g hg
  · intro hg
    have h := hconj a ha (a⁻¹ * g * a) hg
    simpa [mul_assoc] using h

/-! ### 2. Five-Group Classification (`A_4, T_h, T_d, O, O_h`) -/

/-- Product of `negOrth 3` and `cubicG110` lies in the `cubicBar4z` coset of `cubicA4`. -/
theorem negOrth_mul_cubicG110_mul_inv_bar4z :
    negOrth 3 * cubicG110 * cubicBar4z⁻¹ ∈ cubicA4 := by
  rw [← ohOfCode_codeNeg, ← ohOfCode_codeG110, ← ohOfCode_codeBar4z,
    ← ohOfCode_inv, ← ohOfCode_mul, ← ohOfCode_mul, ohOfCode_mem_cubicA4_iff]
  decide

/-- **Exact 5-Group Classification of `cubicA4 ≤ G ≤ cubicOh`:**
the triple `(negOrth 3 ∈ G, cubicG110 ∈ G, cubicBar4z ∈ G)` takes only the five values
corresponding to `A_4, T_h, T_d, O, O_h`. -/
theorem cubicOh_five_groups (G : Subgroup (Orth 3))
    (hA4 : cubicA4 ≤ G) :
    (negOrth 3 ∉ G ∧ cubicG110 ∉ G ∧ cubicBar4z ∉ G) ∨
    (negOrth 3 ∈ G ∧ cubicG110 ∉ G ∧ cubicBar4z ∉ G) ∨
    (negOrth 3 ∉ G ∧ cubicG110 ∉ G ∧ cubicBar4z ∈ G) ∨
    (negOrth 3 ∉ G ∧ cubicG110 ∈ G ∧ cubicBar4z ∉ G) ∨
    (negOrth 3 ∈ G ∧ cubicG110 ∈ G ∧ cubicBar4z ∈ G) := by
  have hrel : negOrth 3 * cubicG110 * cubicBar4z⁻¹ ∈ G :=
    hA4 negOrth_mul_cubicG110_mul_inv_bar4z
  have hneg_sq : negOrth 3 * negOrth 3 = 1 := by
    apply LinearIsometryEquiv.ext; intro v; change -(-v) = v; simp
  by_cases hneg : negOrth 3 ∈ G <;> by_cases hg : cubicG110 ∈ G <;> by_cases hb : cubicBar4z ∈ G
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hneg, hg, hb⟩)))
  · exfalso; apply hb
    have h1 : (negOrth 3 * cubicG110 * cubicBar4z⁻¹)⁻¹ * (negOrth 3 * cubicG110) = cubicBar4z := by group
    rw [← h1]; exact G.mul_mem (G.inv_mem hrel) (G.mul_mem hneg hg)
  · exfalso; apply hg
    have h1 : negOrth 3 * ((negOrth 3 * cubicG110 * cubicBar4z⁻¹) * cubicBar4z) = cubicG110 := by
      rw [inv_mul_cancel_right, ← mul_assoc, hneg_sq, one_mul]
    rw [← h1]; exact G.mul_mem hneg (G.mul_mem hrel hb)
  · exact Or.inr (Or.inl ⟨hneg, hg, hb⟩)
  · exfalso; apply hneg
    have h1 : ((negOrth 3 * cubicG110 * cubicBar4z⁻¹) * cubicBar4z) * cubicG110⁻¹ = negOrth 3 := by group
    rw [← h1]; exact G.mul_mem (G.mul_mem hrel hb) (G.inv_mem hg)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hneg, hg, hb⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨hneg, hg, hb⟩))
  · exact Or.inl ⟨hneg, hg, hb⟩

/-! ### 3. Exact 1D-Axis Classification for `H ≤ G ≤ cubicOh` -/

/-- Decidable `OhCode` action on an integer 3-tuple `ℤ × ℤ × ℤ`. -/
def ohAct3 (c : OhCode) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let get : Fin 3 → ℤ := fun i => match i with | 0 => v.1 | 1 => v.2.1 | 2 => v.2.2
  let f : Fin 3 → ℤ := fun i => (if c.2 i then -1 else 1) * get (c.1 i)
  (f 0, f 1, f 2)

/-- Convert `v : ℤ × ℤ × ℤ` to `Euc 3`. -/
noncomputable def int3ToEuc3 (v : ℤ × ℤ × ℤ) : Euc 3 :=
  WithLp.toLp 2 ![(v.1 : ℝ), (v.2.1 : ℝ), (v.2.2 : ℝ)]

theorem ohOfCode_int3ToEuc3 (c : OhCode) (v : ℤ × ℤ × ℤ) :
    ohOfCode c (int3ToEuc3 v) = int3ToEuc3 (ohAct3 c v) := by
  have hget : ∀ j : Fin 3, int3ToEuc3 v j =
      ((match j with | 0 => v.1 | 1 => v.2.1 | 2 => v.2.2 : ℤ) : ℝ) := by
    intro j; fin_cases j <;> rfl
  ext i; fin_cases i
  · change (if c.2 0 then (-1 : ℝ) else 1) * int3ToEuc3 v (c.1 0) = _
    rw [hget (c.1 0)]
    cases h0 : c.2 0 <;> simp [h0, int3ToEuc3, ohAct3]
  · change (if c.2 1 then (-1 : ℝ) else 1) * int3ToEuc3 v (c.1 1) = _
    rw [hget (c.1 1)]
    cases h1 : c.2 1 <;> simp [h1, int3ToEuc3, ohAct3]
  · change (if c.2 2 then (-1 : ℝ) else 1) * int3ToEuc3 v (c.1 2) = _
    rw [hget (c.1 2)]
    cases h2 : c.2 2 <;> simp [h2, int3ToEuc3, ohAct3]

/-- Every nontrivial proper rotation `c ∈ OhCode` is `A_4`-conjugate (possibly after squaring)
to `codeS`, `ohInv codeS`, `codeRx`, or `codeG110`. -/
theorem ohCode_so3_nontriv_class (c : OhCode) (hso : isCodeSO3 c = true) (hne : c ≠ ohOne) :
    (∃ a ∈ listA4, ohConj a c = codeS ∨ ohConj a c = ohInv codeS) ∨
    (∃ a ∈ listA4, ohConj a c = codeRx ∨ ohConj a (ohMul c c) = codeRx) ∨
    (∃ a ∈ listA4, ohConj a c = codeG110) := by
  have hcheck : allOhCodes.all (fun x =>
      !(isCodeSO3 x) || ohBeq x ohOne ||
      listA4.any (fun a => ohBeq (ohConj a x) codeS || ohBeq (ohConj a x) (ohInv codeS)) ||
      listA4.any (fun a => ohBeq (ohConj a x) codeRx || ohBeq (ohConj a (ohMul x x)) codeRx) ||
      listA4.any (fun a => ohBeq (ohConj a x) codeG110)) = true := by decide
  have hc := List.all_eq_true.mp hcheck c (mem_allOhCodes c)
  have hneB : ohBeq c ohOne = false := by
    cases hb : ohBeq c ohOne
    · rfl
    · exact absurd ((ohBeq_eq_true_iff c ohOne).mp hb) hne
  simp only [hso, Bool.not_true, hneB, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
    ohBeq_eq_true_iff] at hc
  rcases hc with ((h1 | h2) | h3)
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

/-- `isCodeSO3` is a group homomorphism to `Bool` (`==` multiplication). -/
theorem isCodeSO3_mul (c₁ c₂ : OhCode) :
    isCodeSO3 (ohMul c₁ c₂) = (isCodeSO3 c₁ == isCodeSO3 c₂) := by
  have hcheck : allOhCodes.all (fun x =>
      allOhCodes.all (fun y =>
        isCodeSO3 (ohMul x y) == (isCodeSO3 x == isCodeSO3 y))) = true := by decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp hcheck c₁ (mem_allOhCodes c₁)) c₂ (mem_allOhCodes c₂)
  exact beq_iff_eq.mp h

/-- Every improper element (`isCodeSO3 c = false`) of `OhCode` is either:
- `codeNeg` (`-I`),
- a 6-fold rotoinversion (`c^3 = codeNeg`),
- `A_4`-conjugate to `codeBar4z`, or
- a mirror (`c^2 = ohOne ∧ c ≠ codeNeg`, fixing a 2D plane). -/
theorem ohCode_improper_class (c : OhCode) (himp : isCodeSO3 c = false) :
    c = codeNeg ∨
    ohMul c (ohMul c c) = codeNeg ∨
    (∃ a ∈ listA4, ohConj a c = codeBar4z) ∨
    (ohMul c c = ohOne ∧ c ≠ codeNeg) := by
  have hcheck : allOhCodes.all (fun x =>
      isCodeSO3 x ||
      ohBeq x codeNeg ||
      ohBeq (ohMul x (ohMul x x)) codeNeg ||
      listA4.any (fun a => ohBeq (ohConj a x) codeBar4z) ||
      (ohBeq (ohMul x x) ohOne && !(ohBeq x codeNeg))) = true := by decide
  have hc := List.all_eq_true.mp hcheck c (mem_allOhCodes c)
  simp only [himp, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_true, ohBeq_eq_true_iff] at hc
  rcases hc with (((h1 | h2) | h3) | ⟨h4, h5⟩)
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr ⟨h4, fun heq => by rw [(ohBeq_eq_true_iff c codeNeg).mpr heq] at h5; exact Bool.noConfusion h5⟩))

/-- Every mirror (`isCodeSO3 c = false ∧ c^2 = 1 ∧ c ≠ -I`) has 2 linearly independent
integer fixed vectors, hence `finrank ≥ 2`. -/
theorem ohCode_mirror_two_fixed (c : OhCode) (himp : isCodeSO3 c = false)
    (hsq : ohMul c c = ohOne) (hne : c ≠ codeNeg) :
    ∃ (v₁ v₂ : ℤ × ℤ × ℤ),
      ohAct3 c v₁ = v₁ ∧ ohAct3 c v₂ = v₂ ∧
      (v₁.1 * v₂.2.1 - v₁.2.1 * v₂.1 ≠ 0 ∨ v₁.1 * v₂.2.2 - v₁.2.2 * v₂.1 ≠ 0 ∨
        v₁.2.1 * v₂.2.2 - v₁.2.2 * v₂.2.1 ≠ 0) := by
  let vecs : List (ℤ × ℤ × ℤ) :=
    [(1, 0, 0), (0, 1, 0), (0, 0, 1),
     (1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1)]
  have hcheck : allOhCodes.all (fun x =>
      isCodeSO3 x || !(ohBeq (ohMul x x) ohOne) || ohBeq x codeNeg ||
      vecs.any (fun v₁ => vecs.any (fun v₂ =>
        (ohAct3 x v₁ == v₁) && (ohAct3 x v₂ == v₂) &&
        ((v₁.1 * v₂.2.1 - v₁.2.1 * v₂.1 != 0) ||
         (v₁.1 * v₂.2.2 - v₁.2.2 * v₂.1 != 0) ||
         (v₁.2.1 * v₂.2.2 - v₁.2.2 * v₂.2.1 != 0))))) = true := by decide
  have hc := List.all_eq_true.mp hcheck c (mem_allOhCodes c)
  have hsqB : ohBeq (ohMul c c) ohOne = true := (ohBeq_eq_true_iff _ _).mpr hsq
  have hneB : ohBeq c codeNeg = false := by
    cases hb : ohBeq c codeNeg
    · rfl
    · exact absurd ((ohBeq_eq_true_iff _ _).mp hb) hne
  simp only [himp, hsqB, hneB, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    List.any_eq_true, beq_iff_eq, bne_iff_ne] at hc
  rcases hc with ⟨v₁, _, v₂, _, ⟨h1, h2⟩, hdet⟩
  refine ⟨v₁, v₂, h1, h2, ?_⟩
  rcases hdet with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Linear independence of two vectors in `Euc 3` with nonzero cross-product component. -/
private theorem finrank_ge_two_of_two_fixed {S : Submodule ℝ (Euc 3)}
    {v₁ v₂ : ℤ × ℤ × ℤ} (h1 : int3ToEuc3 v₁ ∈ S) (h2 : int3ToEuc3 v₂ ∈ S)
    (hdet : v₁.1 * v₂.2.1 - v₁.2.1 * v₂.1 ≠ 0 ∨ v₁.1 * v₂.2.2 - v₁.2.2 * v₂.1 ≠ 0 ∨
      v₁.2.1 * v₂.2.2 - v₁.2.2 * v₂.2.1 ≠ 0) :
    2 ≤ Module.finrank ℝ S := by
  let u : Fin 2 → S := ![⟨int3ToEuc3 v₁, h1⟩, ⟨int3ToEuc3 v₂, h2⟩]
  have hind : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have h0 : f 0 * (v₁.1 : ℝ) + f 1 * (v₂.1 : ℝ) = 0 := by
      have h := congrArg (fun x : S => x.1 0) hf
      simpa [u, Fin.sum_univ_two, int3ToEuc3] using h
    have h1' : f 0 * (v₁.2.1 : ℝ) + f 1 * (v₂.2.1 : ℝ) = 0 := by
      have h := congrArg (fun x : S => x.1 1) hf
      simpa [u, Fin.sum_univ_two, int3ToEuc3] using h
    have h2' : f 0 * (v₁.2.2 : ℝ) + f 1 * (v₂.2.2 : ℝ) = 0 := by
      have h := congrArg (fun x : S => x.1 2) hf
      simpa [u, Fin.sum_univ_two, int3ToEuc3] using h
    have hsolve : ∀ (a₁ b₁ a₂ b₂ : ℤ), a₁ * b₂ - a₂ * b₁ ≠ 0 →
        f 0 * (a₁ : ℝ) + f 1 * (b₁ : ℝ) = 0 → f 0 * (a₂ : ℝ) + f 1 * (b₂ : ℝ) = 0 →
        f 0 = 0 ∧ f 1 = 0 := fun a₁ b₁ a₂ b₂ hne e1 e2 => by
      have hneR : (a₁ : ℝ) * (b₂ : ℝ) - (a₂ : ℝ) * (b₁ : ℝ) ≠ 0 := by exact_mod_cast hne
      have hf0 : f 0 * ((a₁ : ℝ) * (b₂ : ℝ) - (a₂ : ℝ) * (b₁ : ℝ)) = 0 := by
        linear_combination (b₂ : ℝ) * e1 - (b₁ : ℝ) * e2
      have hf1 : f 1 * ((a₁ : ℝ) * (b₂ : ℝ) - (a₂ : ℝ) * (b₁ : ℝ)) = 0 := by
        linear_combination -(a₂ : ℝ) * e1 + (a₁ : ℝ) * e2
      exact ⟨(mul_eq_zero.mp hf0).resolve_right hneR, (mul_eq_zero.mp hf1).resolve_right hneR⟩
    have hff : f 0 = 0 ∧ f 1 = 0 := by
      rcases hdet with h | h | h
      · exact hsolve v₁.1 v₂.1 v₁.2.1 v₂.2.1 h h0 h1'
      · exact hsolve v₁.1 v₂.1 v₁.2.2 v₂.2.2 h h0 h2'
      · exact hsolve v₁.2.1 v₂.2.1 v₁.2.2 v₂.2.2 h h1' h2'
    intro i; fin_cases i; exact hff.1; exact hff.2
  have hle := hind.fintype_card_le_finrank
  simpa using hle

/-- Fixed subspace of `⟨cubicS⟩` is `ℝ(1,1,1)` and has finrank `1`. -/
theorem fixSubspace_cubicS_finrank {Γ : Subgroup (EucIsom 3)}
    (hs : cubicS ∈ pointGroup Γ) :
    (∀ v : Euc 3, v ∈ pointFixSubspace (Subgroup.closure ({⟨cubicS, hs⟩} : Set (pointGroup Γ))) ↔
      v 0 = v 1 ∧ v 1 = v 2) ∧
    Module.finrank ℝ (pointFixSubspace (Subgroup.closure ({⟨cubicS, hs⟩} : Set (pointGroup Γ)))) = 1 := by
  let S := pointFixSubspace (Subgroup.closure ({⟨cubicS, hs⟩} : Set (pointGroup Γ)))
  have hmem : ∀ v : Euc 3, v ∈ S ↔ v 0 = v 1 ∧ v 1 = v 2 := by
    intro v; constructor
    · intro hv
      have h := hv ⟨cubicS, hs⟩ (Subgroup.subset_closure rfl)
      have h0 := congrArg (fun w : Euc 3 => w 0) h
      have h1 := congrArg (fun w : Euc 3 => w 1) h
      exact ⟨h0.symm, h1.symm⟩
    · rintro ⟨h01, h12⟩ g hg
      refine Subgroup.closure_induction (p := fun x _ => x.1 v = v)
        (fun x hx => by
          rcases hx with rfl
          ext i; fin_cases i
          · exact h01.symm
          · exact h12.symm
          · exact h01.trans h12)
        (by simp)
        (fun a b _ _ ha hb => by change a.1 (b.1 v) = v; rw [hb, ha])
        (fun a _ ha => by change a.1⁻¹ v = v; conv_lhs => rw [← ha]; exact a.1.symm_apply_apply v)
        hg
  let e : S ≃ₗ[ℝ] ℝ :=
    { toFun := fun v => v.1 0
      invFun := fun t => ⟨WithLp.toLp 2 ![t, t, t], (hmem _).mpr ⟨rfl, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by
        rcases (hmem v.1).mp v.2 with ⟨h01, h12⟩
        apply Subtype.ext; ext i; fin_cases i
        · rfl
        · exact h01
        · exact h01.trans h12
      right_inv := fun _ => rfl }
  exact ⟨hmem, by rw [e.finrank_eq, Module.finrank_self]⟩

/-- Fixed subspace of `⟨cubicRx⟩` is `ℝ(1,0,0)` and has finrank `1`. -/
theorem fixSubspace_cubicRx_finrank {Γ : Subgroup (EucIsom 3)}
    (hrx : cubicRx ∈ pointGroup Γ) :
    (∀ v : Euc 3, v ∈ pointFixSubspace (Subgroup.closure ({⟨cubicRx, hrx⟩} : Set (pointGroup Γ))) ↔
      v 1 = 0 ∧ v 2 = 0) ∧
    Module.finrank ℝ (pointFixSubspace (Subgroup.closure ({⟨cubicRx, hrx⟩} : Set (pointGroup Γ)))) = 1 := by
  let S := pointFixSubspace (Subgroup.closure ({⟨cubicRx, hrx⟩} : Set (pointGroup Γ)))
  have hmem : ∀ v : Euc 3, v ∈ S ↔ v 1 = 0 ∧ v 2 = 0 := by
    intro v; constructor
    · intro hv
      have h := hv ⟨cubicRx, hrx⟩ (Subgroup.subset_closure rfl)
      have h1 := congrArg (fun w : Euc 3 => w 1) h
      have h2 := congrArg (fun w : Euc 3 => w 2) h
      change -v 1 = v 1 at h1; change -v 2 = v 2 at h2
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩ g hg
      refine Subgroup.closure_induction (p := fun x _ => x.1 v = v)
        (fun x hx => by
          rcases hx with rfl
          ext i; fin_cases i
          · rfl
          · change -v 1 = v 1; linarith
          · change -v 2 = v 2; linarith)
        (by simp)
        (fun a b _ _ ha hb => by change a.1 (b.1 v) = v; rw [hb, ha])
        (fun a _ ha => by change a.1⁻¹ v = v; conv_lhs => rw [← ha]; exact a.1.symm_apply_apply v)
        hg
  let e : S ≃ₗ[ℝ] ℝ :=
    { toFun := fun v => v.1 0
      invFun := fun t => ⟨WithLp.toLp 2 ![t, 0, 0], (hmem _).mpr ⟨rfl, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by
        rcases (hmem v.1).mp v.2 with ⟨h1, h2⟩
        apply Subtype.ext; ext i; fin_cases i
        · rfl
        · exact h1.symm
        · exact h2.symm
      right_inv := fun _ => rfl }
  exact ⟨hmem, by rw [e.finrank_eq, Module.finrank_self]⟩

/-- Fixed subspace of `⟨cubicG110⟩` is `ℝ(1,1,0)` and has finrank `1`. -/
theorem fixSubspace_cubicG110_finrank {Γ : Subgroup (EucIsom 3)}
    (hg : cubicG110 ∈ pointGroup Γ) :
    (∀ v : Euc 3, v ∈ pointFixSubspace (Subgroup.closure ({⟨cubicG110, hg⟩} : Set (pointGroup Γ))) ↔
      v 0 = v 1 ∧ v 2 = 0) ∧
    Module.finrank ℝ (pointFixSubspace (Subgroup.closure ({⟨cubicG110, hg⟩} : Set (pointGroup Γ)))) = 1 := by
  let S := pointFixSubspace (Subgroup.closure ({⟨cubicG110, hg⟩} : Set (pointGroup Γ)))
  have hmem : ∀ v : Euc 3, v ∈ S ↔ v 0 = v 1 ∧ v 2 = 0 := by
    intro v; constructor
    · intro hv
      have h := hv ⟨cubicG110, hg⟩ (Subgroup.subset_closure rfl)
      have h0 := congrArg (fun w : Euc 3 => w 0) h
      have h2 := congrArg (fun w : Euc 3 => w 2) h
      change v 1 = v 0 at h0; change -v 2 = v 2 at h2
      exact ⟨h0.symm, by linarith⟩
    · rintro ⟨h01, h2⟩ g hg'
      refine Subgroup.closure_induction (p := fun x _ => x.1 v = v)
        (fun x hx => by
          rcases hx with rfl
          ext i; fin_cases i
          · exact h01.symm
          · exact h01
          · change -v 2 = v 2; linarith)
        (by simp)
        (fun a b _ _ ha hb => by change a.1 (b.1 v) = v; rw [hb, ha])
        (fun a _ ha => by change a.1⁻¹ v = v; conv_lhs => rw [← ha]; exact a.1.symm_apply_apply v)
        hg'
  let e : S ≃ₗ[ℝ] ℝ :=
    { toFun := fun v => v.1 0
      invFun := fun t => ⟨WithLp.toLp 2 ![t, t, 0], (hmem _).mpr ⟨rfl, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by
        rcases (hmem v.1).mp v.2 with ⟨h01, h2⟩
        apply Subtype.ext; ext i; fin_cases i
        · rfl
        · exact h01
        · exact h2.symm
      right_inv := fun _ => rfl }
  exact ⟨hmem, by rw [e.finrank_eq, Module.finrank_self]⟩

/-- Conjugating a subgroup `H ≤ pointGroup Γ` by `a : pointGroup Γ` maps `pointFixSubspace`
isomorphically, preserving `finrank`. -/
theorem pointFixSubspace_conj {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (a : pointGroup Γ) (H : Subgroup (pointGroup Γ)) :
    let H' : Subgroup (pointGroup Γ) := H.map (MulAut.conj a).toMonoidHom
    (∀ v : Euc n, v ∈ pointFixSubspace H' ↔ a.1⁻¹ v ∈ pointFixSubspace H) ∧
    Module.finrank ℝ (pointFixSubspace H') = Module.finrank ℝ (pointFixSubspace H) := by
  intro H'
  have hiff : ∀ v : Euc n, v ∈ pointFixSubspace H' ↔ a.1⁻¹ v ∈ pointFixSubspace H := by
    intro v; constructor
    · intro hv h hh
      have h1 := hv (a * h * a⁻¹) ⟨h, hh, rfl⟩
      change a.1 (h.1 (a.1⁻¹ v)) = v at h1
      conv_rhs at h1 => rw [← a.1.apply_symm_apply v]
      exact a.1.injective h1
    · rintro hv _ ⟨h, hh, rfl⟩
      change a.1 (h.1 (a.1⁻¹ v)) = v
      rw [hv h hh]; exact a.1.apply_symm_apply v
  let e : pointFixSubspace H' ≃ₗ[ℝ] pointFixSubspace H :=
    { toFun := fun v => ⟨a.1⁻¹ v.1, (hiff v.1).mp v.2⟩
      invFun := fun v => ⟨a.1 v.1, (hiff _).mpr (by simp [v.2])⟩
      map_add' := fun _ _ => Subtype.ext (map_add a.1⁻¹ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul a.1⁻¹ _ _)
      left_inv := fun v => Subtype.ext (a.1.apply_symm_apply v.1)
      right_inv := fun v => Subtype.ext (a.1.symm_apply_apply v.1) }
  exact ⟨hiff, e.finrank_eq⟩

/-- Every subgroup `H ≤ pointGroup Γ ≤ cubicOh` with `dim(pointFixSubspace H) = 1`
MUST contain a nontrivial proper rotation! -/
theorem exists_nontriv_so3_of_dim1 {Γ : Subgroup (EucIsom 3)}
    (hOh : pointGroup Γ ≤ cubicOh)
    (H : Subgroup (pointGroup Γ))
    (hdim : Module.finrank ℝ (pointFixSubspace H) = 1) :
    ∃ h ∈ H, ∃ c : OhCode, ohOfCode c = h.1 ∧ isCodeSO3 c = true ∧ c ≠ ohOne := by
  by_contra hno
  push Not at hno
  have hall_imp : ∀ h ∈ H, h ≠ 1 → ∃ c : OhCode, ohOfCode c = h.1 ∧ isCodeSO3 c = false := by
    intro h hh hne
    rcases (mem_cubicOh_iff h.1).mp (hOh h.2) with ⟨c, hc⟩
    have hcne : c ≠ ohOne := fun heq => hne (Subtype.ext (by rw [← hc, heq, ohOfCode_one]; rfl))
    cases hso : isCodeSO3 c
    · exact ⟨c, hc, hso⟩
    · exact absurd (hno h hh c hc hso) hcne
  have hex1 : ∃ h₁ ∈ H, h₁ ≠ 1 := by
    by_contra hall1; push Not at hall1
    have htop : pointFixSubspace H = ⊤ := by
      rw [eq_top_iff]; intro v _ h hh
      rw [hall1 h hh]; rfl
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hdim; omega
  rcases hex1 with ⟨h₁, hh₁, hne₁⟩
  have huniq : ∀ h ∈ H, h = 1 ∨ h = h₁ := by
    intro h hh
    by_cases h1 : h = 1
    · exact Or.inl h1
    · right
      by_contra hneh
      have hprod_ne : h * h₁⁻¹ ≠ 1 := fun heq => hneh (eq_of_mul_inv_eq_one heq)
      rcases hall_imp h hh h1 with ⟨c, hc, hcimp⟩
      rcases hall_imp h₁ hh₁ hne₁ with ⟨c₁, hc₁, hc₁imp⟩
      rcases hall_imp (h * h₁⁻¹) (H.mul_mem hh (H.inv_mem hh₁)) hprod_ne with ⟨cp, hcp, hcpimp⟩
      have hcinv_imp : isCodeSO3 (ohInv c₁) = false := by
        have h1' := isCodeSO3_mul c₁ (ohInv c₁)
        have hmul : ohMul c₁ (ohInv c₁) = ohOne := ohOfCode_inj (by rw [ohOfCode_mul, ohOfCode_inv, ohOfCode_one, mul_inv_cancel])
        rw [hmul, hc₁imp] at h1'
        have hone : isCodeSO3 ohOne = true := by decide
        rw [hone] at h1'
        cases hinv : isCodeSO3 (ohInv c₁) <;> simp [hinv] at h1' ⊢
      have hceq : cp = ohMul c (ohInv c₁) := ohOfCode_inj (by
        rw [ohOfCode_mul, ohOfCode_inv, hc, hc₁, hcp]; rfl)
      rw [hceq, isCodeSO3_mul, hcimp, hcinv_imp] at hcpimp
      simp at hcpimp
  rcases hall_imp h₁ hh₁ hne₁ with ⟨c₁, hc₁, hc₁imp⟩
  have hsq1 : h₁ * h₁ = 1 := by
    rcases huniq (h₁ * h₁) (H.mul_mem hh₁ hh₁) with h | h
    · exact h
    · exfalso; exact hne₁ (mul_left_cancel (h.trans (mul_one h₁).symm))
  have hc₁sq : ohMul c₁ c₁ = ohOne := ohOfCode_inj (by
    rw [ohOfCode_mul, ohOfCode_one, hc₁]; exact congrArg Subtype.val hsq1)
  by_cases hneg : c₁ = codeNeg
  · have hbot : pointFixSubspace H = ⊥ := by
      rw [eq_bot_iff]; intro v hv
      have hfix := hv h₁ hh₁
      rw [← hc₁, hneg, ohOfCode_codeNeg] at hfix
      change -v = v at hfix
      rw [Submodule.mem_bot]
      have : (2 : ℝ) • v = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hfix.symm
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    rw [hbot, finrank_bot] at hdim; omega
  · rcases ohCode_mirror_two_fixed c₁ hc₁imp hc₁sq hneg with ⟨v₁, v₂, hv₁, hv₂, hdet⟩
    have hmem : ∀ w : ℤ × ℤ × ℤ, ohAct3 c₁ w = w → int3ToEuc3 w ∈ pointFixSubspace H := by
      intro w hw h hh
      rcases huniq h hh with rfl | rfl
      · rfl
      · rw [← hc₁, ohOfCode_int3ToEuc3, hw]
    have hge2 := finrank_ge_two_of_two_fixed (hmem v₁ hv₁) (hmem v₂ hv₂) hdet
    omega

/-- **1D Axis Classification (`C22` Step 1):** for any `cubicA4 ≤ pointGroup Γ ≤ cubicOh`
and any subgroup `H ≤ pointGroup Γ` with `dim(pointFixSubspace H) = 1`, there exists
`a ∈ cubicA4` such that the conjugate `H' = a H a⁻¹` contains `cubicS`, `cubicRx`, or
`cubicG110` with the EXACT SAME 1D fixed subspace! -/
theorem cubicOh_dim1_axis_of_sub {Γ : Subgroup (EucIsom 3)}
    (hA4 : cubicA4 ≤ pointGroup Γ) (hOh : pointGroup Γ ≤ cubicOh)
    (H : Subgroup (pointGroup Γ))
    (hdim : Module.finrank ℝ (pointFixSubspace H) = 1) :
    ∃ (a : pointGroup Γ), a.1 ∈ cubicA4 ∧
      let H' : Subgroup (pointGroup Γ) := H.map (MulAut.conj a).toMonoidHom
      (∃ hs : cubicS ∈ pointGroup Γ, ⟨cubicS, hs⟩ ∈ H' ∧
        pointFixSubspace H' = pointFixSubspace (Subgroup.closure ({⟨cubicS, hs⟩} : Set (pointGroup Γ)))) ∨
      (∃ hrx : cubicRx ∈ pointGroup Γ, ⟨cubicRx, hrx⟩ ∈ H' ∧
        pointFixSubspace H' = pointFixSubspace (Subgroup.closure ({⟨cubicRx, hrx⟩} : Set (pointGroup Γ)))) ∨
      (∃ hg : cubicG110 ∈ pointGroup Γ, ⟨cubicG110, hg⟩ ∈ H' ∧
        pointFixSubspace H' = pointFixSubspace (Subgroup.closure ({⟨cubicG110, hg⟩} : Set (pointGroup Γ)))) := by
  rcases exists_nontriv_so3_of_dim1 hOh H hdim with ⟨h, hh, c, hc, hso, hne⟩
  have hsub_eq : ∀ (H' : Subgroup (pointGroup Γ)) (g : pointGroup Γ),
      g ∈ H' → Module.finrank ℝ (pointFixSubspace H') = 1 →
      Module.finrank ℝ (pointFixSubspace (Subgroup.closure ({g} : Set (pointGroup Γ)))) = 1 →
      pointFixSubspace H' = pointFixSubspace (Subgroup.closure ({g} : Set (pointGroup Γ))) := by
    intro H' g hg hd1 hd2
    have hle : pointFixSubspace H' ≤ pointFixSubspace (Subgroup.closure ({g} : Set (pointGroup Γ))) := by
      intro v hv x hx
      have hxH : x ∈ H' := (Subgroup.closure_le H').mpr (Set.singleton_subset_iff.mpr hg) hx
      exact hv x hxH
    exact Submodule.eq_of_le_of_finrank_eq hle (hd1.trans hd2.symm)
  rcases ohCode_so3_nontriv_class c hso hne with
    ⟨ac, hac, hS⟩ | ⟨ac, hac, hRx⟩ | ⟨ac, hac, hG⟩
  · have ha4 : ohOfCode ac ∈ cubicA4 := ohOfCode_mem_cubicA4_of_mem_listA4 hac
    let a : pointGroup Γ := ⟨ohOfCode ac, hA4 ha4⟩
    let H' : Subgroup (pointGroup Γ) := H.map (MulAut.conj a).toMonoidHom
    have hdim' : Module.finrank ℝ (pointFixSubspace H') = 1 := by
      rw [(pointFixSubspace_conj a H).2, hdim]
    have hsG : cubicS ∈ pointGroup Γ := hA4 (Subgroup.subset_closure (Or.inr rfl))
    have hmem : a * h * a⁻¹ ∈ H' := ⟨h, hh, rfl⟩
    have hsH' : ⟨cubicS, hsG⟩ ∈ H' := by
      rcases hS with hS | hS
      · have heq : a * h * a⁻¹ = ⟨cubicS, hsG⟩ := Subtype.ext (by
          change ohOfCode ac * h.1 * (ohOfCode ac)⁻¹ = cubicS
          rw [← hc, ← ohOfCode_conj, hS, ohOfCode_codeS])
        rwa [← heq]
      · have heq : (a * h * a⁻¹)⁻¹ = ⟨cubicS, hsG⟩ := Subtype.ext (by
          change (ohOfCode ac * h.1 * (ohOfCode ac)⁻¹)⁻¹ = cubicS
          rw [← hc, ← ohOfCode_conj, hS, ohOfCode_inv, inv_inv, ohOfCode_codeS])
        rw [← heq]; exact H'.inv_mem hmem
    exact ⟨a, ha4, Or.inl ⟨hsG, hsH', hsub_eq H' ⟨cubicS, hsG⟩ hsH' hdim' (fixSubspace_cubicS_finrank hsG).2⟩⟩
  · have ha4 : ohOfCode ac ∈ cubicA4 := ohOfCode_mem_cubicA4_of_mem_listA4 hac
    let a : pointGroup Γ := ⟨ohOfCode ac, hA4 ha4⟩
    let H' : Subgroup (pointGroup Γ) := H.map (MulAut.conj a).toMonoidHom
    have hdim' : Module.finrank ℝ (pointFixSubspace H') = 1 := by
      rw [(pointFixSubspace_conj a H).2, hdim]
    have hrxG : cubicRx ∈ pointGroup Γ := hA4 (Subgroup.subset_closure (Or.inl rfl))
    have hrxH' : ⟨cubicRx, hrxG⟩ ∈ H' := by
      rcases hRx with hRx | hRx
      · have heq : a * h * a⁻¹ = ⟨cubicRx, hrxG⟩ := Subtype.ext (by
          change ohOfCode ac * h.1 * (ohOfCode ac)⁻¹ = cubicRx
          rw [← hc, ← ohOfCode_conj, hRx, ohOfCode_codeRx])
        rw [← heq]; exact ⟨h, hh, rfl⟩
      · have heq : a * (h * h) * a⁻¹ = ⟨cubicRx, hrxG⟩ := Subtype.ext (by
          change ohOfCode ac * (h.1 * h.1) * (ohOfCode ac)⁻¹ = cubicRx
          rw [← hc, ← ohOfCode_mul, ← ohOfCode_conj, hRx, ohOfCode_codeRx])
        rw [← heq]; exact ⟨h * h, H.mul_mem hh hh, rfl⟩
    exact ⟨a, ha4, Or.inr (Or.inl ⟨hrxG, hrxH', hsub_eq H' ⟨cubicRx, hrxG⟩ hrxH' hdim' (fixSubspace_cubicRx_finrank hrxG).2⟩)⟩
  · have ha4 : ohOfCode ac ∈ cubicA4 := ohOfCode_mem_cubicA4_of_mem_listA4 hac
    let a : pointGroup Γ := ⟨ohOfCode ac, hA4 ha4⟩
    let H' : Subgroup (pointGroup Γ) := H.map (MulAut.conj a).toMonoidHom
    have hdim' : Module.finrank ℝ (pointFixSubspace H') = 1 := by
      rw [(pointFixSubspace_conj a H).2, hdim]
    have hgG : cubicG110 ∈ pointGroup Γ := by
      have h1 := (a * h * a⁻¹).2
      have heq : (a * h * a⁻¹).1 = cubicG110 := by
        change ohOfCode ac * h.1 * (ohOfCode ac)⁻¹ = cubicG110
        rw [← hc, ← ohOfCode_conj, hG, ohOfCode_codeG110]
      rwa [heq] at h1
    have hgH' : ⟨cubicG110, hgG⟩ ∈ H' := by
      have heq : a * h * a⁻¹ = ⟨cubicG110, hgG⟩ := Subtype.ext (by
        change ohOfCode ac * h.1 * (ohOfCode ac)⁻¹ = cubicG110
        rw [← hc, ← ohOfCode_conj, hG, ohOfCode_codeG110])
      rw [← heq]; exact ⟨h, hh, rfl⟩
    exact ⟨a, ha4, Or.inr (Or.inr ⟨hgG, hgH', hsub_eq H' ⟨cubicG110, hgG⟩ hgH' hdim' (fixSubspace_cubicG110_finrank hgG).2⟩)⟩

/-! ### 4. Exact Minimal 0D Subgroup Classification for `H ≤ G ≤ cubicOh` -/

/-- Deduplicated 4-step closure in `OhCode` generated by `c₁, c₂` (using fast `ohBeq`). -/
def ohDedup : List OhCode → List OhCode
  | [] => []
  | x :: xs =>
    let rest := ohDedup xs
    if ohMem x rest then rest else x :: rest

theorem mem_ohDedup_iff (x : OhCode) (L : List OhCode) : x ∈ ohDedup L ↔ x ∈ L := by
  induction L generalizing x with
  | nil => simp [ohDedup]
  | cons y ys ih =>
    simp only [ohDedup]
    by_cases hmem : ohMem y (ohDedup ys) = true
    · simp only [hmem, ↓reduceIte, ih, List.mem_cons]
      have hy : y ∈ ys := (ih y).mp ((ohMem_eq_true_iff y _).mp hmem)
      exact ⟨fun h => Or.inr h, fun h => h.elim (fun r => r ▸ hy) id⟩
    · simp only [hmem, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

def ohGenStep (c₁ c₂ : OhCode) (L : List OhCode) : List OhCode :=
  ohDedup (L ++ L.map (ohMul c₁) ++ L.map (ohMul c₂))

def ohGenClosure (c₁ c₂ : OhCode) : List OhCode :=
  ohGenStep c₁ c₂ (ohGenStep c₁ c₂ (ohGenStep c₁ c₂ (ohGenStep c₁ c₂ [ohOne])))

theorem ohGenClosure_mem_subgroup {G : Subgroup (Orth 3)} {c₁ c₂ : OhCode}
    (h₁ : ohOfCode c₁ ∈ G) (h₂ : ohOfCode c₂ ∈ G) :
    ∀ x ∈ ohGenClosure c₁ c₂, ohOfCode x ∈ G := by
  have hstep : ∀ L : List OhCode, (∀ x ∈ L, ohOfCode x ∈ G) →
      ∀ x ∈ ohGenStep c₁ c₂ L, ohOfCode x ∈ G := by
    intro L hL x hx
    rw [ohGenStep, mem_ohDedup_iff] at hx
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (h | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
    · exact hL x h
    · rw [ohOfCode_mul]; exact G.mul_mem h₁ (hL y hy)
    · rw [ohOfCode_mul]; exact G.mul_mem h₂ (hL y hy)
  have h0 : ∀ x ∈ ([ohOne] : List OhCode), ohOfCode x ∈ G := by
    intro x hx; simp only [List.mem_singleton] at hx; rw [hx, ohOfCode_one]; exact G.one_mem
  exact hstep _ (hstep _ (hstep _ (hstep _ h0)))

/-- Check if `c₁` (in `{codeS, codeRx, codeG110}`) and a proper rotation `c₂` (of order 2 or 3)
that does NOT fix `v₁` (the axis of `c₁`) generate a subgroup containing an `A_4`-conjugate of
`V_4`, `D_2'`, or `D_3`! -/
theorem ohCode_two_rot_minimal_0d (c₁ : OhCode) (v₁ : ℤ × ℤ × ℤ)
    (hc₁ : (c₁ = codeS ∧ v₁ = (1, 1, 1)) ∨
      (c₁ = codeRx ∧ v₁ = (1, 0, 0)) ∨
      (c₁ = codeG110 ∧ v₁ = (1, 1, 0)))
    (c₂ : OhCode) (hso₂ : isCodeSO3 c₂ = true) (hne₂ : c₂ ≠ ohOne)
    (hord₂ : ohMul c₂ c₂ = ohOne ∨ ohMul c₂ (ohMul c₂ c₂) = ohOne)
    (hnotfix : ohAct3 c₂ v₁ ≠ v₁) :
    ∃ a ∈ listA4,
      let S := (ohGenClosure c₁ c₂).map (ohConj a)
      (codeRx ∈ S ∧ codeRy ∈ S) ∨
      (codeRz ∈ S ∧ codeG110 ∈ S) ∨
      (codeS ∈ S ∧ codeG1m10 ∈ S) := by
  have hcheck : ([(codeS, (1, 1, 1)), (codeRx, (1, 0, 0)), (codeG110, (1, 1, 0))] :
      List (OhCode × (ℤ × ℤ × ℤ))).all (fun p =>
    allOhCodes.all (fun x =>
      !(isCodeSO3 x) || ohBeq x ohOne ||
      !(ohBeq (ohMul x x) ohOne || ohBeq (ohMul x (ohMul x x)) ohOne) ||
      (ohAct3 x p.2 == p.2) ||
      listA4.any (fun a =>
        let S := (ohGenClosure p.1 x).map (ohConj a)
        (ohMem codeRx S && ohMem codeRy S) ||
        (ohMem codeRz S && ohMem codeG110 S) ||
        (ohMem codeS S && ohMem codeG1m10 S)))) = true := by decide
  have hp : (c₁, v₁) ∈ ([(codeS, (1, 1, 1)), (codeRx, (1, 0, 0)), (codeG110, (1, 1, 0))] :
      List (OhCode × (ℤ × ℤ × ℤ))) := by
    rcases hc₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hcheck (c₁, v₁) hp) c₂ (mem_allOhCodes c₂)
  have hneB : ohBeq c₂ ohOne = false := by
    cases hb : ohBeq c₂ ohOne
    · rfl
    · exact absurd ((ohBeq_eq_true_iff _ _).mp hb) hne₂
  have hordB : (ohBeq (ohMul c₂ c₂) ohOne || ohBeq (ohMul c₂ (ohMul c₂ c₂)) ohOne) = true := by
    rw [Bool.or_eq_true, ohBeq_eq_true_iff, ohBeq_eq_true_iff]; exact hord₂
  have hnfB : (ohAct3 c₂ v₁ == v₁) = false := by
    cases hb : (ohAct3 c₂ v₁ == v₁)
    · rfl
    · exact absurd (beq_iff_eq.mp hb) hnotfix
  simp only [hso₂, hneB, hordB, hnfB, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    Bool.and_eq_true, List.any_eq_true, ohMem_eq_true_iff] at hc
  rcases hc with ⟨a, ha, hcases⟩
  refine ⟨a, ha, ?_⟩
  rcases hcases with (h1 | h2) | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

/-- Every mirror `m` that does NOT fix the axis `v₁` of `c₁ ∈ {codeS, codeRx, codeG110}`
either gives `m * c₁ = codeNeg`, or `m * c₁ * m` is a proper rotation NOT fixing `v₁`! -/
theorem ohCode_mirror_not_fixing_axis (c₁ : OhCode) (v₁ : ℤ × ℤ × ℤ)
    (hc₁ : (c₁ = codeS ∧ v₁ = (1, 1, 1)) ∨
      (c₁ = codeRx ∧ v₁ = (1, 0, 0)) ∨
      (c₁ = codeG110 ∧ v₁ = (1, 1, 0)))
    (m : OhCode) (himp : isCodeSO3 m = false) (hsq : ohMul m m = ohOne) (hne : m ≠ codeNeg)
    (hnotfix : ohAct3 m v₁ ≠ v₁) :
    ohMul m c₁ = codeNeg ∨
    (isCodeSO3 (ohConj m c₁) = true ∧ ohConj m c₁ ≠ ohOne ∧
      (ohMul (ohConj m c₁) (ohConj m c₁) = ohOne ∨
        ohMul (ohConj m c₁) (ohMul (ohConj m c₁) (ohConj m c₁)) = ohOne) ∧
      ohAct3 (ohConj m c₁) v₁ ≠ v₁) := by
  have hcheck1 : ∀ (c0 : OhCode) (v0 : ℤ × ℤ × ℤ),
      (c0 = codeS ∧ v0 = (1, 1, 1)) ∨ (c0 = codeRx ∧ v0 = (1, 0, 0)) ∨ (c0 = codeG110 ∧ v0 = (1, 1, 0)) →
      allOhCodes.all (fun x =>
        if !(isCodeSO3 x) && ohBeq (ohMul x x) ohOne && !(ohBeq x codeNeg) && !(ohAct3 x v0 == v0) then
          ohBeq (ohMul x c0) codeNeg ||
          allOhCodes.any (fun y =>
            ohBeq y (ohConj x c0) &&
            isCodeSO3 y && !(ohBeq y ohOne) &&
            (ohBeq (ohMul y y) ohOne || ohBeq (ohMul y (ohMul y y)) ohOne) &&
            !(ohAct3 y v0 == v0))
        else true) = true := by
    rintro c0 v0 (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · decide
    · decide
    · decide
  have hc := List.all_eq_true.mp (hcheck1 c₁ v₁ hc₁) m (mem_allOhCodes m)
  have hsqB : ohBeq (ohMul m m) ohOne = true := (ohBeq_eq_true_iff _ _).mpr hsq
  have hneB : ohBeq m codeNeg = false := by
    cases hb : ohBeq m codeNeg
    · rfl
    · exact absurd ((ohBeq_eq_true_iff _ _).mp hb) hne
  have hnfB : (ohAct3 m v₁ == v₁) = false := by
    cases hb : (ohAct3 m v₁ == v₁)
    · rfl
    · exact absurd (beq_iff_eq.mp hb) hnotfix
  simp only [himp, hsqB, hneB, hnfB, Bool.not_false, Bool.and_self, ↓reduceIte,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    ohBeq_eq_true_iff] at hc
  rcases hc with h1 | ⟨y, _, ⟨⟨⟨⟨hy, hso⟩, hne1⟩, hord⟩, hnf⟩⟩
  · exact Or.inl h1
  · subst hy
    refine Or.inr ⟨hso, fun heq => ?_, hord, fun heq => ?_⟩
    · rw [(ohBeq_eq_true_iff _ _).mpr heq] at hne1; exact Bool.noConfusion hne1
    · rw [beq_iff_eq.mpr heq] at hnf; exact Bool.noConfusion hnf

/-- Every nontrivial proper rotation `c` of order 4 has `c^2` nontrivial of order 2 with the same
fixed-vector behavior on `v₁ ∈ {(1,1,1), (1,0,0), (1,1,0)}`! -/
theorem ohCode_so3_to_ord23 (c : OhCode) (hso : isCodeSO3 c = true) (hne : c ≠ ohOne)
    (v₁ : ℤ × ℤ × ℤ) (hv₁ : v₁ = (1, 1, 1) ∨ v₁ = (1, 0, 0) ∨ v₁ = (1, 1, 0))
    (hnotfix : ohAct3 c v₁ ≠ v₁) :
    (ohMul c c = ohOne ∨ ohMul c (ohMul c c) = ohOne) ∨
    (isCodeSO3 (ohMul c c) = true ∧ ohMul c c ≠ ohOne ∧
      ohMul (ohMul c c) (ohMul c c) = ohOne ∧ ohAct3 (ohMul c c) v₁ ≠ v₁) := by
  have hcheck : ([(1, 1, 1), (1, 0, 0), (1, 1, 0)] : List (ℤ × ℤ × ℤ)).all (fun w =>
    allOhCodes.all (fun x =>
      !(isCodeSO3 x) || ohBeq x ohOne || (ohAct3 x w == w) ||
      (ohBeq (ohMul x x) ohOne || ohBeq (ohMul x (ohMul x x)) ohOne) ||
      (isCodeSO3 (ohMul x x) && !(ohBeq (ohMul x x) ohOne) &&
        ohBeq (ohMul (ohMul x x) (ohMul x x)) ohOne &&
        !(ohAct3 (ohMul x x) w == w)))) = true := by decide
  have hw : v₁ ∈ ([(1, 1, 1), (1, 0, 0), (1, 1, 0)] : List (ℤ × ℤ × ℤ)) := by
    rcases hv₁ with rfl | rfl | rfl <;> simp
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hcheck v₁ hw) c (mem_allOhCodes c)
  have hneB : ohBeq c ohOne = false := by
    cases hb : ohBeq c ohOne
    · rfl
    · exact absurd ((ohBeq_eq_true_iff _ _).mp hb) hne
  have hnfB : (ohAct3 c v₁ == v₁) = false := by
    cases hb : (ohAct3 c v₁ == v₁)
    · rfl
    · exact absurd (beq_iff_eq.mp hb) hnotfix
  simp only [hso, hneB, hnfB, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', ohBeq_eq_true_iff] at hc
  rcases hc with hord | ⟨⟨⟨hso2, hne2⟩, hsq2⟩, hnf2⟩
  · exact Or.inl hord
  · refine Or.inr ⟨hso2, fun heq => ?_, hsq2, fun heq => ?_⟩
    · rw [(ohBeq_eq_true_iff _ _).mpr heq] at hne2; exact Bool.noConfusion hne2
    · rw [beq_iff_eq.mpr heq] at hnf2; exact Bool.noConfusion hnf2

/-- **Minimal 0D Subgroup Classification (`C22` Step 1):** for any `cubicA4 ≤ pointGroup Γ ≤ cubicOh`
and any subgroup `H ≤ pointGroup Γ` with `pointFixSubspace H = ⊥`, there exists `a ∈ cubicA4`
such that `H' := a H a⁻¹` contains at least one of the five minimal 0D subgroups:
1. `negOrth 3 ∈ H'`
2. `cubicV4 ≤ H'` (i.e. `cubicRx, cubicRy ∈ H'`)
3. `cubicBar4z ∈ H'`
4. `cubicD2p ≤ H'` (i.e. `cubicRz, cubicG110 ∈ H'`)
5. `cubicD3 ≤ H'` (i.e. `cubicS, cubicG1m10 ∈ H'`). -/
theorem cubicOh_dim0_minimal_of_sub {Γ : Subgroup (EucIsom 3)}
    (hA4 : cubicA4 ≤ pointGroup Γ) (hOh : pointGroup Γ ≤ cubicOh)
    (H : Subgroup (pointGroup Γ))
    (hdim : Module.finrank ℝ (pointFixSubspace H) = 0) :
    ∃ (a : pointGroup Γ), a.1 ∈ cubicA4 ∧
      let H' : Subgroup (Orth 3) := (H.map (MulAut.conj a).toMonoidHom).map (pointGroup Γ).subtype
      negOrth 3 ∈ H' ∨
      cubicV4 ≤ H' ∨
      cubicBar4z ∈ H' ∨
      cubicD2p ≤ H' ∨
      cubicD3 ≤ H' := by
  by_cases hneg : ∃ h ∈ H, h.1 = negOrth 3
  · rcases hneg with ⟨h, hh, hval⟩
    refine ⟨1, cubicA4.one_mem, Or.inl ⟨h, ⟨h, hh, by simp⟩, hval⟩⟩
  by_cases hbar4 : ∃ h ∈ H, ∃ c : OhCode, ohOfCode c = h.1 ∧ ∃ ac ∈ listA4, ohConj ac c = codeBar4z
  · rcases hbar4 with ⟨h, hh, c, hc, ac, hac, hconj⟩
    have ha4 : ohOfCode ac ∈ cubicA4 := ohOfCode_mem_cubicA4_of_mem_listA4 hac
    let a : pointGroup Γ := ⟨ohOfCode ac, hA4 ha4⟩
    refine ⟨a, ha4, Or.inr (Or.inr (Or.inl ⟨a * h * a⁻¹, ⟨h, hh, rfl⟩, ?_⟩))⟩
    change ohOfCode ac * h.1 * (ohOfCode ac)⁻¹ = cubicBar4z
    rw [← hc, ← ohOfCode_conj, hconj, ohOfCode_codeBar4z]
  have hno_bar6 : ∀ h ∈ H, ∀ c : OhCode, ohOfCode c = h.1 → isCodeSO3 c = false →
      ohMul c c = ohOne ∧ c ≠ codeNeg := by
    intro h hh c hc himp
    rcases ohCode_improper_class c himp with rfl | hcube | h4 | hmir
    · exfalso; exact hneg ⟨h, hh, by rw [← hc, ohOfCode_codeNeg]⟩
    · exfalso; refine hneg ⟨h * h * h, H.mul_mem (H.mul_mem hh hh) hh, ?_⟩
      change h.1 * h.1 * h.1 = negOrth 3
      rw [← hc, mul_assoc, ← ohOfCode_mul, ← ohOfCode_mul, hcube, ohOfCode_codeNeg]
    · exfalso; exact hbar4 ⟨h, hh, c, hc, h4⟩
    · exact hmir
  have hex_so3 : ∃ h₁ ∈ H, ∃ c₁ : OhCode, ohOfCode c₁ = h₁.1 ∧ isCodeSO3 c₁ = true ∧ c₁ ≠ ohOne := by
    by_contra hno; push Not at hno
    have hall_imp : ∀ h ∈ H, h ≠ 1 → ∃ c : OhCode, ohOfCode c = h.1 ∧ isCodeSO3 c = false := by
      intro h hh hne
      rcases (mem_cubicOh_iff h.1).mp (hOh h.2) with ⟨c, hc⟩
      have hcne : c ≠ ohOne := fun heq => hne (Subtype.ext (by rw [← hc, heq, ohOfCode_one]; rfl))
      cases hso : isCodeSO3 c
      · exact ⟨c, hc, hso⟩
      · exact absurd (hno h hh c hc hso) hcne
    have hex1 : ∃ h₁ ∈ H, h₁ ≠ 1 := by
      by_contra hall1; push Not at hall1
      have htop : pointFixSubspace H = ⊤ := by
        rw [eq_top_iff]; intro v _ h hh; rw [hall1 h hh]; rfl
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at hdim; omega
    rcases hex1 with ⟨h₁, hh₁, hne₁⟩
    have huniq : ∀ h ∈ H, h = 1 ∨ h = h₁ := by
      intro h hh
      by_cases h1 : h = 1
      · exact Or.inl h1
      · right; by_contra hneh
        have hprod_ne : h * h₁⁻¹ ≠ 1 := fun heq => hneh (eq_of_mul_inv_eq_one heq)
        rcases hall_imp h hh h1 with ⟨c, hc, hcimp⟩
        rcases hall_imp h₁ hh₁ hne₁ with ⟨c₁, hc₁, hc₁imp⟩
        rcases hall_imp (h * h₁⁻¹) (H.mul_mem hh (H.inv_mem hh₁)) hprod_ne with ⟨cp, hcp, hcpimp⟩
        have hcinv_imp : isCodeSO3 (ohInv c₁) = false := by
          have h1' := isCodeSO3_mul c₁ (ohInv c₁)
          have hmul : ohMul c₁ (ohInv c₁) = ohOne := ohOfCode_inj (by rw [ohOfCode_mul, ohOfCode_inv, ohOfCode_one, mul_inv_cancel])
          rw [hmul, hc₁imp] at h1'
          have hone : isCodeSO3 ohOne = true := by decide
          rw [hone] at h1'
          cases hinv : isCodeSO3 (ohInv c₁) <;> simp [hinv] at h1' ⊢
        have hceq : cp = ohMul c (ohInv c₁) := ohOfCode_inj (by
          rw [ohOfCode_mul, ohOfCode_inv, hc, hc₁, hcp]; rfl)
        rw [hceq, isCodeSO3_mul, hcimp, hcinv_imp] at hcpimp; simp at hcpimp
    rcases hall_imp h₁ hh₁ hne₁ with ⟨c₁, hc₁, hc₁imp⟩
    rcases hno_bar6 h₁ hh₁ c₁ hc₁ hc₁imp with ⟨hc₁sq, hc₁ne⟩
    rcases ohCode_mirror_two_fixed c₁ hc₁imp hc₁sq hc₁ne with ⟨v₁, v₂, hv₁, hv₂, hdet⟩
    have hmem : ∀ w : ℤ × ℤ × ℤ, ohAct3 c₁ w = w → int3ToEuc3 w ∈ pointFixSubspace H := by
      intro w hw h hh
      rcases huniq h hh with rfl | rfl
      · rfl
      · rw [← hc₁, ohOfCode_int3ToEuc3, hw]
    have hge2 := finrank_ge_two_of_two_fixed (hmem v₁ hv₁) (hmem v₂ hv₂) hdet
    omega
  rcases hex_so3 with ⟨h₁, hh₁, c₁raw, hc₁raw, hso₁, hne₁⟩
  have hex_std : ∃ (a₁ : pointGroup Γ), a₁.1 ∈ cubicA4 ∧
      ∃ (c₁ : OhCode) (v₁ : ℤ × ℤ × ℤ),
        ((c₁ = codeS ∧ v₁ = (1, 1, 1)) ∨
         (c₁ = codeRx ∧ v₁ = (1, 0, 0)) ∨
         (c₁ = codeG110 ∧ v₁ = (1, 1, 0))) ∧
        ohOfCode c₁ ∈ (H.map (MulAut.conj a₁).toMonoidHom).map (pointGroup Γ).subtype := by
    rcases ohCode_so3_nontriv_class c₁raw hso₁ hne₁ with
      ⟨ac, hac, hS⟩ | ⟨ac, hac, hRx⟩ | ⟨ac, hac, hG⟩
    · have ha4 := ohOfCode_mem_cubicA4_of_mem_listA4 hac
      let a₁ : pointGroup Γ := ⟨ohOfCode ac, hA4 ha4⟩
      refine ⟨a₁, ha4, codeS, (1, 1, 1), Or.inl ⟨rfl, rfl⟩, ?_⟩
      rcases hS with hS | hS
      · refine ⟨a₁ * h₁ * a₁⁻¹, ⟨h₁, hh₁, rfl⟩, ?_⟩
        change ohOfCode ac * h₁.1 * (ohOfCode ac)⁻¹ = ohOfCode codeS
        rw [← hc₁raw, ← ohOfCode_conj, hS]
      · refine ⟨(a₁ * h₁ * a₁⁻¹)⁻¹, (H.map (MulAut.conj a₁).toMonoidHom).inv_mem ⟨h₁, hh₁, rfl⟩, ?_⟩
        change (ohOfCode ac * h₁.1 * (ohOfCode ac)⁻¹)⁻¹ = ohOfCode codeS
        rw [← hc₁raw, ← ohOfCode_conj, hS, ohOfCode_inv, inv_inv]
    · have ha4 := ohOfCode_mem_cubicA4_of_mem_listA4 hac
      let a₁ : pointGroup Γ := ⟨ohOfCode ac, hA4 ha4⟩
      refine ⟨a₁, ha4, codeRx, (1, 0, 0), Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
      rcases hRx with hRx | hRx
      · refine ⟨a₁ * h₁ * a₁⁻¹, ⟨h₁, hh₁, rfl⟩, ?_⟩
        change ohOfCode ac * h₁.1 * (ohOfCode ac)⁻¹ = ohOfCode codeRx
        rw [← hc₁raw, ← ohOfCode_conj, hRx]
      · refine ⟨a₁ * (h₁ * h₁) * a₁⁻¹, ⟨h₁ * h₁, H.mul_mem hh₁ hh₁, rfl⟩, ?_⟩
        change ohOfCode ac * (h₁.1 * h₁.1) * (ohOfCode ac)⁻¹ = ohOfCode codeRx
        rw [← hc₁raw, ← ohOfCode_mul, ← ohOfCode_conj, hRx]
    · have ha4 := ohOfCode_mem_cubicA4_of_mem_listA4 hac
      let a₁ : pointGroup Γ := ⟨ohOfCode ac, hA4 ha4⟩
      refine ⟨a₁, ha4, codeG110, (1, 1, 0), Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
      refine ⟨a₁ * h₁ * a₁⁻¹, ⟨h₁, hh₁, rfl⟩, ?_⟩
      change ohOfCode ac * h₁.1 * (ohOfCode ac)⁻¹ = ohOfCode codeG110
      rw [← hc₁raw, ← ohOfCode_conj, hG]
  rcases hex_std with ⟨a₁, ha₁A4, c₁, v₁, hc₁v₁, hc₁mem⟩
  let H₁ : Subgroup (pointGroup Γ) := H.map (MulAut.conj a₁).toMonoidHom
  let H₁O : Subgroup (Orth 3) := H₁.map (pointGroup Γ).subtype
  have hH₁_bot : pointFixSubspace H₁ = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    rw [(pointFixSubspace_conj a₁ H).2, hdim]
  have hv₁_ne : int3ToEuc3 v₁ ≠ 0 := by
    intro h0
    rcases hc₁v₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    · have := congrArg (fun x : Euc 3 => x 0) h0; norm_num [int3ToEuc3] at this
  have hex₂ : ∃ h₂ ∈ H₁, h₂.1 (int3ToEuc3 v₁) ≠ int3ToEuc3 v₁ := by
    by_contra hall; push Not at hall
    have hmem : int3ToEuc3 v₁ ∈ pointFixSubspace H₁ := fun h hh => hall h hh
    rw [hH₁_bot, Submodule.mem_bot] at hmem
    exact hv₁_ne hmem
  rcases hex₂ with ⟨h₂, hh₂, hh₂_nf⟩
  rcases (mem_cubicOh_iff h₂.1).mp (hOh h₂.2) with ⟨c₂, hc₂⟩
  have hc₂_nf : ohAct3 c₂ v₁ ≠ v₁ := fun heq => hh₂_nf (by rw [← hc₂, ohOfCode_int3ToEuc3, heq])
  have hfinish : ∀ c₂' : OhCode, ohOfCode c₂' ∈ H₁O →
      isCodeSO3 c₂' = true → c₂' ≠ ohOne →
      (ohMul c₂' c₂' = ohOne ∨ ohMul c₂' (ohMul c₂' c₂') = ohOne) →
      ohAct3 c₂' v₁ ≠ v₁ →
      ∃ (a : pointGroup Γ), a.1 ∈ cubicA4 ∧
        let H' : Subgroup (Orth 3) := (H.map (MulAut.conj a).toMonoidHom).map (pointGroup Γ).subtype
        negOrth 3 ∈ H' ∨ cubicV4 ≤ H' ∨ cubicBar4z ∈ H' ∨ cubicD2p ≤ H' ∨ cubicD3 ≤ H' := by
    intro c₂' hc₂'mem hso₂' hne₂' hord₂' hnf₂'
    rcases ohCode_two_rot_minimal_0d c₁ v₁ hc₁v₁ c₂' hso₂' hne₂' hord₂' hnf₂' with ⟨ac₂, hac₂, hcases⟩
    have ha₂A4 : ohOfCode ac₂ ∈ cubicA4 := ohOfCode_mem_cubicA4_of_mem_listA4 hac₂
    let a₂ : pointGroup Γ := ⟨ohOfCode ac₂, hA4 ha₂A4⟩
    let a : pointGroup Γ := a₂ * a₁
    have haA4 : a.1 ∈ cubicA4 := cubicA4.mul_mem ha₂A4 ha₁A4
    let H' : Subgroup (Orth 3) := (H.map (MulAut.conj a).toMonoidHom).map (pointGroup Γ).subtype
    have hconj_in : ∀ x ∈ (ohGenClosure c₁ c₂').map (ohConj ac₂), ohOfCode x ∈ H' := by
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      have hyH₁ : ohOfCode y ∈ H₁O := ohGenClosure_mem_subgroup hc₁mem hc₂'mem y hy
      rcases hyH₁ with ⟨g, ⟨h0, hh0, rfl⟩, hgeq⟩
      refine ⟨a * h0 * a⁻¹, ⟨h0, hh0, rfl⟩, ?_⟩
      have hconj_eq : (a * h0 * a⁻¹).1 = ohOfCode ac₂ * (a₁ * h0 * a₁⁻¹).1 * (ohOfCode ac₂)⁻¹ := by
        show (a₂ * a₁ * h0 * (a₂ * a₁)⁻¹).1 = a₂.1 * (a₁ * h0 * a₁⁻¹).1 * a₂.1⁻¹
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc]
      show (a * h0 * a⁻¹).1 = ohOfCode (ohConj ac₂ y)
      rw [hconj_eq, show (a₁ * h0 * a₁⁻¹).1 = ohOfCode y from hgeq, ohOfCode_conj]
    refine ⟨a, haA4, ?_⟩
    rcases hcases with ⟨hrx, hry⟩ | ⟨hrz, hg⟩ | ⟨hs, hgm⟩
    · right; left; rw [cubicV4, Subgroup.closure_le]
      rintro x (rfl | rfl)
      · rw [← ohOfCode_codeRx]; exact hconj_in _ hrx
      · rw [← ohOfCode_codeRy]; exact hconj_in _ hry
    · right; right; right; left; rw [cubicD2p, Subgroup.closure_le]
      rintro x (rfl | rfl)
      · rw [← ohOfCode_codeRz]; exact hconj_in _ hrz
      · rw [← ohOfCode_codeG110]; exact hconj_in _ hg
    · right; right; right; right; rw [cubicD3, Subgroup.closure_le]
      rintro x (rfl | rfl)
      · rw [← ohOfCode_codeS]; exact hconj_in _ hs
      · rw [← ohOfCode_codeG1m10]; exact hconj_in _ hgm
  cases hso₂ : isCodeSO3 c₂
  · rcases hh₂ with ⟨h₂0, hh₂0, rfl⟩
    have hc₂' : ohOfCode c₂ = a₁.1 * h₂0.1 * a₁.1⁻¹ := hc₂
    have hconj_neg : ∀ g : Orth 3, a₁.1 * g * a₁.1⁻¹ = negOrth 3 → g = negOrth 3 := by
      intro g hg
      have h2 := congrArg (fun z => a₁.1⁻¹ * z * a₁.1) hg
      have hrhs : a₁.1⁻¹ * negOrth 3 * a₁.1 = negOrth 3 := by
        rw [mul_assoc, negOrth_comm_cubic, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [hrhs] at h2
      simpa [mul_assoc] using h2
    have hne_neg : ohOfCode c₂ ≠ negOrth 3 := fun heq =>
      hneg ⟨h₂0, hh₂0, hconj_neg h₂0.1 (hc₂'.symm.trans heq)⟩
    have hc₂_mir : ohMul c₂ c₂ = ohOne ∧ c₂ ≠ codeNeg := by
      rcases ohCode_improper_class c₂ hso₂ with rfl | hcube | h4 | hmir
      · exfalso; exact hne_neg ohOfCode_codeNeg
      · exfalso
        have h1 : (a₁.1 * h₂0.1 * a₁.1⁻¹) * (a₁.1 * h₂0.1 * a₁.1⁻¹) * (a₁.1 * h₂0.1 * a₁.1⁻¹) = negOrth 3 := by
          rw [← hc₂', mul_assoc, ← ohOfCode_mul, ← ohOfCode_mul, hcube, ohOfCode_codeNeg]
        have h2 : a₁.1 * (h₂0 * h₂0 * h₂0).1 * a₁.1⁻¹ = negOrth 3 := by
          simpa only [Subgroup.coe_mul, mul_assoc, inv_mul_cancel_left] using h1
        exact hneg ⟨h₂0 * h₂0 * h₂0, H.mul_mem (H.mul_mem hh₂0 hh₂0) hh₂0, hconj_neg _ h2⟩
      · exfalso
        rcases h4 with ⟨ac', hac', hconj'⟩
        rcases (mem_cubicOh_iff a₁.1).mp (hOh a₁.2) with ⟨ca₁, hca₁⟩
        have hca₁_a4 : isCodeA4 ca₁ = true := (ohOfCode_mem_cubicA4_iff ca₁).mp (by rwa [hca₁])
        rcases (mem_cubicOh_iff h₂0.1).mp (hOh h₂0.2) with ⟨ch₂0, hch₂0⟩
        have hc₂eq : c₂ = ohConj ca₁ ch₂0 := ohOfCode_inj (by
          rw [ohOfCode_conj, hca₁, hch₂0, hc₂'])
        have hmulA4 : ohMul ac' ca₁ ∈ listA4 := by
          rw [mem_listA4_iff, ← ohOfCode_mem_cubicA4_iff, ohOfCode_mul]
          exact cubicA4.mul_mem (ohOfCode_mem_cubicA4_of_mem_listA4 hac')
            ((ohOfCode_mem_cubicA4_iff ca₁).mpr hca₁_a4)
        have hconj_comp : ohConj (ohMul ac' ca₁) ch₂0 = codeBar4z := ohOfCode_inj (by
          rw [ohOfCode_conj, ohOfCode_mul, mul_inv_rev, ← hconj', ohOfCode_conj, hc₂eq, ohOfCode_conj]
          group)
        exact hbar4 ⟨h₂0, hh₂0, ch₂0, hch₂0, ohMul ac' ca₁, hmulA4, hconj_comp⟩
      · exact hmir
    rcases ohCode_mirror_not_fixing_axis c₁ v₁ hc₁v₁ c₂ hso₂ hc₂_mir.1 hc₂_mir.2 hc₂_nf with
      hneg' | ⟨hso', hne', hord', hnf'⟩
    · refine ⟨a₁, ha₁A4, Or.inl ?_⟩
      rw [← ohOfCode_codeNeg, ← hneg', ohOfCode_mul]
      exact H₁O.mul_mem ⟨a₁ * h₂0 * a₁⁻¹, ⟨h₂0, hh₂0, rfl⟩, hc₂'.symm⟩ hc₁mem
    · have hconj_mem : ohOfCode (ohConj c₂ c₁) ∈ H₁O := by
        rw [ohOfCode_conj]
        have hc₂mem : ohOfCode c₂ ∈ H₁O := ⟨a₁ * h₂0 * a₁⁻¹, ⟨h₂0, hh₂0, rfl⟩, hc₂'.symm⟩
        exact H₁O.mul_mem (H₁O.mul_mem hc₂mem hc₁mem) (H₁O.inv_mem hc₂mem)
      exact hfinish (ohConj c₂ c₁) hconj_mem hso' hne' hord' hnf'
  · have hc₂ne : c₂ ≠ ohOne := fun heq => hc₂_nf (by
      rw [heq]; rcases v₁ with ⟨a, b, d⟩; simp [ohAct3, ohOne])
    have hc₂mem : ohOfCode c₂ ∈ H₁O := ⟨h₂, hh₂, hc₂.symm⟩
    have hv₁_cases : v₁ = (1, 1, 1) ∨ v₁ = (1, 0, 0) ∨ v₁ = (1, 1, 0) := by
      rcases hc₁v₁ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
    rcases ohCode_so3_to_ord23 c₂ hso₂ hc₂ne v₁ hv₁_cases hc₂_nf with hord23 | ⟨hso2, hne2, hsq2, hnf2⟩
    · exact hfinish c₂ hc₂mem hso₂ hc₂ne hord23 hc₂_nf
    · have hsqmem : ohOfCode (ohMul c₂ c₂) ∈ H₁O := by
        rw [ohOfCode_mul]; exact H₁O.mul_mem hc₂mem hc₂mem
      exact hfinish (ohMul c₂ c₂) hsqmem hso2 hne2 (Or.inl hsq2) hnf2

end LebedevaOrbifolds.Proofs
