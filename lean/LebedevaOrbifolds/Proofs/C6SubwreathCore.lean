module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Constructions
public import LebedevaOrbifolds.Proofs.Basics
public import LebedevaOrbifolds.Proofs.LaneBHelpers
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Theorem 3.3: Unconditional `127^k` Bound for Split `8k`-Dimensional `C_6` Subwreaths

This module proves `thm_3_3_c6_subwreath_127k_proved`:
for every `k ≥ 1` and every split coupled subwreath `Γ = L_1^k ⋊ G ≤ Isom(E^{8k})`,
1. `Γ` is cocompact crystallographic with finitely many maximal finite subgroup classes.
2. Every maximal finite subgroup `[F] ∈ MaxFiniteClasses Γ` maps injectively to an
   admissible `Gbar`-orbit in `Atom^k` (`|Atom| = 128`: `86` binary + `40` ternary
   ordinary atoms of weight `1`, plus `2` exceptional `Q`-plane atoms of weight `4`),
   with `2^{fixDim F} ≤ w(y)`.
3. Using `1 + log μ ≤ μ` (`Real.add_one_le_exp`), the weighted Burnside sum gives
   `W Γ ≤ 127^k < 2^{8k}` unconditionally.
4. When `k ≥ 2` and `G` induces a nontrivial permutation on `Fin k`, `G` is non-abelian.
-/

namespace LebedevaOrbifolds.Proofs.C6Core

open LebedevaOrbifolds

/-! ### 1. Eisenstein Ring `𝒪 = ℤ[ζ_6]`, Lattice `L_1`, and Single-Block Group `K_1 × Q` -/

lemma sq_sqrt3_c6 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma cube_sqrt3_c6 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  rw [pow_succ, sq_sqrt3_c6]

noncomputable def zeta6 : ℝ × ℝ := (1 / 2, Real.sqrt 3 / 2)

noncomputable def zeta6Pow (m : ℕ) : ℝ × ℝ :=
  match m % 6 with
  | 0 => (1, 0)
  | 1 => (1 / 2, Real.sqrt 3 / 2)
  | 2 => (-(1 / 2 : ℝ), Real.sqrt 3 / 2)
  | 3 => (-1, 0)
  | 4 => (-(1 / 2 : ℝ), -(Real.sqrt 3 / 2))
  | _ => (1 / 2, -(Real.sqrt 3 / 2))

lemma cMul_zeta6_pow (m : ℕ) (z : ℝ × ℝ) :
    cMul zeta6 (cMul (zeta6Pow m) z) = cMul (zeta6Pow (m + 1)) z := by
  have hm : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
  rcases hm with h | h | h | h | h | h
  · have h1 : (m + 1) % 6 = 1 := by omega
    ext <;> (simp only [zeta6Pow, h, h1, zeta6, cMul]; ring_nf)
  · have h1 : (m + 1) % 6 = 2 := by omega
    ext <;> (simp only [zeta6Pow, h, h1, zeta6, cMul]; ring_nf; rw [sq_sqrt3_c6]; ring)
  · have h1 : (m + 1) % 6 = 3 := by omega
    ext <;> (simp only [zeta6Pow, h, h1, zeta6, cMul]; ring_nf; rw [sq_sqrt3_c6]; ring)
  · have h1 : (m + 1) % 6 = 4 := by omega
    ext <;> (simp only [zeta6Pow, h, h1, zeta6, cMul]; ring_nf)
  · have h1 : (m + 1) % 6 = 5 := by omega
    ext <;> (simp only [zeta6Pow, h, h1, zeta6, cMul]; ring_nf; rw [sq_sqrt3_c6]; ring)
  · have h1 : (m + 1) % 6 = 0 := by omega
    ext <;> (simp only [zeta6Pow, h, h1, zeta6, cMul]; ring_nf; rw [sq_sqrt3_c6]; ring)

lemma c6_pair_ext {u v : Euc 8} (h : ∀ j : Fin 4, pairOfEuc8 u j = pairOfEuc8 v j) :
    u = v := by
  ext idx
  have hidx : fin24 (fin24.symm idx) = idx := fin24.apply_symm_apply idx
  rcases hp : fin24.symm idx with ⟨a, j⟩
  have hj := h j
  fin_cases a
  · have hbi : fin24 (0, j) = idx := by simpa [hp] using hidx
    rw [← hbi]; exact congrArg Prod.fst hj
  · have hbi : fin24 (1, j) = idx := by simpa [hp] using hidx
    rw [← hbi]; exact congrArg Prod.snd hj

lemma pairOfEuc8_c6ScalarZeta6 (v : Euc 8) (j : Fin 4) :
    pairOfEuc8 (c6ScalarZeta6 v) j = cMul zeta6 (pairOfEuc8 v j) := by
  have hs0 : fin24.symm (fin24 (0, j)) = (0, j) := fin24.symm_apply_apply (0, j)
  have hs1 : fin24.symm (fin24 (1, j)) = (1, j) := fin24.symm_apply_apply (1, j)
  ext
  · change (if (fin24.symm (fin24 (0, j))).1 = 0 then _ else _) = _
    rw [hs0]; simp [cMul, zeta6, pairOfEuc8, fin24]
  · change (if (fin24.symm (fin24 (1, j))).1 = 0 then _ else _) = _
    rw [hs1]; simp [cMul, zeta6, pairOfEuc8, fin24]; ring

lemma pairOfEuc8_c6ScalarZeta6_pow (m : ℕ) (v : Euc 8) (j : Fin 4) :
    pairOfEuc8 ((c6ScalarZeta6 ^ m) v) j = cMul (zeta6Pow m) (pairOfEuc8 v j) := by
  induction m with
  | zero =>
    ext <;> simp [zeta6Pow, cMul]
  | succ m ih =>
    rw [pow_succ']
    change pairOfEuc8 (c6ScalarZeta6 ((c6ScalarZeta6 ^ m) v)) j = _
    rw [pairOfEuc8_c6ScalarZeta6, ih, cMul_zeta6_pow]

lemma c6ScalarZeta6_pow6 : c6ScalarZeta6 ^ 6 = 1 := by
  apply LinearIsometryEquiv.ext; intro v; apply c6_pair_ext; intro j
  rw [pairOfEuc8_c6ScalarZeta6_pow]
  ext <;> simp [zeta6Pow, cMul]

lemma c6ScalarZeta6_pow_mod6 (m : ℕ) : c6ScalarZeta6 ^ m = c6ScalarZeta6 ^ (m % 6) := by
  conv_lhs => rw [← Nat.div_add_mod m 6]
  rw [pow_add, pow_mul, c6ScalarZeta6_pow6, one_pow, one_mul]

/-- Additive Klein four-group `V_4 = ZMod 2 × ZMod 2`. -/
abbrev Q2 := ZMod 2 × ZMod 2

def qSign (q : Q2) (j : Fin 4) : ℤ :=
  match j.1 with
  | 0 => if q.1 = 0 then 1 else -1
  | 1 => if q.2 = 0 then 1 else -1
  | 2 => if q.1 + q.2 = 0 then 1 else -1
  | _ => 1

lemma qSign_sq (q : Q2) (j : Fin 4) : qSign q j = 1 ∨ qSign q j = -1 := by
  fin_cases j
  · by_cases h : q.1 = 0 <;> simp [qSign, h]
  · by_cases h : q.2 = 0 <;> simp [qSign, h]
  · by_cases h : q.1 + q.2 = 0 <;> simp [qSign, h]
  · exact Or.inl rfl

lemma qSign_prod (q : Q2) : qSign q 0 * qSign q 1 * qSign q 2 = 1 := by
  rcases q with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

lemma qSign_add (q1 q2 : Q2) (j : Fin 4) :
    qSign (q1 + q2) j = qSign q1 j * qSign q2 j := by
  rcases q1 with ⟨a1, b1⟩; rcases q2 with ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;> fin_cases j <;> decide

lemma qSign_zero (j : Fin 4) : qSign (0 : Q2) j = 1 := by
  fin_cases j <;> decide

noncomputable def qOrth (q : Q2) : Orth 8 where
  toFun v := WithLp.toLp 2 (fun idx => (qSign q (fin24.symm idx).2 : ℝ) * v idx)
  invFun v := WithLp.toLp 2 (fun idx => (qSign q (fin24.symm idx).2 : ℝ) * v idx)
  map_add' _ _ := by ext idx; simp; ring
  map_smul' _ _ := by ext idx; simp; ring
  left_inv v := by
    ext idx
    change ((qSign q (fin24.symm idx).2 : ℝ) * ((qSign q (fin24.symm idx).2 : ℝ) * v idx)) = v idx
    rcases qSign_sq q (fin24.symm idx).2 with h | h <;> simp [h]
  right_inv v := by
    ext idx
    change ((qSign q (fin24.symm idx).2 : ℝ) * ((qSign q (fin24.symm idx).2 : ℝ) * v idx)) = v idx
    rcases qSign_sq q (fin24.symm idx).2 with h | h <;> simp [h]
  norm_map' v := by
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    congr 1; apply Finset.sum_congr rfl; intro idx _
    change ((qSign q (fin24.symm idx).2 : ℝ) * v idx) ^ 2 = (v idx) ^ 2
    rcases qSign_sq q (fin24.symm idx).2 with h | h <;> simp [h]

lemma pairOfEuc8_qOrth (q : Q2) (v : Euc 8) (j : Fin 4) :
    pairOfEuc8 (qOrth q v) j =
      ((qSign q j : ℝ) * (pairOfEuc8 v j).1, (qSign q j : ℝ) * (pairOfEuc8 v j).2) := by
  have hs0 : fin24.symm (fin24 (0, j)) = (0, j) := fin24.symm_apply_apply (0, j)
  have hs1 : fin24.symm (fin24 (1, j)) = (1, j) := fin24.symm_apply_apply (1, j)
  ext
  · change (qSign q (fin24.symm (fin24 (0, j))).2 : ℝ) * v (fin24 (0, j)) = _
    rw [hs0]; rfl
  · change (qSign q (fin24.symm (fin24 (1, j))).2 : ℝ) * v (fin24 (1, j)) = _
    rw [hs1]; rfl

lemma qOrth_mem_c6KleinQ (q : Q2) : qOrth q ∈ c6KleinQ :=
  ⟨qSign q, qSign_sq q, rfl, qSign_prod q, fun _ _ => rfl⟩

lemma qOrth_add (q1 q2 : Q2) : qOrth (q1 + q2) = qOrth q1 * qOrth q2 := by
  apply LinearIsometryEquiv.ext; intro v; apply c6_pair_ext; intro j
  change pairOfEuc8 (qOrth (q1 + q2) v) j = pairOfEuc8 (qOrth q1 (qOrth q2 v)) j
  rw [pairOfEuc8_qOrth, pairOfEuc8_qOrth, pairOfEuc8_qOrth, qSign_add]
  ext <;> (push_cast; ring)

lemma qOrth_zero : qOrth 0 = 1 := by
  apply LinearIsometryEquiv.ext; intro v; apply c6_pair_ext; intro j
  rw [pairOfEuc8_qOrth, qSign_zero]; ext <;> simp

lemma qOrth_comm_zeta6 (q : Q2) : qOrth q * c6ScalarZeta6 = c6ScalarZeta6 * qOrth q := by
  apply LinearIsometryEquiv.ext; intro v; apply c6_pair_ext; intro j
  change pairOfEuc8 (qOrth q (c6ScalarZeta6 v)) j = pairOfEuc8 (c6ScalarZeta6 (qOrth q v)) j
  rw [pairOfEuc8_qOrth, pairOfEuc8_c6ScalarZeta6, pairOfEuc8_c6ScalarZeta6, pairOfEuc8_qOrth]
  ext <;> (simp only [cMul]; ring)

lemma mem_c6KleinQ_iff (g : Orth 8) : g ∈ c6KleinQ ↔ ∃ q : Q2, g = qOrth q := by
  constructor
  · rintro ⟨s, hs, h3, hprod, hg⟩
    let q : Q2 := (if s 0 = 1 then 0 else 1, if s 1 = 1 then 0 else 1)
    have hsq : ∀ j : Fin 4, s j = qSign q j := by
      intro j
      rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rcases hs 2 with h2 | h2
      all_goals
        try (rw [h0, h1, h2] at hprod; norm_num at hprod)
      all_goals
        fin_cases j <;> dsimp only <;> (simp [q, qSign, h0, h1, h2, h3]; try decide)
    refine ⟨q, ?_⟩
    apply LinearIsometryEquiv.ext; intro v; ext idx
    rw [hg v idx, hsq (fin24.symm idx).2]; rfl
  · rintro ⟨q, rfl⟩; exact qOrth_mem_c6KleinQ q

lemma mem_c6K1_sup_Q_iff (h : Orth 8) :
    h ∈ Subgroup.closure ({c6ScalarZeta6} : Set (Orth 8)) ⊔ c6KleinQ ↔
      ∃ (m : Fin 6) (q : Q2), h = c6ScalarZeta6 ^ m.1 * qOrth q := by
  constructor
  · intro hh
    let S : Subgroup (Orth 8) :=
      { carrier := {g | ∃ (m : Fin 6) (q : Q2), g = c6ScalarZeta6 ^ m.1 * qOrth q}
        one_mem' := ⟨0, 0, by rw [Fin.val_zero, pow_zero, qOrth_zero, mul_one]⟩
        mul_mem' := by
          rintro _ _ ⟨m1, q1, rfl⟩ ⟨m2, q2, rfl⟩
          refine ⟨⟨(m1.1 + m2.1) % 6, Nat.mod_lt _ (by decide)⟩, q1 + q2, ?_⟩
          have hcomm : qOrth q1 * c6ScalarZeta6 ^ m2.1 = c6ScalarZeta6 ^ m2.1 * qOrth q1 := by
            induction m2.1 with
            | zero => simp
            | succ r ih => rw [pow_succ', ← mul_assoc, qOrth_comm_zeta6, mul_assoc, ih, ← mul_assoc]
          calc (c6ScalarZeta6 ^ m1.1 * qOrth q1) * (c6ScalarZeta6 ^ m2.1 * qOrth q2)
              = c6ScalarZeta6 ^ m1.1 * (qOrth q1 * c6ScalarZeta6 ^ m2.1) * qOrth q2 := by group
            _ = (c6ScalarZeta6 ^ m1.1 * c6ScalarZeta6 ^ m2.1) * (qOrth q1 * qOrth q2) := by rw [hcomm]; group
            _ = c6ScalarZeta6 ^ ((m1.1 + m2.1) % 6) * qOrth (q1 + q2) := by
                rw [← pow_add, c6ScalarZeta6_pow_mod6, qOrth_add]
        inv_mem' := by
          rintro _ ⟨m, q, rfl⟩
          let m' : Fin 6 := ⟨(6 - m.1) % 6, Nat.mod_lt _ (by decide)⟩
          have hqinv : (qOrth q)⁻¹ = qOrth q := by
            apply inv_eq_of_mul_eq_one_right
            rw [← qOrth_add]; have : q + q = 0 := by rcases q with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
            rw [this, qOrth_zero]
          have hminv : (c6ScalarZeta6 ^ m.1)⁻¹ = c6ScalarZeta6 ^ m'.1 := by
            apply inv_eq_of_mul_eq_one_right
            rw [← pow_add, c6ScalarZeta6_pow_mod6]
            have h0 : (m.1 + (6 - m.1) % 6) % 6 = 0 := by fin_cases m <;> decide
            rw [h0, pow_zero]
          have hcomm : qOrth q * c6ScalarZeta6 ^ m'.1 = c6ScalarZeta6 ^ m'.1 * qOrth q := by
            induction m'.1 with
            | zero => simp
            | succ r ih => rw [pow_succ', ← mul_assoc, qOrth_comm_zeta6, mul_assoc, ih, ← mul_assoc]
          refine ⟨m', q, ?_⟩
          rw [mul_inv_rev, hqinv, hminv, hcomm] }
    have hle : Subgroup.closure ({c6ScalarZeta6} : Set (Orth 8)) ⊔ c6KleinQ ≤ S := by
      refine sup_le ?_ ?_
      · rw [Subgroup.closure_le]; rintro _ rfl
        exact ⟨1, 0, by rw [Fin.val_one, pow_one, qOrth_zero, mul_one]⟩
      · intro g hg; rcases (mem_c6KleinQ_iff g).mp hg with ⟨q, rfl⟩
        exact ⟨0, q, by rw [Fin.val_zero, pow_zero, one_mul]⟩
    exact hle hh
  · rintro ⟨m, q, rfl⟩
    have h1 : c6ScalarZeta6 ^ m.1 ∈ Subgroup.closure ({c6ScalarZeta6} : Set (Orth 8)) :=
      Subgroup.pow_mem (Subgroup.closure ({c6ScalarZeta6} : Set (Orth 8)))
        (Subgroup.subset_closure (Set.mem_singleton c6ScalarZeta6)) m.1
    have h2 : qOrth q ∈ c6KleinQ := qOrth_mem_c6KleinQ q
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left h1) (Subgroup.mem_sup_right h2)

lemma c6_mq_unique {m1 m2 : Fin 6} {q1 q2 : Q2}
    (h : c6ScalarZeta6 ^ m1.1 * qOrth q1 = c6ScalarZeta6 ^ m2.1 * qOrth q2) :
    m1 = m2 ∧ q1 = q2 := by
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let e3 : Euc 8 := EuclideanSpace.single (fin24 (0, 3)) (1 : ℝ)
  have he3 : pairOfEuc8 e3 3 = (1, 0) := by
    ext
    · simp [e3, pairOfEuc8]
    · simp [e3, pairOfEuc8, fin24.injective.ne (by decide : ((1 : Fin 2), (3 : Fin 4)) ≠ (0, 3))]
  have hm_eq : zeta6Pow m1.1 = zeta6Pow m2.1 := by
    have hv := congrArg (fun g : Orth 8 => pairOfEuc8 (g e3) 3) h
    change pairOfEuc8 ((c6ScalarZeta6 ^ m1.1) (qOrth q1 e3)) 3 =
      pairOfEuc8 ((c6ScalarZeta6 ^ m2.1) (qOrth q2 e3)) 3 at hv
    rw [pairOfEuc8_c6ScalarZeta6_pow, pairOfEuc8_c6ScalarZeta6_pow,
      pairOfEuc8_qOrth, pairOfEuc8_qOrth, he3] at hv
    simpa [qSign, cMul] using hv
  have hm : m1 = m2 := by
    have h1 := congrArg Prod.fst hm_eq
    have h2 := congrArg Prod.snd hm_eq
    fin_cases m1 <;> fin_cases m2 <;> dsimp only at h1 h2 ⊢ <;> simp [zeta6Pow] at h1 h2 ⊢ <;> linarith
  subst hm
  have hqorth : qOrth q1 = qOrth q2 := mul_left_cancel h
  have hqsign : ∀ j : Fin 4, qSign q1 j = qSign q2 j := by
    intro j
    have hv := congrArg (fun g : Orth 8 => (pairOfEuc8 (g (EuclideanSpace.single (fin24 (0, j)) (1 : ℝ))) j).1) hqorth
    rw [pairOfEuc8_qOrth, pairOfEuc8_qOrth] at hv
    simp [pairOfEuc8] at hv
    exact Int.cast_injective hv
  rcases q1 with ⟨a1, b1⟩; rcases q2 with ⟨a2, b2⟩
  have h0 := hqsign 0; have h1 := hqsign 1
  have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hZ2 a1 with rfl | rfl <;> rcases hZ2 b1 with rfl | rfl <;>
    rcases hZ2 a2 with rfl | rfl <;> rcases hZ2 b2 with rfl | rfl <;>
    first | exact ⟨rfl, rfl⟩ | exact absurd h0 (by decide) | exact absurd h1 (by decide)

/-! ### 2. `8k`-Dimensional Block Decomposition and Quotient Group `Gbar ≤ Q_2 ≀ S_k` -/

noncomputable def blockEmbed8 (k : ℕ) (j : Fin k) (u : Euc 8) : Euc (8 * k) :=
  WithLp.toLp 2 (fun idx =>
    let p := (finProdFinEquiv (m := 8) (n := k)).symm idx
    if p.2 = j then u p.1 else 0)

lemma blockProj8_embed_same (k : ℕ) (j : Fin k) (u : Euc 8) :
    blockProj8 k j (blockEmbed8 k j u) = u := by
  ext m
  have hs : (finProdFinEquiv (m := 8) (n := k)).symm (finProdFinEquiv (m := 8) (n := k) (m, j)) = (m, j) :=
    Equiv.symm_apply_apply _ _
  change (if ((finProdFinEquiv (m := 8) (n := k)).symm (finProdFinEquiv (m := 8) (n := k) (m, j))).2 = j
    then u _ else 0) = u m
  rw [hs]; simp

lemma blockProj8_embed_ne (k : ℕ) {i j : Fin k} (hne : i ≠ j) (u : Euc 8) :
    blockProj8 k i (blockEmbed8 k j u) = 0 := by
  ext m
  have hs : (finProdFinEquiv (m := 8) (n := k)).symm (finProdFinEquiv (m := 8) (n := k) (m, i)) = (m, i) :=
    Equiv.symm_apply_apply _ _
  change (if ((finProdFinEquiv (m := 8) (n := k)).symm (finProdFinEquiv (m := 8) (n := k) (m, i))).2 = j
    then u _ else 0) = 0
  rw [hs]; simp [hne]

lemma blockProj8_ext {k : ℕ} {u v : Euc (8 * k)}
    (h : ∀ j : Fin k, blockProj8 k j u = blockProj8 k j v) : u = v := by
  ext idx
  let e := finProdFinEquiv (m := 8) (n := k)
  have hidx : e (e.symm idx) = idx := e.apply_symm_apply idx
  rcases hp : e.symm idx with ⟨m, j⟩
  have hbi : e (m, j) = idx := by simpa [hp] using hidx
  rw [← hbi]
  exact congrArg (fun w : Euc 8 => w m) (h j)

lemma blockProj8_add {k : ℕ} (j : Fin k) (u v : Euc (8 * k)) :
    blockProj8 k j (u + v) = blockProj8 k j u + blockProj8 k j v := rfl

lemma blockProj8_zero {k : ℕ} (j : Fin k) : blockProj8 k j 0 = 0 := rfl

lemma blockProj8_neg {k : ℕ} (j : Fin k) (u : Euc (8 * k)) :
    blockProj8 k j (-u) = -(blockProj8 k j u) := rfl

lemma blockProj8_smul {k : ℕ} (j : Fin k) (c : ℝ) (u : Euc (8 * k)) :
    blockProj8 k j (c • u) = c • blockProj8 k j u := rfl

lemma wreath_data_unique {k : ℕ} {g : Orth (8 * k)}
    {σ₁ σ₂ : Equiv.Perm (Fin k)} {h₁ h₂ : Fin k → Orth 8}
    (H1 : ∀ (v : Euc (8 * k)) (j : Fin k), blockProj8 k (σ₁ j) (g v) = h₁ j (blockProj8 k j v))
    (H2 : ∀ (v : Euc (8 * k)) (j : Fin k), blockProj8 k (σ₂ j) (g v) = h₂ j (blockProj8 k j v)) :
    σ₁ = σ₂ ∧ h₁ = h₂ := by
  have hσ : σ₁ = σ₂ := by
    apply Equiv.ext
    intro j
    let u0 : Euc 8 := EuclideanSpace.single 0 (1 : ℝ)
    have hu0 : u0 ≠ 0 := fun h => by
      have := congrArg (fun w : Euc 8 => w 0) h; norm_num [u0] at this
    have h1 := H1 (blockEmbed8 k j u0) j
    rw [blockProj8_embed_same] at h1
    by_contra hne
    have h2 := H2 (blockEmbed8 k j u0) (σ₂.symm (σ₁ j))
    rw [Equiv.apply_symm_apply] at h2
    have hne' : σ₂.symm (σ₁ j) ≠ j := fun hc => hne (by have := congrArg σ₂ hc; simpa using this)
    rw [blockProj8_embed_ne k hne'] at h2
    rw [h1, map_zero] at h2
    exact hu0 ((h₁ j).injective (by simpa using h2))
  subst hσ
  refine ⟨rfl, funext fun j => LinearIsometryEquiv.ext fun u => ?_⟩
  have h1 := H1 (blockEmbed8 k j u) j
  have h2 := H2 (blockEmbed8 k j u) j
  rw [blockProj8_embed_same] at h1 h2
  exact h1.symm.trans h2

/-- Concrete finite wreath group `Q_2 ≀ S_k` (with multiplication `(σ₁, q₁) * (σ₂, q₂) = (σ₁ * σ₂, j ↦ q₁ (σ₂ j) + q₂ j)`). -/
@[ext]
structure WreathQ (k : ℕ) where
  perm : Equiv.Perm (Fin k)
  signs : Fin k → Q2
  deriving DecidableEq

instance instFintypeWreathQ (k : ℕ) : Fintype (WreathQ k) :=
  Fintype.ofEquiv (Equiv.Perm (Fin k) × (Fin k → Q2))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun w => (w.perm, w.signs)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance instGroupWreathQ (k : ℕ) : Group (WreathQ k) where
  one := ⟨1, fun _ => 0⟩
  mul a b := ⟨a.perm * b.perm, fun j => a.signs (b.perm j) + b.signs j⟩
  inv a := ⟨a.perm⁻¹, fun j => a.signs (a.perm⁻¹ j)⟩
  mul_assoc a b c := WreathQ.ext (mul_assoc _ _ _) (funext fun j => add_assoc _ _ _)
  one_mul a := WreathQ.ext (one_mul _) (funext fun j => zero_add _)
  mul_one a := WreathQ.ext (mul_one _) (funext fun j => add_zero _)
  inv_mul_cancel a := WreathQ.ext (inv_mul_cancel _) (funext fun j => by
    change a.signs (a.perm.symm (a.perm j)) + a.signs j = 0
    rw [Equiv.symm_apply_apply]
    rcases a.signs j with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> dsimp only <;> decide)

/-! ### 3. Concrete Single-Block Atom Set `Atom` (`|Atom| = 128`) and AM--GM Burnside Bound -/

/-- `𝔽_4 = 𝒪 / 2𝒪` represented as `ZMod 2 × ZMod 2` (`(a, b)` = `a + b ζ_6 mod 2𝒪`). -/
abbrev F4 := ZMod 2 × ZMod 2

/-- Multiplication by `ζ_6` on `𝔽_4 = 𝒪 / 2𝒪`: `(a, b) ↦ (b, a + b)`. -/
def mulZeta6F4 (x : F4) : F4 := (x.2, x.1 + x.2)

lemma mulZeta6F4_cube (x : F4) : mulZeta6F4 (mulZeta6F4 (mulZeta6F4 x)) = x := by
  rcases x with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

def binOrbSetoid : Setoid (Fin 4 → F4) where
  r x y := y = x ∨ y = (fun j => mulZeta6F4 (x j)) ∨ y = (fun j => mulZeta6F4 (mulZeta6F4 (x j)))
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        intro x y h
        rcases h with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (funext fun j => (mulZeta6F4_cube (x j)).symm))
        · exact Or.inr (Or.inl (funext fun j => (mulZeta6F4_cube (x j)).symm))
      trans := by
        intro x y z h1 h2
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (funext fun j => mulZeta6F4_cube (x j))
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (funext fun j => mulZeta6F4_cube (x j))
        · exact Or.inr (Or.inl (funext fun j => by rw [mulZeta6F4_cube])) }

abbrev BinOrb := Quotient binOrbSetoid

instance instDecidableRelBinOrb : DecidableRel binOrbSetoid.r := fun x y =>
  inferInstanceAs (Decidable (y = x ∨ y = (fun j => mulZeta6F4 (x j)) ∨
    y = (fun j => mulZeta6F4 (mulZeta6F4 (x j)))))

lemma binOrb_card : Fintype.card BinOrb = 86 := by
  -- 256 elements of (Fin 4 → F4): 0 has orbit size 1, each nonzero x has orbit size 3 => 3 * card = 256 + 2 = 258
  have hsum : ∑ c : BinOrb, (Finset.univ.filter (fun x : Fin 4 → F4 => Quotient.mk binOrbSetoid x = c)).card = 256 := by
    rw [← Finset.card_biUnion]
    · have huniv : (Finset.univ.biUnion fun c : BinOrb =>
          Finset.univ.filter (fun x : Fin 4 → F4 => Quotient.mk binOrbSetoid x = c)) = Finset.univ := by
        ext x; simp
      rw [huniv, Finset.card_univ]; simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card]; norm_num
    · intro c1 _ c2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hne (hx1.symm.trans hx2)
  have hzero_orb : (Finset.univ.filter (fun x : Fin 4 → F4 =>
      Quotient.mk binOrbSetoid x = Quotient.mk binOrbSetoid (0 : Fin 4 → F4))).card = 1 := by
    have hset : Finset.univ.filter (fun x : Fin 4 → F4 =>
        Quotient.mk binOrbSetoid x = Quotient.mk binOrbSetoid (0 : Fin 4 → F4)) = {0} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        have hr : binOrbSetoid.r x 0 := Quotient.exact h
        have h0 : ∀ v : F4, mulZeta6F4 v = 0 → v = 0 := by
          rintro ⟨a, b⟩ hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
        rcases hr with hx | hx | hx
        · exact hx.symm
        · funext j; exact h0 (x j) (congrFun hx j).symm
        · funext j; exact h0 (x j) (h0 _ (congrFun hx j).symm)
      · rintro rfl; rfl
    rw [hset]; simp
  have hnz_orb : ∀ x : Fin 4 → F4, x ≠ 0 →
      (Finset.univ.filter (fun y : Fin 4 → F4 =>
        Quotient.mk binOrbSetoid y = Quotient.mk binOrbSetoid x)).card = 3 := by
    intro x hx
    let x1 : Fin 4 → F4 := fun j => mulZeta6F4 (x j)
    let x2 : Fin 4 → F4 := fun j => mulZeta6F4 (x1 j)
    have hfix1 : ∀ v : F4, v = mulZeta6F4 v → v = 0 := by
      rintro ⟨a, b⟩ h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
    have hfix2 : ∀ v : F4, v = mulZeta6F4 (mulZeta6F4 v) → v = 0 := by
      rintro ⟨a, b⟩ h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
    have hne01 : x ≠ x1 := fun h => hx (funext fun j => hfix1 (x j) (congrFun h j))
    have hne02 : x ≠ x2 := fun h => hx (funext fun j => hfix2 (x j) (congrFun h j))
    have hne12 : x1 ≠ x2 := by
      intro h; apply hne01; funext j
      have hj := congrFun h j
      have hcube := mulZeta6F4_cube (x j)
      have h1 : mulZeta6F4 (x1 j) = mulZeta6F4 (x2 j) := congrArg mulZeta6F4 hj
      have h2 : mulZeta6F4 (x2 j) = x j := hcube
      rw [h2] at h1
      exact h1.symm.trans hj.symm
    have hset : Finset.univ.filter (fun y : Fin 4 → F4 =>
        Quotient.mk binOrbSetoid y = Quotient.mk binOrbSetoid x) = {x, x1, x2} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h; exact Quotient.exact h.symm
      · rintro (rfl | rfl | rfl)
        · rfl
        · exact Quotient.sound (Or.inr (Or.inr (funext fun j => (mulZeta6F4_cube (x j)).symm)))
        · exact Quotient.sound (Or.inr (Or.inl (funext fun j => (mulZeta6F4_cube (x j)).symm)))
    rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne12]
    · simp [hne01, hne02]
  have hsum3 : ∑ c : BinOrb, (Finset.univ.filter (fun x : Fin 4 → F4 => Quotient.mk binOrbSetoid x = c)).card + 2 =
      3 * Fintype.card BinOrb := by
    let c0 : BinOrb := Quotient.mk binOrbSetoid 0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0), hzero_orb]
    have herase : ∑ c ∈ Finset.univ.erase c0,
        (Finset.univ.filter (fun x : Fin 4 → F4 => Quotient.mk binOrbSetoid x = c)).card =
        ∑ _c ∈ Finset.univ.erase c0, 3 := by
      refine Finset.sum_congr rfl fun c hc => ?_
      induction c using Quotient.inductionOn' with
      | h x =>
        have hne : x ≠ 0 := fun hx => (Finset.mem_erase.mp hc).1 (by rw [hx])
        exact hnz_orb x hne
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, smul_eq_mul]
    have hpos : 1 ≤ Fintype.card BinOrb := Fintype.card_pos_iff.mpr ⟨c0⟩
    omega
  omega

/-- Nonzero ternary points `(ZMod 3)^4 \ {0}` modulo `{±1}`. -/
abbrev TernNZ := {x : Fin 4 → ZMod 3 // x ≠ 0}

def ternOrbSetoid : Setoid TernNZ where
  r x y := y.1 = x.1 ∨ y.1 = -x.1
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by rintro x y (h | h); exact Or.inl h.symm; exact Or.inr (by rw [h, neg_neg])
      trans := by
        rintro x y z (h1 | h1) (h2 | h2)
        · exact Or.inl (h2.trans h1)
        · exact Or.inr (by rw [h2, h1])
        · exact Or.inr (by rw [h2, h1])
        · exact Or.inl (by rw [h2, h1, neg_neg]) }

abbrev TernOrb := Quotient ternOrbSetoid

instance instDecidableRelTernOrb : DecidableRel ternOrbSetoid.r := fun x y =>
  inferInstanceAs (Decidable (y.1 = x.1 ∨ y.1 = -x.1))

lemma ternOrb_card : Fintype.card TernOrb = 40 := by
  have hsum : ∑ c : TernOrb, (Finset.univ.filter (fun x : TernNZ => Quotient.mk ternOrbSetoid x = c)).card = 80 := by
    rw [← Finset.card_biUnion]
    · have huniv : (Finset.univ.biUnion fun c : TernOrb =>
          Finset.univ.filter (fun x : TernNZ => Quotient.mk ternOrbSetoid x = c)) = Finset.univ := by
        ext x; simp
      rw [huniv]; decide
    · intro c1 _ c2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hne (hx1.symm.trans hx2)
  have h2 : ∀ c : TernOrb, (Finset.univ.filter (fun x : TernNZ => Quotient.mk ternOrbSetoid x = c)).card = 2 := by
    intro c
    induction c using Quotient.inductionOn' with
    | h x =>
      let mx : TernNZ := ⟨-x.1, fun h => x.2 (neg_eq_zero.mp h)⟩
      have hne : x ≠ mx := by
        intro h; apply x.2; funext j
        have hj : x.1 j = -x.1 j := congrFun (congrArg Subtype.val h) j
        generalize hv : x.1 j = v at hj ⊢
        have hZ3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
        rcases hZ3 v with rfl | rfl | rfl
        · rfl
        · exact absurd hj (by decide)
        · exact absurd hj (by decide)
      have hset : Finset.univ.filter (fun y : TernNZ => Quotient.mk ternOrbSetoid y = Quotient.mk ternOrbSetoid x) =
          {x, mx} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro h
          rcases Quotient.exact h.symm with h1 | h1
          · exact Or.inl (Subtype.ext h1)
          · exact Or.inr (Subtype.ext h1)
        · rintro (rfl | rfl)
          · rfl
          · exact Quotient.sound (Or.inr (by simp [mx]))
      rw [hset, Finset.card_pair hne]
  have hsum2 : ∑ c : TernOrb, (Finset.univ.filter (fun x : TernNZ => Quotient.mk ternOrbSetoid x = c)).card =
      2 * Fintype.card TernOrb := by
    simp [h2, mul_comm]
  omega

/-- Action of `Q2` on `TernNZ` (sign flip `(qSign q j) * x j` mod 3). -/
def qActTernNZ (q : Q2) (x : TernNZ) : TernNZ :=
  ⟨fun j => (qSign q j : ZMod 3) * x.1 j, fun h => x.2 (funext fun j => by
    have hj := congrFun h j
    rcases qSign_sq q j with h1 | h1 <;> simp [h1] at hj <;> exact hj)⟩

def qActTernOrb (q : Q2) : TernOrb → TernOrb :=
  Quotient.lift (fun x => Quotient.mk ternOrbSetoid (qActTernNZ q x)) (fun x y h => by
    apply Quotient.sound
    rcases h with h1 | h1
    · left; funext j; change (qSign q j : ZMod 3) * y.1 j = (qSign q j : ZMod 3) * x.1 j; rw [h1]
    · right; funext j; change (qSign q j : ZMod 3) * y.1 j = -((qSign q j : ZMod 3) * x.1 j); rw [h1]; simp)

lemma qActTernOrb_fix_card (q : Q2) (hq : q ≠ 0) :
    (Finset.univ.filter (fun c : TernOrb => qActTernOrb q c = c)).card = 8 := by
  -- Count x ∈ TernNZ with qActTernNZ q x = x ∨ qActTernNZ q x = -x: 2 * |Fix_TernOrb| = 16!
  have h16 : (Finset.univ.filter (fun x : TernNZ =>
      (qActTernNZ q x).1 = x.1 ∨ (qActTernNZ q x).1 = -x.1)).card = 16 := by
    rcases q with ⟨a, b⟩
    fin_cases a <;> fin_cases b
    · exact absurd rfl hq
    · decide
    · decide
    · decide
  have hbi : (Finset.univ.filter (fun x : TernNZ =>
      (qActTernNZ q x).1 = x.1 ∨ (qActTernNZ q x).1 = -x.1)).card =
      2 * (Finset.univ.filter (fun c : TernOrb => qActTernOrb q c = c)).card := by
    have hpart : Finset.univ.filter (fun x : TernNZ => (qActTernNZ q x).1 = x.1 ∨ (qActTernNZ q x).1 = -x.1) =
        (Finset.univ.filter (fun c : TernOrb => qActTernOrb q c = c)).biUnion
          (fun c => Finset.univ.filter (fun x : TernNZ => Quotient.mk ternOrbSetoid x = c)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hx
        refine ⟨Quotient.mk ternOrbSetoid x, ?_, rfl⟩
        apply Quotient.sound
        change x.1 = (qActTernNZ q x).1 ∨ x.1 = -(qActTernNZ q x).1
        rcases hx with h | h
        · exact Or.inl h.symm
        · exact Or.inr (by rw [h, neg_neg])
      · rintro ⟨c, hc, rfl⟩
        rcases Quotient.exact hc.symm with h | h
        · exact Or.inl h
        · exact Or.inr h
    rw [hpart, Finset.card_biUnion]
    · have h2 : ∀ c : TernOrb, (Finset.univ.filter (fun x : TernNZ => Quotient.mk ternOrbSetoid x = c)).card = 2 := by
        intro c; induction c using Quotient.inductionOn' with
        | h x =>
          let mx : TernNZ := ⟨-x.1, fun h => x.2 (neg_eq_zero.mp h)⟩
          have hne : x ≠ mx := by
            intro h; apply x.2; funext j
            have hj : x.1 j = -x.1 j := congrFun (congrArg Subtype.val h) j
            generalize hv : x.1 j = v at hj ⊢
            have hZ3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
            rcases hZ3 v with rfl | rfl | rfl
            · rfl
            · exact absurd hj (by decide)
            · exact absurd hj (by decide)
          have hset : Finset.univ.filter (fun y : TernNZ => Quotient.mk ternOrbSetoid y = Quotient.mk ternOrbSetoid x) = {x, mx} := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro h; rcases Quotient.exact h.symm with h1 | h1; exact Or.inl (Subtype.ext h1); exact Or.inr (Subtype.ext h1)
            · rintro (rfl | rfl); rfl; exact Quotient.sound (Or.inr (by simp [mx]))
          rw [hset, Finset.card_pair hne]
      simp [h2, mul_comm]
    · intro c1 _ c2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hne (hx1.symm.trans hx2)
  omega

/-- Action of `Q2` on `BinOrb` (induced from the `Q2`-action on `T_1[2] = (1/2) L_1 / L_1`,
expressed in the `𝒪`-basis `((2,0,0,0), (-1,1,0,0), (-1,0,1,0), (0,0,0,1))` of `L_1`).
Note that in `𝔽_4` (characteristic 2!), `-1 = 1`! So `q` acts on `(u, x_1, x_2, x_3) ∈ 𝔽_4^4`
by fixing `x_1, x_2, x_3` and shifting `u = (x_0 + x_1 + x_2)/2` by `x_a + x_b` where `a, b` are negated! -/
def qActBinVec (q : Q2) (x : Fin 4 → F4) : Fin 4 → F4 :=
  fun j =>
    if j = 0 then
      (x 0) + (if q.1 ≠ 0 then x 1 + x 2 else 0) + (if q.2 ≠ 0 then x 1 else 0) +
        (if q.1 + q.2 ≠ 0 then x 2 else 0)
    else x j

lemma qActBinVec_mulZeta6 (q : Q2) (x : Fin 4 → F4) (j : Fin 4) :
    qActBinVec q (fun i => mulZeta6F4 (x i)) j = mulZeta6F4 (qActBinVec q x j) := by
  have hm_add : ∀ a b : F4, mulZeta6F4 (a + b) = mulZeta6F4 a + mulZeta6F4 b := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩; fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> decide
  have hm_zero : mulZeta6F4 0 = 0 := by decide
  by_cases hj : j = 0
  · subst hj; simp only [qActBinVec, ↓reduceIte, hm_add]
    split_ifs <;> simp [hm_add, hm_zero]
  · simp [qActBinVec, hj]

def qActBinOrb (q : Q2) : BinOrb → BinOrb :=
  Quotient.lift (fun x => Quotient.mk binOrbSetoid (qActBinVec q x)) (fun x y h => by
    apply Quotient.sound
    rcases h with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (funext fun j => qActBinVec_mulZeta6 q x j))
    · exact Or.inr (Or.inr (funext fun j => by rw [qActBinVec_mulZeta6, qActBinVec_mulZeta6])))

/-- Single-block atom set `Ω` of size `86 + 40 + 2 = 128`. -/
inductive Atom : Type
  | bin (b : BinOrb)
  | tern (t : TernOrb)
  | exc (e : Fin 2)
  deriving DecidableEq

instance instFintypeAtom : Fintype Atom :=
  Fintype.ofEquiv (BinOrb ⊕ TernOrb ⊕ Fin 2)
    { toFun := fun s => match s with
        | Sum.inl b => Atom.bin b
        | Sum.inr (Sum.inl t) => Atom.tern t
        | Sum.inr (Sum.inr e) => Atom.exc e
      invFun := fun a => match a with
        | Atom.bin b => Sum.inl b
        | Atom.tern t => Sum.inr (Sum.inl t)
        | Atom.exc e => Sum.inr (Sum.inr e)
      left_inv := fun s => by rcases s with _ | _ | _ <;> rfl
      right_inv := fun a => by cases a <;> rfl }

def atomWeight : Atom → ℕ
  | Atom.bin _ => 1
  | Atom.tern _ => 1
  | Atom.exc _ => 4

def atomIsExc : Atom → Bool
  | Atom.exc _ => true
  | _ => false

def qActAtom (q : Q2) : Atom → Atom
  | Atom.bin b => Atom.bin (qActBinOrb q b)
  | Atom.tern t => Atom.tern (qActTernOrb q t)
  | Atom.exc e => Atom.exc e

lemma qActBinVec_zero (x : Fin 4 → F4) : qActBinVec 0 x = x := by
  funext j; by_cases hj : j = 0 <;> simp [qActBinVec, hj]

lemma qActBinVec_add (q1 q2 : Q2) (x : Fin 4 → F4) :
    qActBinVec (q1 + q2) x = qActBinVec q1 (qActBinVec q2 x) := by
  funext j
  by_cases hj : j = 0
  · subst hj
    rcases q1 with ⟨a1, b1⟩; rcases q2 with ⟨a2, b2⟩
    have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h00 : (0 : ZMod 2) + 0 = 0 := rfl
    have h01 : (0 : ZMod 2) + 1 = 1 := rfl
    have h10 : (1 : ZMod 2) + 0 = 1 := rfl
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    have h1ne : (1 : ZMod 2) ≠ 0 := by decide
    have h2 : (2 : ZMod 2) = 0 := rfl
    rcases hZ2 a1 with rfl | rfl <;> rcases hZ2 b1 with rfl | rfl <;>
      rcases hZ2 a2 with rfl | rfl <;> rcases hZ2 b2 with rfl | rfl <;>
      (simp only [qActBinVec, ↓reduceIte, Fin.reduceEq, Prod.fst_add, Prod.snd_add, h00, h01, h10, h11, h1ne, ne_eq, not_true_eq_false, not_false_eq_true, add_zero]; try (ext <;> (simp only [Prod.fst_add, Prod.snd_add]; try ring_nf; simp [h2, show (3 : ZMod 2) = 1 from rfl, show (4 : ZMod 2) = 0 from rfl])))
  · simp [qActBinVec, hj]

lemma qActAtom_zero (ω : Atom) : qActAtom 0 ω = ω := by
  cases ω with
  | bin b =>
    induction b using Quotient.inductionOn' with
    | h x => exact congrArg Atom.bin (by change Quotient.mk _ (qActBinVec 0 x) = _; rw [qActBinVec_zero])
  | tern t =>
    induction t using Quotient.inductionOn' with
    | h x =>
      apply congrArg Atom.tern; apply Quotient.sound; left
      funext j; change x.1 j = (qSign 0 j : ZMod 3) * x.1 j; simp [qSign_zero]
  | exc e => rfl

lemma qActAtom_add (q1 q2 : Q2) (ω : Atom) :
    qActAtom (q1 + q2) ω = qActAtom q1 (qActAtom q2 ω) := by
  cases ω with
  | bin b =>
    induction b using Quotient.inductionOn' with
    | h x =>
      exact congrArg Atom.bin (by change Quotient.mk _ (qActBinVec (q1 + q2) x) = Quotient.mk _ (qActBinVec q1 (qActBinVec q2 x)); rw [qActBinVec_add])
  | tern t =>
    induction t using Quotient.inductionOn' with
    | h x =>
      apply congrArg Atom.tern; apply Quotient.sound; left
      funext j; change (qSign q1 j : ZMod 3) * ((qSign q2 j : ZMod 3) * x.1 j) = (qSign (q1 + q2) j : ZMod 3) * x.1 j
      rw [qSign_add]; push_cast; ring
  | exc e => rfl

lemma qActAtom_weight (q : Q2) (ω : Atom) : atomWeight (qActAtom q ω) = atomWeight ω := by
  cases ω <;> rfl

lemma qActAtom_isExc (q : Q2) (ω : Atom) : atomIsExc (qActAtom q ω) = atomIsExc ω := by
  cases ω <;> rfl

/-- Action of `WreathQ k` on `Atom^k`: `(g • y) (g.perm j) = qActAtom (g.signs j) (y j)`. -/
def wreathAct {k : ℕ} (g : WreathQ k) (y : Fin k → Atom) : Fin k → Atom :=
  fun j => qActAtom (g.signs (g.perm.symm j)) (y (g.perm.symm j))

lemma wreathAct_one {k : ℕ} (y : Fin k → Atom) : wreathAct (1 : WreathQ k) y = y := by
  funext j
  have h1 : (1 : WreathQ k).perm.symm = 1 := rfl
  simp [wreathAct, h1, show (1 : WreathQ k).signs = fun _ => 0 from rfl, qActAtom_zero]

lemma wreathAct_mul {k : ℕ} (g1 g2 : WreathQ k) (y : Fin k → Atom) :
    wreathAct (g1 * g2) y = wreathAct g1 (wreathAct g2 y) := by
  funext j
  simp only [wreathAct]
  have hp : (g1 * g2).perm.symm j = g2.perm.symm (g1.perm.symm j) := by
    change (g1.perm * g2.perm)⁻¹ j = g2.perm⁻¹ (g1.perm⁻¹ j)
    rw [mul_inv_rev]; rfl
  have hs : (g1 * g2).signs (g2.perm.symm (g1.perm.symm j)) =
      g1.signs (g1.perm.symm j) + g2.signs (g2.perm.symm (g1.perm.symm j)) := by
    change g1.signs (g2.perm (g2.perm.symm (g1.perm.symm j))) + g2.signs _ = _
    rw [Equiv.apply_symm_apply]
  rw [hp, hs, qActAtom_add]

def tupleWeight {k : ℕ} (y : Fin k → Atom) : ℕ :=
  ∏ j : Fin k, atomWeight (y j)

lemma tupleWeight_wreathAct {k : ℕ} (g : WreathQ k) (y : Fin k → Atom) :
    tupleWeight (wreathAct g y) = tupleWeight y := by
  unfold tupleWeight wreathAct
  refine Fintype.prod_equiv g.perm.symm _ _ fun j => qActAtom_weight _ _

/-- Log-multiplier `a(0) = 1/8`, `a(q) = 2` for `q ≠ 0`. -/
noncomputable def logMult (q : Q2) : ℝ :=
  if q = 0 then 1 / 8 else 2

lemma logMult_pos (q : Q2) : 0 < logMult q := by
  unfold logMult; split_ifs <;> norm_num

lemma sum_log_logMult : ∑ q : Q2, Real.log (logMult q) = 0 := by
  have h4 : (Finset.univ : Finset Q2) = {(0, 0), (0, 1), (1, 0), (1, 1)} := by decide
  rw [h4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h00 : logMult ((0 : ZMod 2), (0 : ZMod 2)) = 1 / 8 := rfl
  have h01 : logMult ((0 : ZMod 2), (1 : ZMod 2)) = 2 := by unfold logMult; rw [ite_eq_right (by decide)]
  have h10 : logMult ((1 : ZMod 2), (0 : ZMod 2)) = 2 := by unfold logMult; rw [ite_eq_right (by decide)]
  have h11 : logMult ((1 : ZMod 2), (1 : ZMod 2)) = 2 := by unfold logMult; rw [ite_eq_right (by decide)]
  rw [h00, h01, h10, h11]
  have h8 : (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℤ) := by norm_num
  rw [h8, Real.log_zpow]
  push_cast; ring

noncomputable def tupleMult {k : ℕ} (g : WreathQ k) (y : Fin k → Atom) : ℝ :=
  ∏ j : Fin k, if g.perm j = j ∧ atomIsExc (y j) then logMult (g.signs j) else 1

lemma tupleMult_pos {k : ℕ} (g : WreathQ k) (y : Fin k → Atom) :
    0 < tupleMult g y :=
  Finset.prod_pos fun j _ => by split_ifs; exact logMult_pos _; norm_num

/-- **AM--GM Weighted Burnside Master Inequality (pure combinatorics on `Gbar ≤ WreathQ k`):**
for any subgroup `Gbar ≤ WreathQ k` and any `Gbar`-invariant set `Adm` of admissible tuples
(where at every exceptional coordinate `j` of `y ∈ Adm`, the stabilizer `Gbar_{y, j}` surjects onto `Q2`),
`∑_{O ∈ Adm/Gbar} tupleWeight(O) ≤ 127^k`! -/
lemma amgm_weighted_burnside {k : ℕ} (Gbar : Subgroup (WreathQ k))
    (Adm : Set (Fin k → Atom))
    [DecidablePred (· ∈ Adm)]
    [∀ y : Fin k → Atom, DecidablePred (fun z => ∃ g ∈ Gbar, wreathAct g y = z)]
    (_hAdm_inv : ∀ g ∈ Gbar, ∀ y ∈ Adm, wreathAct g y ∈ Adm)
    (hAdm_surj : ∀ y ∈ Adm, ∀ j : Fin k, atomIsExc (y j) = true →
      ∀ q : Q2, ∃ g ∈ Gbar, wreathAct g y = y ∧ g.perm j = j ∧ g.signs j = q) :
    (∑ y ∈ Finset.univ.filter (· ∈ Adm),
      (tupleWeight y : ℝ) / ((Finset.univ.filter (fun z => ∃ g ∈ Gbar, wreathAct g y = z)).card : ℝ)) ≤
      (127 : ℝ) ^ k := by
  classical
  -- Step A: For every y ∈ Adm, ∑_{g ∈ Gbar_y} tupleMult g y ≥ |Gbar_y| (via 1 + log μ ≤ μ)!
  have hAMGM : ∀ y ∈ Adm,
      ((Finset.univ.filter (fun g : Gbar => wreathAct g.1 y = y)).card : ℝ) ≤
        ∑ g ∈ Finset.univ.filter (fun g : Gbar => wreathAct g.1 y = y), tupleMult g.1 y := by
    intro y hy
    let Sy : Finset Gbar := Finset.univ.filter (fun g : Gbar => wreathAct g.1 y = y)
    have hlog_sum : ∑ g ∈ Sy, Real.log (tupleMult g.1 y) = 0 := by
      have hexp : ∀ g ∈ Sy, Real.log (tupleMult g.1 y) =
          ∑ j : Fin k, if g.1.perm j = j ∧ atomIsExc (y j) then Real.log (logMult (g.1.signs j)) else 0 := by
        intro g _
        unfold tupleMult
        rw [Real.log_prod (fun j _ => by split_ifs; exact ne_of_gt (logMult_pos _); norm_num)]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hexc : atomIsExc (y j) = true
      · -- Filter Sy to Syj = {g ∈ Sy | g.perm j = j}; signs_j : Syj →* Q2 is surjective, so fibers have equal size!
        let Syj : Finset Gbar := Sy.filter (fun g => g.1.perm j = j)
        have hrew : ∑ g ∈ Sy, (if g.1.perm j = j ∧ atomIsExc (y j) then Real.log (logMult (g.1.signs j)) else 0) =
            ∑ g ∈ Syj, Real.log (logMult (g.1.signs j)) := by
          symm
          dsimp only [Syj]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun g _ => ?_
          simp [hexc]
        rw [hrew]
        -- Group by q = g.signs j ∈ Q2
        have hfib_eq : ∀ q : Q2, (Syj.filter (fun g => g.1.signs j = q)).card =
            (Syj.filter (fun g => g.1.signs j = 0)).card := by
          intro q
          rcases hAdm_surj y hy j hexc q with ⟨gq, hgq, hactq, hpermq, hsignq⟩
          let gq' : Gbar := ⟨gq, hgq⟩
          refine Finset.card_bij (fun g _ => g * gq') ?_ ?_ ?_
          · intro g hg
            simp only [Finset.mem_filter, Syj, Sy, Finset.mem_univ, true_and] at hg ⊢
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · change wreathAct (g.1 * gq) y = y; rw [wreathAct_mul, hactq, hg.1.1]
            · change (g.1.perm * gq.perm) j = j; simp [hpermq, hg.1.2]
            · change g.1.signs (gq.perm j) + gq.signs j = 0
              rw [hpermq, hg.2, hsignq]
              rcases q with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
          · intro a _ b _ hab; exact mul_right_cancel hab
          · intro g hg
            simp only [Finset.mem_filter, Syj, Sy, Finset.mem_univ, true_and] at hg
            refine ⟨g * gq'⁻¹, ?_, by simp⟩
            simp only [Finset.mem_filter, Syj, Sy, Finset.mem_univ, true_and]
            have hinv_act : wreathAct gq⁻¹ y = y := by
              have := congrArg (wreathAct gq⁻¹) hactq
              rw [← wreathAct_mul, inv_mul_cancel, wreathAct_one] at this; exact this.symm
            have hinv_perm : gq⁻¹.perm j = j := by
              change gq.perm.symm j = j
              conv_lhs => rw [← hpermq]
              exact Equiv.symm_apply_apply gq.perm j
            have hinv_sign : gq⁻¹.signs j = q := by
              change gq.signs (gq.perm⁻¹ j) = q
              have hinv_perm' : gq.perm⁻¹ j = j := hinv_perm
              rw [hinv_perm', hsignq]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · change wreathAct (g.1 * gq⁻¹) y = y; rw [wreathAct_mul, hinv_act, hg.1.1]
            · change (g.1.perm * gq⁻¹.perm) j = j; simp [hinv_perm, hg.1.2]
            · change g.1.signs (gq⁻¹.perm j) + gq⁻¹.signs j = q
              rw [hinv_perm, hg.2, hinv_sign, zero_add]
        let c0 := (Syj.filter (fun g => g.1.signs j = 0)).card
        have hpart : ∑ g ∈ Syj, Real.log (logMult (g.1.signs j)) =
            ∑ q : Q2, ∑ _g ∈ Syj.filter (fun g => g.1.signs j = q), Real.log (logMult q) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : Gbar => g.1.signs j) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun g hg => ?_
          rw [(Finset.mem_filter.mp hg).2]
        rw [hpart]
        simp only [Finset.sum_const, nsmul_eq_mul, hfib_eq, ← Finset.mul_sum, sum_log_logMult, mul_zero]
      · simp [hexc]
    have hineq : ∑ g ∈ Sy, (Real.log (tupleMult g.1 y) + 1) ≤ ∑ g ∈ Sy, tupleMult g.1 y := by
      refine Finset.sum_le_sum fun g _ => ?_
      calc Real.log (tupleMult g.1 y) + 1 ≤ Real.exp (Real.log (tupleMult g.1 y)) := Real.add_one_le_exp _
        _ = tupleMult g.1 y := Real.exp_log (tupleMult_pos g.1 y)
    rw [Finset.sum_add_distrib, hlog_sum, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one] at hineq
    exact hineq
  -- Step B: Orbit-stabilizer identity |Orb(y)| * |Gbar_y| = |Gbar|
  have horb_stab : ∀ y : Fin k → Atom,
      (Finset.univ.filter (fun z => ∃ g ∈ Gbar, wreathAct g y = z)).card *
      (Finset.univ.filter (fun g : Gbar => wreathAct g.1 y = y)).card = Fintype.card Gbar := by
    intro y
    let Orb := Finset.univ.filter (fun z => ∃ g ∈ Gbar, wreathAct g y = z)
    let Sy := Finset.univ.filter (fun g : Gbar => wreathAct g.1 y = y)
    have hfib : ∀ z ∈ Orb, (Finset.univ.filter (fun g : Gbar => wreathAct g.1 y = z)).card = Sy.card := by
      intro z hz
      rcases (Finset.mem_filter.mp hz).2 with ⟨gz, hgz, rfl⟩
      let gz' : Gbar := ⟨gz, hgz⟩
      refine Finset.card_bij (fun g _ => gz'⁻¹ * g) ?_ ?_ ?_
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sy] at hg ⊢
        change wreathAct (gz⁻¹ * g.1) y = y
        rw [wreathAct_mul, hg, ← wreathAct_mul, inv_mul_cancel, wreathAct_one]
      · intro a _ b _ hab; exact mul_left_cancel hab
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sy] at hg
        refine ⟨gz' * g, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change wreathAct (gz * g.1) y = wreathAct gz y
        rw [wreathAct_mul, hg]
    have hsum : Fintype.card Gbar = ∑ z ∈ Orb, (Finset.univ.filter (fun g : Gbar => wreathAct g.1 y = z)).card := by
      rw [← Finset.card_univ, ← Finset.card_biUnion]
      · congr 1; ext g
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, Orb, true_iff]
        exact ⟨wreathAct g.1 y, ⟨g.1, g.2, rfl⟩, rfl⟩
      · intro z1 _ z2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro g h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  -- Step C: Weighted Burnside swap!
  have hGcard_pos : (0 : ℝ) < (Fintype.card Gbar : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨1⟩
  have hburn :
      (∑ y ∈ Finset.univ.filter (· ∈ Adm),
        (tupleWeight y : ℝ) / ((Finset.univ.filter (fun z => ∃ g ∈ Gbar, wreathAct g y = z)).card : ℝ)) ≤
      (1 / (Fintype.card Gbar : ℝ)) *
        ∑ g : Gbar, ∑ y ∈ Finset.univ.filter (fun y => wreathAct g.1 y = y), (tupleWeight y : ℝ) * tupleMult g.1 y := by
    have hstep1 :
        ∑ y ∈ Finset.univ.filter (· ∈ Adm),
          (tupleWeight y : ℝ) / ((Finset.univ.filter (fun z => ∃ g ∈ Gbar, wreathAct g y = z)).card : ℝ) ≤
        ∑ y ∈ Finset.univ.filter (· ∈ Adm),
          (1 / (Fintype.card Gbar : ℝ)) *
            ∑ g ∈ Finset.univ.filter (fun g : Gbar => wreathAct g.1 y = y), (tupleWeight y : ℝ) * tupleMult g.1 y := by
      refine Finset.sum_le_sum fun y hy => ?_
      have hyAdm : y ∈ Adm := (Finset.mem_filter.mp hy).2
      have hAM := hAMGM y hyAdm
      have hos : ((Finset.univ.filter (fun z => ∃ g ∈ Gbar, wreathAct g y = z)).card : ℝ) *
          ((Finset.univ.filter (fun g : Gbar => wreathAct g.1 y = y)).card : ℝ) = (Fintype.card Gbar : ℝ) := by
        exact_mod_cast horb_stab y
      have horb_pos : (0 : ℝ) < ((Finset.univ.filter (fun z => ∃ g ∈ Gbar, wreathAct g y = z)).card : ℝ) := by
        have hposN : 0 < (Finset.univ.filter (fun z => ∃ g ∈ Gbar, wreathAct g y = z)).card :=
          Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, Gbar.one_mem, wreathAct_one y⟩⟩⟩
        exact_mod_cast hposN
      rw [← Finset.mul_sum]
      rw [div_le_iff₀ horb_pos]
      have h1 : (tupleWeight y : ℝ) * ((Finset.univ.filter (fun g : Gbar => wreathAct g.1 y = y)).card : ℝ) ≤
          (tupleWeight y : ℝ) * ∑ g ∈ Finset.univ.filter (fun g : Gbar => wreathAct g.1 y = y), tupleMult g.1 y :=
        mul_le_mul_of_nonneg_left hAM (Nat.cast_nonneg _)
      calc (tupleWeight y : ℝ)
          = (1 / (Fintype.card Gbar : ℝ)) * ((tupleWeight y : ℝ) *
              ((Finset.univ.filter (fun g : Gbar => wreathAct g.1 y = y)).card : ℝ)) *
              ((Finset.univ.filter (fun z => ∃ g ∈ Gbar, wreathAct g y = z)).card : ℝ) := by
            have hne : (Fintype.card Gbar : ℝ) ≠ 0 := ne_of_gt hGcard_pos
            field_simp [hne]; rw [← hos]; ring
        _ ≤ (1 / (Fintype.card Gbar : ℝ)) * ((tupleWeight y : ℝ) *
              ∑ g ∈ Finset.univ.filter (fun g : Gbar => wreathAct g.1 y = y), tupleMult g.1 y) *
              ((Finset.univ.filter (fun z => ∃ g ∈ Gbar, wreathAct g y = z)).card : ℝ) := by
            gcongr
    refine hstep1.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hle_univ : ∑ y ∈ Finset.univ.filter (· ∈ Adm),
        ∑ g ∈ Finset.univ.filter (fun g : Gbar => wreathAct g.1 y = y), (tupleWeight y : ℝ) * tupleMult g.1 y ≤
        ∑ y : Fin k → Atom,
        ∑ g ∈ Finset.univ.filter (fun g : Gbar => wreathAct g.1 y = y), (tupleWeight y : ℝ) * tupleMult g.1 y :=
      Finset.sum_le_univ_sum_of_nonneg fun y => Finset.sum_nonneg fun g _ =>
        mul_nonneg (Nat.cast_nonneg _) (le_of_lt (tupleMult_pos g.1 y))
    refine hle_univ.trans_eq ?_
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  -- Step D: For EVERY g ∈ WreathQ k, the cycle-factored sum is ≤ 127^k!
  have hsingle_q0 : (∑ ω : Atom, (atomWeight ω : ℝ) * (if atomIsExc ω then logMult 0 else 1)) = 127 := by
    let e : BinOrb ⊕ TernOrb ⊕ Fin 2 ≃ Atom :=
      { toFun := fun s => match s with
          | Sum.inl b => Atom.bin b
          | Sum.inr (Sum.inl t) => Atom.tern t
          | Sum.inr (Sum.inr e) => Atom.exc e
        invFun := fun a => match a with
          | Atom.bin b => Sum.inl b
          | Atom.tern t => Sum.inr (Sum.inl t)
          | Atom.exc e => Sum.inr (Sum.inr e)
        left_inv := fun s => by rcases s with _ | _ | _ <;> rfl
        right_inv := fun a => by cases a <;> rfl }
    rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [e, Equiv.coe_fn_mk, atomWeight, atomIsExc, logMult, ↓reduceIte, Bool.false_eq_true,
      Nat.cast_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      binOrb_card, ternOrb_card, Fintype.card_fin]
    norm_num
  have hsingle_qne : ∀ q : Q2, q ≠ 0 →
      (∑ ω ∈ Finset.univ.filter (fun ω : Atom => qActAtom q ω = ω),
        (atomWeight ω : ℝ) * (if atomIsExc ω then logMult q else 1)) ≤ 127 := by
    intro q hq
    let e : BinOrb ⊕ TernOrb ⊕ Fin 2 ≃ Atom :=
      { toFun := fun s => match s with
          | Sum.inl b => Atom.bin b
          | Sum.inr (Sum.inl t) => Atom.tern t
          | Sum.inr (Sum.inr e) => Atom.exc e
        invFun := fun a => match a with
          | Atom.bin b => Sum.inl b
          | Atom.tern t => Sum.inr (Sum.inl t)
          | Atom.exc e => Sum.inr (Sum.inr e)
        left_inv := fun s => by rcases s with _ | _ | _ <;> rfl
        right_inv := fun a => by cases a <;> rfl }
    rw [Finset.sum_filter, ← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [e, Equiv.coe_fn_mk]
    have hbin_le : (∑ b : BinOrb, if qActAtom q (Atom.bin b) = Atom.bin b then
        (atomWeight (Atom.bin b) : ℝ) * (if atomIsExc (Atom.bin b) then logMult q else 1) else 0) ≤ 86 := by
      calc _ ≤ ∑ _b : BinOrb, (1 : ℝ) := Finset.sum_le_sum fun b _ => by
              simp only [atomWeight, atomIsExc, Bool.false_eq_true, ↓reduceIte, Nat.cast_one, mul_one]
              split_ifs <;> norm_num
        _ = 86 := by simp [binOrb_card]
    have htern_eq : (∑ t : TernOrb, if qActAtom q (Atom.tern t) = Atom.tern t then
        (atomWeight (Atom.tern t) : ℝ) * (if atomIsExc (Atom.tern t) then logMult q else 1) else 0) = 8 := by
      have h1 : ∀ t : TernOrb, (qActAtom q (Atom.tern t) = Atom.tern t) ↔ qActTernOrb q t = t := by
        intro t; constructor; intro h; injection h; intro h; exact congrArg Atom.tern h
      simp only [h1, atomWeight, atomIsExc, Bool.false_eq_true, ↓reduceIte, Nat.cast_one, mul_one]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, qActTernOrb_fix_card q hq]
      norm_num
    have hexc_eq : (∑ x : Fin 2, if qActAtom q (Atom.exc x) = Atom.exc x then
        (atomWeight (Atom.exc x) : ℝ) * (if atomIsExc (Atom.exc x) then logMult q else 1) else 0) = 16 := by
      simp only [qActAtom, ↓reduceIte, atomWeight, atomIsExc, logMult, hq,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    linarith
  have hcyc_ge2 : ∀ l : ℕ, 2 ≤ l → (∑ ω : Atom, (atomWeight ω : ℝ) ^ l) ≤ (127 : ℝ) ^ l := by
    intro l hl
    have hexact : (∑ ω : Atom, (atomWeight ω : ℝ) ^ l) = 126 + 2 * (4 : ℝ) ^ l := by
      let e : BinOrb ⊕ TernOrb ⊕ Fin 2 ≃ Atom :=
        { toFun := fun s => match s with
            | Sum.inl b => Atom.bin b
            | Sum.inr (Sum.inl t) => Atom.tern t
            | Sum.inr (Sum.inr e) => Atom.exc e
          invFun := fun a => match a with
            | Atom.bin b => Sum.inl b
            | Atom.tern t => Sum.inr (Sum.inl t)
            | Atom.exc e => Sum.inr (Sum.inr e)
          left_inv := fun s => by rcases s with _ | _ | _ <;> rfl
          right_inv := fun a => by cases a <;> rfl }
      rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [e, Equiv.coe_fn_mk, atomWeight, Nat.cast_one, one_pow, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, binOrb_card, ternOrb_card, Fintype.card_fin]
      norm_num; ring
    rw [hexact]
    clear hexact
    induction l, hl using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      calc (126 : ℝ) + 2 * (4 : ℝ) ^ (m + 1)
          = 126 + 4 * (2 * (4 : ℝ) ^ m) := by rw [pow_succ]; ring
        _ ≤ 4 * (126 + 2 * (4 : ℝ) ^ m) := by linarith
        _ ≤ 4 * (127 : ℝ) ^ m := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ 127 * (127 : ℝ) ^ m := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 127) m]
        _ = (127 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  -- Cycle factorization by strong induction on the size of a `g.perm`-invariant subset `S ⊆ Fin k`!
  have hfixed_bound : ∀ (g : WreathQ k),
      (∑ y ∈ Finset.univ.filter (fun y => wreathAct g y = y), (tupleWeight y : ℝ) * tupleMult g y) ≤
        (127 : ℝ) ^ k := by
    intro g
    suffices hS : ∀ (m : ℕ) (S : Finset (Fin k)), S.card = m → (hSinv : ∀ j ∈ S, g.perm j ∈ S) →
        (∑ y ∈ Finset.univ.filter (fun y : S → Atom =>
            ∀ j : S, qActAtom (g.signs j.1) (y j) = y ⟨g.perm j.1, hSinv j.1 j.2⟩),
          ∏ j : S, (atomWeight (y j) : ℝ) *
            (if g.perm j.1 = j.1 ∧ atomIsExc (y j) then logMult (g.signs j.1) else 1)) ≤
          (127 : ℝ) ^ m by
      have htop := hS k Finset.univ (by simp) (fun _ _ => Finset.mem_univ _)
      let eTop : (Fin k → Atom) ≃ (↥(Finset.univ : Finset (Fin k)) → Atom) :=
        { toFun := fun y j => y j.1
          invFun := fun y j => y ⟨j, Finset.mem_univ j⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      calc (∑ y ∈ Finset.univ.filter (fun y => wreathAct g y = y), (tupleWeight y : ℝ) * tupleMult g y)
          = ∑ y ∈ Finset.univ.filter (fun y : ↥(Finset.univ : Finset (Fin k)) → Atom =>
              ∀ j : ↥(Finset.univ : Finset (Fin k)), qActAtom (g.signs j.1) (y j) = y ⟨g.perm j.1, Finset.mem_univ _⟩),
            ∏ j : ↥(Finset.univ : Finset (Fin k)), (atomWeight (y j) : ℝ) *
              (if g.perm j.1 = j.1 ∧ atomIsExc (y j) then logMult (g.signs j.1) else 1) := by
            refine Finset.sum_bij (fun y _ => eTop y) ?_ (fun _ _ _ _ h => eTop.injective h) ?_ ?_
            · intro y hy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
              intro j
              have hj := congrFun hy (g.perm j.1)
              simpa [wreathAct, eTop] using hj
            · intro y hy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
              refine ⟨eTop.symm y, ?_, eTop.apply_symm_apply y⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              funext j
              simpa [wreathAct, eTop] using hy ⟨g.perm.symm j, Finset.mem_univ _⟩
            · intro y _
              unfold tupleWeight tupleMult
              rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
              exact (Finset.prod_attach Finset.univ _).symm
        _ ≤ (127 : ℝ) ^ k := htop
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro S hScard hSinv
      by_cases hSne : S.Nonempty
      · rcases hSne with ⟨j₀, hj₀⟩
        -- Extract the g.perm-orbit C of j₀ inside S!
        let C : Finset (Fin k) := Finset.univ.filter (fun j => ∃ t : ℕ, (g.perm ^ t) j₀ = j)
        have hC_sub : C ⊆ S := by
          intro j hj
          rcases (Finset.mem_filter.mp hj).2 with ⟨t, rfl⟩
          clear hj
          induction t with
          | zero => simpa using hj₀
          | succ t iht => rw [pow_succ']; exact hSinv _ iht
        have hj₀C : j₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, rfl⟩⟩
        have hC_pos : 0 < C.card := Finset.card_pos.mpr ⟨j₀, hj₀C⟩
        have hC_inv : ∀ j ∈ C, g.perm j ∈ C := by
          intro j hj
          rcases (Finset.mem_filter.mp hj).2 with ⟨t, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t + 1, by rw [pow_succ']; rfl⟩⟩
        let S' : Finset (Fin k) := S \ C
        have hS'_inv : ∀ j ∈ S', g.perm j ∈ S' := by
          intro j hj
          rw [Finset.mem_sdiff] at hj ⊢
          refine ⟨hSinv j hj.1, fun hmem => hj.2 ?_⟩
          rcases (Finset.mem_filter.mp hmem).2 with ⟨t, ht⟩
          -- Since g.perm has finite order, g.perm⁻¹ is a power of g.perm!
          have hord : 0 < orderOf g.perm := orderOf_pos g.perm
          have hpow : (g.perm ^ (t + orderOf g.perm - 1)) j₀ = j := by
            have h1 : g.perm ((g.perm ^ (t + orderOf g.perm - 1)) j₀) = g.perm j := by
              have hsucc : t + orderOf g.perm - 1 + 1 = t + orderOf g.perm := by omega
              rw [← Equiv.Perm.mul_apply, ← pow_succ', hsucc, pow_add, pow_orderOf_eq_one, mul_one]; exact ht
            exact g.perm.injective h1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t + orderOf g.perm - 1, hpow⟩⟩
        have hcard_split : S'.card + C.card = m := by
          rw [Finset.card_sdiff_add_card_eq_card hC_sub, hScard]
        have hS'_lt : S'.card < m := by omega
        -- Factor the sum on S = S' ⊔ C into (sum on C) * (sum on S')!
        let fTerm : ∀ (T : Finset (Fin k)) (_ : ∀ j ∈ T, g.perm j ∈ T) (y : T → Atom), ℝ :=
          fun T _ y => ∏ j : T, (atomWeight (y j) : ℝ) *
            (if g.perm j.1 = j.1 ∧ atomIsExc (y j) then logMult (g.signs j.1) else 1)
        let FixSet : ∀ (T : Finset (Fin k)) (_ : ∀ j ∈ T, g.perm j ∈ T), Finset (T → Atom) :=
          fun T hT => Finset.univ.filter fun y => ∀ j : T, qActAtom (g.signs j.1) (y j) = y ⟨g.perm j.1, hT j.1 j.2⟩
        have hfactor :
            (∑ y ∈ FixSet S hSinv, fTerm S hSinv y) =
            (∑ yC ∈ FixSet C hC_inv, fTerm C hC_inv yC) * (∑ y' ∈ FixSet S' hS'_inv, fTerm S' hS'_inv y') := by
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun y _ => (fun j => y ⟨j.1, hC_sub j.2⟩, fun j => y ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩))
            ?_ ?_ ?_ ?_
          · intro y hy
            simp only [Finset.mem_product, FixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact ⟨fun j => hy ⟨j.1, hC_sub j.2⟩, fun j => hy ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩⟩
          · intro y1 _ y2 _ heq
            funext j
            by_cases hjC : j.1 ∈ C
            · exact congrFun (congrArg Prod.fst heq) ⟨j.1, hjC⟩
            · exact congrFun (congrArg Prod.snd heq) ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hjC⟩⟩
          · rintro ⟨yC, y'⟩ hp
            simp only [Finset.mem_product, FixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            let y : S → Atom := fun j =>
              if hj : j.1 ∈ C then yC ⟨j.1, hj⟩ else y' ⟨j.1, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩
            refine ⟨y, ?_, ?_⟩
            · simp only [FixSet, Finset.mem_filter, Finset.mem_univ, true_and]
              intro j
              by_cases hjC : j.1 ∈ C
              · have hgC := hC_inv j.1 hjC
                simp only [y, hjC, hgC, ↓reduceDIte]
                exact hp.1 ⟨j.1, hjC⟩
              · have hjS' : j.1 ∈ S' := Finset.mem_sdiff.mpr ⟨j.2, hjC⟩
                have hgS' := hS'_inv j.1 hjS'
                have hgC : g.perm j.1 ∉ C := (Finset.mem_sdiff.mp hgS').2
                simp only [y, hjC, hgC, ↓reduceDIte]
                exact hp.2 ⟨j.1, hjS'⟩
            · ext j
              · simp [y, j.2]
              · simp [y, (Finset.mem_sdiff.mp j.2).2]
          · intro y _
            dsimp only [fTerm]
            simp_rw [Finset.univ_eq_attach]
            have hdisj : Disjoint C S' := disjoint_sdiff_self_right
            have hunion : C ∪ S' = S := Finset.union_sdiff_of_subset hC_sub
            have hprod_eq : ∀ (T : Finset (Fin k)) (hT : T ⊆ S),
                ∏ j ∈ T.attach, (atomWeight (y ⟨j.1, hT j.2⟩) : ℝ) *
                  (if g.perm j.1 = j.1 ∧ atomIsExc (y ⟨j.1, hT j.2⟩) then logMult (g.signs j.1) else 1) =
                ∏ j ∈ T, if hj : j ∈ S then (atomWeight (y ⟨j, hj⟩) : ℝ) *
                  (if g.perm j = j ∧ atomIsExc (y ⟨j, hj⟩) then logMult (g.signs j) else 1) else 1 := by
              intro T hT
              rw [← Finset.prod_attach T]
              exact Finset.prod_congr rfl fun j _ => by simp [hT j.2]
            rw [hprod_eq C hC_sub, hprod_eq S' Finset.sdiff_subset, hprod_eq S (Finset.Subset.refl S),
              ← Finset.prod_union hdisj, hunion]
        -- Bound the single cycle C by 127^{C.card}!
        have hC_bound : (∑ yC ∈ FixSet C hC_inv, fTerm C hC_inv yC) ≤ (127 : ℝ) ^ C.card := by
          by_cases hC1 : C.card = 1
          · have hCeq : C = {j₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hj₀C, fun j hj => by
              rcases Finset.card_eq_one.mp hC1 with ⟨a, ha⟩
              rw [ha, Finset.mem_singleton] at hj hj₀C; exact hj.trans hj₀C.symm⟩
            have hfix0 : g.perm j₀ = j₀ := by
              have := hC_inv j₀ hj₀C; rw [hCeq, Finset.mem_singleton] at this; exact this
            have hCmem : ∀ x ∈ C, x = j₀ := fun x hx => by
              rw [hCeq, Finset.mem_singleton] at hx; exact hx
            have hrew : (∑ yC ∈ FixSet C hC_inv, fTerm C hC_inv yC) =
                ∑ ω ∈ Finset.univ.filter (fun ω : Atom => qActAtom (g.signs j₀) ω = ω),
                  (atomWeight ω : ℝ) * (if atomIsExc ω then logMult (g.signs j₀) else 1) := by
              refine Finset.sum_bij (fun yC _ => yC ⟨j₀, hj₀C⟩) ?_ ?_ ?_ ?_
              · intro yC hyC
                simp only [FixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hyC ⊢
                have h := hyC ⟨j₀, hj₀C⟩
                simpa [hfix0] using h
              · intro y1 _ y2 _ heq
                funext j
                have hj : j = ⟨j₀, hj₀C⟩ := Subtype.ext (hCmem j.1 j.2)
                rw [hj]; exact heq
              · intro ω hω
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
                refine ⟨fun _ => ω, ?_, rfl⟩
                simp only [FixSet, Finset.mem_filter, Finset.mem_univ, true_and]
                intro j
                have hj : j.1 = j₀ := hCmem j.1 j.2
                rw [hj]; exact hω
              · intro yC _
                dsimp only [fTerm]
                have hunivC : (Finset.univ : Finset C) = {⟨j₀, hj₀C⟩} := by
                  ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
                  exact Subtype.ext (hCmem j.1 j.2)
                rw [hunivC, Finset.prod_singleton, hfix0]; simp
            rw [hC1, pow_one, hrew]
            by_cases hq0 : g.signs j₀ = 0
            · rw [hq0]
              have hfilt : Finset.univ.filter (fun ω : Atom => qActAtom 0 ω = ω) = Finset.univ := by
                ext ω; simp [qActAtom_zero]
              rw [hfilt, hsingle_q0]
            · exact hsingle_qne (g.signs j₀) hq0
          · have hC2 : 2 ≤ C.card := by omega
            -- On a cycle of length ≥ 2, NO j ∈ C is fixed by g.perm, and yC is uniquely determined by yC j₀!
            have hnofix : ∀ j ∈ C, g.perm j ≠ j := by
              intro j hj hfix
              have hCeq : C = {j} := by
                apply Finset.eq_singleton_iff_unique_mem.mpr
                refine ⟨hj, fun x hx => ?_⟩
                rcases (Finset.mem_filter.mp hj).2 with ⟨t1, ht1⟩
                rcases (Finset.mem_filter.mp hx).2 with ⟨t2, ht2⟩
                have hfix_pow : ∀ r : ℕ, (g.perm ^ r) j = j := by
                  intro r; induction r with
                  | zero => rfl
                  | succ r ihr => rw [pow_succ']; exact (congrArg g.perm ihr).trans hfix
                have hj0 : j₀ = j := by
                  have h1 : (g.perm ^ (t1 * (orderOf g.perm - 1) + t1)) j₀ = j₀ := by
                    have hmul : t1 * (orderOf g.perm - 1) + t1 = t1 * orderOf g.perm := by
                      have hpos := orderOf_pos g.perm
                      cases hord : orderOf g.perm with
                      | zero => omega
                      | succ d => simp; ring
                    rw [hmul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]; rfl
                  rw [pow_add] at h1
                  change (g.perm ^ (t1 * (orderOf g.perm - 1))) ((g.perm ^ t1) j₀) = j₀ at h1
                  rw [ht1, hfix_pow] at h1; exact h1.symm
                rw [← ht2, hj0, hfix_pow]
              rw [hCeq, Finset.card_singleton] at hC1
              exact hC1 rfl
            have hinj0 : Set.InjOn (fun yC : C → Atom => yC ⟨j₀, hj₀C⟩) (FixSet C hC_inv : Set (C → Atom)) := by
              intro y1 hy1 y2 hy2 heq
              simp only [Finset.mem_coe, FixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
              funext j
              rcases (Finset.mem_filter.mp j.2).2 with ⟨t, ht⟩
              have hpow_eq : ∀ r : ℕ, ∀ hr : (g.perm ^ r) j₀ ∈ C,
                  y1 ⟨(g.perm ^ r) j₀, hr⟩ = y2 ⟨(g.perm ^ r) j₀, hr⟩ := by
                intro r
                induction r with
                | zero => intro _; exact heq
                | succ r ihr =>
                  intro hr
                  have hr0 : (g.perm ^ r) j₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, rfl⟩⟩
                  have h1 := hy1 ⟨(g.perm ^ r) j₀, hr0⟩
                  have h2 := hy2 ⟨(g.perm ^ r) j₀, hr0⟩
                  have hnext : (⟨g.perm ((g.perm ^ r) j₀), hC_inv _ hr0⟩ : C) = ⟨(g.perm ^ (r + 1)) j₀, hr⟩ :=
                    Subtype.ext (show g.perm ((g.perm ^ r) j₀) = (g.perm ^ (r + 1)) j₀ by rw [pow_succ']; rfl)
                  rw [hnext] at h1 h2
                  rw [← h1, ← h2, ihr hr0]
              have hj_eq : j = ⟨(g.perm ^ t) j₀, ht ▸ j.2⟩ := Subtype.ext ht.symm
              rw [hj_eq]; exact hpow_eq t _
            have hterm_eq : ∀ yC ∈ FixSet C hC_inv,
                fTerm C hC_inv yC = (atomWeight (yC ⟨j₀, hj₀C⟩) : ℝ) ^ C.card := by
              intro yC hyC
              simp only [FixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hyC
              have hw_const : ∀ j : C, atomWeight (yC j) = atomWeight (yC ⟨j₀, hj₀C⟩) := by
                intro j
                rcases (Finset.mem_filter.mp j.2).2 with ⟨t, ht⟩
                have hpow_w : ∀ r : ℕ, ∀ hr : (g.perm ^ r) j₀ ∈ C,
                    atomWeight (yC ⟨(g.perm ^ r) j₀, hr⟩) = atomWeight (yC ⟨j₀, hj₀C⟩) := by
                  intro r
                  induction r with
                  | zero => intro _; rfl
                  | succ r ihr =>
                    intro hr
                    have hr0 : (g.perm ^ r) j₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, rfl⟩⟩
                    have h1 := hyC ⟨(g.perm ^ r) j₀, hr0⟩
                    have hnext : (⟨g.perm ((g.perm ^ r) j₀), hC_inv _ hr0⟩ : C) = ⟨(g.perm ^ (r + 1)) j₀, hr⟩ :=
                      Subtype.ext (show g.perm ((g.perm ^ r) j₀) = (g.perm ^ (r + 1)) j₀ by rw [pow_succ']; rfl)
                    rw [hnext] at h1
                    rw [← h1, qActAtom_weight, ihr hr0]
                have hj_eq : j = ⟨(g.perm ^ t) j₀, ht ▸ j.2⟩ := Subtype.ext ht.symm
                rw [hj_eq]; exact hpow_w t _
              dsimp only [fTerm]
              have hprod : ∏ j : C, (atomWeight (yC j) : ℝ) *
                  (if g.perm j.1 = j.1 ∧ atomIsExc (yC j) then logMult (g.signs j.1) else 1) =
                  ∏ _j : C, (atomWeight (yC ⟨j₀, hj₀C⟩) : ℝ) := by
                refine Finset.prod_congr rfl fun j _ => ?_
                rw [ite_eq_right (fun h => hnofix j.1 j.2 h.1), mul_one, hw_const j]
              rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
            calc (∑ yC ∈ FixSet C hC_inv, fTerm C hC_inv yC)
                = ∑ yC ∈ FixSet C hC_inv, (atomWeight (yC ⟨j₀, hj₀C⟩) : ℝ) ^ C.card :=
                  Finset.sum_congr rfl hterm_eq
              _ = ∑ ω ∈ (FixSet C hC_inv).image (fun yC => yC ⟨j₀, hj₀C⟩), (atomWeight ω : ℝ) ^ C.card :=
                  (Finset.sum_image (f := fun ω : Atom => (atomWeight ω : ℝ) ^ C.card)
                    (fun a ha b hb h => hinj0 ha hb h)).symm
              _ ≤ ∑ ω : Atom, (atomWeight ω : ℝ) ^ C.card :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
              _ ≤ (127 : ℝ) ^ C.card := hcyc_ge2 C.card hC2
        have hS'_bound := ih S'.card hS'_lt S' rfl hS'_inv
        rw [hfactor]
        have h1_nn : 0 ≤ ∑ yC ∈ FixSet C hC_inv, fTerm C hC_inv yC :=
          Finset.sum_nonneg fun yC _ => Finset.prod_nonneg fun j _ =>
            mul_nonneg (Nat.cast_nonneg _) (by split_ifs; exact le_of_lt (logMult_pos _); norm_num)
        have h2_nn : 0 ≤ ∑ y' ∈ FixSet S' hS'_inv, fTerm S' hS'_inv y' :=
          Finset.sum_nonneg fun y' _ => Finset.prod_nonneg fun j _ =>
            mul_nonneg (Nat.cast_nonneg _) (by split_ifs; exact le_of_lt (logMult_pos _); norm_num)
        calc _ ≤ (127 : ℝ) ^ C.card * (127 : ℝ) ^ S'.card := mul_le_mul hC_bound hS'_bound h2_nn (by positivity)
          _ = (127 : ℝ) ^ (C.card + S'.card) := (pow_add _ _ _).symm
          _ = (127 : ℝ) ^ m := by rw [add_comm, hcard_split]
      · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
        subst hSempty
        have hm0 : m = 0 := hScard.symm
        subst hm0
        simp only [pow_zero]
        have hcard1 : (Finset.univ.filter (fun y : ↥(∅ : Finset (Fin k)) → Atom =>
            ∀ j : ↥(∅ : Finset (Fin k)), qActAtom (g.signs j.1) (y j) = y ⟨g.perm j.1, hSinv j.1 j.2⟩)).card = 1 := by
          have : (Finset.univ.filter (fun y : ↥(∅ : Finset (Fin k)) → Atom =>
              ∀ j : ↥(∅ : Finset (Fin k)), qActAtom (g.signs j.1) (y j) = y ⟨g.perm j.1, hSinv j.1 j.2⟩)) = Finset.univ := by
            ext y; simp
          rw [this, Finset.card_univ]; simp
        simp
  -- Combine Step C and Step D!
  refine hburn.trans ?_
  calc (1 / (Fintype.card Gbar : ℝ)) *
        ∑ g : Gbar, ∑ y ∈ Finset.univ.filter (fun y => wreathAct g.1 y = y), (tupleWeight y : ℝ) * tupleMult g.1 y
      ≤ (1 / (Fintype.card Gbar : ℝ)) * ∑ _g : Gbar, (127 : ℝ) ^ k := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => hfixed_bound g.1) (by positivity)
    _ = (127 : ℝ) ^ k := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hne : (Fintype.card Gbar : ℝ) ≠ 0 := ne_of_gt hGcard_pos
        field_simp [hne]

/-! ### 4. Lattice `L_1` Structure, Single-Block Classification, and Injection `[F] ↦ Gbar · y` -/

noncomputable def eisenPair (a b : ℤ) : ℝ × ℝ :=
  ((a : ℝ) + (b : ℝ) / 2, (b : ℝ) * Real.sqrt 3 / 2)

lemma eisenPair_mem (a b : ℤ) : eisenPair a b ∈ eisensteinO := ⟨a, b, rfl, rfl⟩

lemma eisenPair_unique {a1 b1 a2 b2 : ℤ} (h : eisenPair a1 b1 = eisenPair a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  have hsqrt : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [eisenPair] at h1 h2
  have hb : (b1 : ℝ) = (b2 : ℝ) := mul_right_cancel₀ hsqrt (by linarith)
  have hbZ : b1 = b2 := Int.cast_injective hb
  subst hbZ
  exact ⟨Int.cast_injective (by linarith : (a1 : ℝ) = (a2 : ℝ)), rfl⟩

lemma cMul_zeta6_eisenPair (a b : ℤ) :
    cMul zeta6 (eisenPair a b) = eisenPair (-b) (a + b) := by
  ext
  · simp only [cMul, zeta6, eisenPair]; push_cast; ring_nf; rw [sq_sqrt3_c6]; ring
  · simp only [cMul, zeta6, eisenPair]; push_cast; ring

lemma eisensteinO_zero : (0, 0) ∈ eisensteinO := ⟨0, 0, by simp, by simp⟩

lemma eisensteinO_add {p q : ℝ × ℝ} (hp : p ∈ eisensteinO) (hq : q ∈ eisensteinO) :
    (p.1 + q.1, p.2 + q.2) ∈ eisensteinO := by
  rcases hp with ⟨a1, b1, h1, h2⟩; rcases hq with ⟨a2, b2, h3, h4⟩
  exact ⟨a1 + a2, b1 + b2, by push_cast; linarith, by push_cast; linarith⟩

lemma eisensteinO_neg {p : ℝ × ℝ} (hp : p ∈ eisensteinO) : (-p.1, -p.2) ∈ eisensteinO := by
  rcases hp with ⟨a, b, h1, h2⟩
  exact ⟨-a, -b, by push_cast; linarith, by push_cast; linarith⟩

lemma eisensteinO_sub {p q : ℝ × ℝ} (hp : p ∈ eisensteinO) (hq : q ∈ eisensteinO) :
    (p.1 - q.1, p.2 - q.2) ∈ eisensteinO := by
  simpa [sub_eq_add_neg] using eisensteinO_add hp (eisensteinO_neg hq)

lemma twoEisensteinO_iff (a b : ℤ) :
    eisenPair a b ∈ twoEisensteinO ↔ 2 ∣ a ∧ 2 ∣ b := by
  constructor
  · rintro ⟨q, ⟨qa, qb, hq1, hq2⟩, heq⟩
    have h1 : eisenPair a b = eisenPair (2 * qa) (2 * qb) := by
      ext
      · have := congrArg Prod.fst heq; simp only [eisenPair] at this ⊢; push_cast; linarith
      · have := congrArg Prod.snd heq; simp only [eisenPair] at this ⊢; push_cast; linarith
    rcases eisenPair_unique h1 with ⟨rfl, rfl⟩
    exact ⟨dvd_mul_right 2 qa, dvd_mul_right 2 qb⟩
  · rintro ⟨⟨qa, rfl⟩, ⟨qb, rfl⟩⟩
    refine ⟨eisenPair qa qb, eisenPair_mem qa qb, ?_⟩
    ext <;> (simp only [eisenPair]; push_cast; ring)

lemma c6BlockLatticeL1_zero : (0 : Euc 8) ∈ c6BlockLatticeL1 :=
  ⟨fun _ => eisensteinO_zero, ⟨(0, 0), eisensteinO_zero, by simp [pairOfEuc8]⟩⟩

lemma c6BlockLatticeL1_add {u v : Euc 8} (hu : u ∈ c6BlockLatticeL1) (hv : v ∈ c6BlockLatticeL1) :
    u + v ∈ c6BlockLatticeL1 := by
  refine ⟨fun j => eisensteinO_add (hu.1 j) (hv.1 j), ?_⟩
  rcases hu.2 with ⟨qu, hqu, hequ⟩; rcases hv.2 with ⟨qv, hqv, heqv⟩
  refine ⟨(qu.1 + qv.1, qu.2 + qv.2), eisensteinO_add hqu hqv, ?_⟩
  have h1 := congrArg Prod.fst hequ; have h2 := congrArg Prod.snd hequ
  have h3 := congrArg Prod.fst heqv; have h4 := congrArg Prod.snd heqv
  dsimp only at h1 h2 h3 h4
  ext <;> (simp only [pairOfEuc8, PiLp.add_apply] at h1 h2 h3 h4 ⊢; linarith)

lemma c6BlockLatticeL1_neg {u : Euc 8} (hu : u ∈ c6BlockLatticeL1) :
    -u ∈ c6BlockLatticeL1 := by
  refine ⟨fun j => eisensteinO_neg (hu.1 j), ?_⟩
  rcases hu.2 with ⟨qu, hqu, hequ⟩
  refine ⟨(-qu.1, -qu.2), eisensteinO_neg hqu, ?_⟩
  have h1 := congrArg Prod.fst hequ; have h2 := congrArg Prod.snd hequ
  dsimp only at h1 h2
  ext <;> (simp only [pairOfEuc8, PiLp.neg_apply] at h1 h2 ⊢; linarith)

lemma c6BlockLatticeL1_sub {u v : Euc 8} (hu : u ∈ c6BlockLatticeL1) (hv : v ∈ c6BlockLatticeL1) :
    u - v ∈ c6BlockLatticeL1 := by
  rw [sub_eq_add_neg]; exact c6BlockLatticeL1_add hu (c6BlockLatticeL1_neg hv)

lemma c6BlockLatticeL1_zeta6 {u : Euc 8} (hu : u ∈ c6BlockLatticeL1) :
    c6ScalarZeta6 u ∈ c6BlockLatticeL1 := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [pairOfEuc8_c6ScalarZeta6]
    rcases hu.1 j with ⟨a, b, h1, h2⟩
    have : pairOfEuc8 u j = eisenPair a b := Prod.ext h1 h2
    rw [this, cMul_zeta6_eisenPair]; exact eisenPair_mem _ _
  · rcases hu.2 with ⟨⟨q1, q2⟩, ⟨qa, qb, hq1, hq2⟩, heq⟩
    have hq_eq : (q1, q2) = eisenPair qa qb := Prod.ext hq1 hq2
    refine ⟨eisenPair (-qb) (qa + qb), eisenPair_mem _ _, ?_⟩
    have hf := congrArg Prod.fst heq; have hs := congrArg Prod.snd heq
    dsimp only at hf hs hq1 hq2
    simp only [pairOfEuc8_c6ScalarZeta6]
    ext
    · simp only [cMul, zeta6, eisenPair]; push_cast
      calc (1 / 2 * (pairOfEuc8 u 0).1 - Real.sqrt 3 / 2 * (pairOfEuc8 u 0).2) +
            (1 / 2 * (pairOfEuc8 u 1).1 - Real.sqrt 3 / 2 * (pairOfEuc8 u 1).2) +
            (1 / 2 * (pairOfEuc8 u 2).1 - Real.sqrt 3 / 2 * (pairOfEuc8 u 2).2)
          = 1 / 2 * ((pairOfEuc8 u 0).1 + (pairOfEuc8 u 1).1 + (pairOfEuc8 u 2).1) -
            Real.sqrt 3 / 2 * ((pairOfEuc8 u 0).2 + (pairOfEuc8 u 1).2 + (pairOfEuc8 u 2).2) := by ring
        _ = 1 / 2 * (2 * ((qa : ℝ) + (qb : ℝ) / 2)) - Real.sqrt 3 / 2 * (2 * ((qb : ℝ) * Real.sqrt 3 / 2)) := by
            rw [hf, hs, hq1, hq2]
        _ = 2 * (-(qb : ℝ) + ((qa : ℝ) + (qb : ℝ)) / 2) := by ring_nf; rw [sq_sqrt3_c6]; ring
    · simp only [cMul, zeta6, eisenPair]; push_cast
      calc (1 / 2 * (pairOfEuc8 u 0).2 + Real.sqrt 3 / 2 * (pairOfEuc8 u 0).1) +
            (1 / 2 * (pairOfEuc8 u 1).2 + Real.sqrt 3 / 2 * (pairOfEuc8 u 1).1) +
            (1 / 2 * (pairOfEuc8 u 2).2 + Real.sqrt 3 / 2 * (pairOfEuc8 u 2).1)
          = 1 / 2 * ((pairOfEuc8 u 0).2 + (pairOfEuc8 u 1).2 + (pairOfEuc8 u 2).2) +
            Real.sqrt 3 / 2 * ((pairOfEuc8 u 0).1 + (pairOfEuc8 u 1).1 + (pairOfEuc8 u 2).1) := by ring
        _ = 1 / 2 * (2 * ((qb : ℝ) * Real.sqrt 3 / 2)) + Real.sqrt 3 / 2 * (2 * ((qa : ℝ) + (qb : ℝ) / 2)) := by
            rw [hf, hs, hq1, hq2]
        _ = 2 * (((qa : ℝ) + (qb : ℝ)) * Real.sqrt 3 / 2) := by ring

lemma c6BlockLatticeL1_qOrth (q : Q2) {u : Euc 8} (hu : u ∈ c6BlockLatticeL1) :
    qOrth q u ∈ c6BlockLatticeL1 := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [pairOfEuc8_qOrth]
    rcases qSign_sq q j with h | h
    · simpa [h] using hu.1 j
    · simpa [h] using eisensteinO_neg (hu.1 j)
  · rcases hu.2 with ⟨p, hp, hpeq⟩
    -- Changing the sign of two of u 0, u 1, u 2 changes their sum by -2*(u_a + u_b) ∈ 2𝒪!
    have hdiff : ∀ j : Fin 4,
        ((qSign q j : ℝ) * (pairOfEuc8 u j).1 - (pairOfEuc8 u j).1,
         (qSign q j : ℝ) * (pairOfEuc8 u j).2 - (pairOfEuc8 u j).2) ∈ twoEisensteinO := by
      intro j
      rcases qSign_sq q j with h | h
      · rw [h]; refine ⟨(0, 0), eisensteinO_zero, by ext <;> simp⟩
      · rw [h]; refine ⟨(-(pairOfEuc8 u j).1, -(pairOfEuc8 u j).2), eisensteinO_neg (hu.1 j), by ext <;> ring⟩
    rcases hdiff 0 with ⟨d0, hd0, h0⟩
    rcases hdiff 1 with ⟨d1, hd1, h1⟩
    rcases hdiff 2 with ⟨d2, hd2, h2⟩
    refine ⟨(p.1 + d0.1 + d1.1 + d2.1, p.2 + d0.2 + d1.2 + d2.2),
      eisensteinO_add (eisensteinO_add (eisensteinO_add hp hd0) hd1) hd2, ?_⟩
    simp only [pairOfEuc8_qOrth]
    have hp1 := congrArg Prod.fst hpeq; have hp2 := congrArg Prod.snd hpeq
    have h01 := congrArg Prod.fst h0; have h02 := congrArg Prod.snd h0
    have h11 := congrArg Prod.fst h1; have h12 := congrArg Prod.snd h1
    have h21 := congrArg Prod.fst h2; have h22 := congrArg Prod.snd h2
    ext <;> linarith

/-! ### 5. Exact Coordinate Maps into `BinOrb`, `TernOrb`, `ExcOrb`, and Canonical Representatives -/

/-- Check if `x ∈ (1/2) L_1` (`2 • x ∈ c6BlockLatticeL1`), and map it to its `BinOrb`. -/
def isBinPt (x : Euc 8) : Prop := (2 : ℝ) • x ∈ c6BlockLatticeL1

/-- Check if `(ζ_6^2 - 1) x ∈ L_1` and `x ∉ L_1` (non-origin ternary point). -/
def isTernPt (x : Euc 8) : Prop :=
  (c6ScalarZeta6 ^ 2) x - x ∈ c6BlockLatticeL1 ∧ x ∉ c6BlockLatticeL1

/-- Check if `x` lies on one of the 12 exceptional `Q`-planes (`2 x_i ∈ 𝒪` share a nonzero residue `r ∈ 𝔽_4 \ {0}`). -/
def isExcPt (x : Euc 8) : Prop :=
  (∀ j : Fin 3, (2 * (pairOfEuc8 x j.castSucc).1, 2 * (pairOfEuc8 x j.castSucc).2) ∈ eisensteinO) ∧
  (2 * (pairOfEuc8 x 0).1 - 2 * (pairOfEuc8 x 1).1, 2 * (pairOfEuc8 x 0).2 - 2 * (pairOfEuc8 x 1).2) ∈ twoEisensteinO ∧
  (2 * (pairOfEuc8 x 0).1 - 2 * (pairOfEuc8 x 2).1, 2 * (pairOfEuc8 x 0).2 - 2 * (pairOfEuc8 x 2).2) ∈ twoEisensteinO ∧
  (2 * (pairOfEuc8 x 0).1, 2 * (pairOfEuc8 x 0).2) ∉ twoEisensteinO

/-- Map any `u ∈ L_1` to its `𝔽_4^4` residue in the `𝒪`-basis `((2,0,0,0), (-1,1,0,0), (-1,0,1,0), (0,0,0,1))`. -/
noncomputable def l1ToF4 (u : Euc 8) (hu : u ∈ c6BlockLatticeL1) : Fin 4 → F4 :=
  fun j =>
    if j = 0 then
      let _q := Classical.choose hu.2
      let hq := (Classical.choose_spec hu.2).1
      let a := Classical.choose hq
      let b := Classical.choose (Classical.choose_spec hq)
      ((a : ZMod 2), (b : ZMod 2))
    else
      let a := Classical.choose (hu.1 j)
      let b := Classical.choose (Classical.choose_spec (hu.1 j))
      ((a : ZMod 2), (b : ZMod 2))

lemma l1ToF4_eq_of_coords {u : Euc 8} (hu : u ∈ c6BlockLatticeL1)
    {a0 b0 a1 b1 a2 b2 a3 b3 : ℤ}
    (h1 : pairOfEuc8 u 1 = eisenPair a1 b1)
    (h2 : pairOfEuc8 u 2 = eisenPair a2 b2)
    (h3 : pairOfEuc8 u 3 = eisenPair a3 b3)
    (hsum : ((pairOfEuc8 u 0).1 + (pairOfEuc8 u 1).1 + (pairOfEuc8 u 2).1,
             (pairOfEuc8 u 0).2 + (pairOfEuc8 u 1).2 + (pairOfEuc8 u 2).2) =
            (2 * (eisenPair a0 b0).1, 2 * (eisenPair a0 b0).2)) :
    l1ToF4 u hu 0 = ((a0 : ZMod 2), (b0 : ZMod 2)) ∧
    l1ToF4 u hu 1 = ((a1 : ZMod 2), (b1 : ZMod 2)) ∧
    l1ToF4 u hu 2 = ((a2 : ZMod 2), (b2 : ZMod 2)) ∧
    l1ToF4 u hu 3 = ((a3 : ZMod 2), (b3 : ZMod 2)) := by
  have hcoord_eq : ∀ (p : ℝ × ℝ) (hp : p ∈ eisensteinO) (a b : ℤ),
      p = eisenPair a b →
      Classical.choose hp = a ∧ Classical.choose (Classical.choose_spec hp) = b := by
    intro p hp a b heq
    have hs := Classical.choose_spec (Classical.choose_spec hp)
    exact eisenPair_unique (Prod.ext hs.1.symm hs.2.symm |>.trans heq)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [l1ToF4, ↓reduceIte]
    have hq_spec := Classical.choose_spec hu.2
    have hq_eq : Classical.choose hu.2 = eisenPair a0 b0 := by
      have heq := hq_spec.2.symm.trans hsum
      have hf := congrArg Prod.fst heq; have hs := congrArg Prod.snd heq
      ext <;> linarith
    rcases hcoord_eq _ hq_spec.1 a0 b0 hq_eq with ⟨ha, hb⟩
    exact Prod.ext (congrArg Int.cast ha) (congrArg Int.cast hb)
  · simp only [l1ToF4, Fin.reduceEq, ↓reduceIte]
    rcases hcoord_eq _ (hu.1 1) a1 b1 h1 with ⟨ha, hb⟩
    exact Prod.ext (congrArg Int.cast ha) (congrArg Int.cast hb)
  · simp only [l1ToF4, Fin.reduceEq, ↓reduceIte]
    rcases hcoord_eq _ (hu.1 2) a2 b2 h2 with ⟨ha, hb⟩
    exact Prod.ext (congrArg Int.cast ha) (congrArg Int.cast hb)
  · simp only [l1ToF4, Fin.reduceEq, ↓reduceIte]
    rcases hcoord_eq _ (hu.1 3) a3 b3 h3 with ⟨ha, hb⟩
    exact Prod.ext (congrArg Int.cast ha) (congrArg Int.cast hb)

lemma l1ToF4_add {u v : Euc 8} (hu : u ∈ c6BlockLatticeL1) (hv : v ∈ c6BlockLatticeL1) :
    l1ToF4 (u + v) (c6BlockLatticeL1_add hu hv) = fun j => l1ToF4 u hu j + l1ToF4 v hv j := by
  rcases hu.1 1 with ⟨a1, b1, h1a, h1b⟩; rcases hu.1 2 with ⟨a2, b2, h2a, h2b⟩; rcases hu.1 3 with ⟨a3, b3, h3a, h3b⟩
  rcases hu.2 with ⟨qu, ⟨a0, b0, h0a, h0b⟩, hqu⟩
  rcases hv.1 1 with ⟨c1, d1, k1a, k1b⟩; rcases hv.1 2 with ⟨c2, d2, k2a, k2b⟩; rcases hv.1 3 with ⟨c3, d3, k3a, k3b⟩
  rcases hv.2 with ⟨qv, ⟨c0, d0, k0a, k0b⟩, hqv⟩
  have hu' := l1ToF4_eq_of_coords hu (Prod.ext h1a h1b) (Prod.ext h2a h2b) (Prod.ext h3a h3b)
    (by rw [hqu, h0a, h0b]; rfl)
  have hv' := l1ToF4_eq_of_coords hv (Prod.ext k1a k1b) (Prod.ext k2a k2b) (Prod.ext k3a k3b)
    (by rw [hqv, k0a, k0b]; rfl)
  have huv' := l1ToF4_eq_of_coords (c6BlockLatticeL1_add hu hv) (a0 := a0 + c0) (b0 := b0 + d0)
    (a1 := a1 + c1) (b1 := b1 + d1) (a2 := a2 + c2) (b2 := b2 + d2) (a3 := a3 + c3) (b3 := b3 + d3)
    (by ext <;> (simp only [pairOfEuc8, PiLp.add_apply, eisenPair] at h1a h1b k1a k1b ⊢; push_cast; linarith))
    (by ext <;> (simp only [pairOfEuc8, PiLp.add_apply, eisenPair] at h2a h2b k2a k2b ⊢; push_cast; linarith))
    (by ext <;> (simp only [pairOfEuc8, PiLp.add_apply, eisenPair] at h3a h3b k3a k3b ⊢; push_cast; linarith))
    (by
      have hf1 := congrArg Prod.fst hqu; have hs1 := congrArg Prod.snd hqu
      have hf2 := congrArg Prod.fst hqv; have hs2 := congrArg Prod.snd hqv
      dsimp only at hf1 hs1 hf2 hs2
      ext <;> (simp only [pairOfEuc8, PiLp.add_apply, eisenPair] at hf1 hs1 hf2 hs2 ⊢; push_cast; linarith))
  funext j
  have hFin4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases hFin4 j with rfl | rfl | rfl | rfl
  · rw [huv'.1, hu'.1, hv'.1]; ext <;> simp
  · rw [huv'.2.1, hu'.2.1, hv'.2.1]; ext <;> simp
  · rw [huv'.2.2.1, hu'.2.2.1, hv'.2.2.1]; ext <;> simp
  · rw [huv'.2.2.2, hu'.2.2.2, hv'.2.2.2]; ext <;> simp

lemma l1ToF4_eq_zero_iff {u : Euc 8} (hu : u ∈ c6BlockLatticeL1) :
    l1ToF4 u hu = 0 ↔ ∃ w ∈ c6BlockLatticeL1, u = (2 : ℝ) • w := by
  rcases hu.1 0 with ⟨a0', b0', h0'a, h0'b⟩
  rcases hu.1 1 with ⟨a1, b1, h1a, h1b⟩
  rcases hu.1 2 with ⟨a2, b2, h2a, h2b⟩
  rcases hu.1 3 with ⟨a3, b3, h3a, h3b⟩
  rcases hu.2 with ⟨qu, ⟨a0, b0, h0a, h0b⟩, hqu⟩
  have hu' := l1ToF4_eq_of_coords hu (Prod.ext h1a h1b) (Prod.ext h2a h2b) (Prod.ext h3a h3b)
    (by rw [hqu, h0a, h0b]; rfl)
  have hz2 : ∀ n : ℤ, (n : ZMod 2) = 0 ↔ 2 ∣ n := fun n => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_cast
  constructor
  · intro h0
    have ha0 : 2 ∣ a0 := (hz2 a0).mp (congrArg Prod.fst (hu'.1.symm.trans (congrFun h0 0)))
    have hb0 : 2 ∣ b0 := (hz2 b0).mp (congrArg Prod.snd (hu'.1.symm.trans (congrFun h0 0)))
    have ha1 : 2 ∣ a1 := (hz2 a1).mp (congrArg Prod.fst (hu'.2.1.symm.trans (congrFun h0 1)))
    have hb1 : 2 ∣ b1 := (hz2 b1).mp (congrArg Prod.snd (hu'.2.1.symm.trans (congrFun h0 1)))
    have ha2 : 2 ∣ a2 := (hz2 a2).mp (congrArg Prod.fst (hu'.2.2.1.symm.trans (congrFun h0 2)))
    have hb2 : 2 ∣ b2 := (hz2 b2).mp (congrArg Prod.snd (hu'.2.2.1.symm.trans (congrFun h0 2)))
    have ha3 : 2 ∣ a3 := (hz2 a3).mp (congrArg Prod.fst (hu'.2.2.2.symm.trans (congrFun h0 3)))
    have hb3 : 2 ∣ b3 := (hz2 b3).mp (congrArg Prod.snd (hu'.2.2.2.symm.trans (congrFun h0 3)))
    rcases ha0 with ⟨k0, rfl⟩; rcases hb0 with ⟨l0, rfl⟩
    rcases ha1 with ⟨k1, rfl⟩; rcases hb1 with ⟨l1, rfl⟩
    rcases ha2 with ⟨k2, rfl⟩; rcases hb2 with ⟨l2, rfl⟩
    rcases ha3 with ⟨k3, rfl⟩; rcases hb3 with ⟨l3, rfl⟩
    -- Note a0' + a1 + a2 = 2 * (2 * k0) and b0' + b1 + b2 = 2 * (2 * l0), so 2 ∣ a0' and 2 ∣ b0' too!
    have hsum_ab : a0' + 2 * k1 + 2 * k2 = 4 * k0 ∧ b0' + 2 * l1 + 2 * l2 = 4 * l0 := by
      have hf := congrArg Prod.fst hqu; have hs := congrArg Prod.snd hqu
      dsimp only at hf hs
      exact eisenPair_unique (by
        ext <;> (simp only [eisenPair]; push_cast at h0'a h0'b h1a h1b h2a h2b h0a h0b ⊢; linarith))
    refine ⟨(1 / 2 : ℝ) • u, ?_, by simp⟩
    refine ⟨fun j => ?_, ?_⟩
    · fin_cases j <;> dsimp only
      · refine ⟨2 * k0 - k1 - k2, 2 * l0 - l1 - l2, ?_, ?_⟩
        · change (1 / 2 : ℝ) * (pairOfEuc8 u 0).1 = _; push_cast
          have h1 : (a0' : ℝ) = 4 * (k0 : ℝ) - 2 * (k1 : ℝ) - 2 * (k2 : ℝ) := by exact_mod_cast (by omega : a0' = 4 * k0 - 2 * k1 - 2 * k2)
          have h2 : (b0' : ℝ) = 4 * (l0 : ℝ) - 2 * (l1 : ℝ) - 2 * (l2 : ℝ) := by exact_mod_cast (by omega : b0' = 4 * l0 - 2 * l1 - 2 * l2)
          linarith
        · change (1 / 2 : ℝ) * (pairOfEuc8 u 0).2 = _; push_cast
          have h2 : (b0' : ℝ) = 4 * (l0 : ℝ) - 2 * (l1 : ℝ) - 2 * (l2 : ℝ) := by exact_mod_cast (by omega : b0' = 4 * l0 - 2 * l1 - 2 * l2)
          rw [h0'b, h2]; ring
      · exact ⟨k1, l1, by change (1 / 2 : ℝ) * (pairOfEuc8 u 1).1 = _; push_cast at h1a; linarith,
          by change (1 / 2 : ℝ) * (pairOfEuc8 u 1).2 = _; push_cast at h1b; linarith⟩
      · exact ⟨k2, l2, by change (1 / 2 : ℝ) * (pairOfEuc8 u 2).1 = _; push_cast at h2a; linarith,
          by change (1 / 2 : ℝ) * (pairOfEuc8 u 2).2 = _; push_cast at h2b; linarith⟩
      · exact ⟨k3, l3, by change (1 / 2 : ℝ) * (pairOfEuc8 u 3).1 = _; push_cast at h3a; linarith,
          by change (1 / 2 : ℝ) * (pairOfEuc8 u 3).2 = _; push_cast at h3b; linarith⟩
    · refine ⟨eisenPair k0 l0, eisenPair_mem k0 l0, ?_⟩
      have hf := congrArg Prod.fst hqu; have hs := congrArg Prod.snd hqu
      dsimp only at hf hs
      ext
      · simp only [pairOfEuc8, PiLp.smul_apply, smul_eq_mul, eisenPair] at hf ⊢
        push_cast at h0a ⊢; linarith
      · simp only [pairOfEuc8, PiLp.smul_apply, smul_eq_mul, eisenPair] at hs ⊢
        push_cast at h0b ⊢; linarith
  · rintro ⟨w, hw, rfl⟩
    have h2 : (2 : ℝ) • w = w + w := two_smul ℝ w
    have h1 := l1ToF4_add hw hw
    funext j
    have heq : ∀ (u' : Euc 8) (hu' : u' ∈ c6BlockLatticeL1), u' = w + w →
        l1ToF4 u' hu' j = l1ToF4 (w + w) (c6BlockLatticeL1_add hw hw) j := by
      rintro _ _ rfl; rfl
    rw [heq _ hu h2, congrFun h1 j]
    change l1ToF4 w hw j + l1ToF4 w hw j = 0
    have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases l1ToF4 w hw j with ⟨x, y⟩
    rcases hZ2 x with rfl | rfl <;> rcases hZ2 y with rfl | rfl <;> decide

lemma l1ToF4_zeta6 {u : Euc 8} (hu : u ∈ c6BlockLatticeL1) :
    l1ToF4 (c6ScalarZeta6 u) (c6BlockLatticeL1_zeta6 hu) = fun j => mulZeta6F4 (l1ToF4 u hu j) := by
  rcases hu.1 1 with ⟨a1, b1, h1a, h1b⟩; rcases hu.1 2 with ⟨a2, b2, h2a, h2b⟩; rcases hu.1 3 with ⟨a3, b3, h3a, h3b⟩
  rcases hu.2 with ⟨qu, ⟨a0, b0, h0a, h0b⟩, hqu⟩
  have hu' := l1ToF4_eq_of_coords hu (Prod.ext h1a h1b) (Prod.ext h2a h2b) (Prod.ext h3a h3b)
    (by rw [hqu, h0a, h0b]; rfl)
  have hzu' := l1ToF4_eq_of_coords (c6BlockLatticeL1_zeta6 hu) (a0 := -b0) (b0 := a0 + b0)
    (a1 := -b1) (b1 := a1 + b1) (a2 := -b2) (b2 := a2 + b2) (a3 := -b3) (b3 := a3 + b3)
    (by rw [pairOfEuc8_c6ScalarZeta6, (Prod.ext h1a h1b : pairOfEuc8 u 1 = eisenPair a1 b1), cMul_zeta6_eisenPair])
    (by rw [pairOfEuc8_c6ScalarZeta6, (Prod.ext h2a h2b : pairOfEuc8 u 2 = eisenPair a2 b2), cMul_zeta6_eisenPair])
    (by rw [pairOfEuc8_c6ScalarZeta6, (Prod.ext h3a h3b : pairOfEuc8 u 3 = eisenPair a3 b3), cMul_zeta6_eisenPair])
    (by
      have hf := congrArg Prod.fst hqu; have hs := congrArg Prod.snd hqu
      dsimp only at hf hs
      simp only [pairOfEuc8_c6ScalarZeta6]
      ext
      · simp only [cMul, zeta6, eisenPair]; push_cast
        calc (1 / 2 * (pairOfEuc8 u 0).1 - Real.sqrt 3 / 2 * (pairOfEuc8 u 0).2) +
              (1 / 2 * (pairOfEuc8 u 1).1 - Real.sqrt 3 / 2 * (pairOfEuc8 u 1).2) +
              (1 / 2 * (pairOfEuc8 u 2).1 - Real.sqrt 3 / 2 * (pairOfEuc8 u 2).2)
            = 1 / 2 * ((pairOfEuc8 u 0).1 + (pairOfEuc8 u 1).1 + (pairOfEuc8 u 2).1) -
              Real.sqrt 3 / 2 * ((pairOfEuc8 u 0).2 + (pairOfEuc8 u 1).2 + (pairOfEuc8 u 2).2) := by ring
          _ = 1 / 2 * (2 * ((a0 : ℝ) + (b0 : ℝ) / 2)) - Real.sqrt 3 / 2 * (2 * ((b0 : ℝ) * Real.sqrt 3 / 2)) := by
              rw [hf, hs, h0a, h0b]
          _ = 2 * (-(b0 : ℝ) + ((a0 : ℝ) + (b0 : ℝ)) / 2) := by ring_nf; rw [sq_sqrt3_c6]; ring
      · simp only [cMul, zeta6, eisenPair]; push_cast
        calc (1 / 2 * (pairOfEuc8 u 0).2 + Real.sqrt 3 / 2 * (pairOfEuc8 u 0).1) +
              (1 / 2 * (pairOfEuc8 u 1).2 + Real.sqrt 3 / 2 * (pairOfEuc8 u 1).1) +
              (1 / 2 * (pairOfEuc8 u 2).2 + Real.sqrt 3 / 2 * (pairOfEuc8 u 2).1)
            = 1 / 2 * ((pairOfEuc8 u 0).2 + (pairOfEuc8 u 1).2 + (pairOfEuc8 u 2).2) +
              Real.sqrt 3 / 2 * ((pairOfEuc8 u 0).1 + (pairOfEuc8 u 1).1 + (pairOfEuc8 u 2).1) := by ring
          _ = 1 / 2 * (2 * ((b0 : ℝ) * Real.sqrt 3 / 2)) + Real.sqrt 3 / 2 * (2 * ((a0 : ℝ) + (b0 : ℝ) / 2)) := by
              rw [hf, hs, h0a, h0b]
          _ = 2 * (((a0 : ℝ) + (b0 : ℝ)) * Real.sqrt 3 / 2) := by ring)
  have hneg2 : ∀ n : ℤ, ((-n : ℤ) : ZMod 2) = (n : ZMod 2) := fun n => by
    push_cast; exact CharTwo.neg_eq _
  funext j
  have hFin4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases hFin4 j with rfl | rfl | rfl | rfl
  · rw [hzu'.1, hu'.1]; simp [mulZeta6F4, hneg2]
  · rw [hzu'.2.1, hu'.2.1]; simp [mulZeta6F4, hneg2]
  · rw [hzu'.2.2.1, hu'.2.2.1]; simp [mulZeta6F4, hneg2]
  · rw [hzu'.2.2.2, hu'.2.2.2]; simp [mulZeta6F4, hneg2]

lemma l1ToF4_qOrth (q : Q2) {u : Euc 8} (hu : u ∈ c6BlockLatticeL1) :
    l1ToF4 (qOrth q u) (c6BlockLatticeL1_qOrth q hu) = qActBinVec q (l1ToF4 u hu) := by
  rcases hu.1 0 with ⟨a0', b0', h0'a, h0'b⟩
  rcases hu.1 1 with ⟨a1, b1, h1a, h1b⟩
  rcases hu.1 2 with ⟨a2, b2, h2a, h2b⟩
  rcases hu.1 3 with ⟨a3, b3, h3a, h3b⟩
  rcases hu.2 with ⟨qu, ⟨a0, b0, h0a, h0b⟩, hqu⟩
  have hu' := l1ToF4_eq_of_coords hu (Prod.ext h1a h1b) (Prod.ext h2a h2b) (Prod.ext h3a h3b)
    (by rw [hqu, h0a, h0b]; rfl)
  have hsum_ab : a0' + a1 + a2 = 2 * a0 ∧ b0' + b1 + b2 = 2 * b0 := by
    have hf := congrArg Prod.fst hqu; have hs := congrArg Prod.snd hqu
    dsimp only at hf hs
    exact eisenPair_unique (by ext <;> (simp only [eisenPair]; push_cast; linarith))
  have hneg2 : ∀ n : ℤ, ((-n : ℤ) : ZMod 2) = (n : ZMod 2) := fun n => by
    push_cast; exact CharTwo.neg_eq _
  have hq01 : qSign ((0 : ZMod 2), (1 : ZMod 2)) 0 = 1 ∧ qSign ((0 : ZMod 2), (1 : ZMod 2)) 1 = -1 ∧
      qSign ((0 : ZMod 2), (1 : ZMod 2)) 2 = -1 ∧ qSign ((0 : ZMod 2), (1 : ZMod 2)) 3 = 1 := by decide
  have hq10 : qSign ((1 : ZMod 2), (0 : ZMod 2)) 0 = -1 ∧ qSign ((1 : ZMod 2), (0 : ZMod 2)) 1 = 1 ∧
      qSign ((1 : ZMod 2), (0 : ZMod 2)) 2 = -1 ∧ qSign ((1 : ZMod 2), (0 : ZMod 2)) 3 = 1 := by decide
  have hq11 : qSign ((1 : ZMod 2), (1 : ZMod 2)) 0 = -1 ∧ qSign ((1 : ZMod 2), (1 : ZMod 2)) 1 = -1 ∧
      qSign ((1 : ZMod 2), (1 : ZMod 2)) 2 = 1 ∧ qSign ((1 : ZMod 2), (1 : ZMod 2)) 3 = 1 := by decide
  have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hFin4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases q with ⟨qa, qb⟩
  rcases hZ2 qa with rfl | rfl <;> rcases hZ2 qb with rfl | rfl
  · -- q = (0, 0) = 0
    have hq0 : qOrth ((0 : ZMod 2), (0 : ZMod 2)) u = u := by
      rw [show ((0 : ZMod 2), (0 : ZMod 2)) = (0 : Q2) from rfl, qOrth_zero]; rfl
    have h1 := l1ToF4_eq_of_coords (c6BlockLatticeL1_qOrth ((0 : ZMod 2), (0 : ZMod 2)) hu)
      (by rw [hq0]; exact Prod.ext h1a h1b) (by rw [hq0]; exact Prod.ext h2a h2b)
      (by rw [hq0]; exact Prod.ext h3a h3b) (by rw [hq0, hqu, h0a, h0b]; rfl)
    funext j; rcases hFin4 j with rfl | rfl | rfl | rfl <;> simp [qActBinVec, h1, hu']
  · -- q = (0, 1): signs (1, -1, -1, 1); sum = u0 - u1 - u2 = 2*(a0 - a1 - a2)
    have h1 := l1ToF4_eq_of_coords (c6BlockLatticeL1_qOrth ((0 : ZMod 2), (1 : ZMod 2)) hu)
      (a0 := a0 - a1 - a2) (b0 := b0 - b1 - b2) (a1 := -a1) (b1 := -b1) (a2 := -a2) (b2 := -b2) (a3 := a3) (b3 := b3)
      (by rw [pairOfEuc8_qOrth, hq01.2.1]; ext <;> (simp only [eisenPair, h1a, h1b]; push_cast; ring))
      (by rw [pairOfEuc8_qOrth, hq01.2.2.1]; ext <;> (simp only [eisenPair, h2a, h2b]; push_cast; ring))
      (by rw [pairOfEuc8_qOrth, hq01.2.2.2]; ext <;> (simp only [eisenPair, h3a, h3b]; push_cast; ring))
      (by
        have hf := congrArg Prod.fst hqu; have hs := congrArg Prod.snd hqu
        dsimp only at hf hs
        simp only [pairOfEuc8_qOrth, hq01.1, hq01.2.1, hq01.2.2.1]
        ext <;> (simp only [eisenPair]; push_cast; linarith))
    funext j; rcases hFin4 j with rfl | rfl | rfl | rfl
    · simp only [qActBinVec, ↓reduceIte, h1.1, hu'.1, hu'.2.1, hu'.2.2.1]
      have hne : (1 : ZMod 2) ≠ 0 := by decide
      have hne2 : (0 : ZMod 2) + 1 ≠ 0 := by decide
      simp only [ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, hne, hne2, add_zero]
      ext <;> (simp only [Prod.fst_add, Prod.snd_add]; push_cast; simp only [sub_eq_add_neg, CharTwo.neg_eq])
    · simp [qActBinVec, h1.2.1, hu'.2.1, hneg2]
    · simp [qActBinVec, h1.2.2.1, hu'.2.2.1, hneg2]
    · simp [qActBinVec, h1.2.2.2, hu'.2.2.2]
  · -- q = (1, 0): signs (-1, 1, -1, 1); sum = -u0 + u1 - u2 = 2*(a1 - a0)
    have h1 := l1ToF4_eq_of_coords (c6BlockLatticeL1_qOrth ((1 : ZMod 2), (0 : ZMod 2)) hu)
      (a0 := a1 - a0) (b0 := b1 - b0) (a1 := a1) (b1 := b1) (a2 := -a2) (b2 := -b2) (a3 := a3) (b3 := b3)
      (by rw [pairOfEuc8_qOrth, hq10.2.1]; ext <;> (simp only [eisenPair, h1a, h1b]; push_cast; ring))
      (by rw [pairOfEuc8_qOrth, hq10.2.2.1]; ext <;> (simp only [eisenPair, h2a, h2b]; push_cast; ring))
      (by rw [pairOfEuc8_qOrth, hq10.2.2.2]; ext <;> (simp only [eisenPair, h3a, h3b]; push_cast; ring))
      (by
        have hf := congrArg Prod.fst hqu; have hs := congrArg Prod.snd hqu
        dsimp only at hf hs
        simp only [pairOfEuc8_qOrth, hq10.1, hq10.2.1, hq10.2.2.1]
        ext <;> (simp only [eisenPair]; push_cast; linarith))
    funext j; rcases hFin4 j with rfl | rfl | rfl | rfl
    · simp only [qActBinVec, ↓reduceIte, h1.1, hu'.1, hu'.2.1, hu'.2.2.1]
      have hne : (1 : ZMod 2) ≠ 0 := by decide
      simp only [ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, hne, add_zero]
      ext <;> (simp only [Prod.fst_add, Prod.snd_add]; push_cast; simp only [sub_eq_add_neg, CharTwo.neg_eq]; ring_nf; simp [show (2 : ZMod 2) = 0 from rfl])
    · simp [qActBinVec, h1.2.1, hu'.2.1]
    · simp [qActBinVec, h1.2.2.1, hu'.2.2.1, hneg2]
    · simp [qActBinVec, h1.2.2.2, hu'.2.2.2]
  · -- q = (1, 1): signs (-1, -1, 1, 1); sum = -u0 - u1 + u2 = 2*(a2 - a0)
    have h1 := l1ToF4_eq_of_coords (c6BlockLatticeL1_qOrth ((1 : ZMod 2), (1 : ZMod 2)) hu)
      (a0 := a2 - a0) (b0 := b2 - b0) (a1 := -a1) (b1 := -b1) (a2 := a2) (b2 := b2) (a3 := a3) (b3 := b3)
      (by rw [pairOfEuc8_qOrth, hq11.2.1]; ext <;> (simp only [eisenPair, h1a, h1b]; push_cast; ring))
      (by rw [pairOfEuc8_qOrth, hq11.2.2.1]; ext <;> (simp only [eisenPair, h2a, h2b]; push_cast; ring))
      (by rw [pairOfEuc8_qOrth, hq11.2.2.2]; ext <;> (simp only [eisenPair, h3a, h3b]; push_cast; ring))
      (by
        have hf := congrArg Prod.fst hqu; have hs := congrArg Prod.snd hqu
        dsimp only at hf hs
        simp only [pairOfEuc8_qOrth, hq11.1, hq11.2.1, hq11.2.2.1]
        ext <;> (simp only [eisenPair]; push_cast; linarith))
    funext j; rcases hFin4 j with rfl | rfl | rfl | rfl
    · simp only [qActBinVec, ↓reduceIte, h1.1, hu'.1, hu'.2.1, hu'.2.2.1]
      have hne : (1 : ZMod 2) ≠ 0 := by decide
      have h0 : (1 : ZMod 2) + 1 = 0 := by decide
      simp only [ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, hne, h0, add_zero]
      ext <;> (simp only [Prod.fst_add, Prod.snd_add]; push_cast; simp only [sub_eq_add_neg, CharTwo.neg_eq]; ring_nf; simp [show (2 : ZMod 2) = 0 from rfl])
    · simp [qActBinVec, h1.2.1, hu'.2.1, hneg2]
    · simp [qActBinVec, h1.2.2.1, hu'.2.2.1]
    · simp [qActBinVec, h1.2.2.2, hu'.2.2.2]

end LebedevaOrbifolds.Proofs.C6Core
