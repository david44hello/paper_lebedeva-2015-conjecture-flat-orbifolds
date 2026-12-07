module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Basic
public import LebedevaOrbifolds.Defs.ExternalHyps
public import LebedevaOrbifolds.Defs.TorusAndDescent
public import LebedevaOrbifolds.Proofs.LaneBHelpers
public import LebedevaOrbifolds.Proofs.TorusAndCliff
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

/-!
# Proof of the Cyclotomic Component Bound (Lemma 2.8(2), C17)

This module proves `C17` (`lem_2_8_cyclotomic_bound_proved`):
for any `g ∈ G(Γ)` with `d = dim ker(g - I)` and characteristic polynomial `∏_j Φ_{k_j}(x)`
on `L₁ ⊗ ℚ = im((g - I)|_{L ⊗ ℚ})`, `c(g) ≤ ∏_j |Φ_{k_j}(1)| ≤ 2^{n-d}`,
with equality iff `Fix_T(g) ≠ ∅`, `g^2 = 1`, and `(g - I)L = (g - I)L₁`,
and `4 * c(g) ≤ 3 * 2^{n-d}` whenever `ord(g) > 2`.
-/

namespace LebedevaOrbifolds.Proofs

open LebedevaOrbifolds
open LebedevaOrbifolds.Proofs.LaneB

/-- Cyclic shift permutation `j ↦ (j + 1) mod m` on `Fin m`. -/
private def cycShiftPerm (m : ℕ) : Equiv.Perm (Fin m) :=
  match m with
  | 0 => Equiv.refl _
  | k + 1 =>
    { toFun := fun j => ⟨(j.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
      invFun := fun j => ⟨(j.1 + k) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
      left_inv := fun j => Fin.ext (by
        dsimp only
        have hj := j.2
        by_cases h : j.1 + 1 < k + 1
        · rw [Nat.mod_eq_of_lt h]
          have : j.1 + 1 + k = j.1 + (k + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · have hjeq : j.1 = k := by omega
          rw [hjeq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self k)])
      right_inv := fun j => Fin.ext (by
        dsimp only
        have hj := j.2
        by_cases h : j.1 = 0
        · rw [h, zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self k), Nat.mod_self]
        · have : j.1 + k = (j.1 - 1) + (k + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.1 - 1 < k + 1)]
          have h1 : j.1 - 1 + 1 = j.1 := by omega
          rw [h1, Nat.mod_eq_of_lt hj]) }

private theorem cycShiftPerm_val {m : ℕ} (hm : 0 < m) (j : Fin m) :
    (cycShiftPerm m j).1 = (j.1 + 1) % m := by
  cases m with
  | zero => omega
  | succ k => rfl

/-! ### 5. Cyclotomic Component Bound (Lemma 2.8(2), C17) -/

/-- Arithmetic bound `4 * m ≤ 3 * 2 ^ (m - 1)` for every `m ≥ 3`. -/
private theorem four_mul_le_three_mul_two_pow (m : ℕ) (hm : 3 ≤ m) :
    4 * m ≤ 3 * 2 ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 3
    · have hk2 : k = 2 := by omega
      subst hk2; norm_num
    · have hk3 : 3 ≤ k := by omega
      have h1 := ih hk3
      have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hsub, pow_succ]
      omega

/-- Elementary cyclotomic evaluation-at-1 bounds for `k ≥ 2`:
`|Φ_k(1)| ≤ 2^{φ(k)}`, with equality iff `k = 2`, and `4 * |Φ_k(1)| ≤ 3 * 2^{φ(k)}`
for all `k ≥ 3`. -/
theorem cyclotomic_eval_one_bounds (k : ℕ) (hk : 2 ≤ k) :
    ((Polynomial.cyclotomic k ℤ).eval 1).natAbs ≤ 2 ^ Nat.totient k ∧
    (((Polynomial.cyclotomic k ℤ).eval 1).natAbs = 2 ^ Nat.totient k ↔ k = 2) ∧
    (3 ≤ k → 4 * ((Polynomial.cyclotomic k ℤ).eval 1).natAbs ≤ 3 * 2 ^ Nat.totient k) := by
  by_cases hk2 : k = 2
  · subst hk2
    have hphi : Nat.totient 2 = 1 := by decide
    have heval : ((Polynomial.cyclotomic 2 ℤ).eval 1).natAbs = 2 := by
      rw [Polynomial.cyclotomic_two]; norm_num
    rw [hphi, heval]
    exact ⟨by omega, ⟨fun _ => rfl, fun _ => rfl⟩, fun h => by omega⟩
  · have hk3 : 3 ≤ k := by omega
    have hphi2 : 2 ≤ Nat.totient k := by
      have hpos : 0 < Nat.totient k := Nat.totient_pos.mpr (by omega)
      have heven : Even (Nat.totient k) := Nat.totient_even hk3
      rcases heven with ⟨r, hr⟩
      omega
    have h43 : 4 * ((Polynomial.cyclotomic k ℤ).eval 1).natAbs ≤ 3 * 2 ^ Nat.totient k := by
      by_cases hpp : IsPrimePow k
      · rw [isPrimePow_nat_iff] at hpp
        rcases hpp with ⟨p, a, hp, ha, rfl⟩
        have : Fact p.Prime := ⟨hp⟩
        rcases Nat.exists_eq_succ_of_ne_zero ha.ne' with ⟨b, rfl⟩
        have heval : (Polynomial.cyclotomic (p ^ (b + 1)) ℤ).eval 1 = (p : ℤ) :=
          Polynomial.eval_one_cyclotomic_prime_pow b
        rw [heval, Int.natAbs_natCast]
        by_cases hp2 : p = 2
        · subst hp2
          have hpow : 4 ≤ 2 ^ Nat.totient (2 ^ (b + 1)) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ Nat.totient (2 ^ (b + 1)) := Nat.pow_le_pow_right (by norm_num) hphi2
          change 4 * 2 ≤ 3 * 2 ^ Nat.totient (2 ^ (b + 1))
          omega
        · have hp3 : 3 ≤ p := by
            have := hp.two_le
            omega
          have hphi_ge : p - 1 ≤ Nat.totient (p ^ (b + 1)) := by
            rw [Nat.totient_prime_pow hp (Nat.succ_pos b)]
            have h1 : 1 ≤ p ^ b := Nat.one_le_pow _ _ hp.pos
            simpa using Nat.le_mul_of_pos_left (p - 1) h1
          have hpow : 2 ^ (p - 1) ≤ 2 ^ Nat.totient (p ^ (b + 1)) :=
            Nat.pow_le_pow_right (by norm_num) hphi_ge
          exact (four_mul_le_three_mul_two_pow p hp3).trans (Nat.mul_le_mul_left 3 hpow)
      · have heval : (Polynomial.cyclotomic k ℤ).eval 1 = 1 :=
          Polynomial.eval_one_cyclotomic_not_prime_pow (fun {p} hp r h => by
            rcases r.eq_zero_or_pos with rfl | hr
            · simp at h; omega
            · exact hpp ((isPrimePow_nat_iff _).mpr ⟨p, r, hp, hr, h⟩))
        rw [heval]
        have hpow : 4 ≤ 2 ^ Nat.totient k := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ Nat.totient k := Nat.pow_le_pow_right (by norm_num) hphi2
        norm_num
        omega
    have hlt : ((Polynomial.cyclotomic k ℤ).eval 1).natAbs < 2 ^ Nat.totient k := by
      have hpos : 0 < 2 ^ Nat.totient k := Nat.two_pow_pos _
      omega
    exact ⟨le_of_lt hlt, ⟨fun h => (ne_of_lt hlt h).elim, fun h => (hk2 h).elim⟩, fun _ => h43⟩

/-- Multiset product form of the cyclotomic evaluation-at-1 bounds. -/
theorem cyclotomic_multiset_bounds (ks : Multiset ℕ) (hks : ∀ k ∈ ks, 2 ≤ k) :
    (ks.map (fun k => ((Polynomial.cyclotomic k ℤ).eval 1).natAbs)).prod ≤
      2 ^ (ks.map Nat.totient).sum ∧
    ((ks.map (fun k => ((Polynomial.cyclotomic k ℤ).eval 1).natAbs)).prod =
      2 ^ (ks.map Nat.totient).sum ↔ ∀ k ∈ ks, k = 2) ∧
    ((∃ k ∈ ks, 3 ≤ k) →
      4 * (ks.map (fun k => ((Polynomial.cyclotomic k ℤ).eval 1).natAbs)).prod ≤
        3 * 2 ^ (ks.map Nat.totient).sum) := by
  induction ks using Multiset.induction_on with
  | empty =>
    simp
  | cons a s ih =>
    have ha2 : 2 ≤ a := hks a (Multiset.mem_cons_self a s)
    have hs2 : ∀ k ∈ s, 2 ≤ k := fun k hk => hks k (Multiset.mem_cons_of_mem hk)
    rcases ih hs2 with ⟨hs_le, hs_eq, hs_43⟩
    rcases cyclotomic_eval_one_bounds a ha2 with ⟨ha_le, ha_eq, ha_43⟩
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, pow_add]
    have hprod_le : ((Polynomial.cyclotomic a ℤ).eval 1).natAbs *
        (s.map (fun k => ((Polynomial.cyclotomic k ℤ).eval 1).natAbs)).prod ≤
        2 ^ Nat.totient a * 2 ^ (s.map Nat.totient).sum :=
      Nat.mul_le_mul ha_le hs_le
    refine ⟨hprod_le, ?_, ?_⟩
    · constructor
      · intro heq
        have ha_pos : 0 < 2 ^ Nat.totient a := Nat.two_pow_pos _
        have hs_pos : 0 < 2 ^ (s.map Nat.totient).sum := Nat.two_pow_pos _
        have ha_eq1 : ((Polynomial.cyclotomic a ℤ).eval 1).natAbs = 2 ^ Nat.totient a := by
          by_contra hne
          have hlt : ((Polynomial.cyclotomic a ℤ).eval 1).natAbs < 2 ^ Nat.totient a :=
            lt_of_le_of_ne ha_le hne
          have hstrict : ((Polynomial.cyclotomic a ℤ).eval 1).natAbs *
              (s.map (fun k => ((Polynomial.cyclotomic k ℤ).eval 1).natAbs)).prod <
              2 ^ Nat.totient a * 2 ^ (s.map Nat.totient).sum :=
            calc _ ≤ ((Polynomial.cyclotomic a ℤ).eval 1).natAbs * 2 ^ (s.map Nat.totient).sum :=
                    Nat.mul_le_mul_left _ hs_le
              _ < 2 ^ Nat.totient a * 2 ^ (s.map Nat.totient).sum :=
                    Nat.mul_lt_mul_of_pos_right hlt hs_pos
          omega
        have hs_eq1 : (s.map (fun k => ((Polynomial.cyclotomic k ℤ).eval 1).natAbs)).prod =
            2 ^ (s.map Nat.totient).sum := by
          rw [ha_eq1] at heq
          exact Nat.eq_of_mul_eq_mul_left ha_pos heq
        intro k hk
        rcases Multiset.mem_cons.mp hk with rfl | hks'
        · exact ha_eq.mp ha_eq1
        · exact hs_eq.mp hs_eq1 k hks'
      · intro hall
        rw [ha_eq.mpr (hall a (Multiset.mem_cons_self a s)),
          hs_eq.mpr (fun k hk => hall k (Multiset.mem_cons_of_mem hk))]
    · rintro ⟨k, hk, hk3⟩
      rcases Multiset.mem_cons.mp hk with rfl | hks'
      · calc 4 * (((Polynomial.cyclotomic k ℤ).eval 1).natAbs *
              (s.map (fun j => ((Polynomial.cyclotomic j ℤ).eval 1).natAbs)).prod)
            = (4 * ((Polynomial.cyclotomic k ℤ).eval 1).natAbs) *
              (s.map (fun j => ((Polynomial.cyclotomic j ℤ).eval 1).natAbs)).prod := by ring
          _ ≤ (3 * 2 ^ Nat.totient k) * 2 ^ (s.map Nat.totient).sum :=
              Nat.mul_le_mul (ha_43 hk3) hs_le
          _ = 3 * (2 ^ Nat.totient k * 2 ^ (s.map Nat.totient).sum) := by ring
      · calc 4 * (((Polynomial.cyclotomic a ℤ).eval 1).natAbs *
              (s.map (fun j => ((Polynomial.cyclotomic j ℤ).eval 1).natAbs)).prod)
            = ((Polynomial.cyclotomic a ℤ).eval 1).natAbs *
              (4 * (s.map (fun j => ((Polynomial.cyclotomic j ℤ).eval 1).natAbs)).prod) := by ring
          _ ≤ 2 ^ Nat.totient a * (3 * 2 ^ (s.map Nat.totient).sum) :=
              Nat.mul_le_mul ha_le (hs_43 ⟨k, hks', hk3⟩)
          _ = 3 * (2 ^ Nat.totient a * 2 ^ (s.map Nat.totient).sum) := by ring

/-- Any monic divisor of `∏_{k ∈ S} Φ_k(X)` in `ℚ[X]` (where `∀ k ∈ S, 1 ≤ k`) is itself
a product of cyclotomic polynomials `Φ_k` (`k ∈ S`). -/
theorem monic_dvd_cyclotomic_prod {S : Finset ℕ} (hS : ∀ k ∈ S, 1 ≤ k)
    {p : Polynomial ℚ} (hmon : p.Monic)
    (hdvd : p ∣ ∏ k ∈ S, Polynomial.cyclotomic k ℚ) :
    ∃ ks : Multiset ℕ, (∀ k ∈ ks, k ∈ S) ∧
      (ks.map (fun k => Polynomial.cyclotomic k ℚ)).prod = p := by
  induction S using Finset.induction_on generalizing p with
  | empty =>
    simp only [Finset.prod_empty, isUnit_iff_dvd_one.symm] at hdvd
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon (Polynomial.natDegree_eq_zero_of_isUnit hdvd)
    exact ⟨0, fun _ h => (Multiset.notMem_zero _ h).elim, hp1.symm⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    have ha1 : 1 ≤ a := hS a (Finset.mem_insert_self a s)
    have hs1 : ∀ k ∈ s, 1 ≤ k := fun k hk => hS k (Finset.mem_insert_of_mem hk)
    have hirr : Irreducible (Polynomial.cyclotomic a ℚ) := Polynomial.cyclotomic.irreducible_rat ha1
    have hmon_a : (Polynomial.cyclotomic a ℚ).Monic := Polynomial.cyclotomic.monic a ℚ
    by_cases hadvd : Polynomial.cyclotomic a ℚ ∣ p
    · rcases hadvd with ⟨q, rfl⟩
      have hq_mon : q.Monic := hmon_a.of_mul_monic_left hmon
      have hq_dvd : q ∣ ∏ k ∈ s, Polynomial.cyclotomic k ℚ :=
        (mul_dvd_mul_iff_left hirr.ne_zero).mp hdvd
      rcases ih hs1 hq_mon hq_dvd with ⟨ks, hks_mem, hks_eq⟩
      refine ⟨a ::ₘ ks, fun k hk => ?_, ?_⟩
      · rcases Multiset.mem_cons.mp hk with rfl | h
        · exact Finset.mem_insert_self k s
        · exact Finset.mem_insert_of_mem (hks_mem k h)
      · simp [hks_eq]
    · have hcop : IsCoprime (Polynomial.cyclotomic a ℚ) p :=
        hirr.coprime_iff_not_dvd.mpr hadvd
      have hp_dvd : p ∣ ∏ k ∈ s, Polynomial.cyclotomic k ℚ :=
        hcop.symm.dvd_of_dvd_mul_left hdvd
      rcases ih hs1 hmon hp_dvd with ⟨ks, hks_mem, hks_eq⟩
      exact ⟨ks, fun k hk => Finset.mem_insert_of_mem (hks_mem k hk), hks_eq⟩

/-- For a finite-order `ℚ`-linear endomorphism `T` (`T ^ m = 1`, `m ≥ 1`) with no nonzero fixed
vector (`ker(T - 1) = ⊥`), `T.charpoly` is a product of cyclotomic polynomials `Φ_k` (`k ≥ 2`),
their totients sum to `finrank ℚ V`, and `T * T ≠ 1` forces some `k ≥ 3`. -/
private theorem natDegree_prod_cyclotomic (ks : Multiset ℕ) :
    (ks.map (fun k => Polynomial.cyclotomic k ℚ)).prod.natDegree = (ks.map Nat.totient).sum := by
  induction ks using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have ha_mon : (Polynomial.cyclotomic a ℚ).Monic := Polynomial.cyclotomic.monic a ℚ
    have hs_ne : (s.map (fun k => Polynomial.cyclotomic k ℚ)).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      intro h0
      rcases Multiset.mem_map.mp h0 with ⟨k, _, hk⟩
      exact (Polynomial.cyclotomic.monic k ℚ).ne_zero hk
    rw [Polynomial.natDegree_mul ha_mon.ne_zero hs_ne, Polynomial.natDegree_cyclotomic, ih]

theorem charpoly_eq_cyclotomic_prod {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (T : Module.End ℚ V) {m : ℕ} (hm : 0 < m) (hTm : T ^ m = 1)
    (hfpf : ∀ v : V, T v = v → v = 0) :
    ∃ ks : Multiset ℕ,
      (∀ k ∈ ks, 2 ≤ k) ∧
      (ks.map (fun k => Polynomial.cyclotomic k ℚ)).prod = T.charpoly ∧
      (ks.map Nat.totient).sum = Module.finrank ℚ V ∧
      (T * T ≠ 1 → ∃ k ∈ ks, 3 ≤ k) := by
  -- Helper: strong induction on finrank ℚ V for the factorization
  suffices hfac : ∀ r : ℕ, ∀ {W : Type} [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
      (S : Module.End ℚ W), Module.finrank ℚ W ≤ r →
      S ^ m = 1 → (∀ w : W, S w = w → w = 0) →
      ∃ ks : Multiset ℕ,
        (∀ k ∈ ks, 2 ≤ k) ∧
        (ks.map (fun k => Polynomial.cyclotomic k ℚ)).prod = S.charpoly by
    rcases hfac (Module.finrank ℚ V) T le_rfl hTm hfpf with ⟨ks, hks2, hks_eq⟩
    have hdeg_sum : (ks.map Nat.totient).sum = Module.finrank ℚ V := by
      have hdeg := congrArg Polynomial.natDegree hks_eq
      rw [LinearMap.charpoly_natDegree] at hdeg
      have hprod_deg : (ks.map (fun k => Polynomial.cyclotomic k ℚ)).prod.natDegree =
          (ks.map Nat.totient).sum := natDegree_prod_cyclotomic ks
      rw [← hprod_deg, hdeg]
    refine ⟨ks, hks2, hks_eq, hdeg_sum, fun hT2 => ?_⟩
    by_contra hall
    push Not at hall
    have hall2 : ∀ k ∈ ks, k = 2 := fun k hk => by
      have h1 := hks2 k hk
      have h2 := hall k hk
      omega
    -- Then T.charpoly = (X + 1)^d, while minpoly ℚ T ∣ X^m - 1 (squarefree) and minpoly ℚ T ∣ T.charpoly
    have hchar_pow : T.charpoly = (Polynomial.cyclotomic 2 ℚ) ^ (Multiset.card ks) := by
      rw [← hks_eq]
      have hmap : ks.map (fun k => Polynomial.cyclotomic k ℚ) =
          Multiset.replicate (Multiset.card ks) (Polynomial.cyclotomic 2 ℚ) := by
        refine Multiset.eq_replicate.mpr ⟨by simp, fun p hp => ?_⟩
        rcases Multiset.mem_map.mp hp with ⟨k, hk, rfl⟩
        rw [hall2 k hk]
      rw [hmap, Multiset.prod_replicate]
    have hmin_dvd_char : minpoly ℚ T ∣ T.charpoly := LinearMap.minpoly_dvd_charpoly T
    have hmin_dvd_Xm : minpoly ℚ T ∣ (Polynomial.X ^ m - 1 : Polynomial ℚ) := by
      apply minpoly.dvd ℚ T
      simp [map_sub, map_pow, hTm]
    have hXm_eq : (Polynomial.X ^ m - 1 : Polynomial ℚ) =
        ∏ k ∈ m.divisors, Polynomial.cyclotomic k ℚ :=
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm ℚ).symm
    have hmin_mon : (minpoly ℚ T).Monic :=
      minpoly.monic (IsIntegral.of_finite ℚ T)
    rw [hXm_eq] at hmin_dvd_Xm
    rcases monic_dvd_cyclotomic_prod (fun k hk => Nat.pos_of_mem_divisors hk) hmin_mon hmin_dvd_Xm with
      ⟨ms, hms_mem, hms_eq⟩
    -- Every k ∈ ms must equal 2 (since Φ_k ∣ minpoly ∣ Φ_2^r and Φ_k, Φ_2 are irreducible)
    have hms_eq2 : ∀ k ∈ ms, k = 2 := by
      intro k hk
      have hkdvd : Polynomial.cyclotomic k ℚ ∣ (Polynomial.cyclotomic 2 ℚ) ^ (Multiset.card ks) := by
        rw [← hchar_pow]
        exact (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hk)).trans (hms_eq.symm ▸ hmin_dvd_char)
      have hk_pos : 1 ≤ k := Nat.pos_of_mem_divisors (hms_mem k hk)
      have hirr_k : Irreducible (Polynomial.cyclotomic k ℚ) := Polynomial.cyclotomic.irreducible_rat hk_pos
      have hirr_2 : Irreducible (Polynomial.cyclotomic 2 ℚ) := Polynomial.cyclotomic.irreducible_rat (by norm_num)
      have hkdvd2 : Polynomial.cyclotomic k ℚ ∣ Polynomial.cyclotomic 2 ℚ :=
        hirr_k.prime.dvd_of_dvd_pow hkdvd
      have hassoc : Associated (Polynomial.cyclotomic k ℚ) (Polynomial.cyclotomic 2 ℚ) :=
        hirr_k.associated_of_dvd hirr_2 hkdvd2
      have hpoly_eq : Polynomial.cyclotomic k ℚ = Polynomial.cyclotomic 2 ℚ :=
        Polynomial.eq_of_monic_of_associated (Polynomial.cyclotomic.monic k ℚ)
          (Polynomial.cyclotomic.monic 2 ℚ) hassoc
      have hdeg := congrArg Polynomial.natDegree hpoly_eq
      rw [Polynomial.natDegree_cyclotomic, Polynomial.natDegree_cyclotomic] at hdeg
      -- If k ≠ 2, totient k = 1 forces k = 1, impossible since Φ_1(1) = 0 ≠ 2 = Φ_2(1)
      have hval := congrArg (Polynomial.eval 1) hpoly_eq
      by_cases hk1 : k = 1
      · subst hk1; rw [Polynomial.cyclotomic_one, Polynomial.cyclotomic_two] at hval; norm_num at hval
      · have hphi1 : Nat.totient k = 1 := by
          have : Nat.totient 2 = 1 := by decide
          omega
        by_contra hk2
        have hk3 : 3 ≤ k := by omega
        have hev := Nat.totient_even hk3
        rcases hev with ⟨t, ht⟩
        omega
    -- Also X^m - 1 is squarefree (separable), so minpoly is squarefree, hence ms has card ≤ 1!
    have hsqf : Squarefree (Polynomial.X ^ m - 1 : Polynomial ℚ) := by
      have hsep : Polynomial.Separable (Polynomial.X ^ m - (1 : Polynomial ℚ)) := by
        rw [← Polynomial.C_1]
        exact Polynomial.separable_X_pow_sub_C 1 (by exact_mod_cast hm.ne') one_ne_zero
      exact hsep.squarefree
    have hmin_sqf : Squarefree (minpoly ℚ T) :=
      hsqf.squarefree_of_dvd (hXm_eq ▸ hmin_dvd_Xm)
    have hmin_dvd_phi2 : minpoly ℚ T ∣ Polynomial.cyclotomic 2 ℚ := by
      rw [← hms_eq]
      by_cases hms0 : ms = 0
      · rw [hms0]; simp
      · rcases Multiset.exists_mem_of_ne_zero hms0 with ⟨a, ha⟩
        rcases Multiset.exists_cons_of_mem ha with ⟨s', hs'⟩
        have ha2 : a = 2 := hms_eq2 a ha
        subst ha2
        by_cases hs'0 : s' = 0
        · rw [hs', hs'0]; simp
        · exfalso
          rcases Multiset.exists_mem_of_ne_zero hs'0 with ⟨b, hb⟩
          rcases Multiset.exists_cons_of_mem hb with ⟨s'', hs''⟩
          have hb2 : b = 2 := hms_eq2 b (hs'.symm ▸ Multiset.mem_cons_of_mem hb)
          subst hb2
          have hdvd2 : (Polynomial.cyclotomic 2 ℚ) * (Polynomial.cyclotomic 2 ℚ) ∣ minpoly ℚ T := by
            rw [← hms_eq, hs', hs'']
            simp only [Multiset.map_cons, Multiset.prod_cons]
            exact ⟨(s''.map (fun k => Polynomial.cyclotomic k ℚ)).prod, (mul_assoc _ _ _).symm⟩
          have hunit := hmin_sqf (Polynomial.cyclotomic 2 ℚ) hdvd2
          exact (Polynomial.cyclotomic.irreducible_rat (by norm_num : 0 < 2)).not_isUnit hunit
    -- Hence aeval T (X + 1) = 0, so T = -1, so T * T = 1!
    have hT_neg : T + 1 = 0 := by
      rcases hmin_dvd_phi2 with ⟨q, hq⟩
      have h0 : Polynomial.aeval T (Polynomial.cyclotomic 2 ℚ) = 0 := by
        rw [hq, map_mul, minpoly.aeval, zero_mul]
      rw [Polynomial.cyclotomic_two, map_add, Polynomial.aeval_X, map_one] at h0
      exact h0
    apply hT2
    have hTeq : T = -1 := eq_neg_of_add_eq_zero_left hT_neg
    rw [hTeq]; simp
  -- Prove hfac by induction on r
  intro r
  induction r with
  | zero =>
    intro W _ _ _ S hW _ _
    have h0 : Module.finrank ℚ W = 0 := Nat.eq_zero_of_le_zero hW
    have hsub : Subsingleton W := Module.finrank_zero_iff.mp h0
    refine ⟨0, fun _ h => (Multiset.notMem_zero _ h).elim, ?_⟩
    simp only [Multiset.map_zero, Multiset.prod_zero]
    have hdeg0 : S.charpoly.natDegree = 0 := by rw [LinearMap.charpoly_natDegree, h0]
    exact (Polynomial.eq_one_of_monic_natDegree_zero S.charpoly_monic hdeg0).symm
  | succ r ih =>
    intro W _ _ _ S hW hSm hSfpf
    by_cases hW0 : Module.finrank ℚ W = 0
    · exact ih S (by omega) hSm hSfpf
    · have hWpos : 0 < Module.finrank ℚ W := Nat.pos_of_ne_zero hW0
      have : Nontrivial W := Module.nontrivial_of_finrank_pos hWpos
      rcases exists_ne (0 : W) with ⟨v, hv0⟩
      -- Cyclic subspace generated by v under S
      let ev : Polynomial ℚ →ₗ[ℚ] W :=
        { toFun := fun p => Polynomial.aeval S p v
          map_add' := fun p q => by simp [map_add]
          map_smul' := fun c p => by simp [map_smul] }
      let C : Submodule ℚ W := LinearMap.range ev
      have hC_inv : ∀ w ∈ C, S w ∈ C := by
        rintro _ ⟨p, rfl⟩
        exact ⟨Polynomial.X * p, by simp [ev, map_mul]⟩
      -- Kernel of ev is a nonzero ideal in ℚ[X] containing X^m - 1
      let I : Ideal (Polynomial ℚ) :=
        { carrier := LinearMap.ker ev
          add_mem' := fun ha hb => Submodule.add_mem _ ha hb
          zero_mem' := Submodule.zero_mem _
          smul_mem' := fun q p hp => by
            change Polynomial.aeval S (q * p) v = 0
            rw [map_mul]
            change Polynomial.aeval S q (Polynomial.aeval S p v) = 0
            have hp0 : Polynomial.aeval S p v = 0 := hp
            rw [hp0, map_zero] }
      have hXm_mem : (Polynomial.X ^ m - 1 : Polynomial ℚ) ∈ I := by
        change Polynomial.aeval S (Polynomial.X ^ m - 1) v = 0
        simp [map_sub, map_pow, hSm]
      have hI_ne_bot : I ≠ ⊥ := by
        intro hbot
        have : (Polynomial.X ^ m - 1 : Polynomial ℚ) = 0 := by
          rwa [hbot, Submodule.mem_bot] at hXm_mem
        have hdeg := congrArg Polynomial.natDegree this
        rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
        omega
      let g0 := Submodule.IsPrincipal.generator I
      have hg0_ne : g0 ≠ 0 := by
        intro h0
        apply hI_ne_bot
        rw [← Submodule.IsPrincipal.span_singleton_generator I]
        change Ideal.span {g0} = ⊥
        rw [h0, Ideal.span_singleton_zero]
      let μ : Polynomial ℚ := Polynomial.C (g0.leadingCoeff⁻¹) * g0
      have hμ_mon : μ.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0_ne)]
      have hI_eq : I = Ideal.span {μ} := by
        have hspan := (Submodule.IsPrincipal.span_singleton_generator I).symm
        rw [hspan]
        apply Ideal.span_singleton_eq_span_singleton.mpr
        have hu : IsUnit (Polynomial.C (g0.leadingCoeff⁻¹)) :=
          Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0_ne)))
        exact associated_unit_mul_left g0 (Polynomial.C (g0.leadingCoeff⁻¹)) hu |>.symm
      have hμ_dvd_Xm : μ ∣ (Polynomial.X ^ m - 1 : Polynomial ℚ) := by
        rw [← Ideal.mem_span_singleton, ← hI_eq]
        exact hXm_mem
      have hμ_deg_pos : 0 < μ.natDegree := by
        by_contra h0
        have hd0 : μ.natDegree = 0 := by omega
        have hμ1 : μ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hμ_mon hd0
        have h1mem : (1 : Polynomial ℚ) ∈ I := by rw [hI_eq, hμ1]; exact Ideal.subset_span rfl
        have : v = 0 := by simpa [I, ev] using h1mem
        exact hv0 this
      -- Dimension of C equals μ.natDegree (basis v, S v, ..., S^{d-1} v)
      have hC_dim : Module.finrank ℚ C = μ.natDegree := by
        let bFun : Fin μ.natDegree → C := fun i => ⟨(S ^ i.1) v, ⟨Polynomial.X ^ i.1, by simp [ev]⟩⟩
        have hbLI : LinearIndependent ℚ bFun := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          let q : Polynomial ℚ := ∑ i : Fin μ.natDegree, Polynomial.C (c i) * Polynomial.X ^ i.1
          have hqI : q ∈ I := by
            change Polynomial.aeval S q v = 0
            simp only [q, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
              LinearMap.sum_apply]
            have hval := congrArg Subtype.val hc
            simpa [bFun, Submodule.coe_sum, Algebra.smul_def] using hval
          have hμ_dvd_q : μ ∣ q := by rwa [hI_eq, Ideal.mem_span_singleton] at hqI
          have hq0 : q = 0 := by
            by_contra hqne
            have hqdeg : q.natDegree < μ.natDegree := by
              have hle : q.natDegree ≤ μ.natDegree - 1 := by
                refine (Polynomial.natDegree_sum_le _ _).trans ?_
                rw [Finset.fold_max_le]
                refine ⟨Nat.zero_le _, fun i _ => ?_⟩
                refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
                rw [Polynomial.natDegree_X_pow]
                omega
              omega
            have hge := Polynomial.natDegree_le_of_dvd hμ_dvd_q hqne
            omega
          intro i
          have hcoeff : q.coeff i.1 = c i := by
            simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              mul_ite, mul_one, mul_zero]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; have : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm); simp [this]
            · intro h; exact (h (Finset.mem_univ i)).elim
          rw [hq0, Polynomial.coeff_zero] at hcoeff
          exact hcoeff.symm
        have hbSpan : Submodule.span ℚ (Set.range bFun) = ⊤ := by
          rw [eq_top_iff]
          rintro ⟨_, ⟨p, rfl⟩⟩ _
          let r_poly := p %ₘ μ
          have hr_eq : ev p = ev r_poly := by
            have hdiv := Polynomial.modByMonic_add_div p μ
            have hmem : μ * (p /ₘ μ) ∈ I := by
              rw [hI_eq, Ideal.mem_span_singleton]; exact dvd_mul_right _ _
            have h0 : ev (μ * (p /ₘ μ)) = 0 := hmem
            calc ev p = ev (r_poly + μ * (p /ₘ μ)) := by rw [hdiv]
              _ = ev r_poly + ev (μ * (p /ₘ μ)) := map_add ev _ _
              _ = ev r_poly := by rw [h0, add_zero]
          have hr_lt : r_poly.natDegree < μ.natDegree ∨ r_poly = 0 := by
            by_cases h0 : r_poly = 0
            · exact Or.inr h0
            · exact Or.inl (Polynomial.natDegree_modByMonic_lt p hμ_mon (by
                intro hμ1; rw [hμ1, Polynomial.natDegree_one] at hμ_deg_pos; omega))
          have hmem_span : (⟨ev r_poly, ⟨r_poly, rfl⟩⟩ : C) ∈ Submodule.span ℚ (Set.range bFun) := by
            rcases hr_lt with hlt | h0
            · have hr_sum : r_poly = ∑ i : Fin μ.natDegree,
                  Polynomial.C (r_poly.coeff i.1) * Polynomial.X ^ i.1 := by
                ext k
                simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                  mul_ite, mul_one, mul_zero]
                by_cases hk : k < μ.natDegree
                · rw [Finset.sum_eq_single ⟨k, hk⟩]
                  · simp
                  · intro j _ hjk
                    have hne : k ≠ j.1 := fun h => hjk (Fin.ext h.symm)
                    simp [hne]
                  · intro h; exact (h (Finset.mem_univ _)).elim
                · have hsum0 : ∑ x : Fin μ.natDegree, (if k = x.1 then r_poly.coeff x.1 else 0) = 0 :=
                    Finset.sum_eq_zero (fun j _ => by
                      have hne : k ≠ j.1 := by omega
                      simp [hne])
                  rw [hsum0]
                  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              have hceq : (⟨ev r_poly, ⟨r_poly, rfl⟩⟩ : C) =
                  ∑ i : Fin μ.natDegree, r_poly.coeff i.1 • bFun i := by
                apply Subtype.ext
                conv_lhs => rw [hr_sum]
                simp [ev, bFun, map_sum]
              rw [hceq]
              exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
            · rw [h0]; have hzero : (⟨ev 0, ⟨0, rfl⟩⟩ : C) = 0 := Subtype.ext (map_zero ev); rw [hzero]; exact Submodule.zero_mem _
          have heq_sub : (⟨ev p, ⟨p, rfl⟩⟩ : C) = ⟨ev r_poly, ⟨r_poly, rfl⟩⟩ := Subtype.ext hr_eq
          rwa [heq_sub]
        let bC : Module.Basis (Fin μ.natDegree) ℚ C := Module.Basis.mk hbLI hbSpan.ge
        rw [Module.finrank_eq_card_basis bC, Fintype.card_fin]
      -- charpoly (S|_C) = μ
      let SC : Module.End ℚ C := S.restrict hC_inv
      have hSC_charpoly : SC.charpoly = μ := by
        have hmin_dvd : minpoly ℚ SC ∣ SC.charpoly := LinearMap.minpoly_dvd_charpoly SC
        have hμ_dvd_min : μ ∣ minpoly ℚ SC := by
          rw [← Ideal.mem_span_singleton, ← hI_eq]
          change Polynomial.aeval S (minpoly ℚ SC) v = 0
          have hvC : v ∈ C := ⟨1, by simp [ev]⟩
          have h0 : Polynomial.aeval SC (minpoly ℚ SC) ⟨v, hvC⟩ = 0 := by
            rw [minpoly.aeval]; rfl
          have haeval_sub : ∀ p : Polynomial ℚ,
              (Polynomial.aeval SC p ⟨v, hvC⟩ : W) = Polynomial.aeval S p v := fun p => by
            induction p using Polynomial.induction_on' with
            | add p q hp hq => simp [map_add, hp, hq]
            | monomial k a =>
              have hpow : ∀ t : ℕ, ((SC ^ t) ⟨v, hvC⟩ : W) = (S ^ t) v := fun t => by
                induction t with
                | zero => rfl
                | succ t iht =>
                  rw [pow_succ', pow_succ']
                  change S ((SC ^ t) ⟨v, hvC⟩ : W) = S ((S ^ t) v)
                  rw [iht]
              simp [hpow]
          rw [← haeval_sub]
          exact congrArg Subtype.val h0
        have hμ_dvd_char : μ ∣ SC.charpoly := hμ_dvd_min.trans hmin_dvd
        have hdeg_eq : μ.natDegree = SC.charpoly.natDegree := by
          rw [LinearMap.charpoly_natDegree, hC_dim]
        rcases hμ_dvd_char with ⟨q, hq⟩
        have hq_mon : q.Monic := hμ_mon.of_mul_monic_left (hq ▸ SC.charpoly_monic)
        have hq_deg : q.natDegree = 0 := by
          have := congrArg Polynomial.natDegree hq
          rw [Polynomial.natDegree_mul hμ_mon.ne_zero hq_mon.ne_zero] at this
          omega
        have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hq_deg
        rw [hq, hq1, mul_one]
      -- Maschke S-invariant complement C' of C via Reynolds averaging
      rcases Submodule.exists_isCompl C with ⟨U, hCU⟩
      let π : W →ₗ[ℚ] W := C.subtype.comp (Submodule.projectionOnto C U hCU)
      let P : W →ₗ[ℚ] W := ((m : ℚ)⁻¹) • ∑ j : Fin m, (S ^ (m - j.1)).comp (π.comp (S ^ j.1))
      have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
      have hP_range : ∀ w : W, P w ∈ C := fun w => by
        dsimp only [P]
        rw [LinearMap.smul_apply, LinearMap.sum_apply]
        apply Submodule.smul_mem
        apply Submodule.sum_mem
        intro j _
        have hpow_inv : ∀ t : ℕ, ∀ u ∈ C, (S ^ t) u ∈ C := fun t => by
          induction t with
          | zero => intro u hu; exact hu
          | succ t iht => intro u hu; rw [pow_succ']; exact hC_inv _ (iht u hu)
        exact hpow_inv (m - j.1) _ (Submodule.projectionOnto C U hCU ((S ^ j.1) w)).2
      have hP_fix : ∀ w ∈ C, P w = w := fun w hw => by
        dsimp only [P]
        rw [LinearMap.smul_apply, LinearMap.sum_apply]
        have hpow_inv : ∀ t : ℕ, ∀ u ∈ C, (S ^ t) u ∈ C := fun t => by
          induction t with
          | zero => intro u hu; exact hu
          | succ t iht => intro u hu; rw [pow_succ']; exact hC_inv _ (iht u hu)
        have hterm : ∀ j : Fin m, (S ^ (m - j.1)) (π ((S ^ j.1) w)) = w := fun j => by
          have hSj : (S ^ j.1) w ∈ C := hpow_inv j.1 w hw
          have hπ : π ((S ^ j.1) w) = (S ^ j.1) w := by
            change (Submodule.projectionOnto C U hCU ((S ^ j.1) w) : W) = (S ^ j.1) w
            have h1 := Submodule.projectionOnto_apply_left hCU (⟨(S ^ j.1) w, hSj⟩ : C)
            exact congrArg Subtype.val h1
          rw [hπ]
          change ((S ^ (m - j.1)) * (S ^ j.1)) w = w
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt j.2), hSm]
          rfl
        simp_rw [LinearMap.comp_apply, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
      have hP_comm : ∀ w : W, P (S w) = S (P w) := fun w => by
        dsimp only [P]
        rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.sum_apply,
          LinearMap.sum_apply, map_sum]
        congr 1
        let σ : Equiv.Perm (Fin m) := cycShiftPerm m
        refine Fintype.sum_equiv σ _ _ (fun j => ?_)
        have hSmod : ∀ a : ℕ, S ^ a = S ^ (a % m) := fun a => by
          conv_lhs => rw [← Nat.div_add_mod a m]
          rw [pow_add, pow_mul, hSm, one_pow, one_mul]
        have hσval : (σ j).1 = (j.1 + 1) % m := cycShiftPerm_val hm j
        have h1 : (S ^ j.1) (S w) = (S ^ (σ j).1) w := by
          change (S ^ j.1 * S) w = (S ^ (σ j).1) w
          rw [← pow_succ, hσval, hSmod (j.1 + 1)]
        have h2 : S ^ (m - j.1) = S * S ^ (m - (σ j).1) := by
          rw [← pow_succ']
          have heq_mod : (m - j.1) % m = (m - (σ j).1 + 1) % m := by
            rw [hσval]
            by_cases hlast : j.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hlast]
              have : m - (j.1 + 1) + 1 = m - j.1 := by omega
              rw [this]
            · have hj : j.1 + 1 = m := by omega
              rw [hj, Nat.mod_self, Nat.sub_zero]
              have h1 : m - j.1 = 1 := by omega
              rw [h1, Nat.add_mod_left]
          rw [hSmod (m - j.1), hSmod (m - (σ j).1 + 1), heq_mod]
        simp only [LinearMap.comp_apply]
        rw [h1, h2]
        rfl
      let C' : Submodule ℚ W := LinearMap.ker P
      have hC'_inv : ∀ w ∈ C', S w ∈ C' := fun w hw => by
        change P (S w) = 0
        rw [hP_comm w]
        have hw0 : P w = 0 := hw
        rw [hw0, map_zero]
      have hCompl : IsCompl C C' := by
        rw [isCompl_iff, disjoint_iff, codisjoint_iff]
        constructor
        · rw [eq_bot_iff]
          rintro w ⟨hwC, hwC'⟩
          have h1 : P w = w := hP_fix w hwC
          have h2 : P w = 0 := hwC'
          rw [Submodule.mem_bot, ← h1, h2]
        · rw [eq_top_iff]
          intro w _
          have hdecomp : w = P w + (w - P w) := by abel
          rw [hdecomp]
          refine Submodule.add_mem _ (Submodule.mem_sup_left (hP_range w))
            (Submodule.mem_sup_right ?_)
          change P (w - P w) = 0
          rw [map_sub, hP_fix (P w) (hP_range w), sub_self]
      -- Block-diagonal charpoly split via C × C' ≃ₗ[ℚ] W
      let SC' : Module.End ℚ C' := S.restrict hC'_inv
      let eProd : (C × C') ≃ₗ[ℚ] W := Submodule.prodEquivOfIsCompl C C' hCompl
      have hconj : eProd.symm.conj S = LinearMap.prodMap SC SC' := by
        apply LinearMap.ext
        rintro ⟨a, b⟩
        apply eProd.injective
        change eProd (eProd.symm (S (eProd (a, b)))) = eProd (SC a, SC' b)
        rw [eProd.apply_symm_apply]
        exact map_add S a.1 b.1
      have hchar_split : S.charpoly = μ * SC'.charpoly := by
        have h1 : S.charpoly = (eProd.symm.conj S).charpoly := (eProd.symm.charpoly_conj S).symm
        rw [h1, hconj, LinearMap.charpoly_prodMap, hSC_charpoly]
      -- Factor μ into cyclotomic polynomials
      have hXm_eq : (Polynomial.X ^ m - 1 : Polynomial ℚ) =
          ∏ k ∈ m.divisors, Polynomial.cyclotomic k ℚ :=
        (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm ℚ).symm
      rw [hXm_eq] at hμ_dvd_Xm
      rcases monic_dvd_cyclotomic_prod (fun k hk => Nat.pos_of_mem_divisors hk) hμ_mon hμ_dvd_Xm with
        ⟨ks₁, hks₁_mem, hks₁_eq⟩
      have hks₁_ge2 : ∀ k ∈ ks₁, 2 ≤ k := by
        intro k hk
        have hkpos : 1 ≤ k := Nat.pos_of_mem_divisors (hks₁_mem k hk)
        by_contra hlt2
        have hk1 : k = 1 := by omega
        subst hk1
        have hμ1 : μ.eval 1 = 0 := by
          rw [← hks₁_eq]
          have hmem : Polynomial.cyclotomic 1 ℚ ∈ ks₁.map (fun j => Polynomial.cyclotomic j ℚ) :=
            Multiset.mem_map_of_mem _ hk
          rcases Multiset.dvd_prod hmem with ⟨q, hq⟩
          rw [hq, Polynomial.eval_mul, Polynomial.cyclotomic_one]
          simp
        -- But μ = SC.charpoly, so SC.charpoly.eval 1 = det(1 - SC) = 0, contradicting hfpf!
        let fSC : Module.End ℚ C := LinearMap.id - SC
        have hdet0 : LinearMap.det fSC = 0 := by
          have h := LinearMap.eval_charpoly SC 1
          rw [hSC_charpoly, hμ1, map_one] at h
          exact h.symm
        have hnot_inj : ¬ Function.Injective fSC := by
          intro hinj
          have hsurj : Function.Surjective fSC := LinearMap.injective_iff_surjective.mp hinj
          let eqv : C ≃ₗ[ℚ] C := LinearEquiv.ofBijective fSC ⟨hinj, hsurj⟩
          have h1 : LinearMap.det eqv.symm.toLinearMap * LinearMap.det fSC = 1 := by
            rw [← LinearMap.det_comp]
            have hcomp : eqv.symm.toLinearMap.comp fSC = LinearMap.id := by
              apply LinearMap.ext; intro x; exact eqv.symm_apply_apply x
            rw [hcomp, LinearMap.det_id]
          rw [hdet0, mul_zero] at h1
          exact zero_ne_one h1
        have hker_ne : ∃ u : C, fSC u = 0 ∧ u ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hnot_inj
          exact (injective_iff_map_eq_zero fSC).mpr hall
        rcases hker_ne with ⟨u, hu0, hune⟩
        have hSu : S u.1 = u.1 := by
          have h1 : u.1 - S u.1 = 0 := congrArg Subtype.val hu0
          exact (sub_eq_zero.mp h1).symm
        exact hune (Subtype.ext (hSfpf u.1 hSu))
      -- Apply IH to SC' on C' (strictly smaller finrank since μ.natDegree ≥ 1!)
      have hC'_dim : Module.finrank ℚ C' ≤ r := by
        have hsum := Submodule.finrank_add_eq_of_isCompl hCompl
        rw [hC_dim] at hsum
        omega
      have hSC'm : SC' ^ m = 1 := by
        apply LinearMap.ext; intro w
        apply Subtype.ext
        have hpow : ∀ t : ℕ, ((SC' ^ t) w : W) = (S ^ t) w.1 := fun t => by
          induction t with
          | zero => rfl
          | succ t iht => rw [pow_succ', pow_succ']; change S ((SC' ^ t) w : W) = S ((S ^ t) w.1); rw [iht]
        rw [hpow, hSm]; rfl
      have hSC'fpf : ∀ w : C', SC' w = w → w = 0 := fun w hw =>
        Subtype.ext (hSfpf w.1 (congrArg Subtype.val hw))
      rcases ih SC' hC'_dim hSC'm hSC'fpf with ⟨ks₂, hks₂_ge2, hks₂_eq⟩
      refine ⟨ks₁ + ks₂, fun k hk => ?_, ?_⟩
      · rcases Multiset.mem_add.mp hk with h1 | h2
        · exact hks₁_ge2 k h1
        · exact hks₂_ge2 k h2
      · rw [Multiset.map_add, Multiset.prod_add, hks₁_eq, hks₂_eq, hchar_split.symm]

/-- The `ℚ`-dimension of `ker((g - I)|_{V_ℚ})` equals `dim_ℝ pointFixSubspace ⟨g⟩`. -/
theorem finrank_ker_pointGroupQMap_sub_id {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hΓ : IsCocompactCryst Γ) (g : pointGroup Γ) :
    Module.finrank ℚ (LinearMap.ker (pointGroupQMap Γ g - LinearMap.id)) =
      Module.finrank ℝ (pointFixSubspace (Subgroup.closure ({g} : Set (pointGroup Γ)))) := by
  have hfinV := rationalSpace_finite_and_finrank hΓ
  have : Module.Finite ℚ (rationalSpace Γ) := hfinV.1
  have : Finite (pointGroup Γ) := hΓ.2.2.to_subtype
  have hord_pos : 0 < orderOf g := orderOf_pos g
  let m := orderOf g
  let Kℚ := LinearMap.ker (pointGroupQMap Γ g - LinearMap.id)
  let Vfix := pointFixSubspace (Subgroup.closure ({g} : Set (pointGroup Γ)))
  have hmem_Vfix : ∀ v : Euc n, v ∈ Vfix ↔ g.1 v = v := fun v => by
    constructor
    · intro hv; exact hv g (Subgroup.subset_closure rfl)
    · intro hv h hh
      refine Subgroup.closure_induction (p := fun x _ => x.1 v = v)
        (fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact hv)
        rfl
        (fun x y _ _ hx hy => by change x.1 (y.1 v) = v; rw [hy, hx])
        (fun x _ hx => by
          change x.1⁻¹ v = v
          calc x.1⁻¹ v = x.1⁻¹ (x.1 v) := by rw [hx]
            _ = v := x.1.symm_apply_apply v)
        hh
  let bK := Module.finBasis ℚ Kℚ
  let d := Module.finrank ℚ Kℚ
  let v : Fin d → Vfix := fun i =>
    ⟨(bK i).1.1, (hmem_Vfix _).mpr (by
      have h0 : pointGroupQMap Γ g (bK i).1 - (bK i).1 = 0 := (bK i).2
      exact congrArg Subtype.val (sub_eq_zero.mp h0))⟩
  rcases exists_latticeBasis_of_cocompact hΓ with ⟨bL, hbL⟩
  have hliR : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro r hr
    have hrat_coord : ∀ x ∈ rationalSpace Γ, ∀ j : Fin n, ∃ q : ℚ, bL.repr x j = (q : ℝ) := by
      intro x hx
      refine Submodule.span_induction
        (p := fun w _ => ∀ j : Fin n, ∃ q : ℚ, bL.repr w j = (q : ℝ))
        (fun w hw j => by rcases (hbL w).mp hw j with ⟨k, hk⟩; exact ⟨(k : ℚ), by simpa using hk⟩)
        (fun j => ⟨0, by simp⟩)
        (fun a b _ _ ha hb j => by
          rcases ha j with ⟨q₁, hq₁⟩; rcases hb j with ⟨q₂, hq₂⟩
          exact ⟨q₁ + q₂, by simp [map_add, hq₁, hq₂]⟩)
        (fun c a _ ha j => by
          rcases ha j with ⟨q, hq⟩
          exact ⟨c * q, by
            rw [← Rat.cast_smul_eq_qsmul ℝ c a, map_smul, Finsupp.coe_smul, Pi.smul_apply,
              smul_eq_mul, hq]; push_cast; ring⟩)
        hx
    choose A hA using fun (i : Fin d) => hrat_coord (v i).1 (bK i).1.2
    have hA_inj : Function.Injective (Matrix.mulVec (Matrix.of (fun j i => A i j))) := by
      intro c₁ c₂ hceq
      have hdiff : Matrix.mulVec (Matrix.of (fun j i => A i j)) (c₁ - c₂) = 0 := by
        rw [Matrix.mulVec_sub, hceq, sub_self]
      have hsum0 : ∑ i : Fin d, (c₁ i - c₂ i) • bK i = 0 := by
        apply Subtype.ext; apply Subtype.ext
        apply bL.repr.injective
        ext j
        have hj := congrArg (fun f : Fin n → ℚ => f j) hdiff
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.zero_apply] at hj
        have hrepr : bL.repr (∑ i : Fin d, (c₁ i - c₂ i) • bK i : Kℚ).1.1 j =
            ((∑ i : Fin d, A i j * (c₁ i - c₂ i) : ℚ) : ℝ) := by
          have hval : (∑ i : Fin d, (c₁ i - c₂ i) • bK i : Kℚ).1.1 =
              ∑ i : Fin d, ((c₁ i - c₂ i : ℚ) : ℝ) • (v i).1 := by
            simp only [Submodule.coe_sum, Submodule.coe_smul, v]
            apply Finset.sum_congr rfl
            intro i _
            exact (Rat.cast_smul_eq_qsmul ℝ (c₁ i - c₂ i) (bK i).1.1).symm
          rw [hval, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
          push_cast
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hA i j]; ring
        rw [hrepr, hj]; simp
      have h0 := Fintype.linearIndependent_iff.mp bK.linearIndependent (fun i => c₁ i - c₂ i) hsum0
      ext i; exact sub_eq_zero.mp (h0 i)
    let Mℚ : (Fin d → ℚ) →ₗ[ℚ] (Fin n → ℚ) := Matrix.mulVecLin (Matrix.of (fun j i => A i j))
    rcases Mℚ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA_inj) with ⟨Lℚ, hLℚ⟩
    let B := LinearMap.toMatrix' Lℚ
    have hBA : B * Matrix.of (fun j i => A i j) = 1 := by
      have h1 : LinearMap.toMatrix' (Lℚ.comp Mℚ) = 1 := by rw [hLℚ]; simp
      rw [LinearMap.toMatrix'_comp] at h1
      have hM : LinearMap.toMatrix' Mℚ = Matrix.of (fun j i => A i j) := by
        ext j i
        simp [Mℚ, LinearMap.toMatrix'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hM] at h1; exact h1
    have hMℝ_r : Matrix.mulVec (Matrix.of (fun j i => (A i j : ℝ))) r = 0 := by
      ext j
      have hj := congrArg (fun w : Vfix => bL.repr w.1 j) hr
      have hval : (∑ i : Fin d, r i • v i : Vfix).1 = ∑ i : Fin d, r i • (v i).1 := by
        simp
      rw [hval, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, ZeroMemClass.coe_zero,
        map_zero, Finsupp.zero_apply] at hj
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      have hsum : (∑ i : Fin d, (A i j : ℝ) * r i) =
          ∑ i : Fin d, (bL.repr (r i • (v i).1)) j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hA i j, mul_comm]
      rw [hsum, hj]
    have hB_cast : (B.map (algebraMap ℚ ℝ)) * Matrix.of (fun j i => (A i j : ℝ)) = 1 := by
      have h := congrArg (Matrix.map · (algebraMap ℚ ℝ)) hBA
      rw [Matrix.map_mul, Matrix.map_one (algebraMap ℚ ℝ) (map_zero _) (map_one _)] at h
      have hA_map : (Matrix.of (fun j i => A i j)).map (algebraMap ℚ ℝ) =
          Matrix.of (fun j i => (A i j : ℝ)) := by ext j i; rfl
      rwa [hA_map] at h
    have hr0 : r = 0 := by
      calc r = Matrix.mulVec 1 r := (Matrix.one_mulVec r).symm
        _ = Matrix.mulVec ((B.map (algebraMap ℚ ℝ)) * Matrix.of (fun j i => (A i j : ℝ))) r := by rw [hB_cast]
        _ = Matrix.mulVec (B.map (algebraMap ℚ ℝ)) (Matrix.mulVec (Matrix.of (fun j i => (A i j : ℝ))) r) := by
            rw [Matrix.mulVec_mulVec]
        _ = Matrix.mulVec (B.map (algebraMap ℚ ℝ)) 0 := by rw [hMℝ_r]
        _ = 0 := Matrix.mulVec_zero _
    intro i; exact congrArg (fun f => f i) hr0
  have hspanR : Submodule.span ℝ (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hord_pos.ne'
    have hgm : g.1 ^ m = 1 := by
      have h1 : g ^ m = 1 := pow_orderOf_eq_one g
      exact congrArg Subtype.val h1
    let avg : Euc n → Euc n := fun w => ((m : ℝ)⁻¹) • ∑ j : Fin m, (g.1 ^ j.1) w
    have havg_fix : ∀ w, g.1 (avg w) = avg w := fun w => by
      dsimp only [avg]
      rw [map_smul, map_sum]
      congr 1
      let σ : Equiv.Perm (Fin m) := cycShiftPerm m
      refine Fintype.sum_equiv σ _ _ (fun j => ?_)
      have hσval : (σ j).1 = (j.1 + 1) % m := cycShiftPerm_val hord_pos j
      change (g.1 * g.1 ^ j.1) w = (g.1 ^ (σ j).1) w
      rw [← pow_succ', hσval]
      conv_lhs => rw [← Nat.div_add_mod (j.1 + 1) m]
      rw [pow_add, pow_mul, hgm, one_pow, one_mul]
    have havg_self : avg x = x := by
      dsimp only [avg]
      have hgx : g.1 x = x := (hmem_Vfix x).mp hx
      have hpowx : ∀ t : ℕ, (g.1 ^ t) x = x := fun t => by
        induction t with
        | zero => rfl
        | succ t iht => rw [pow_succ']; change g.1 ((g.1 ^ t) x) = x; rw [iht, hgx]
      simp_rw [hpowx, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
    have havg_rat : ∀ j : Fin n, avg (bL j) ∈ rationalSpace Γ := fun j => by
      have hbj : bL j ∈ transLattice Γ := by
        rw [hbL]; intro k; by_cases hkj : k = j
        · subst hkj; exact ⟨1, by simp⟩
        · exact ⟨0, by simp [hkj]⟩
      have hpow_rat : ∀ t : ℕ, (g.1 ^ t) (bL j) ∈ transLattice Γ := fun t => by
        have hgt : g.1 ^ t ∈ pointGroup Γ := Subgroup.pow_mem _ g.2 t
        rcases hgt with ⟨γ, hγΓ, hγeq⟩
        rw [← hγeq]
        exact linearPart_mem_transLattice (γ := ⟨γ, hγΓ⟩) hbj
      have hsum_rat : (∑ i : Fin m, (g.1 ^ i.1) (bL j)) ∈ rationalSpace Γ :=
        Submodule.sum_mem _ (fun i _ => Submodule.subset_span (hpow_rat i.1))
      have hq : avg (bL j) = ((m : ℚ)⁻¹) • ∑ i : Fin m, (g.1 ^ i.1) (bL j) := by
        dsimp only [avg]; rw [← Rat.cast_smul_eq_qsmul ℝ]; simp
      rw [hq]
      exact Submodule.smul_mem _ _ hsum_rat
    have havg_mem : ∀ j : Fin n, (⟨avg (bL j), (hmem_Vfix _).mpr (havg_fix (bL j))⟩ : Vfix) ∈
        Submodule.span ℝ (Set.range v) := fun j => by
      let u : Kℚ := ⟨⟨avg (bL j), havg_rat j⟩, by
        change pointGroupQMap Γ g ⟨avg (bL j), havg_rat j⟩ - ⟨avg (bL j), havg_rat j⟩ = 0
        rw [sub_eq_zero]; exact Subtype.ext (havg_fix (bL j))⟩
      have hu_eq : (⟨avg (bL j), (hmem_Vfix _).mpr (havg_fix (bL j))⟩ : Vfix) =
          ∑ i : Fin d, ((bK.repr u i : ℚ) : ℝ) • v i := by
        apply Subtype.ext
        have h1 := congrArg (fun z : Kℚ => z.1.1) (bK.sum_repr u)
        change u.1.1 = (∑ i : Fin d, ((bK.repr u i : ℚ) : ℝ) • v i : Vfix).1
        rw [← h1]
        simp only [Submodule.coe_sum, Submodule.coe_smul, v]
        apply Finset.sum_congr rfl
        intro i _
        exact (Rat.cast_smul_eq_qsmul ℝ (bK.repr u i) (bK i).1.1).symm
      rw [hu_eq]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have hx_eq : (⟨x, hx⟩ : Vfix) =
        ∑ j : Fin n, bL.repr x j • (⟨avg (bL j), (hmem_Vfix _).mpr (havg_fix (bL j))⟩ : Vfix) := by
      apply Subtype.ext
      change x = (∑ j : Fin n, bL.repr x j • (⟨avg (bL j), (hmem_Vfix _).mpr (havg_fix (bL j))⟩ : Vfix)).1
      calc x = avg x := havg_self.symm
        _ = avg (∑ j : Fin n, bL.repr x j • bL j) := by rw [bL.sum_repr x]
        _ = ((m : ℝ)⁻¹) • ∑ i : Fin m, ∑ j : Fin n, bL.repr x j • (g.1 ^ i.1) (bL j) := by
            simp only [avg, map_sum, map_smul]
        _ = ∑ j : Fin n, bL.repr x j • avg (bL j) := by
            rw [Finset.sum_comm, Finset.smul_sum]
            apply Finset.sum_congr rfl
            intro j _
            simp only [avg, Finset.smul_sum]
            apply Finset.sum_congr rfl
            intro i _; rw [smul_comm]
        _ = (∑ j : Fin n, bL.repr x j • (⟨avg (bL j), (hmem_Vfix _).mpr (havg_fix (bL j))⟩ : Vfix)).1 := by
            simp
    rw [hx_eq]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (havg_mem j))
  let bR : Module.Basis (Fin d) ℝ Vfix := Module.Basis.mk hliR hspanR.ge
  rw [Module.finrank_eq_card_basis bR, Fintype.card_fin]

/-- The sublattice `L₁ = L ∩ (g - I)(ℝ^n)` as an `AddSubgroup (Euc n)`. -/
private def L1AddSubgroup {n : ℕ} (Γ : Subgroup (EucIsom n)) (g : pointGroup Γ) :
    AddSubgroup (Euc n) where
  carrier := {v ∈ transLattice Γ | ∃ w : Euc n, g.1 w - w = v}
  zero_mem' := ⟨(transLattice Γ).zero_mem, ⟨0, by simp⟩⟩
  add_mem' {a b} := fun ⟨haL, wa, hwa⟩ ⟨hbL, wb, hwb⟩ =>
    ⟨(transLattice Γ).add_mem haL hbL, ⟨wa + wb, by rw [map_add, ← hwa, ← hwb]; abel⟩⟩
  neg_mem' {a} := fun ⟨haL, wa, hwa⟩ =>
    ⟨(transLattice Γ).neg_mem haL, ⟨-wa, by rw [map_neg, ← hwa]; abel⟩⟩

/-- Image `(g - I)(L)` viewed as a subgroup of `L₁ = L ∩ (g - I)(ℝ^n)`. -/
private def imgLSubgroup {n : ℕ} (Γ : Subgroup (EucIsom n)) (g : pointGroup Γ) :
    AddSubgroup (L1AddSubgroup Γ g).toIntSubmodule where
  carrier := {u | ∃ v ∈ transLattice Γ, g.1 v - v = u.1}
  zero_mem' := ⟨0, (transLattice Γ).zero_mem, by simp⟩
  add_mem' {a b} := fun ⟨va, hva, hea⟩ ⟨vb, hvb, heb⟩ =>
    ⟨va + vb, (transLattice Γ).add_mem hva hvb, by
      rw [Submodule.coe_add, map_add, ← hea, ← heb]; abel⟩
  neg_mem' {a} := fun ⟨va, hva, hea⟩ =>
    ⟨-va, (transLattice Γ).neg_mem hva, by
      rw [Submodule.coe_neg, map_neg, ← hea]; abel⟩

private theorem pointGroupQMap_pow_val {n : ℕ} {Γ : Subgroup (EucIsom n)} (g : pointGroup Γ)
    (u : rationalSpace Γ) :
    ∀ t : ℕ, (((pointGroupQMap Γ g) ^ t) u : Euc n) = (g.1 ^ t) u.1 := fun t => by
  induction t with
  | zero => rfl
  | succ t iht =>
    rw [pow_succ', pow_succ']
    change g.1 (((pointGroupQMap Γ g) ^ t) u : Euc n) = g.1 ((g.1 ^ t) u.1)
    rw [iht]

private theorem sub_pow_mem_imSubspaceQ {n : ℕ} {Γ : Subgroup (EucIsom n)} (g : pointGroup Γ)
    (vQ : rationalSpace Γ) :
    ∀ t : ℕ, vQ - ((pointGroupQMap Γ g) ^ t) vQ ∈ imSubspaceQ Γ g := fun t => by
  induction t with
  | zero => simp
  | succ t iht =>
    let D : Module.End ℚ (rationalSpace Γ) := pointGroupQMap Γ g - LinearMap.id
    have hstep : vQ - ((pointGroupQMap Γ g) ^ (t + 1)) vQ =
        (vQ - ((pointGroupQMap Γ g) ^ t) vQ) - D (((pointGroupQMap Γ g) ^ t) vQ) := by
      rw [pow_succ']
      change _ = _ - (pointGroupQMap Γ g ((pointGroupQMap Γ g ^ t) vQ) - (pointGroupQMap Γ g ^ t) vQ)
      abel
    rw [hstep]
    exact Submodule.sub_mem _ iht ⟨(pointGroupQMap Γ g ^ t) vQ, rfl⟩

private theorem g_sq_eq_one_iff_gRestrictIm_sq {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hΓ : IsCocompactCryst Γ) (g : pointGroup Γ) :
    g * g = 1 ↔ gRestrictIm Γ g * gRestrictIm Γ g = 1 := by
  have : Finite (pointGroup Γ) := hΓ.2.2.to_subtype
  let m := orderOf g
  have hm : 0 < m := orderOf_pos g
  have hgm : g.1 ^ m = 1 := congrArg Subtype.val (pow_orderOf_eq_one g)
  constructor
  · intro hsq
    apply LinearMap.ext; intro v; apply Subtype.ext; apply Subtype.ext
    change (g.1 * g.1) v.1.1 = v.1.1
    rw [show g.1 * g.1 = 1 from congrArg Subtype.val hsq]; rfl
  · intro hsq
    apply Subtype.ext
    apply LinearIsometryEquiv.ext
    intro x
    suffices hlat : ∀ v ∈ transLattice Γ, (g.1 * g.1) v = v by
      have hmem : x ∈ Submodule.span ℝ (transLattice Γ : Set (Euc n)) := by
        rw [hΓ.2.1]; exact Submodule.mem_top
      refine Submodule.span_induction (p := fun w _ => (g.1 * g.1) w = w)
        (fun w hw => hlat w hw) (map_zero _)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb])
        (fun c a _ ha => by rw [map_smul, ha]) hmem
    intro v hv
    let vQ : rationalSpace Γ := ⟨v, Submodule.subset_span hv⟩
    let avgQ : rationalSpace Γ := ((m : ℚ)⁻¹) • ∑ j : Fin m, ((pointGroupQMap Γ g) ^ j.1) vQ
    have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    have hpow_m : (pointGroupQMap Γ g) ^ m = 1 := by
      apply LinearMap.ext; intro u; apply Subtype.ext
      rw [pointGroupQMap_pow_val g u m, hgm]; rfl
    have havg_fix : pointGroupQMap Γ g avgQ = avgQ := by
      dsimp only [avgQ]
      rw [map_smul, map_sum]
      congr 1
      let σ : Equiv.Perm (Fin m) := cycShiftPerm m
      refine Fintype.sum_equiv σ _ _ (fun j => ?_)
      have hσval : (σ j).1 = (j.1 + 1) % m := cycShiftPerm_val hm j
      change ((pointGroupQMap Γ g) * (pointGroupQMap Γ g) ^ j.1) vQ = ((pointGroupQMap Γ g) ^ (σ j).1) vQ
      rw [← pow_succ', hσval]
      conv_lhs => rw [← Nat.div_add_mod (j.1 + 1) m]
      rw [pow_add, pow_mul, hpow_m, one_pow, one_mul]
    have hdiff_im : vQ - avgQ ∈ imSubspaceQ Γ g := by
      have hsum_eq : vQ - avgQ = ((m : ℚ)⁻¹) • ∑ j : Fin m, (vQ - ((pointGroupQMap Γ g) ^ j.1) vQ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℚ, smul_sub, smul_smul, inv_mul_cancel₀ hmQ, one_smul]
      rw [hsum_eq]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun j _ => sub_pow_mem_imSubspaceQ g vQ j.1))
    have hsq_diff : (g.1 * g.1) (vQ - avgQ).1 = (vQ - avgQ).1 :=
      congrArg (fun T : Module.End ℚ (imSubspaceQ Γ g) => (T ⟨vQ - avgQ, hdiff_im⟩).1.1) hsq
    have hsq_avg : (g.1 * g.1) avgQ.1 = avgQ.1 := by
      have h1 : g.1 avgQ.1 = avgQ.1 := congrArg Subtype.val havg_fix
      change g.1 (g.1 avgQ.1) = avgQ.1
      rw [h1, h1]
    have hdecomp : v = avgQ.1 + (vQ - avgQ).1 := by
      change vQ.1 = avgQ.1 + (vQ.1 - avgQ.1); abel
    conv_lhs => rw [hdecomp]
    rw [map_add, hsq_avg, hsq_diff, ← hdecomp]

private theorem prod_eval_one_cyclotomic_rat (ks : Multiset ℕ) :
    (ks.map (fun k => Polynomial.cyclotomic k ℚ)).prod.eval 1 =
      ((ks.map (fun k => (Polynomial.cyclotomic k ℤ).eval 1)).prod : ℚ) := by
  induction ks using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Int.cast_mul, ih]
    congr 1
    have hmap : Polynomial.cyclotomic a ℚ = (Polynomial.cyclotomic a ℤ).map (algebraMap ℤ ℚ) :=
      (Polynomial.map_cyclotomic a (algebraMap ℤ ℚ)).symm
    rw [hmap, ← map_one (algebraMap ℤ ℚ), Polynomial.eval_map_apply]
    rfl

private theorem prod_natAbs_eval_one (ks : Multiset ℕ) :
    ((ks.map (fun k => (Polynomial.cyclotomic k ℤ).eval 1)).prod).natAbs =
      (ks.map (fun k => ((Polynomial.cyclotomic k ℤ).eval 1).natAbs)).prod := by
  induction ks using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Int.natAbs_mul, ih]

private theorem prod_natAbs_eval_one_pos (ks : Multiset ℕ) (hks : ∀ k ∈ ks, 2 ≤ k) :
    0 < (ks.map (fun k => ((Polynomial.cyclotomic k ℤ).eval 1).natAbs)).prod := by
  induction ks using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    apply Nat.mul_pos
    · have ha2 : 2 ≤ a := hks a (Multiset.mem_cons_self a s)
      by_cases hpp : IsPrimePow a
      · rw [isPrimePow_nat_iff] at hpp
        rcases hpp with ⟨p, k, hp, hk, rfl⟩
        rcases Nat.exists_eq_succ_of_ne_zero hk.ne' with ⟨b, rfl⟩
        have : Fact p.Prime := ⟨hp⟩
        rw [Polynomial.eval_one_cyclotomic_prime_pow b, Int.natAbs_natCast]
        exact hp.pos
      · have heval : (Polynomial.cyclotomic a ℤ).eval 1 = 1 :=
          Polynomial.eval_one_cyclotomic_not_prime_pow (fun {p} hp r h => by
            rcases r.eq_zero_or_pos with rfl | hr
            · simp at h; omega
            · exact hpp ((isPrimePow_nat_iff _).mpr ⟨p, r, hp, hr, h⟩))
        rw [heval]; norm_num
    · exact ih (fun k hk => hks k (Multiset.mem_cons_of_mem hk))

private theorem L1_index_bounds {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hΓ : IsCocompactCryst Γ) (g : pointGroup Γ)
    (ks : Multiset ℕ) (hks2 : ∀ k ∈ ks, 2 ≤ k)
    (hks_prod : (ks.map (fun k => Polynomial.cyclotomic k ℚ)).prod = gImCharpoly Γ g)
    (him_dim : Module.finrank ℚ (imSubspaceQ Γ g) =
      n - Module.finrank ℝ (pointFixSubspace (Subgroup.closure ({g} : Set (pointGroup Γ)))))
    (hgIm_fpf : ∀ v : imSubspaceQ Γ g, gRestrictIm Γ g v = v → v = 0) :
    let Pks := (ks.map (fun k => ((Polynomial.cyclotomic k ℤ).eval 1).natAbs)).prod
    Finite ((L1AddSubgroup Γ g).toIntSubmodule ⧸ imgLSubgroup Γ g) ∧
    (imgLSubgroup Γ g).index ≤ Pks ∧
    ((imgLSubgroup Γ g).index = Pks ↔
      ∀ v ∈ transLattice Γ, ∃ w ∈ (L1AddSubgroup Γ g : Set (Euc n)), g.1 w - w = g.1 v - v) := by
  intro Pks
  have hfinV := rationalSpace_finite_and_finrank hΓ
  have : Module.Finite ℚ (rationalSpace Γ) := hfinV.1
  have : Module.Finite ℚ (imSubspaceQ Γ g) := inferInstance
  have : Finite (pointGroup Γ) := hΓ.2.2.to_subtype
  let d := Module.finrank ℝ (pointFixSubspace (Subgroup.closure ({g} : Set (pointGroup Γ))))
  let m := orderOf g
  have hm : 0 < m := orderOf_pos g
  have hgm : g.1 ^ m = 1 := congrArg Subtype.val (pow_orderOf_eq_one g)
  have hchar_eq : gImCharpoly Γ g = (gRestrictIm Γ g).charpoly := by
    unfold gImCharpoly
    exact dite_eq_left (inferInstance : Module.Finite ℚ (imSubspaceQ Γ g))
  have hL₁_mem_im : ∀ v ∈ L1AddSubgroup Γ g, ∃ u : imSubspaceQ Γ g, u.1.1 = v := by
    intro v ⟨hvL, w, hw⟩
    have hsum0 : ∑ j : Fin m, (g.1 ^ j.1) v = 0 := by
      have htele : ∀ t : ℕ, ∑ j ∈ Finset.range t, (g.1 ^ j) v = (g.1 ^ t) w - w := fun t => by
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Finset.sum_range_succ, iht, ← hw, map_sub]
          have hstep : (g.1 ^ t) (g.1 w) = (g.1 ^ (t + 1)) w := by
            rw [pow_succ]; rfl
          rw [hstep]
          abel
      rw [Fin.sum_univ_eq_sum_range (fun j => (g.1 ^ j) v) m, htele m, hgm]
      simp
    let vQ : rationalSpace Γ := ⟨v, Submodule.subset_span hvL⟩
    have havg0 : ∑ j : Fin m, ((pointGroupQMap Γ g) ^ j.1) vQ = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, pointGroupQMap_pow_val, Submodule.coe_zero]
      exact hsum0
    have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    have hvQ_im : vQ ∈ imSubspaceQ Γ g := by
      have heq : vQ = ((m : ℚ)⁻¹) • ∑ j : Fin m, (vQ - ((pointGroupQMap Γ g) ^ j.1) vQ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℚ, havg0, sub_zero, smul_smul, inv_mul_cancel₀ hmQ, one_smul]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun j _ => sub_pow_mem_imSubspaceQ g vQ j.1))
    exact ⟨⟨vQ, hvQ_im⟩, rfl⟩
  have : DiscreteTopology (transLattice Γ).toIntSubmodule := discreteTopology_transLattice hΓ.1
  have : IsZLattice ℝ (transLattice Γ).toIntSubmodule := ⟨hΓ.2.1⟩
  have : Module.Finite ℤ (transLattice Γ).toIntSubmodule := ZLattice.module_finite ℝ _
  have : Module.Free ℤ (transLattice Γ).toIntSubmodule := ZLattice.module_free ℝ _
  let L₁Sub : Submodule ℤ (transLattice Γ).toIntSubmodule :=
    (L1AddSubgroup Γ g).toIntSubmodule.comap (transLattice Γ).toIntSubmodule.subtype
  have : Module.Finite ℤ L₁Sub := inferInstance
  have : Module.Free ℤ L₁Sub := inferInstance
  let eL₁ : (L1AddSubgroup Γ g).toIntSubmodule ≃ₗ[ℤ] L₁Sub :=
    { toFun := fun v => ⟨⟨v.1, v.2.1⟩, v.2⟩
      invFun := fun v => ⟨v.1.1, v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Module.Finite ℤ (L1AddSubgroup Γ g).toIntSubmodule := Module.Finite.equiv eL₁.symm
  have : Module.Free ℤ (L1AddSubgroup Γ g).toIntSubmodule := Module.Free.of_equiv eL₁.symm
  let b₁raw := Module.Free.chooseBasis ℤ (L1AddSubgroup Γ g).toIntSubmodule
  let b₁vec : Module.Free.ChooseBasisIndex ℤ (L1AddSubgroup Γ g).toIntSubmodule → imSubspaceQ Γ g :=
    fun i => (hL₁_mem_im (b₁raw i).1 (b₁raw i).2).choose
  have hb₁vec_val : ∀ i, (b₁vec i).1.1 = (b₁raw i).1 := fun i =>
    (hL₁_mem_im (b₁raw i).1 (b₁raw i).2).choose_spec
  have hb₁LI : LinearIndependent ℚ b₁vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let D : ℕ := ∏ i, (c i).den
    have hD_pos : 0 < D := Finset.prod_pos (fun i _ => (c i).pos)
    have hD_int : ∀ i, ∃ k : ℤ, (D : ℚ) * c i = (k : ℚ) := fun i => by
      have hdvd : (c i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      rcases hdvd with ⟨q, hq⟩
      refine ⟨(q : ℤ) * (c i).num, ?_⟩
      have hden_ne : ((c i).den : ℚ) ≠ 0 := by exact_mod_cast (c i).pos.ne'
      calc (D : ℚ) * c i = ((c i).den : ℚ) * (q : ℚ) * ((c i).num / (c i).den) := by
              rw [hq, Nat.cast_mul, Rat.num_div_den]
        _ = ((q : ℤ) * (c i).num : ℤ) := by field_simp [hden_ne]; push_cast; ring
    choose k hk using hD_int
    have hsumZ : ∑ i, k i • b₁raw i = 0 := by
      apply Subtype.ext
      have h0 : ((D : ℚ) • ∑ i, c i • b₁vec i).1.1 = 0 := by rw [hc]; simp
      rw [Finset.smul_sum] at h0
      have hval : (∑ i, (D : ℚ) • (c i • b₁vec i)).1.1 =
          (∑ i, k i • b₁raw i : (L1AddSubgroup Γ g).toIntSubmodule).1 := by
        simp only [Submodule.coe_sum, Submodule.coe_smul, smul_smul, hk, hb₁vec_val]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_intCast, Int.cast_smul_eq_zsmul ℝ]
      rw [← hval]; exact h0
    have hk0 := Fintype.linearIndependent_iff.mp b₁raw.linearIndependent k hsumZ
    intro i
    have h1 : (D : ℚ) * c i = 0 := by rw [hk i, hk0 i, Int.cast_zero]
    exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hD_pos.ne')
  have hb₁Span : Submodule.span ℚ (Set.range b₁vec) = ⊤ := by
    rw [eq_top_iff]
    rintro u _
    rcases u.2 with ⟨w, hw⟩
    have hw_mul : ∃ M : ℕ, 0 < M ∧ (M : ℚ) • w.1 ∈ transLattice Γ := by
      rcases exists_latticeBasis_of_cocompact hΓ with ⟨bL, hbL⟩
      have hw_rat : ∀ j : Fin n, ∃ q : ℚ, bL.repr w.1 j = (q : ℝ) := by
        have hx := w.2
        refine Submodule.span_induction
          (p := fun z _ => ∀ j : Fin n, ∃ q : ℚ, bL.repr z j = (q : ℝ))
          (fun z hz j => by rcases (hbL z).mp hz j with ⟨k, hk⟩; exact ⟨(k : ℚ), by simpa using hk⟩)
          (fun j => ⟨0, by simp⟩)
          (fun a b _ _ ha hb j => by
            rcases ha j with ⟨q₁, hq₁⟩; rcases hb j with ⟨q₂, hq₂⟩
            exact ⟨q₁ + q₂, by simp [map_add, hq₁, hq₂]⟩)
          (fun c a _ ha j => by
            rcases ha j with ⟨q, hq⟩
            exact ⟨c * q, by
              rw [← Rat.cast_smul_eq_qsmul ℝ c a, map_smul, Finsupp.coe_smul, Pi.smul_apply,
                smul_eq_mul, hq]; push_cast; ring⟩)
          hx
      choose q hq using hw_rat
      let M : ℕ := ∏ j : Fin n, (q j).den
      refine ⟨M, Finset.prod_pos (fun j _ => (q j).pos), ?_⟩
      rw [hbL]
      intro j
      have hdvd : (q j).den ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      rcases hdvd with ⟨t, ht⟩
      refine ⟨(t : ℤ) * (q j).num, ?_⟩
      rw [← Rat.cast_smul_eq_qsmul ℝ, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hq j]
      have hden_ne : ((q j).den : ℝ) ≠ 0 := by exact_mod_cast (q j).pos.ne'
      have hqeq : (q j : ℝ) = ((q j).num : ℝ) / ((q j).den : ℝ) := by exact_mod_cast (Rat.num_div_den (q j)).symm
      rw [hqeq, ht]; push_cast; field_simp [hden_ne]
    rcases hw_mul with ⟨M, hMpos, hMw⟩
    have hMu_L1 : ((M : ℚ) • u).1.1 ∈ L1AddSubgroup Γ g := by
      have hgu : ((M : ℚ) • u).1.1 = g.1 ((M : ℚ) • w.1) - (M : ℚ) • w.1 := by
        have h1 : u.1.1 = g.1 w.1 - w.1 := (congrArg Subtype.val hw).symm
        change (M : ℚ) • u.1.1 = _
        rw [h1, ← Rat.cast_smul_eq_qsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ, map_smul, smul_sub]
      rw [hgu]
      refine ⟨(transLattice Γ).sub_mem ?_ hMw, (M : ℚ) • w.1, rfl⟩
      rcases g.2 with ⟨γ, hγΓ, hγeq⟩
      rw [← hγeq]; exact linearPart_mem_transLattice (γ := ⟨γ, hγΓ⟩) hMw
    let z : (L1AddSubgroup Γ g).toIntSubmodule := ⟨((M : ℚ) • u).1.1, hMu_L1⟩
    have hMu_eq : (M : ℚ) • u = ∑ i, (b₁raw.repr z i : ℚ) • b₁vec i := by
      apply Subtype.ext; apply Subtype.ext
      have h1 := congrArg Subtype.val (b₁raw.sum_repr z)
      change z.1 = (∑ i, (b₁raw.repr z i : ℚ) • b₁vec i).1.1
      rw [← h1]
      simp only [Submodule.coe_sum, Submodule.coe_smul, hb₁vec_val]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_intCast, Int.cast_smul_eq_zsmul ℝ]
    have hMne : (M : ℚ) ≠ 0 := by exact_mod_cast hMpos.ne'
    have hu_eq : u = ((M : ℚ)⁻¹) • ∑ i, (b₁raw.repr z i : ℚ) • b₁vec i := by
      rw [← hMu_eq, smul_smul, inv_mul_cancel₀ hMne, one_smul]
    rw [hu_eq]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  let b₁Q : Module.Basis (Module.Free.ChooseBasisIndex ℤ (L1AddSubgroup Γ g).toIntSubmodule) ℚ (imSubspaceQ Γ g) :=
    Module.Basis.mk hb₁LI hb₁Span.ge
  let Tℤ : (L1AddSubgroup Γ g).toIntSubmodule →ₗ[ℤ] (L1AddSubgroup Γ g).toIntSubmodule :=
    { toFun := fun v => ⟨g.1 v.1 - v.1, ⟨(transLattice Γ).sub_mem
        (by rcases g.2 with ⟨γ, hγΓ, hγeq⟩; rw [← hγeq]; exact linearPart_mem_transLattice (γ := ⟨γ, hγΓ⟩) v.2.1)
        v.2.1, v.1, rfl⟩⟩
      map_add' := fun a b => Subtype.ext (by simp [map_add]; abel)
      map_smul' := fun c a => Subtype.ext (by
        change g.1 (c • a.1) - c • a.1 = c • (g.1 a.1 - a.1)
        rw [← Int.cast_smul_eq_zsmul ℝ c a.1, ← Int.cast_smul_eq_zsmul ℝ c (g.1 a.1 - a.1),
          map_smul, smul_sub]) }
  let Dim : Module.End ℚ (imSubspaceQ Γ g) := gRestrictIm Γ g - LinearMap.id
  have hmat_eq : (LinearMap.toMatrix b₁raw b₁raw Tℤ).map (algebraMap ℤ ℚ) =
      LinearMap.toMatrix b₁Q b₁Q Dim := by
    ext i j
    simp only [Matrix.map_apply, LinearMap.toMatrix_apply]
    have h1 : Dim (b₁Q j) = ∑ k, (b₁raw.repr (Tℤ (b₁raw j)) k : ℚ) • b₁Q k := by
      apply Subtype.ext; apply Subtype.ext
      have hrepr := congrArg Subtype.val (b₁raw.sum_repr (Tℤ (b₁raw j)))
      have hb₁Q_val : ∀ k, (b₁Q k).1.1 = (b₁raw k).1 := fun k => by
        simpa [b₁Q] using hb₁vec_val k
      change g.1 (b₁Q j).1.1 - (b₁Q j).1.1 = (∑ k, (b₁raw.repr (Tℤ (b₁raw j)) k : ℚ) • b₁Q k).1.1
      rw [hb₁Q_val j]
      change (Tℤ (b₁raw j)).1 = _
      rw [← hrepr]
      simp only [Submodule.coe_sum, Submodule.coe_smul, hb₁Q_val]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_intCast, Int.cast_smul_eq_zsmul ℝ]
    rw [h1, map_sum]
    simp [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  have hdet_natAbs : (LinearMap.det Tℤ).natAbs = Pks := by
    have hdetQ : ((LinearMap.det Tℤ : ℤ) : ℚ) = LinearMap.det Dim := by
      rw [← LinearMap.det_toMatrix b₁raw Tℤ, ← LinearMap.det_toMatrix b₁Q Dim, ← hmat_eq]
      exact RingHom.map_det (algebraMap ℤ ℚ) (LinearMap.toMatrix b₁raw b₁raw Tℤ)
    have hdet_neg : LinearMap.det Dim =
        (-1 : ℚ) ^ (n - d) * LinearMap.det (LinearMap.id - gRestrictIm Γ g) := by
      have hsub : Dim = (-1 : ℚ) • (LinearMap.id - gRestrictIm Γ g) := by
        ext v; simp [Dim]
      rw [hsub, LinearMap.det_smul, him_dim]
    have hchar1 : LinearMap.det (LinearMap.id - gRestrictIm Γ g) = (gImCharpoly Γ g).eval 1 := by
      rw [hchar_eq, LinearMap.eval_charpoly, map_one]; rfl
    have hprod_eval : (gImCharpoly Γ g).eval 1 =
        ((ks.map (fun k => (Polynomial.cyclotomic k ℤ).eval 1)).prod : ℚ) := by
      rw [← hks_prod]
      exact prod_eval_one_cyclotomic_rat ks
    have hdet_eq : ((LinearMap.det Tℤ : ℤ) : ℚ) =
        (((-1 : ℤ) ^ (n - d) * (ks.map (fun k => (Polynomial.cyclotomic k ℤ).eval 1)).prod : ℤ) : ℚ) := by
      rw [hdetQ, hdet_neg, hchar1, hprod_eval]
      push_cast; ring
    have hdetZ : LinearMap.det Tℤ =
        (-1 : ℤ) ^ (n - d) * (ks.map (fun k => (Polynomial.cyclotomic k ℤ).eval 1)).prod :=
      Int.cast_injective hdet_eq
    rw [hdetZ, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
    exact prod_natAbs_eval_one ks
  have hPks_pos : 0 < Pks := prod_natAbs_eval_one_pos ks hks2
  let imgL₁ : AddSubgroup (L1AddSubgroup Γ g).toIntSubmodule := (LinearMap.range Tℤ).toAddSubgroup
  have himgL₁_index : imgL₁.index = Pks := by
    have hTinj : Function.Injective Tℤ := (injective_iff_map_eq_zero Tℤ).mpr (fun v hv => by
      have hv0 : g.1 v.1 = v.1 := sub_eq_zero.mp (congrArg Subtype.val hv)
      rcases hL₁_mem_im v.1 v.2 with ⟨u, hu⟩
      have hu_fix : gRestrictIm Γ g u = u := by
        apply Subtype.ext; apply Subtype.ext
        change g.1 u.1.1 = u.1.1
        rw [hu, hv0]
      have hu0 := hgIm_fpf u hu_fix
      apply Subtype.ext
      rw [← hu, hu0]; rfl)
    let bImg : Module.Basis (Module.Free.ChooseBasisIndex ℤ (L1AddSubgroup Γ g).toIntSubmodule) ℤ (LinearMap.range Tℤ) :=
      b₁raw.map (LinearEquiv.ofInjective Tℤ hTinj)
    have hidx := AddSubgroup.index_eq_natAbs_det b₁raw imgL₁ bImg
    rw [hidx, ← hdet_natAbs]
    congr 1
    rw [← LinearMap.det_toMatrix b₁raw Tℤ, Module.Basis.det_apply]
    congr 1
    ext i j
    simp [bImg, LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
  have himgL₁_le_imgL : imgL₁ ≤ imgLSubgroup Γ g := by
    rintro u ⟨v, rfl⟩
    exact ⟨v.1, v.2.1, rfl⟩
  have hfin_L₁_imgL₁ : Finite ((L1AddSubgroup Γ g).toIntSubmodule ⧸ imgL₁) := by
    have hcard : Nat.card ((L1AddSubgroup Γ g).toIntSubmodule ⧸ imgL₁) = Pks := himgL₁_index
    exact Nat.finite_of_card_ne_zero (hcard ▸ hPks_pos.ne')
  let qMap : ((L1AddSubgroup Γ g).toIntSubmodule ⧸ imgL₁) →+
      ((L1AddSubgroup Γ g).toIntSubmodule ⧸ imgLSubgroup Γ g) :=
    QuotientAddGroup.map imgL₁ (imgLSubgroup Γ g) (AddMonoidHom.id _) (by simpa using himgL₁_le_imgL)
  have hqSurj : Function.Surjective qMap := by
    intro y
    induction y using Quotient.inductionOn' with
    | h x => exact ⟨QuotientAddGroup.mk x, rfl⟩
  have hfin_L₁_imgL : Finite ((L1AddSubgroup Γ g).toIntSubmodule ⧸ imgLSubgroup Γ g) :=
    Finite.of_surjective qMap hqSurj
  have himgL_le : (imgLSubgroup Γ g).index ≤ Pks := by
    rw [← himgL₁_index]
    exact Nat.card_le_card_of_surjective qMap hqSurj
  have himgL_eq_iff : (imgLSubgroup Γ g).index = Pks ↔ imgLSubgroup Γ g = imgL₁ := by
    constructor
    · intro heq
      let _ : Fintype ((L1AddSubgroup Γ g).toIntSubmodule ⧸ imgL₁) := Fintype.ofFinite _
      let _ : Fintype ((L1AddSubgroup Γ g).toIntSubmodule ⧸ imgLSubgroup Γ g) := Fintype.ofFinite _
      have hcard_eq : Fintype.card ((L1AddSubgroup Γ g).toIntSubmodule ⧸ imgL₁) =
          Fintype.card ((L1AddSubgroup Γ g).toIntSubmodule ⧸ imgLSubgroup Γ g) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact himgL₁_index.trans heq.symm
      have hbij : Function.Bijective qMap :=
        (Fintype.bijective_iff_surjective_and_card qMap).mpr ⟨hqSurj, hcard_eq⟩
      apply le_antisymm _ himgL₁_le_imgL
      intro u hu
      have hq0 : qMap (QuotientAddGroup.mk u) = 0 := (QuotientAddGroup.eq_zero_iff u).mpr hu
      have hmk0 : (QuotientAddGroup.mk u : (L1AddSubgroup Γ g).toIntSubmodule ⧸ imgL₁) = 0 :=
        hbij.1 (hq0.trans (map_zero qMap).symm)
      exact (QuotientAddGroup.eq_zero_iff u).mp hmk0
    · intro heq; rw [heq, himgL₁_index]
  have himgL_eq_cond : imgLSubgroup Γ g = imgL₁ ↔
      ∀ v ∈ transLattice Γ, ∃ w ∈ (L1AddSubgroup Γ g : Set (Euc n)), g.1 w - w = g.1 v - v := by
    constructor
    · intro heq v hv
      have hmem : (⟨g.1 v - v, ⟨(transLattice Γ).sub_mem
          (by rcases g.2 with ⟨γ, hγΓ, hγeq⟩; rw [← hγeq]; exact linearPart_mem_transLattice (γ := ⟨γ, hγΓ⟩) hv)
          hv, v, rfl⟩⟩ : (L1AddSubgroup Γ g).toIntSubmodule) ∈ imgLSubgroup Γ g := ⟨v, hv, rfl⟩
      rw [heq] at hmem
      rcases hmem with ⟨w, hw⟩
      exact ⟨w.1, w.2, congrArg Subtype.val hw⟩
    · intro hall
      apply le_antisymm _ himgL₁_le_imgL
      rintro u ⟨v, hv, hvu⟩
      rcases hall v hv with ⟨w, hwL₁, hwg⟩
      refine ⟨⟨w, hwL₁⟩, Subtype.ext ?_⟩
      exact hwg.trans hvu
  exact ⟨hfin_L₁_imgL, himgL_le, himgL_eq_iff.trans himgL_eq_cond⟩

private theorem torusFixComponents_bijective_L1_quot {n : ℕ} (Γ : Subgroup (EucIsom n))
    (g : pointGroup Γ) (hne : (torusFix Γ (Subgroup.closure ({g} : Set (pointGroup Γ)))).Nonempty) :
    Nonempty (torusFixComponents Γ (Subgroup.closure ({g} : Set (pointGroup Γ))) ≃
      ((L1AddSubgroup Γ g).toIntSubmodule ⧸ imgLSubgroup Γ g)) := by
  let H : Subgroup (pointGroup Γ) := Subgroup.closure ({g} : Set (pointGroup Γ))
  rcases hne with ⟨t₀, ht₀⟩
  induction t₀ using Quotient.inductionOn' with
  | h x₀ =>
    have hg_stab : g ∈ torusStab Γ (QuotientAddGroup.mk x₀) := ht₀ g (Subgroup.subset_closure rfl)
    rcases (mem_torusStab_iff_exists_pointStab Γ x₀ g).mp hg_stab with ⟨γ₀, hγ₀fix, hγ₀lin⟩
    have hfix_iff : ∀ x : Euc n, (QuotientAddGroup.mk x : Torus Γ) ∈ torusFix Γ H ↔
        g.1 (x - x₀) - (x - x₀) ∈ transLattice Γ := by
      intro x
      have hdiff_eq : γ₀.1 x - x = g.1 (x - x₀) - (x - x₀) := by
        have h1 := isom_sub_eq_linearPart γ₀.1 x x₀
        have hfx : γ₀.1 x₀ = x₀ := hγ₀fix
        rw [hfx, hγ₀lin] at h1
        calc γ₀.1 x - x = (γ₀.1 x - x₀) - (x - x₀) := by abel
          _ = g.1 (x - x₀) - (x - x₀) := by rw [h1]
      have hmk_iff : torusAct Γ g (QuotientAddGroup.mk x) = QuotientAddGroup.mk x ↔
          g.1 (x - x₀) - (x - x₀) ∈ transLattice Γ := by
        have hact : torusAct Γ g (QuotientAddGroup.mk x) = QuotientAddGroup.mk (γ₀.1 x) := by
          show QuotientAddGroup.mk (g.2.choose x) = QuotientAddGroup.mk (γ₀.1 x)
          apply QuotientAddGroup.eq.mpr
          have hsub := sub_apply_mem_transLattice_of_linearPart_eq
            (γ₁ := γ₀) (γ₂ := ⟨g.2.choose, g.2.choose_spec.1⟩) (hγ₀lin.trans g.2.choose_spec.2.symm) x
          have : -(g.2.choose x) + γ₀.1 x = γ₀.1 x - g.2.choose x := by abel
          rw [this]; exact hsub
        rw [hact, QuotientAddGroup.eq]
        have hneg : -(γ₀.1 x) + x = -(g.1 (x - x₀) - (x - x₀)) := by rw [← hdiff_eq]; abel
        rw [hneg]
        exact ⟨fun h => by simpa using (transLattice Γ).neg_mem h, fun h => (transLattice Γ).neg_mem h⟩
      constructor
      · intro hx; exact hmk_iff.mp (hx g (Subgroup.subset_closure rfl))
      · intro hmem h hh
        refine Subgroup.closure_induction (p := fun y _ => torusAct Γ y (QuotientAddGroup.mk x) = QuotientAddGroup.mk x)
          (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hmk_iff.mpr hmem)
          (torusAct_one Γ _)
          (fun a b _ _ ha hb => by rw [torusAct_mul, hb, ha])
          (fun a _ ha => by
            calc torusAct Γ a⁻¹ (QuotientAddGroup.mk x)
                = torusAct Γ a⁻¹ (torusAct Γ a (QuotientAddGroup.mk x)) := by rw [ha]
              _ = QuotientAddGroup.mk x := torusAct_inv_apply Γ a _)
          hh
    have hLift : ∀ t : {t : Torus Γ // t ∈ torusFix Γ H},
        ∃ x : Euc n, (QuotientAddGroup.mk x : Torus Γ) = t.1 := fun t => by
      induction t.1 using Quotient.inductionOn' with | h x => exact ⟨x, rfl⟩
    let toQuot : torusFixComponents Γ H → ((L1AddSubgroup Γ g).toIntSubmodule ⧸ imgLSubgroup Γ g) :=
      Quotient.lift
        (fun t =>
          let x := (hLift t).choose
          have hx : g.1 (x - x₀) - (x - x₀) ∈ transLattice Γ :=
            (hfix_iff x).mp ((hLift t).choose_spec.symm ▸ t.2)
          QuotientAddGroup.mk (⟨g.1 (x - x₀) - (x - x₀), ⟨hx, x - x₀, rfl⟩⟩ : (L1AddSubgroup Γ g).toIntSubmodule))
        (fun t₁ t₂ hrel => by
          apply QuotientAddGroup.eq.mpr
          set x₁ := (hLift t₁).choose
          set x₂ := (hLift t₂).choose
          rcases hrel with ⟨v, hv, ht₂⟩
          have hmk : (QuotientAddGroup.mk x₂ : Torus Γ) = QuotientAddGroup.mk (x₁ + v) := by
            rw [(hLift t₂).choose_spec, ht₂, ← (hLift t₁).choose_spec]; rfl
          have hℓ : -(x₁ + v) + x₂ ∈ transLattice Γ := QuotientAddGroup.eq.mp hmk.symm
          have hgv : g.1 v = v := hv g (Subgroup.subset_closure rfl)
          refine ⟨-(x₁ + v) + x₂, hℓ, ?_⟩
          change g.1 (-(x₁ + v) + x₂) - (-(x₁ + v) + x₂) =
            -(g.1 (x₁ - x₀) - (x₁ - x₀)) + (g.1 (x₂ - x₀) - (x₂ - x₀))
          rw [map_add, map_neg, map_add, hgv, map_sub, map_sub]
          abel)
    have htoQuot_bij : Function.Bijective toQuot := by
      constructor
      · intro c₁ c₂ heq
        induction c₁ using Quotient.inductionOn' with
        | h t₁ =>
          induction c₂ using Quotient.inductionOn' with
          | h t₂ =>
            apply Quotient.sound
            have hdiff := QuotientAddGroup.eq.mp heq
            rcases hdiff with ⟨ℓ, hℓ, hℓeq⟩
            set x₁ := (hLift t₁).choose
            set x₂ := (hLift t₂).choose
            have heq_vec : g.1 (x₂ - x₁ - ℓ) = x₂ - x₁ - ℓ := by
              have h1 : g.1 ℓ - ℓ = -(g.1 (x₁ - x₀) - (x₁ - x₀)) + (g.1 (x₂ - x₀) - (x₂ - x₀)) := hℓeq
              rw [map_sub, map_sub] at h1 ⊢
              have h2 : (g.1 x₂ - x₂) - (g.1 x₁ - x₁) = g.1 ℓ - ℓ := by
                calc (g.1 x₂ - x₂) - (g.1 x₁ - x₁)
                    = -(g.1 x₁ - g.1 x₀ - (x₁ - x₀)) + (g.1 x₂ - g.1 x₀ - (x₂ - x₀)) := by abel
                  _ = g.1 ℓ - ℓ := h1.symm
              have h3 : (g.1 x₂ - g.1 x₁ - g.1 ℓ) - (x₂ - x₁ - ℓ) = 0 := by
                calc (g.1 x₂ - g.1 x₁ - g.1 ℓ) - (x₂ - x₁ - ℓ)
                    = ((g.1 x₂ - x₂) - (g.1 x₁ - x₁)) - (g.1 ℓ - ℓ) := by abel
                  _ = 0 := sub_eq_zero.mpr h2
              exact sub_eq_zero.mp h3
            refine ⟨x₂ - x₁ - ℓ, ?_, ?_⟩
            · intro h hh
              refine Subgroup.closure_induction (p := fun y _ => y.1 (x₂ - x₁ - ℓ) = x₂ - x₁ - ℓ)
                (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact heq_vec)
                rfl
                (fun a b _ _ ha hb => by change a.1 (b.1 _) = _; rw [hb, ha])
                (fun a _ ha => by
                  change a.1⁻¹ _ = _
                  calc a.1⁻¹ (x₂ - x₁ - ℓ) = a.1⁻¹ (a.1 (x₂ - x₁ - ℓ)) := by rw [ha]
                    _ = x₂ - x₁ - ℓ := a.1.symm_apply_apply _)
                hh
            · rw [← (hLift t₁).choose_spec, ← (hLift t₂).choose_spec, ← QuotientAddGroup.mk_add]
              apply QuotientAddGroup.eq.mpr
              have hsum : -x₂ + (x₁ + (x₂ - x₁ - ℓ)) = -ℓ := by abel
              rw [hsum]; exact (transLattice Γ).neg_mem hℓ
      · intro q
        induction q using Quotient.inductionOn' with
        | h u =>
          rcases u.2 with ⟨huL, w, hwu⟩
          let x : Euc n := x₀ + w
          have hx_fix : (QuotientAddGroup.mk x : Torus Γ) ∈ torusFix Γ H := by
            rw [hfix_iff x]
            have : x - x₀ = w := by simp [x]
            rw [this, hwu]; exact huL
          refine ⟨Quotient.mk (torusCompSetoid Γ H) ⟨QuotientAddGroup.mk x, hx_fix⟩, ?_⟩
          apply QuotientAddGroup.eq.mpr
          set x' := (hLift ⟨QuotientAddGroup.mk x, hx_fix⟩).choose
          have hmk_eq : (QuotientAddGroup.mk x' : Torus Γ) = QuotientAddGroup.mk x :=
            (hLift ⟨QuotientAddGroup.mk x, hx_fix⟩).choose_spec
          have hℓ : -x' + x ∈ transLattice Γ := QuotientAddGroup.eq.mp hmk_eq
          refine ⟨-x' + x, hℓ, ?_⟩
          change g.1 (-x' + x) - (-x' + x) = -(g.1 (x' - x₀) - (x' - x₀)) + u.1
          rw [← hwu]
          have hxsub : x - x₀ = w := by simp [x]
          rw [← hxsub, map_add, map_neg, map_sub, map_sub]
          abel
    exact ⟨Equiv.ofBijective toQuot htoQuot_bij⟩

/-- **C17 (Lemma 2.8(2) — Cyclotomic Component Bound):**
for any `g ∈ G(Γ)` with `d = dim ker(g - I)` and characteristic polynomial `∏_j Φ_{k_j}(x)`
(`k_j ≥ 2`) on `L_1 ⊗ ℚ = im((g - I)|_{L ⊗ ℚ})`, `c(g) ≤ ∏_j Φ_{k_j}(1) ≤ 2^{n-d}`,
with equality `c(g) = 2^{n-d}` iff `Fix_T(g) ≠ ∅`, `g^2 = 1`, and `(g - I)L = (g - I)L_1`,
and `4 * c(g) ≤ 3 * 2^{n-d}` whenever `ord(g) > 2`. -/
theorem lem_2_8_cyclotomic_bound_proved {n : ℕ} (Γ : Subgroup (EucIsom n))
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
    (2 < orderOf g → 4 * compCount Γ g ≤ 3 * 2 ^ (n - d)) := by
  intro d L₁
  have hfinV := rationalSpace_finite_and_finrank hΓ
  have : Module.Finite ℚ (rationalSpace Γ) := hfinV.1
  have : Module.Finite ℚ (imSubspaceQ Γ g) := inferInstance
  have : Finite (pointGroup Γ) := hΓ.2.2.to_subtype
  let H : Subgroup (pointGroup Γ) := Subgroup.closure ({g} : Set (pointGroup Γ))
  let m := orderOf g
  have hm : 0 < m := orderOf_pos g
  have hgm : g.1 ^ m = 1 := congrArg Subtype.val (pow_orderOf_eq_one g)
  have him_dim : Module.finrank ℚ (imSubspaceQ Γ g) = n - d := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (pointGroupQMap Γ g - LinearMap.id)
    rw [hfinV.2, finrank_ker_pointGroupQMap_sub_id hΓ g] at hrk
    change Module.finrank ℚ (imSubspaceQ Γ g) + d = n at hrk
    omega
  have hgIm_pow : (gRestrictIm Γ g) ^ m = 1 := by
    apply LinearMap.ext; intro v; apply Subtype.ext; apply Subtype.ext
    have hpow : ∀ t : ℕ, (((gRestrictIm Γ g) ^ t) v : rationalSpace Γ).1 = (g.1 ^ t) v.1.1 := fun t => by
      induction t with
      | zero => rfl
      | succ t iht =>
        rw [pow_succ', pow_succ']
        change g.1 (((gRestrictIm Γ g) ^ t) v : rationalSpace Γ).1 = g.1 ((g.1 ^ t) v.1.1)
        rw [iht]
    rw [hpow m, hgm]; rfl
  have hgIm_fpf : ∀ v : imSubspaceQ Γ g, gRestrictIm Γ g v = v → v = 0 := by
    intro v hv
    have hgv : g.1 v.1.1 = v.1.1 := congrArg (fun z : imSubspaceQ Γ g => z.1.1) hv
    rcases v.2 with ⟨w, hw⟩
    have hvw : g.1 w.1 - w.1 = v.1.1 := congrArg Subtype.val hw
    have hinner : @inner ℝ (Euc n) _ v.1.1 (g.1 w.1 - w.1) = 0 := by
      rw [inner_sub_right]
      have h1 : @inner ℝ (Euc n) _ v.1.1 (g.1 w.1) = @inner ℝ (Euc n) _ v.1.1 w.1 := by
        calc @inner ℝ (Euc n) _ v.1.1 (g.1 w.1)
            = @inner ℝ (Euc n) _ (g.1 v.1.1) (g.1 w.1) := by rw [hgv]
          _ = @inner ℝ (Euc n) _ v.1.1 w.1 := g.1.inner_map_map v.1.1 w.1
      rw [h1, sub_self]
    rw [hvw] at hinner
    exact Subtype.ext (Subtype.ext (inner_self_eq_zero.mp hinner))
  have hchar_eq : gImCharpoly Γ g = (gRestrictIm Γ g).charpoly := by
    unfold gImCharpoly
    exact dite_eq_left (inferInstance : Module.Finite ℚ (imSubspaceQ Γ g))
  rcases charpoly_eq_cyclotomic_prod (gRestrictIm Γ g) hm hgIm_pow hgIm_fpf with
    ⟨ks, hks2, hks_prod, hks_sum, hks_ord⟩
  rw [← hchar_eq] at hks_prod
  rw [him_dim] at hks_sum
  rcases cyclotomic_multiset_bounds ks hks2 with ⟨hprod_le, hprod_eq, hprod_43⟩
  rw [hks_sum] at hprod_le hprod_eq hprod_43
  set Pks : ℕ := (ks.map (fun k => ((Polynomial.cyclotomic k ℤ).eval 1).natAbs)).prod
  have hgsq_iff := g_sq_eq_one_iff_gRestrictIm_sq hΓ g
  rcases L1_index_bounds Γ hΓ g ks hks2 hks_prod him_dim hgIm_fpf with
    ⟨hfin_L₁_imgL, himgL_le, himgL_eq_iff⟩
  by_cases hne : (torusFix Γ H).Nonempty
  · rcases torusFixComponents_bijective_L1_quot Γ g hne with ⟨eComp⟩
    have hfin_comp : Finite (torusFixComponents Γ H) := Finite.of_equiv _ eComp.symm
    have hcomp_eq : compCount Γ g = (imgLSubgroup Γ g).index := by
      rw [compCount, AddSubgroup.index]
      exact Nat.card_congr eComp
    refine ⟨hfin_comp, ⟨ks, hks2, hks_prod, hcomp_eq ▸ himgL_le, hprod_le⟩,
      (hcomp_eq ▸ himgL_le).trans hprod_le, ?_, ?_⟩
    · constructor
      · intro heq
        have himgL_eq_Pks : (imgLSubgroup Γ g).index = Pks := by omega
        have hPks_eq_pow : Pks = 2 ^ (n - d) := by omega
        have hall2 : ∀ k ∈ ks, k = 2 := hprod_eq.mp hPks_eq_pow
        have hgsq : g * g = 1 := by
          rw [hgsq_iff]
          by_contra hne2
          rcases hks_ord hne2 with ⟨k, hk, hk3⟩
          have := hall2 k hk
          omega
        exact ⟨hne, hgsq, himgL_eq_iff.mp himgL_eq_Pks⟩
      · rintro ⟨_, hgsq, hcond⟩
        have himgL_eq : (imgLSubgroup Γ g).index = Pks := himgL_eq_iff.mpr hcond
        have hall2 : ∀ k ∈ ks, k = 2 := by
          intro k hk
          have hTsq : gRestrictIm Γ g * gRestrictIm Γ g = 1 := hgsq_iff.mp hgsq
          have hTneg : gRestrictIm Γ g = -1 := by
            apply LinearMap.ext; intro v
            have hfix : gRestrictIm Γ g (gRestrictIm Γ g v + v) = gRestrictIm Γ g v + v := by
              rw [map_add]
              have h2 : gRestrictIm Γ g (gRestrictIm Γ g v) = v := by
                change (gRestrictIm Γ g * gRestrictIm Γ g) v = v; rw [hTsq]; rfl
              rw [h2, add_comm]
            exact eq_neg_of_add_eq_zero_left (hgIm_fpf (gRestrictIm Γ g v + v) hfix)
          have hchar_phi2 : gImCharpoly Γ g = (Polynomial.cyclotomic 2 ℚ) ^ (n - d) := by
            rw [hchar_eq, hTneg]
            let bIm := Module.finBasis ℚ (imSubspaceQ Γ g)
            rw [← LinearMap.charpoly_toMatrix (-1 : Module.End ℚ (imSubspaceQ Γ g)) bIm]
            have hmat : LinearMap.toMatrix bIm bIm (-1 : Module.End ℚ (imSubspaceQ Γ g)) =
                Matrix.diagonal (fun _ => (-1 : ℚ)) := by
              ext i j
              rw [LinearMap.toMatrix_apply]
              change bIm.repr (-bIm j) i = Matrix.diagonal (fun _ => (-1 : ℚ)) i j
              rw [map_neg, Finsupp.coe_neg, Pi.neg_apply, bIm.repr_self, Finsupp.single_apply,
                Matrix.diagonal_apply]
              by_cases h : i = j <;> simp [h, eq_comm]
            rw [hmat, Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              him_dim, Polynomial.cyclotomic_two]
            simp [sub_neg_eq_add]
          have hkdvd : Polynomial.cyclotomic k ℚ ∣ (Polynomial.cyclotomic 2 ℚ) ^ (n - d) := by
            rw [← hchar_phi2, ← hks_prod]
            exact Multiset.dvd_prod (Multiset.mem_map_of_mem _ hk)
          have hirr_k := Polynomial.cyclotomic.irreducible_rat (by have := hks2 k hk; omega : 0 < k)
          have hirr_2 := Polynomial.cyclotomic.irreducible_rat (by norm_num : 0 < 2)
          have hpoly_eq := Polynomial.eq_of_monic_of_associated (Polynomial.cyclotomic.monic k ℚ)
            (Polynomial.cyclotomic.monic 2 ℚ) (hirr_k.associated_of_dvd hirr_2 (hirr_k.prime.dvd_of_dvd_pow hkdvd))
          have hdeg := congrArg Polynomial.natDegree hpoly_eq
          rw [Polynomial.natDegree_cyclotomic, Polynomial.natDegree_cyclotomic] at hdeg
          have hphi2 : Nat.totient 2 = 1 := by decide
          have hk2 := hks2 k hk
          by_contra hne2
          have hev := Nat.totient_even (by omega : 3 ≤ k)
          rcases hev with ⟨t, ht⟩
          omega
        rw [hcomp_eq, himgL_eq, hprod_eq.mpr hall2]
    · intro hord2
      have hgsq_ne : g * g ≠ 1 := by
        intro hsq
        have hdvd : orderOf g ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_two]; exact hsq)
        have hle : orderOf g ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
        omega
      have hTsq_ne : gRestrictIm Γ g * gRestrictIm Γ g ≠ 1 := fun h => hgsq_ne (hgsq_iff.mpr h)
      have hex3 := hks_ord hTsq_ne
      calc 4 * compCount Γ g = 4 * (imgLSubgroup Γ g).index := by rw [hcomp_eq]
        _ ≤ 4 * Pks := Nat.mul_le_mul_left 4 himgL_le
        _ ≤ 3 * 2 ^ (n - d) := hprod_43 hex3
  · have hempty : IsEmpty (torusFixComponents Γ H) := by
      refine ⟨fun c => ?_⟩
      induction c using Quotient.inductionOn' with
      | h t => exact hne ⟨t.1, t.2⟩
    let _ : Fintype (torusFixComponents Γ H) := Fintype.ofIsEmpty
    have hfin : Finite (torusFixComponents Γ H) := Finite.of_fintype _
    have hcomp0 : compCount Γ g = 0 := by
      rw [compCount, Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    refine ⟨hfin, ⟨ks, hks2, hks_prod, hcomp0.symm ▸ Nat.zero_le _, hprod_le⟩,
      hcomp0.symm ▸ Nat.zero_le _, ?_, fun _ => by rw [hcomp0]; simp⟩
    constructor
    · intro h0
      rw [hcomp0] at h0
      have hpos : 0 < 2 ^ (n - d) := Nat.two_pow_pos _
      omega
    · rintro ⟨hne', _, _⟩
      exact (hne hne').elim

end LebedevaOrbifolds.Proofs
