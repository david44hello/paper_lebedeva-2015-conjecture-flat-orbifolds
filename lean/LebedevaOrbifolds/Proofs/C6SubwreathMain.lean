module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Constructions
public import LebedevaOrbifolds.Proofs.Basics
public import LebedevaOrbifolds.Proofs.LaneBHelpers
public import LebedevaOrbifolds.Proofs.C6SubwreathCore
public import LebedevaOrbifolds.Proofs.C6Subwreath

@[expose] public section

/-!
# Theorem 3.3 (Main Proof): Unconditional `127^k` Bound for Split `8k`-Dimensional `C_6` Subwreaths

This module proves `thm_3_3_c6_subwreath_127k_proved` (`C29`) by combining:
- `C6Core` (single-block algebra, concrete `128`-element atom set `Atom`, AM--GM weighted Burnside)
- `C6Single` (ternary/exceptional coordinates and `single_block_local_dichotomy`)
with the `8k`-dimensional orbit-shift conjugation and injection `[F] ↦ Gbar · y`.
-/

namespace LebedevaOrbifolds.Proofs

open LebedevaOrbifolds LebedevaOrbifolds.Proofs.C6Core LebedevaOrbifolds.Proofs.C6Single

/-! ### 1. Pure-Block `C_6` Orthogonal Maps & `IsCocompactCryst` for Split `C_6` Subwreaths -/

private noncomputable def pureZeta6 (k : ℕ) (m : Fin k → Fin 6) : Orth (8 * k) where
  toFun v := WithLp.toLp 2 (fun idx =>
    let p := (finProdFinEquiv (m := 8) (n := k)).symm idx
    ((c6ScalarZeta6 ^ (m p.2).1) (blockProj8 k p.2 v)) p.1)
  invFun v := WithLp.toLp 2 (fun idx =>
    let p := (finProdFinEquiv (m := 8) (n := k)).symm idx
    ((c6ScalarZeta6 ^ ((6 - (m p.2).1) % 6)) (blockProj8 k p.2 v)) p.1)
  map_add' u v := by
    ext idx; simp [blockProj8_add, map_add]
  map_smul' c v := by
    ext idx; simp [blockProj8_smul, map_smul]
  left_inv v := by
    apply blockProj8_ext; intro j; ext a
    have hs : (finProdFinEquiv (m := 8) (n := k)).symm (finProdFinEquiv (m := 8) (n := k) (a, j)) = (a, j) :=
      Equiv.symm_apply_apply _ _
    have hproj : ∀ w : Euc (8 * k), blockProj8 k j (WithLp.toLp 2 fun idx =>
        let p := (finProdFinEquiv (m := 8) (n := k)).symm idx
        ((c6ScalarZeta6 ^ (m p.2).1) (blockProj8 k p.2 w)) p.1) = (c6ScalarZeta6 ^ (m j).1) (blockProj8 k j w) := by
      intro w; ext b
      have hsb : (finProdFinEquiv (m := 8) (n := k)).symm (finProdFinEquiv (m := 8) (n := k) (b, j)) = (b, j) :=
        Equiv.symm_apply_apply _ _
      change ((c6ScalarZeta6 ^ (m ((finProdFinEquiv (m := 8) (n := k)).symm
        (finProdFinEquiv (m := 8) (n := k) (b, j))).2).1) _) _ = _
      rw [hsb]
    change ((c6ScalarZeta6 ^ ((6 - (m ((finProdFinEquiv (m := 8) (n := k)).symm
      (finProdFinEquiv (m := 8) (n := k) (a, j))).2).1) % 6)) _) _ = _
    rw [hs, hproj]
    have hpow : (c6ScalarZeta6 ^ ((6 - (m j).1) % 6)) * (c6ScalarZeta6 ^ (m j).1) = 1 := by
      rw [← pow_add, c6ScalarZeta6_pow_mod6]
      have h0 : ((6 - (m j).1) % 6 + (m j).1) % 6 = 0 := by
        have hm := (m j).2; omega
      rw [h0, pow_zero]
    exact congrArg (fun g : Orth 8 => (g (blockProj8 k j v)) a) hpow
  right_inv v := by
    apply blockProj8_ext; intro j; ext a
    have hs : (finProdFinEquiv (m := 8) (n := k)).symm (finProdFinEquiv (m := 8) (n := k) (a, j)) = (a, j) :=
      Equiv.symm_apply_apply _ _
    have hproj : ∀ w : Euc (8 * k), blockProj8 k j (WithLp.toLp 2 fun idx =>
        let p := (finProdFinEquiv (m := 8) (n := k)).symm idx
        ((c6ScalarZeta6 ^ ((6 - (m p.2).1) % 6)) (blockProj8 k p.2 w)) p.1) =
        (c6ScalarZeta6 ^ ((6 - (m j).1) % 6)) (blockProj8 k j w) := by
      intro w; ext b
      have hsb : (finProdFinEquiv (m := 8) (n := k)).symm (finProdFinEquiv (m := 8) (n := k) (b, j)) = (b, j) :=
        Equiv.symm_apply_apply _ _
      change ((c6ScalarZeta6 ^ ((6 - (m ((finProdFinEquiv (m := 8) (n := k)).symm
        (finProdFinEquiv (m := 8) (n := k) (b, j))).2).1) % 6)) _) _ = _
      rw [hsb]
    change ((c6ScalarZeta6 ^ (m ((finProdFinEquiv (m := 8) (n := k)).symm
      (finProdFinEquiv (m := 8) (n := k) (a, j))).2).1) _) _ = _
    rw [hs, hproj]
    have hpow : (c6ScalarZeta6 ^ (m j).1) * (c6ScalarZeta6 ^ ((6 - (m j).1) % 6)) = 1 := by
      rw [← pow_add, c6ScalarZeta6_pow_mod6]
      have h0 : ((m j).1 + (6 - (m j).1) % 6) % 6 = 0 := by
        have hm := (m j).2; omega
      rw [h0, pow_zero]
    exact congrArg (fun g : Orth 8 => (g (blockProj8 k j v)) a) hpow
  norm_map' v := by
    let e := finProdFinEquiv (m := 8) (n := k)
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    congr 1
    rw [← e.sum_comp, ← e.sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnm := (c6ScalarZeta6 ^ (m j).1).norm_map (blockProj8 k j v)
    have hsq := congrArg (fun r : ℝ => r ^ 2) hnm
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] at hsq
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    refine (Finset.sum_congr rfl fun a _ => ?_).trans hsq
    have hs : e.symm (e (a, j)) = (a, j) := e.symm_apply_apply (a, j)
    change (((c6ScalarZeta6 ^ (m (e.symm (e (a, j))).2).1) _) _) ^ 2 = _
    rw [hs]

private lemma blockProj8_pureZeta6 (k : ℕ) (m : Fin k → Fin 6) (j : Fin k) (v : Euc (8 * k)) :
    blockProj8 k j (pureZeta6 k m v) = (c6ScalarZeta6 ^ (m j).1) (blockProj8 k j v) := by
  ext a
  have hs : (finProdFinEquiv (m := 8) (n := k)).symm (finProdFinEquiv (m := 8) (n := k) (a, j)) = (a, j) :=
    Equiv.symm_apply_apply _ _
  change ((c6ScalarZeta6 ^ (m ((finProdFinEquiv (m := 8) (n := k)).symm
    (finProdFinEquiv (m := 8) (n := k) (a, j))).2).1) _) _ = _
  rw [hs]

private lemma pureZeta6_mem_kernel (k : ℕ) (m : Fin k → Fin 6) :
    pureZeta6 k m ∈ c6PureKernel k := fun j =>
  ⟨c6ScalarZeta6 ^ (m j).1,
   Subgroup.pow_mem (Subgroup.closure ({c6ScalarZeta6} : Set (Orth 8)))
     (Subgroup.subset_closure (Set.mem_singleton c6ScalarZeta6)) (m j).1,
   fun v => blockProj8_pureZeta6 k m j v⟩

private lemma splitC6_isCocompactCryst {k : ℕ} {Γ : Subgroup (EucIsom (8 * k))}
    (hSub : IsSplitC6Subwreath k Γ) : IsCocompactCryst Γ := by
  have hG_fin : (pointGroup Γ : Set (Orth (8 * k))).Finite := by
    have hdata : ∀ g : pointGroup Γ, ∃ p : Equiv.Perm (Fin k) × (Fin k → Fin 6 × Q2),
        ∀ (v : Euc (8 * k)) (j : Fin k),
          blockProj8 k (p.1 j) (g.1 v) = (c6ScalarZeta6 ^ (p.2 j).1.1 * qOrth (p.2 j).2) (blockProj8 k j v) := by
      intro g
      rcases hSub.2.2.2.2 g.1 g.2 with ⟨σ, h, hh, hact⟩
      have hmq : ∀ j, ∃ p : Fin 6 × Q2, h j = c6ScalarZeta6 ^ p.1.1 * qOrth p.2 := fun j => by
        rcases (mem_c6K1_sup_Q_iff (h j)).mp (hh j) with ⟨m, q, hq⟩; exact ⟨(m, q), hq⟩
      choose mq hmq_eq using hmq
      exact ⟨(σ, mq), fun v j => by rw [hact v j, hmq_eq j]⟩
    choose f hf using hdata
    have hinj : Function.Injective f := by
      intro g1 g2 heq
      apply Subtype.ext; apply LinearIsometryEquiv.ext; intro v; apply blockProj8_ext; intro j
      let j0 := (f g1).1.symm j
      have h1 := hf g1 v j0; have h2 := hf g2 v j0
      rw [← heq] at h2
      simpa [j0] using h1.trans h2.symm
    have : Finite (pointGroup Γ) := Finite.of_injective f hinj
    exact Set.toFinite _
  refine ⟨?_, ?_, hG_fin⟩
  · -- Discrete: every γ ∈ Γ is transIsom (γ 0) * (linearPart γ).toIsometryEquiv with γ 0 ∈ c6LatticeK k!
    intro R
    let M : ℤ := ⌊4 * R + 4⌋ + 2
    let B : Set ℤ := Set.Icc (-M) M
    have hBfin : B.Finite := Set.finite_Icc _ _
    let vecOf : (Fin k → Fin 4 → ℤ × ℤ) → Euc (8 * k) := fun c =>
      WithLp.toLp 2 (fun idx =>
        let p := (finProdFinEquiv (m := 8) (n := k)).symm idx
        let q := fin24.symm p.1
        if q.1 = 0 then (eisenPair (c p.2 q.2).1 (c p.2 q.2).2).1
        else (eisenPair (c p.2 q.2).1 (c p.2 q.2).2).2)
    let CSet : Set (Fin k → Fin 4 → ℤ × ℤ) := {c | ∀ j i, (c j i).1 ∈ B ∧ (c j i).2 ∈ B}
    have hCfin : CSet.Finite := by
      have h1 : (Set.pi Set.univ fun _ : Fin k => Set.pi Set.univ fun _ : Fin 4 => B ×ˢ B).Finite :=
        Set.Finite.pi fun _ => Set.Finite.pi fun _ => hBfin.prod hBfin
      exact h1.subset fun c hc j _ i _ => hc j i
    let S : Set (EucIsom (8 * k)) :=
      (fun p : (Fin k → Fin 4 → ℤ × ℤ) × pointGroup Γ =>
        transIsom (vecOf p.1) * p.2.1.toIsometryEquiv) '' (CSet ×ˢ Set.univ)
    have : Finite (pointGroup Γ) := hG_fin.to_subtype
    have hSfin : S.Finite := (hCfin.prod Set.finite_univ).image _
    have hsub : (Subtype.val '' {γ : Γ | ‖γ.1 0‖ ≤ R}) ⊆ S := by
      rintro _ ⟨γ, hR, rfl⟩
      change ‖γ.1 0‖ ≤ R at hR
      let g : pointGroup Γ := ⟨linearPart γ.1, ⟨γ.1, γ.2, rfl⟩⟩
      have hg_mem : g.1.toIsometryEquiv ∈ Γ := hSub.2.2.1 g.1 g.2
      have hγ_eq : γ.1 = transIsom (γ.1 0) * g.1.toIsometryEquiv := by
        apply IsometryEquiv.ext; intro x; exact isom_apply_eq γ.1 x
      have hv_lat : γ.1 0 ∈ c6LatticeK k := by
        rw [← hSub.2.1]
        show transIsom (γ.1 0) ∈ Γ
        have : transIsom (γ.1 0) = γ.1 * g.1.toIsometryEquiv⁻¹ := by
          apply IsometryEquiv.ext; intro y; rw [hγ_eq]; simp
        rw [this]; exact Γ.mul_mem γ.2 (Γ.inv_mem hg_mem)
      have hcoords : ∀ (j : Fin k) (i : Fin 4), ∃ a b : ℤ,
          pairOfEuc8 (blockProj8 k j (γ.1 0)) i = eisenPair a b ∧ a ∈ B ∧ b ∈ B := by
        intro j i
        rcases (hv_lat j).1 i with ⟨a, b, ha, hb⟩
        have hle0 : |(pairOfEuc8 (blockProj8 k j (γ.1 0)) i).1| ≤ R := by
          rw [← Real.norm_eq_abs]
          exact (PiLp.norm_apply_le (γ.1 0) (finProdFinEquiv (m := 8) (n := k) (fin24 (0, i), j))).trans hR
        have hle1 : |(pairOfEuc8 (blockProj8 k j (γ.1 0)) i).2| ≤ R := by
          rw [← Real.norm_eq_abs]
          exact (PiLp.norm_apply_le (γ.1 0) (finProdFinEquiv (m := 8) (n := k) (fin24 (1, i), j))).trans hR
        have hR0 : 0 ≤ R := (abs_nonneg _).trans hle0
        have hsqrt3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by nlinarith [sq_sqrt3_c6, Real.sqrt_nonneg 3]
        have hfl := Int.lt_floor_add_one (4 * R + 4)
        have hM_ge : 4 * R + 4 < (M : ℝ) := by simp only [M]; push_cast; linarith
        rw [ha, abs_le] at hle0; rw [hb, abs_le] at hle1
        refine ⟨a, b, Prod.ext ha hb, ?_, ?_⟩
        · have hub : (a : ℝ) ≤ (M : ℝ) := by nlinarith
          have hlb : ((-M : ℤ) : ℝ) ≤ (a : ℝ) := by rw [Int.cast_neg]; nlinarith
          exact ⟨by exact_mod_cast hlb, by exact_mod_cast hub⟩
        · have hub : (b : ℝ) ≤ (M : ℝ) := by nlinarith
          have hlb : ((-M : ℤ) : ℝ) ≤ (b : ℝ) := by rw [Int.cast_neg]; nlinarith
          exact ⟨by exact_mod_cast hlb, by exact_mod_cast hub⟩
      choose aa bb hab haB hbB using hcoords
      refine ⟨(fun j i => (aa j i, bb j i), g), ⟨fun j i => ⟨haB j i, hbB j i⟩, trivial⟩, ?_⟩
      rw [hγ_eq]
      refine congrArg (fun u => transIsom u * g.1.toIsometryEquiv) ?_
      apply blockProj8_ext; intro j; apply c6_pair_ext; intro i
      have hs0 := Equiv.symm_apply_apply (finProdFinEquiv (m := 8) (n := k)) (fin24 (0, i), j)
      have hs1 := Equiv.symm_apply_apply (finProdFinEquiv (m := 8) (n := k)) (fin24 (1, i), j)
      have hf0 := fin24.symm_apply_apply (0, i); have hf1 := fin24.symm_apply_apply (1, i)
      rw [hab j i]
      ext
      · change (if (fin24.symm ((finProdFinEquiv (m := 8) (n := k)).symm
          (finProdFinEquiv (m := 8) (n := k) (fin24 (0, i), j))).1).1 = 0 then _ else _) = _
        rw [hs0, hf0]; rfl
      · change (if (fin24.symm ((finProdFinEquiv (m := 8) (n := k)).symm
          (finProdFinEquiv (m := 8) (n := k) (fin24 (1, i), j))).1).1 = 0 then _ else _) = _
        rw [hs1, hf1]; simp
    exact (hSfin.subset hsub).of_finite_image Subtype.val_injective.injOn
  · -- Full-rank lattice: 2 * e_{0, i} and 2 * (1/2 e_{0, i} + √3/2 e_{1, i}) lie in L_1 on each block!
    rw [eq_top_iff]
    intro v _
    have hlat_single : ∀ (j : Fin k) (i : Fin 4),
        blockEmbed8 k j (EuclideanSpace.single (fin24 (0, i)) (1 : ℝ)) ∈
          Submodule.span ℝ (transLattice Γ : Set (Euc (8 * k))) ∧
        blockEmbed8 k j (EuclideanSpace.single (fin24 (1, i)) (1 : ℝ)) ∈
          Submodule.span ℝ (transLattice Γ : Set (Euc (8 * k))) := by
      intro j i
      have h2e0_L1 : (2 : ℝ) • EuclideanSpace.single (fin24 (0, i)) (1 : ℝ) ∈ c6BlockLatticeL1 := by
        refine ⟨fun r => ?_, ?_⟩
        · by_cases hri : r = i
          · subst hri
            have h1 : pairOfEuc8 ((2 : ℝ) • EuclideanSpace.single (fin24 (0, r)) (1 : ℝ)) r = eisenPair 2 0 := by
              ext
              · simp [pairOfEuc8, eisenPair]
              · simp [pairOfEuc8, eisenPair, fin24.injective.ne (by simp : ((1 : Fin 2), r) ≠ (0, r))]
            rw [h1]; exact eisenPair_mem 2 0
          · have h0 : pairOfEuc8 ((2 : ℝ) • EuclideanSpace.single (fin24 (0, i)) (1 : ℝ)) r = (0, 0) := by
              ext
              · simp [pairOfEuc8, fin24.injective.ne (by simp [hri] : ((0 : Fin 2), r) ≠ (0, i))]
              · simp [pairOfEuc8, fin24.injective.ne (by simp : ((1 : Fin 2), r) ≠ (0, i))]
            rw [h0]; exact eisensteinO_zero
        · refine ⟨if i = 3 then (0, 0) else eisenPair 1 0,
            by split_ifs <;> [exact eisensteinO_zero; exact eisenPair_mem 1 0], ?_⟩
          fin_cases i <;> ext <;> simp [pairOfEuc8, eisenPair, fin24.injective.ne]
      have h2z_L1 : (1 : ℝ) • EuclideanSpace.single (fin24 (0, i)) (1 : ℝ) +
          (Real.sqrt 3) • EuclideanSpace.single (fin24 (1, i)) (1 : ℝ) ∈ c6BlockLatticeL1 := by
        refine ⟨fun r => ?_, ?_⟩
        · by_cases hri : r = i
          · subst hri
            have h1 : pairOfEuc8 ((1 : ℝ) • EuclideanSpace.single (fin24 (0, r)) (1 : ℝ) +
                (Real.sqrt 3) • EuclideanSpace.single (fin24 (1, r)) (1 : ℝ)) r = eisenPair 0 2 := by
              ext
              · simp [pairOfEuc8, eisenPair, fin24.injective.ne (by simp : ((0 : Fin 2), r) ≠ (1, r))]
              · simp [pairOfEuc8, eisenPair, fin24.injective.ne (by simp : ((1 : Fin 2), r) ≠ (0, r))]
            rw [h1]; exact eisenPair_mem 0 2
          · have h0 : pairOfEuc8 ((1 : ℝ) • EuclideanSpace.single (fin24 (0, i)) (1 : ℝ) +
                (Real.sqrt 3) • EuclideanSpace.single (fin24 (1, i)) (1 : ℝ)) r = (0, 0) := by
              ext
              · simp [pairOfEuc8, fin24.injective.ne (by simp [hri] : ((0 : Fin 2), r) ≠ (0, i)),
                  fin24.injective.ne (by simp : ((0 : Fin 2), r) ≠ (1, i))]
              · simp [pairOfEuc8, fin24.injective.ne (by simp : ((1 : Fin 2), r) ≠ (0, i)),
                  fin24.injective.ne (by simp [hri] : ((1 : Fin 2), r) ≠ (1, i))]
            rw [h0]; exact eisensteinO_zero
        · refine ⟨if i = 3 then (0, 0) else eisenPair 0 1,
            by split_ifs <;> [exact eisensteinO_zero; exact eisenPair_mem 0 1], ?_⟩
          fin_cases i <;> ext <;> (simp [pairOfEuc8, eisenPair, fin24.injective.ne]; try ring)
      have hembed_mem : ∀ u ∈ c6BlockLatticeL1, blockEmbed8 k j u ∈ transLattice Γ := fun u hu => by
        rw [show (blockEmbed8 k j u ∈ transLattice Γ) ↔ blockEmbed8 k j u ∈ (transLattice Γ : Set (Euc (8 * k))) from Iff.rfl,
          hSub.2.1]
        intro j'
        by_cases hjj : j' = j
        · subst hjj; rw [blockProj8_embed_same]; exact hu
        · rw [blockProj8_embed_ne k hjj]; exact c6BlockLatticeL1_zero
      have h0_mem : blockEmbed8 k j (EuclideanSpace.single (fin24 (0, i)) (1 : ℝ)) ∈
          Submodule.span ℝ (transLattice Γ : Set (Euc (8 * k))) := by
        have heq : blockEmbed8 k j (EuclideanSpace.single (fin24 (0, i)) (1 : ℝ)) =
            (1 / 2 : ℝ) • blockEmbed8 k j ((2 : ℝ) • EuclideanSpace.single (fin24 (0, i)) (1 : ℝ)) := by
          apply blockProj8_ext; intro j'
          by_cases hjj : j' = j
          · subst hjj; rw [blockProj8_smul, blockProj8_embed_same, blockProj8_embed_same, smul_smul]; norm_num
          · rw [blockProj8_smul, blockProj8_embed_ne k hjj, blockProj8_embed_ne k hjj, smul_zero]
        rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (hembed_mem _ h2e0_L1))
      have h1_mem : blockEmbed8 k j (EuclideanSpace.single (fin24 (1, i)) (1 : ℝ)) ∈
          Submodule.span ℝ (transLattice Γ : Set (Euc (8 * k))) := by
        have hsqrt_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        have heq : blockEmbed8 k j (EuclideanSpace.single (fin24 (1, i)) (1 : ℝ)) =
            (Real.sqrt 3)⁻¹ • (blockEmbed8 k j ((1 : ℝ) • EuclideanSpace.single (fin24 (0, i)) (1 : ℝ) +
              (Real.sqrt 3) • EuclideanSpace.single (fin24 (1, i)) (1 : ℝ)) -
              blockEmbed8 k j (EuclideanSpace.single (fin24 (0, i)) (1 : ℝ))) := by
          apply blockProj8_ext; intro j'
          by_cases hjj : j' = j
          · subst hjj
            rw [blockProj8_smul, sub_eq_add_neg, blockProj8_add, blockProj8_neg,
              blockProj8_embed_same, blockProj8_embed_same, blockProj8_embed_same]
            ext idx; simp [hsqrt_ne]
          · rw [blockProj8_smul, sub_eq_add_neg, blockProj8_add, blockProj8_neg,
              blockProj8_embed_ne k hjj, blockProj8_embed_ne k hjj, blockProj8_embed_ne k hjj]; simp
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (hembed_mem _ h2z_L1)) h0_mem)
      exact ⟨h0_mem, h1_mem⟩
    have hv_eq : v = ∑ idx : Fin (8 * k), v idx • EuclideanSpace.single idx (1 : ℝ) := by
      have hsum : ∀ (s : Finset (Fin (8 * k))) (f : Fin (8 * k) → Euc (8 * k)) (i : Fin (8 * k)),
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
    refine Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ ?_
    let e := finProdFinEquiv (m := 8) (n := k)
    rcases hp : e.symm idx with ⟨a, j⟩
    have hbi : e (a, j) = idx := by simpa [hp] using e.apply_symm_apply idx
    rcases hq : fin24.symm a with ⟨c, i⟩
    have hci : fin24 (c, i) = a := by simpa [hq] using fin24.apply_symm_apply a
    have hsingle_eq : EuclideanSpace.single idx (1 : ℝ) =
        blockEmbed8 k j (EuclideanSpace.single (fin24 (c, i)) (1 : ℝ)) := by
      apply blockProj8_ext; intro j'; ext a'
      have hidx' : e (a', j') = idx ↔ a' = fin24 (c, i) ∧ j' = j := by
        rw [← hbi, ← hci]; exact ⟨fun h => Prod.mk.inj (e.injective h), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
      by_cases hjj : j' = j
      · subst hjj; rw [blockProj8_embed_same]
        change (EuclideanSpace.single idx (1 : ℝ)) (e (a', j')) = (EuclideanSpace.single (fin24 (c, i)) (1 : ℝ)) a'
        by_cases haa : a' = fin24 (c, i)
        · subst haa; have heq : e (fin24 (c, i), j') = idx := hidx'.mpr ⟨rfl, rfl⟩
          rw [heq]; simp
        · have hne : e (a', j') ≠ idx := fun h => haa (hidx'.mp h).1
          simp [hne, haa]
      · rw [blockProj8_embed_ne k hjj]
        change (EuclideanSpace.single idx (1 : ℝ)) (e (a', j')) = 0
        have hne : e (a', j') ≠ idx := fun h => hjj (hidx'.mp h).2
        simp [hne]
    rw [hsingle_eq]
    fin_cases c
    · exact (hlat_single j i).1
    · exact (hlat_single j i).2

/-! ### 2. Main Theorem 3.3 (`thm_3_3_c6_subwreath_127k_proved`) -/

/-- Pick one canonical lifted representative `atomBasePt ω : Euc 8` for every atom `ω : Atom`. -/
private lemma exists_bin_rep (b : BinOrb) :
    ∃ (x : Euc 8) (hx : isBinPt x), Quotient.mk binOrbSetoid (l1ToF4 ((2 : ℝ) • x) hx) = b := by
  induction b using Quotient.inductionOn' with
  | h vec =>
    let liftF4 : F4 → ℤ × ℤ := fun p => (if p.1 = 0 then 0 else 1, if p.2 = 0 then 0 else 1)
    let u0 := liftF4 (vec 0); let u1 := liftF4 (vec 1); let u2 := liftF4 (vec 2); let u3 := liftF4 (vec 3)
    -- Vector w ∈ L_1 with coords (2*u0 - u1 - u2, u1, u2, u3) in O^4!
    let w : Euc 8 := WithLp.toLp 2 (fun idx =>
      let p := fin24.symm idx
      let pr := match p.2.1 with
        | 0 => eisenPair (2 * u0.1 - u1.1 - u2.1) (2 * u0.2 - u1.2 - u2.2)
        | 1 => eisenPair u1.1 u1.2
        | 2 => eisenPair u2.1 u2.2
        | _ => eisenPair u3.1 u3.2
      if p.1 = 0 then pr.1 else pr.2)
    have hw_pair : ∀ j : Fin 4, pairOfEuc8 w j = match j.1 with
        | 0 => eisenPair (2 * u0.1 - u1.1 - u2.1) (2 * u0.2 - u1.2 - u2.2)
        | 1 => eisenPair u1.1 u1.2
        | 2 => eisenPair u2.1 u2.2
        | _ => eisenPair u3.1 u3.2 := by
      intro j
      have hs0 := fin24.symm_apply_apply (0, j); have hs1 := fin24.symm_apply_apply (1, j)
      ext
      · change (if (fin24.symm (fin24 (0, j))).1 = 0 then _ else _) = _; rw [hs0]; rfl
      · change (if (fin24.symm (fin24 (1, j))).1 = 0 then _ else _) = _; rw [hs1]; simp
    have hwL1 : w ∈ c6BlockLatticeL1 := by
      refine ⟨fun j => ?_, ?_⟩
      · rw [hw_pair j]; fin_cases j <;> exact eisenPair_mem _ _
      · refine ⟨eisenPair u0.1 u0.2, eisenPair_mem _ _, ?_⟩
        rw [hw_pair 0, hw_pair 1, hw_pair 2]
        simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).1 = 2 from rfl]
        ext <;> (simp only [eisenPair]; push_cast; ring)
    have h2half : (2 : ℝ) • ((1 / 2 : ℝ) • w) = w := by simp
    have hw_bin : isBinPt ((1 / 2 : ℝ) • w) := by rw [isBinPt, h2half]; exact hwL1
    refine ⟨(1 / 2 : ℝ) • w, hw_bin, ?_⟩
    apply congrArg (Quotient.mk binOrbSetoid)
    have hc := l1ToF4_eq_of_coords hw_bin
      (a0 := u0.1) (b0 := u0.2) (a1 := u1.1) (b1 := u1.2) (a2 := u2.1) (b2 := u2.2) (a3 := u3.1) (b3 := u3.2)
      (by rw [h2half, hw_pair 1]; simp only [Fin.val_one])
      (by rw [h2half, hw_pair 2]; simp only [show (2 : Fin 4).1 = 2 from rfl])
      (by rw [h2half, hw_pair 3]; simp only [show (3 : Fin 4).1 = 3 from rfl])
      (by rw [h2half, hw_pair 0, hw_pair 1, hw_pair 2]
          simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 4).1 = 2 from rfl]
          ext <;> (simp only [eisenPair]; push_cast; ring))
    have hcast : ∀ p : F4, (((liftF4 p).1 : ZMod 2), ((liftF4 p).2 : ZMod 2)) = p := by
      have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rintro ⟨a, b⟩; rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl <;> decide
    have hFin4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    funext j
    rcases hFin4 j with rfl | rfl | rfl | rfl
    · rw [hc.1]; exact hcast (vec 0)
    · rw [hc.2.1]; exact hcast (vec 1)
    · rw [hc.2.2.1]; exact hcast (vec 2)
    · rw [hc.2.2.2]; exact hcast (vec 3)

private lemma exists_tern_rep (t : TernOrb) :
    ∃ (x : Euc 8) (hx : isTernPt x),
      Quotient.mk ternOrbSetoid ⟨ternVecOf hx.1, fun h0 => hx.2 ((ternVecOf_eq_zero_iff hx.1).mp h0)⟩ = t := by
  induction t using Quotient.inductionOn' with
  | h vec =>
    -- Build u ∈ L_1 with u_j = eisenPair (2 * lift(vec j)) 0 (even => sum ∈ 2𝒪!),
    -- and x = (1/3) • ((ζ_6^4 - 1) u), so (ζ_6^2 - 1) x = u ∈ L_1 and ternVecOf = 2 * lift(vec j) mod 3 = -vec j!
    let lift3 : ZMod 3 → ℤ := fun z => if z = 0 then 0 else if z = 1 then 1 else 2
    let u : Euc 8 := WithLp.toLp 2 (fun idx =>
      let p := fin24.symm idx
      if p.1 = 0 then (2 * lift3 (vec.1 p.2) : ℤ) else 0)
    have hu_pair : ∀ j : Fin 4, pairOfEuc8 u j = eisenPair (2 * lift3 (vec.1 j)) 0 := by
      intro j
      have hs0 := fin24.symm_apply_apply (0, j); have hs1 := fin24.symm_apply_apply (1, j)
      ext
      · change (if (fin24.symm (fin24 (0, j))).1 = 0 then _ else _) = _; rw [hs0]; simp [eisenPair]
      · change (if (fin24.symm (fin24 (1, j))).1 = 0 then _ else _) = _; rw [hs1]; simp [eisenPair]
    have huL1 : u ∈ c6BlockLatticeL1 := by
      refine ⟨fun j => by rw [hu_pair j]; exact eisenPair_mem _ _, ?_⟩
      rw [hu_pair 0, hu_pair 1, hu_pair 2]
      have h : eisenPair (2 * (lift3 (vec.1 0) + lift3 (vec.1 1) + lift3 (vec.1 2))) 0 ∈ twoEisensteinO := by
        rw [twoEisensteinO_iff]; exact ⟨dvd_mul_right 2 _, dvd_zero 2⟩
      convert h using 1; ext <;> (simp only [eisenPair]; push_cast; ring)
    let x : Euc 8 := (1 / 3 : ℝ) • ((c6ScalarZeta6 ^ 4) u - u)
    have hx_eq : (c6ScalarZeta6 ^ 2) x - x = u := by
      have h1 : (c6ScalarZeta6 ^ 2) ((c6ScalarZeta6 ^ 4) u - u) - ((c6ScalarZeta6 ^ 4) u - u) = (3 : ℝ) • u := by
        have := zeta6_sq_sub_one_mul_inv u
        -- Note (ζ_6^2 - 1)(ζ_6^4 - 1) = (ζ_6^4 - 1)(ζ_6^2 - 1) = 3!
        rw [map_sub] at this ⊢
        have hcomm : (c6ScalarZeta6 ^ 2) ((c6ScalarZeta6 ^ 4) u) = (c6ScalarZeta6 ^ 4) ((c6ScalarZeta6 ^ 2) u) := by
          change ((c6ScalarZeta6 ^ 2) * (c6ScalarZeta6 ^ 4)) u = ((c6ScalarZeta6 ^ 4) * (c6ScalarZeta6 ^ 2)) u
          rw [← pow_add, ← pow_add]
        rw [hcomm, ← this]; abel
      dsimp only [x]
      rw [map_smul, ← smul_sub, h1, smul_smul]; norm_num
    have hx1 : (c6ScalarZeta6 ^ 2) x - x ∈ c6BlockLatticeL1 := hx_eq ▸ huL1
    have hvec_eq : ternVecOf hx1 = -vec.1 := by
      funext j
      rw [ternVecOf_eq_of_coords hx1 j (by rw [hx_eq, hu_pair j])]
      have hcast : ∀ z : ZMod 3, ((2 * lift3 z : ℤ) : ZMod 3) + 2 * (0 : ZMod 3) = -z := by
        have hZ3 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
        intro z; rcases hZ3 z with rfl | rfl | rfl <;> decide
      exact hcast (vec.1 j)
    have hx2 : x ∉ c6BlockLatticeL1 := by
      intro hmem
      have h0 := (ternVecOf_eq_zero_iff hx1).mpr hmem
      rw [hvec_eq] at h0
      exact vec.2 (neg_eq_zero.mp h0)
    refine ⟨x, ⟨hx1, hx2⟩, ?_⟩
    apply Quotient.sound
    right; exact neg_eq_iff_eq_neg.mp hvec_eq.symm

private noncomputable def atomBasePt : Atom → Euc 8
  | Atom.bin b => Classical.choose (exists_bin_rep b)
  | Atom.tern t => Classical.choose (exists_tern_rep t)
  | Atom.exc e => excBasePt e

private lemma atomBasePt_spec :
    (∀ b : BinOrb, ∃ hx : isBinPt (atomBasePt (Atom.bin b)),
        Quotient.mk binOrbSetoid (l1ToF4 ((2 : ℝ) • atomBasePt (Atom.bin b)) hx) = b) ∧
    (∀ t : TernOrb, ∃ hx : isTernPt (atomBasePt (Atom.tern t)),
        Quotient.mk ternOrbSetoid ⟨ternVecOf hx.1, fun h0 => hx.2 ((ternVecOf_eq_zero_iff hx.1).mp h0)⟩ = t) ∧
    (∀ e : Fin 2, ∃ hx : isExcPt (atomBasePt (Atom.exc e)),
        excOrbOf (excPlaneCoord hx) = e) :=
  ⟨fun b => Classical.choose_spec (exists_bin_rep b),
   fun t => Classical.choose_spec (exists_tern_rep t),
   fun e => ⟨excBasePt_isExc e, (excBasePt_orb e).2⟩⟩

private lemma l1ToF4_eq_of_eq {u v : Euc 8} (hu : u ∈ c6BlockLatticeL1) (hv : v ∈ c6BlockLatticeL1)
    (h : u = v) : l1ToF4 u hu = l1ToF4 v hv := by subst h; rfl

private lemma ternVecOf_eq_of_eq {u v : Euc 8}
    (hu : (c6ScalarZeta6 ^ 2) u - u ∈ c6BlockLatticeL1)
    (hv : (c6ScalarZeta6 ^ 2) v - v ∈ c6BlockLatticeL1)
    (h : u = v) : ternVecOf hu = ternVecOf hv := by subst h; rfl

private lemma excPlaneCoord_eq_of_eq {u v : Euc 8} (hu : isExcPt u) (hv : isExcPt v)
    (h : u = v) : excPlaneCoord hu = excPlaneCoord hv := by subst h; rfl

set_option maxHeartbeats 1200000 in
theorem thm_3_3_c6_subwreath_127k_proved {k : ℕ} (Γ : Subgroup (EucIsom (8 * k)))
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
      ∃ g₁ ∈ pointGroup Γ, ∃ g₂ ∈ pointGroup Γ, g₁ * g₂ ≠ g₂ * g₁) := by
  have hΓ : IsCocompactCryst Γ := splitC6_isCocompactCryst hSub
  have hfin : Finite (MaxFiniteClasses Γ) := LaneB.finite_maxFiniteClasses_of_cocompact hΓ
  have hlt127 : 127 ^ k < 2 ^ (8 * k) := by
    rw [pow_mul]
    have h256 : (2 : ℕ) ^ 8 = 256 := by norm_num
    rw [h256]
    exact Nat.pow_lt_pow_left (by norm_num) (by have := hSub.1; omega)
  -- Non-abelianness when 2 ≤ k and some g ∈ pointGroup Γ has σ ≠ 1:
  have hnonab : 2 ≤ k →
      (∃ g ∈ pointGroup Γ, ∃ (σ : Equiv.Perm (Fin k)) (h : Fin k → Orth 8),
        σ ≠ 1 ∧
        (∀ j, h j ∈ Subgroup.closure ({c6ScalarZeta6} : Set (Orth 8)) ⊔ c6KleinQ) ∧
        ∀ (v : Euc (8 * k)) (j : Fin k), blockProj8 k (σ j) (g v) = h j (blockProj8 k j v)) →
      ∃ g₁ ∈ pointGroup Γ, ∃ g₂ ∈ pointGroup Γ, g₁ * g₂ ≠ g₂ * g₁ := by
    rintro _ ⟨g, hg, σ, h, hσne, _, hact⟩
    have hex_j : ∃ j : Fin k, σ j ≠ j := by
      by_contra hall; push Not at hall; apply hσne; apply Equiv.ext; intro j; exact hall j
    rcases hex_j with ⟨j, hjne⟩
    let zj : Orth (8 * k) := pureZeta6 k (Function.update (fun _ => 0) j 1)
    have hzj_mem : zj ∈ pointGroup Γ := hSub.2.2.2.1 (pureZeta6_mem_kernel k _)
    refine ⟨g, hg, zj, hzj_mem, fun hcomm => ?_⟩
    let u0 : Euc 8 := EuclideanSpace.single (fin24 (0, 0)) (1 : ℝ)
    let v : Euc (8 * k) := blockEmbed8 k j u0
    have h1 := congrArg (fun f : Orth (8 * k) => blockProj8 k (σ j) (f v)) hcomm
    change blockProj8 k (σ j) (g (zj v)) = blockProj8 k (σ j) (zj (g v)) at h1
    rw [hact (zj v) j, blockProj8_pureZeta6, blockProj8_pureZeta6, hact v j] at h1
    simp only [Function.update_self, Function.update_of_ne hjne, Fin.val_one, Fin.val_zero,
      pow_one, pow_zero, LinearIsometryEquiv.coe_one, id_eq, v, blockProj8_embed_same] at h1
    have h2 : c6ScalarZeta6 u0 = u0 := (h j).injective h1
    have h3 := congrArg (fun w : Euc 8 => (pairOfEuc8 w 0).1) h2
    rw [pairOfEuc8_c6ScalarZeta6] at h3
    have hu0 : pairOfEuc8 u0 0 = (1, 0) := by
      ext
      · simp [u0, pairOfEuc8]
      · simp [u0, pairOfEuc8, fin24.injective.ne (by decide : ((1 : Fin 2), (0 : Fin 4)) ≠ (0, 0))]
    rw [hu0] at h3; norm_num [cMul, zeta6] at h3
  -- Extract canonical wreath coordinates (perm, m_j, q_j) for every g ∈ pointGroup Γ
  have hwreath_ex : ∀ g : pointGroup Γ,
      ∃ (σ : Equiv.Perm (Fin k)) (m : Fin k → Fin 6) (q : Fin k → Q2),
        ∀ (v : Euc (8 * k)) (j : Fin k),
          blockProj8 k (σ j) (g.1 v) = (c6ScalarZeta6 ^ (m j).1 * qOrth (q j)) (blockProj8 k j v) := by
    intro g
    rcases hSub.2.2.2.2 g.1 g.2 with ⟨σ, h, hh, hact⟩
    choose m q hmq using fun j => (mem_c6K1_sup_Q_iff (h j)).mp (hh j)
    exact ⟨σ, m, q, fun v j => by rw [hact v j, hmq j]⟩
  choose gPerm gM gQ hgAct using hwreath_ex
  have hpiBar_mul : ∀ g1 g2 : pointGroup Γ,
      gPerm (g1 * g2) = gPerm g1 * gPerm g2 ∧
      (∀ j, gQ (g1 * g2) j = gQ g1 (gPerm g2 j) + gQ g2 j) := by
    intro g1 g2
    have hact_mul : ∀ (v : Euc (8 * k)) (j : Fin k),
        blockProj8 k ((gPerm g1 * gPerm g2) j) ((g1 * g2).1 v) =
          ((c6ScalarZeta6 ^ (gM g1 (gPerm g2 j)).1 * qOrth (gQ g1 (gPerm g2 j))) *
           (c6ScalarZeta6 ^ (gM g2 j).1 * qOrth (gQ g2 j))) (blockProj8 k j v) := by
      intro v j
      change blockProj8 k (gPerm g1 (gPerm g2 j)) (g1.1 (g2.1 v)) = _
      rw [hgAct g1 (g2.1 v) (gPerm g2 j), hgAct g2 v j]; rfl
    rcases wreath_data_unique (hgAct (g1 * g2)) hact_mul with ⟨hσ, hh⟩
    refine ⟨hσ, fun j => ?_⟩
    have hj := congrFun hh j
    have hcomm : qOrth (gQ g1 (gPerm g2 j)) * c6ScalarZeta6 ^ (gM g2 j).1 =
        c6ScalarZeta6 ^ (gM g2 j).1 * qOrth (gQ g1 (gPerm g2 j)) := by
      induction (gM g2 j).1 with
      | zero => simp
      | succ r ih => rw [pow_succ', ← mul_assoc, qOrth_comm_zeta6, mul_assoc, ih, ← mul_assoc]
    have hprod : (c6ScalarZeta6 ^ (gM g1 (gPerm g2 j)).1 * qOrth (gQ g1 (gPerm g2 j))) *
        (c6ScalarZeta6 ^ (gM g2 j).1 * qOrth (gQ g2 j)) =
        c6ScalarZeta6 ^ (⟨((gM g1 (gPerm g2 j)).1 + (gM g2 j).1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6).1 *
          qOrth (gQ g1 (gPerm g2 j) + gQ g2 j) := by
      calc _ = (c6ScalarZeta6 ^ (gM g1 (gPerm g2 j)).1 * c6ScalarZeta6 ^ (gM g2 j).1) *
              (qOrth (gQ g1 (gPerm g2 j)) * qOrth (gQ g2 j)) := by
            rw [mul_assoc, ← mul_assoc (qOrth _), hcomm]; group
        _ = _ := by rw [← pow_add, c6ScalarZeta6_pow_mod6, ← qOrth_add]
    rw [hprod] at hj
    exact (c6_mq_unique hj).2
  let piBar : pointGroup Γ →* WreathQ k :=
    { toFun := fun g => ⟨gPerm g, gQ g⟩
      map_one' := by
        have h1 : ∀ (v : Euc (8 * k)) (j : Fin k), blockProj8 k ((1 : Equiv.Perm (Fin k)) j) ((1 : pointGroup Γ).1 v) =
            (c6ScalarZeta6 ^ (0 : Fin 6).1 * qOrth 0) (blockProj8 k j v) := fun v j => by simp [qOrth_zero]
        rcases wreath_data_unique (hgAct 1) h1 with ⟨hσ, hh⟩
        exact WreathQ.ext hσ (funext fun j => (c6_mq_unique (congrFun hh j)).2)
      map_mul' := fun g1 g2 => WreathQ.ext (hpiBar_mul g1 g2).1 (funext (hpiBar_mul g1 g2).2) }
  let Gbar : Subgroup (WreathQ k) := piBar.range
  -- Helper: classify a single block point (in bin ∪ tern ∪ exc) into an Atom, equivariantly!
  let blockAtomOf : (u : Euc 8) → (isBinPt u ∨ isTernPt u ∨ isExcPt u) → Atom := fun u hu =>
    by classical exact
      if hb : isBinPt u then Atom.bin (Quotient.mk binOrbSetoid (l1ToF4 ((2 : ℝ) • u) hb))
      else if ht : isTernPt u then Atom.tern (Quotient.mk ternOrbSetoid ⟨ternVecOf ht.1,
        fun h0 => ht.2 ((ternVecOf_eq_zero_iff ht.1).mp h0)⟩)
      else Atom.exc (excOrbOf (excPlaneCoord (by tauto : isExcPt u)))
  -- Equivariance of blockAtomOf under L_1 ⋊ (C_6 × Q)
  have hblockAtom_equiv : ∀ (u w : Euc 8) (m : Fin 6) (q : Q2)
      (hu : isBinPt u ∨ isTernPt u ∨ isExcPt u),
      w ∈ c6BlockLatticeL1 →
      let u' := (c6ScalarZeta6 ^ m.1 * qOrth q) u + w
      ∃ hu' : isBinPt u' ∨ isTernPt u' ∨ isExcPt u',
        blockAtomOf u' hu' = qActAtom q (blockAtomOf u hu) := by
    intro u w m q hu hw u'
    have hL1_h : ∀ v ∈ c6BlockLatticeL1, (c6ScalarZeta6 ^ m.1 * qOrth q) v ∈ c6BlockLatticeL1 := fun v hv =>
      c6BlockLatticeL1_zeta6_pow m.1 (c6BlockLatticeL1_qOrth q hv)
    -- Dispatch on the 3 mutually exclusive cases of hu!
    by_cases hb : isBinPt u
    · have hb' : isBinPt u' := by
        show (2 : ℝ) • ((c6ScalarZeta6 ^ m.1 * qOrth q) u + w) ∈ c6BlockLatticeL1
        rw [smul_add, ← map_smul, show (2 : ℝ) • w = w + w from two_smul ℝ w]
        exact c6BlockLatticeL1_add (hL1_h _ hb) (c6BlockLatticeL1_add hw hw)
      refine ⟨Or.inl hb', ?_⟩
      simp only [blockAtomOf, hb, hb', ↓reduceDIte, qActAtom]
      apply congrArg Atom.bin
      have h2wL1 : (2 : ℝ) • w ∈ c6BlockLatticeL1 := by rw [two_smul]; exact c6BlockLatticeL1_add hw hw
      have h2u' : (2 : ℝ) • u' = (c6ScalarZeta6 ^ m.1) (qOrth q ((2 : ℝ) • u)) + (2 : ℝ) • w := by
        simp only [u', smul_add, ← map_smul]; rfl
      have h2w0 : l1ToF4 ((2 : ℝ) • w) h2wL1 = 0 := (l1ToF4_eq_zero_iff h2wL1).mpr ⟨w, hw, rfl⟩
      have hpow_f4 : ∀ (r : ℕ) (z : Euc 8) (hz : z ∈ c6BlockLatticeL1),
          Quotient.mk binOrbSetoid (l1ToF4 ((c6ScalarZeta6 ^ r) z) (c6BlockLatticeL1_zeta6_pow r hz)) =
          Quotient.mk binOrbSetoid (l1ToF4 z hz) := by
        intro r; induction r with
        | zero => intro z hz; exact congrArg (Quotient.mk binOrbSetoid) (l1ToF4_eq_of_eq _ hz (by simp))
        | succ r ih =>
          intro z hz
          have h1 : Quotient.mk binOrbSetoid (l1ToF4 (c6ScalarZeta6 ((c6ScalarZeta6 ^ r) z))
              (c6BlockLatticeL1_zeta6 (c6BlockLatticeL1_zeta6_pow r hz))) =
              Quotient.mk binOrbSetoid (l1ToF4 ((c6ScalarZeta6 ^ r) z) (c6BlockLatticeL1_zeta6_pow r hz)) := by
            rw [l1ToF4_zeta6 (c6BlockLatticeL1_zeta6_pow r hz)]
            exact Quotient.sound (Or.inr (Or.inr (funext fun j => (mulZeta6F4_cube _).symm)))
          have hstep : l1ToF4 ((c6ScalarZeta6 ^ (r + 1)) z) (c6BlockLatticeL1_zeta6_pow (r + 1) hz) =
              l1ToF4 (c6ScalarZeta6 ((c6ScalarZeta6 ^ r) z)) (c6BlockLatticeL1_zeta6 (c6BlockLatticeL1_zeta6_pow r hz)) :=
            l1ToF4_eq_of_eq (c6BlockLatticeL1_zeta6_pow (r + 1) hz)
              (c6BlockLatticeL1_zeta6 (c6BlockLatticeL1_zeta6_pow r hz)) (by rw [pow_succ']; rfl)
          rw [hstep]; exact h1.trans (ih z hz)
      have hadd_f4 : l1ToF4 ((2 : ℝ) • u') hb' =
          l1ToF4 ((c6ScalarZeta6 ^ m.1) (qOrth q ((2 : ℝ) • u))) (hL1_h _ hb) := by
        have h := l1ToF4_add (hL1_h _ hb) h2wL1
        rw [h2w0] at h
        have hstep := l1ToF4_eq_of_eq hb' (c6BlockLatticeL1_add (hL1_h _ hb) h2wL1) h2u'
        rw [hstep, h]
        funext j; simp
      rw [hadd_f4, hpow_f4 m.1 (qOrth q ((2 : ℝ) • u)) (c6BlockLatticeL1_qOrth q hb), l1ToF4_qOrth q hb]
      rfl
    · by_cases ht : isTernPt u
      · have hcomm_z : (c6ScalarZeta6 ^ 2) * (c6ScalarZeta6 ^ m.1 * qOrth q) =
            (c6ScalarZeta6 ^ m.1 * qOrth q) * (c6ScalarZeta6 ^ 2) := by
          have hcq : c6ScalarZeta6 ^ 2 * qOrth q = qOrth q * c6ScalarZeta6 ^ 2 := by
            rw [pow_two, mul_assoc, ← qOrth_comm_zeta6, ← mul_assoc, ← qOrth_comm_zeta6, mul_assoc]
          have hcm : c6ScalarZeta6 ^ 2 * c6ScalarZeta6 ^ m.1 = c6ScalarZeta6 ^ m.1 * c6ScalarZeta6 ^ 2 := by
            rw [← pow_add, ← pow_add, add_comm]
          calc _ = (c6ScalarZeta6 ^ 2 * c6ScalarZeta6 ^ m.1) * qOrth q := by group
            _ = c6ScalarZeta6 ^ m.1 * (c6ScalarZeta6 ^ 2 * qOrth q) := by rw [hcm]; group
            _ = _ := by rw [hcq]; group
        have ht1' : (c6ScalarZeta6 ^ 2) u' - u' ∈ c6BlockLatticeL1 := by
          have hrew : (c6ScalarZeta6 ^ 2) u' - u' =
              (c6ScalarZeta6 ^ m.1 * qOrth q) ((c6ScalarZeta6 ^ 2) u - u) + ((c6ScalarZeta6 ^ 2) w - w) := by
            simp only [u', map_add, map_sub]
            have h1 : (c6ScalarZeta6 ^ 2) ((c6ScalarZeta6 ^ m.1 * qOrth q) u) =
                (c6ScalarZeta6 ^ m.1 * qOrth q) ((c6ScalarZeta6 ^ 2) u) := congrArg (fun g : Orth 8 => g u) hcomm_z
            rw [h1]; abel
          rw [hrew]
          exact c6BlockLatticeL1_add (hL1_h _ ht.1) (c6BlockLatticeL1_sub (c6BlockLatticeL1_zeta6_pow 2 hw) hw)
        have hvec_rel : ternVecOf ht1' = (if m.1 % 2 = 0 then (1 : ZMod 3) else -1) •
            (fun j => (qSign q j : ZMod 3) * ternVecOf ht.1 j) := by
          -- Step through w, qOrth q, and m applications of c6ScalarZeta6!
          have ht_mq : (c6ScalarZeta6 ^ 2) ((c6ScalarZeta6 ^ m.1 * qOrth q) u) -
              (c6ScalarZeta6 ^ m.1 * qOrth q) u ∈ c6BlockLatticeL1 := by
            have h1 : (c6ScalarZeta6 ^ 2) ((c6ScalarZeta6 ^ m.1 * qOrth q) u) -
                (c6ScalarZeta6 ^ m.1 * qOrth q) u =
                (c6ScalarZeta6 ^ m.1 * qOrth q) ((c6ScalarZeta6 ^ 2) u - u) := by
              rw [map_sub]; congr 1; exact congrArg (fun g : Orth 8 => g u) hcomm_z
            rw [h1]; exact hL1_h _ ht.1
          have hsub_w : ternVecOf ht1' = ternVecOf ht_mq := by
            have hdiff := ternVecOf_sub ht1' ht_mq
            have hw_eq : u' - (c6ScalarZeta6 ^ m.1 * qOrth q) u = w := by simp [u']
            have hwL1' : (c6ScalarZeta6 ^ 2) w - w ∈ c6BlockLatticeL1 :=
              c6BlockLatticeL1_sub (c6BlockLatticeL1_zeta6_pow 2 hw) hw
            have hw0 : ternVecOf hwL1' = 0 := (ternVecOf_eq_zero_iff hwL1').mpr hw
            have hsub0 : ternVecOf ht1' - ternVecOf ht_mq = 0 := by
              rw [← hdiff]
              exact (ternVecOf_eq_of_eq _ hwL1' hw_eq).trans hw0
            exact sub_eq_zero.mp hsub0
          rw [hsub_w]
          have hpow_t : ∀ (r : ℕ) (z : Euc 8) (hz : (c6ScalarZeta6 ^ 2) z - z ∈ c6BlockLatticeL1)
              (hzr : (c6ScalarZeta6 ^ 2) ((c6ScalarZeta6 ^ r) z) - (c6ScalarZeta6 ^ r) z ∈ c6BlockLatticeL1),
              ternVecOf hzr = (if r % 2 = 0 then (1 : ZMod 3) else -1) • ternVecOf hz := by
            intro r; induction r with
            | zero =>
              intro z hz hzr
              have : ternVecOf hzr = ternVecOf hz := ternVecOf_eq_of_eq hzr hz (by simp)
              rw [this]; simp
            | succ r ih =>
              intro z hz hzr
              have hzr' : (c6ScalarZeta6 ^ 2) ((c6ScalarZeta6 ^ r) z) - (c6ScalarZeta6 ^ r) z ∈ c6BlockLatticeL1 := by
                have : (c6ScalarZeta6 ^ 2) ((c6ScalarZeta6 ^ r) z) - (c6ScalarZeta6 ^ r) z =
                    (c6ScalarZeta6 ^ r) ((c6ScalarZeta6 ^ 2) z - z) := by
                  rw [map_sub]; congr 1
                  change (c6ScalarZeta6 ^ 2 * c6ScalarZeta6 ^ r) z = (c6ScalarZeta6 ^ r * c6ScalarZeta6 ^ 2) z
                  rw [← pow_add, ← pow_add, add_comm]
                rw [this]; exact c6BlockLatticeL1_zeta6_pow r hz
              have hstep := ternVecOf_zeta6 hzr'
              have hstep' : ternVecOf hzr = -ternVecOf hzr' :=
                (ternVecOf_eq_of_eq hzr _ (by rw [pow_succ']; rfl)).trans hstep
              rw [hstep', ih z hz hzr']
              by_cases hpar : r % 2 = 0
              · have hpar1 : (r + 1) % 2 ≠ 0 := by omega
                simp [hpar, hpar1]
              · have hpar1 : (r + 1) % 2 = 0 := by omega
                simp [hpar, hpar1]
          have hq_t := ternVecOf_qOrth q ht.1
          exact (hpow_t m.1 (qOrth q u) _ _).trans (by rw [hq_t])
        have ht2' : u' ∉ c6BlockLatticeL1 := by
          intro hmem
          have h0 := (ternVecOf_eq_zero_iff ht1').mpr hmem
          rw [hvec_rel] at h0
          have hq0 : (fun j => (qSign q j : ZMod 3) * ternVecOf ht.1 j) = 0 := by
            by_cases hp : m.1 % 2 = 0
            · simpa [hp] using h0
            · simp only [hp, ↓reduceIte, neg_smul, one_smul, neg_eq_zero] at h0; exact h0
          apply ht.2; rw [← ternVecOf_eq_zero_iff ht.1]
          funext j
          have hj := congrFun hq0 j
          rcases qSign_sq q j with hs | hs <;> simp [hs] at hj <;> exact hj
        have hnotbin' : ¬ isBinPt u' := fun hbu' => ht2' (bin_and_tern_imp_mem_L1 hbu' ht1')
        have ht' : isTernPt u' := ⟨ht1', ht2'⟩
        refine ⟨Or.inr (Or.inl ht'), ?_⟩
        simp only [blockAtomOf, hb, ht, hnotbin', ht', ↓reduceDIte, qActAtom]
        apply congrArg Atom.tern; apply Quotient.sound
        by_cases hp : m.1 % 2 = 0
        · left; simpa [hp, qActTernNZ] using hvec_rel.symm
        · right
          have hvec' : (fun j => (qSign q j : ZMod 3) * ternVecOf ht.1 j) = -ternVecOf ht1' := by
            have h1 : ternVecOf ht1' = -(fun j => (qSign q j : ZMod 3) * ternVecOf ht.1 j) := by
              simpa [hp] using hvec_rel
            exact neg_eq_iff_eq_neg.mp h1.symm
          simpa [qActTernNZ] using hvec'
      · have he : isExcPt u := by tauto
        rcases isExcPt_qOrth_inv q he with ⟨hqe, hqcoord⟩
        have hpow_e : ∀ (r : ℕ) (z : Euc 8) (hz : isExcPt z),
            ∃ hzr : isExcPt ((c6ScalarZeta6 ^ r) z), excPlaneCoord hzr = (stepExcPlane^[r]) (excPlaneCoord hz) := by
          intro r; induction r with
          | zero => intro z hz; exact ⟨by simpa using hz, excPlaneCoord_eq_of_eq _ hz (by simp)⟩
          | succ r ih =>
            intro z hz
            rcases ih z hz with ⟨hzr, hzc⟩
            rcases isExcPt_zeta6_step hzr with ⟨hz1, hzc1⟩
            refine ⟨by simpa [pow_succ'] using hz1, ?_⟩
            rw [Function.iterate_succ_apply', ← hzc]
            exact (excPlaneCoord_eq_of_eq _ hz1 (by rw [pow_succ']; rfl)).trans hzc1
        rcases hpow_e m.1 (qOrth q u) hqe with ⟨hme, hmcoord⟩
        rcases isExcPt_add_L1 hme hw with ⟨he', hcoord'⟩
        have hnotbin' : ¬ isBinPt u' := isExcPt_not_bin he'
        have hnottern' : ¬ isTernPt u' := isExcPt_not_tern he'
        refine ⟨Or.inr (Or.inr he'), ?_⟩
        simp only [blockAtomOf, hb, ht, hnotbin', hnottern', ↓reduceDIte, qActAtom]
        apply congrArg Atom.exc
        have hcoord_eq : excPlaneCoord (by tauto : isExcPt u') = excPlaneCoord he' := rfl
        rw [hcoord_eq, hcoord', hmcoord, hqcoord]
        have horb_iter : ∀ (r : ℕ) (p : F4 × F4), p.1 ≠ 0 →
            excOrbOf ((stepExcPlane^[r]) p) = excOrbOf p := by
          intro r; induction r with
          | zero => intro _ _; rfl
          | succ r ih =>
            intro p hp
            rw [Function.iterate_succ_apply']
            have hne : ((stepExcPlane^[r]) p).1 ≠ 0 := by
              clear ih; induction r with
              | zero => exact hp
              | succ t iht =>
                rw [Function.iterate_succ_apply']
                dsimp only [stepExcPlane]; split_ifs <;> (dsimp only; decide)
            rw [stepExcPlane_orb _ hne, ih p hp]
        exact horb_iter m.1 (excPlaneCoord he) (excPlaneCoord_r_ne_zero he)
  -- Define Adm := {y : Fin k → Atom | ∀ j, atomIsExc (y j) = true → ∀ q : Q2, ∃ g ∈ Gbar, wreathAct g y = y ∧ g.perm j = j ∧ g.signs j = q}
  let Adm : Set (Fin k → Atom) :=
    {y | ∀ j : Fin k, atomIsExc (y j) = true →
      ∀ q : Q2, ∃ g ∈ Gbar, wreathAct g y = y ∧ g.perm j = j ∧ g.signs j = q}
  have hAdm_inv : ∀ g ∈ Gbar, ∀ y ∈ Adm, wreathAct g y ∈ Adm := by
    intro g hg y hy j hj q
    have hj' : atomIsExc (y (g.perm.symm j)) = true := by
      simpa [wreathAct, qActAtom_isExc] using hj
    rcases hy (g.perm.symm j) hj' q with ⟨h, hh, hact, hperm, hsign⟩
    refine ⟨g * h * g⁻¹, Gbar.mul_mem (Gbar.mul_mem hg hh) (Gbar.inv_mem hg), ?_, ?_, ?_⟩
    · rw [wreathAct_mul, wreathAct_mul, ← wreathAct_mul g⁻¹ g, inv_mul_cancel, wreathAct_one, hact]
    · change (g.perm * h.perm * g.perm⁻¹) j = j
      simp [Equiv.Perm.mul_apply, hperm]
    · have h1 : (g * h * g⁻¹).signs j = g.signs (h.perm (g.perm⁻¹ j)) + (h.signs (g.perm⁻¹ j) + g.signs (g.perm⁻¹ j)) := by
        simp [HMul.hMul, Mul.mul, Inv.inv, add_assoc]
      have hgs : g.perm⁻¹ j = g.perm.symm j := rfl
      rw [h1, hgs, hperm, hsign]
      have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases g.signs (g.perm.symm j) with ⟨a, b⟩; rcases q with ⟨c, d⟩
      rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl <;>
        rcases hZ2 c with rfl | rfl <;> rcases hZ2 d with rfl | rfl <;> decide
  let linG : Γ →* pointGroup Γ :=
    { toFun := fun f => ⟨linearPart f.1, ⟨f.1, f.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one linearPart)
      map_mul' := fun a b => Subtype.ext (map_mul linearPart a.1 b.1) }
  -- For every maximal finite F ≤ Γ and x ∈ fixSet F, classify every block j into bin ∪ tern ∪ exc!
  have hF_classify : ∀ (F : Subgroup Γ) (_hF : IsMaximalFinite Γ F) (x : Euc (8 * k)) (_hx : x ∈ fixSet F),
      (∀ j : Fin k, isBinPt (blockProj8 k j x) ∨ isTernPt (blockProj8 k j x) ∨
        (isExcPt (blockProj8 k j x) ∧ ∀ q : Q2, ∃ f ∈ F,
          gPerm (linG f) j = j ∧ gQ (linG f) j = q)) := by
    intro F hF x hx j
    -- Local stabilizer subgroup H_j ≤ K_1 × Q on block j
    let Fj : Subgroup F :=
      { carrier := {f : F | gPerm (linG f.1) j = j}
        one_mem' := by
          change gPerm (linG 1) j = j
          rw [map_one linG]
          exact congrArg (fun w : WreathQ k => w.perm j) (map_one piBar)
        mul_mem' := by
          intro a b ha hb
          change gPerm (linG (a.1 * b.1)) j = j
          rw [map_mul linG, (hpiBar_mul (linG a.1) (linG b.1)).1]
          change gPerm (linG a.1) (gPerm (linG b.1) j) = j
          rw [show gPerm (linG b.1) j = j from hb, show gPerm (linG a.1) j = j from ha]
        inv_mem' := by
          intro a ha
          change gPerm (linG a.1⁻¹) j = j
          have h := (hpiBar_mul (linG a.1) (linG a.1⁻¹)).1
          have h1 : gPerm 1 j = j := congrArg (fun w : WreathQ k => w.perm j) (map_one piBar)
          rw [← map_mul, mul_inv_cancel, map_one] at h
          have h2 : gPerm (linG a.1) (gPerm (linG a.1⁻¹) j) = j := by
            have := congrArg (fun p : Equiv.Perm (Fin k) => p j) h.symm
            simpa [h1] using this
          exact (gPerm (linG a.1)).injective (h2.trans ha.symm) }
    let locLin : Fj →* Orth 8 :=
      { toFun := fun f => c6ScalarZeta6 ^ (gM (linG f.1.1) j).1 * qOrth (gQ (linG f.1.1) j)
        map_one' := by
          apply LinearIsometryEquiv.ext; intro u
          have h := hgAct 1 (blockEmbed8 k j u) j
          have h1 : gPerm 1 j = j := congrArg (fun w : WreathQ k => w.perm j) (map_one piBar)
          rw [h1, blockProj8_embed_same] at h
          change (c6ScalarZeta6 ^ (gM (linG 1) j).1 * qOrth (gQ (linG 1) j)) u = u
          rw [map_one linG]; simpa [blockProj8_embed_same] using h.symm
        map_mul' := fun a b => by
          apply LinearIsometryEquiv.ext; intro u
          let ga : pointGroup Γ := linG a.1.1
          let gb : pointGroup Γ := linG b.1.1
          have h1 := hgAct (ga * gb) (blockEmbed8 k j u) j
          have h2 := hgAct ga (gb.1 (blockEmbed8 k j u)) j
          have h3 := hgAct gb (blockEmbed8 k j u) j
          have hp_ab : gPerm (ga * gb) j = j := by
            rw [(hpiBar_mul ga gb).1]
            change gPerm ga (gPerm gb j) = j
            rw [show gPerm gb j = j from b.2, show gPerm ga j = j from a.2]
          rw [hp_ab, blockProj8_embed_same] at h1
          rw [b.2, blockProj8_embed_same] at h3
          rw [a.2, h3] at h2
          change (c6ScalarZeta6 ^ (gM (linG (a.1.1 * b.1.1)) j).1 * qOrth (gQ (linG (a.1.1 * b.1.1)) j)) u = _
          rw [map_mul linG]; exact h1.symm.trans h2 }
    let Hj : Subgroup (Orth 8) := locLin.range
    have hHj_sub : ∀ h ∈ Hj, h ∈ Subgroup.closure ({c6ScalarZeta6} : Set (Orth 8)) ⊔ c6KleinQ := by
      rintro _ ⟨f, rfl⟩; exact (mem_c6K1_sup_Q_iff _).mpr ⟨_, _, rfl⟩
    have hHj_fix : ∀ h ∈ Hj, h (blockProj8 k j x) - blockProj8 k j x ∈ c6BlockLatticeL1 := by
      rintro _ ⟨f, rfl⟩
      have hfx : f.1.1.1 x = x := hx f.1.1 f.1.2
      let gf : pointGroup Γ := linG f.1.1
      have hf_trans : f.1.1.1 0 ∈ c6LatticeK k := by
        rw [← hSub.2.1]; show transIsom (f.1.1.1 0) ∈ Γ
        have heq : transIsom (f.1.1.1 0) = f.1.1.1 * gf.1.toIsometryEquiv⁻¹ := by
          apply IsometryEquiv.ext; intro y
          have h1 := isom_apply_eq f.1.1.1 (gf.1.symm y); simp [gf, linG] at h1; exact h1.symm
        rw [heq]; exact Γ.mul_mem f.1.1.2 (Γ.inv_mem (hSub.2.2.1 gf.1 gf.2))
      have hact := hgAct gf x j
      rw [f.2] at hact
      have hproj_eq : blockProj8 k j (gf.1 x) + blockProj8 k j (f.1.1.1 0) = blockProj8 k j x := by
        rw [← blockProj8_add]
        change blockProj8 k j (linearPart f.1.1.1 x + f.1.1.1 0) = blockProj8 k j x
        rw [← isom_apply_eq f.1.1.1 x, hfx]
      have hsub_eq : locLin f (blockProj8 k j x) - blockProj8 k j x = -(blockProj8 k j (f.1.1.1 0)) := by
        change (c6ScalarZeta6 ^ (gM gf j).1 * qOrth (gQ gf j)) (blockProj8 k j x) - blockProj8 k j x = _
        rw [← hact]; exact eq_neg_of_add_eq_zero_left (by rw [← hproj_eq]; abel)
      rw [hsub_eq]; exact c6BlockLatticeL1_neg (hf_trans j)
    rcases single_block_local_dichotomy (blockProj8 k j x) Hj hHj_sub hHj_fix with
      hb | ht | ⟨he, hallQ⟩ | ⟨d, hd_fix, hd_bin⟩
    · exact Or.inl hb
    · exact Or.inr (Or.inl ht)
    · right; right; refine ⟨he, fun q => ?_⟩
      rcases hallQ q with ⟨f, hf⟩
      refine ⟨f.1.1, f.1.2, f.2, ?_⟩
      have hf' : c6ScalarZeta6 ^ (gM (linG f.1.1) j).1 * qOrth (gQ (linG f.1.1) j) =
          c6ScalarZeta6 ^ (0 : Fin 6).1 * qOrth q := by
        dsimp only [locLin] at hf; simpa using hf
      exact (c6_mq_unique hf').2
    · -- Propagate d along the F-orbit of block j to build x' ∈ fixSet F with 2 • x'_j ∈ L_1!
      -- Then pureNegBlock j + shift 2 • x'_j lies in pointStab Γ x' = F (by maximality), forcing isBinPt (x_j)!
      classical
      left
      obtain ⟨x', hx'_proj⟩ : ∃ x' : Euc (8 * k), ∀ i : Fin k,
          (∀ f : F, gPerm (linG f.1) j = i →
            blockProj8 k i x' = blockProj8 k i (f.1.1 (x + blockEmbed8 k j d))) ∧
          ((¬ ∃ f : F, gPerm (linG f.1) j = i) →
            blockProj8 k i x' = blockProj8 k i x) := by
        let x0 : Euc (8 * k) := WithLp.toLp 2 fun idx =>
          let p := (finProdFinEquiv (m := 8) (n := k)).symm idx
          if hex : ∃ f : F, gPerm (linG f.1) j = p.2 then
            (blockProj8 k p.2 ((Classical.choose hex).1.1 (x + blockEmbed8 k j d))) p.1
          else x idx
        refine ⟨x0, fun i => ?_⟩
        have hindep : ∀ (f1 f2 : F),
            gPerm (linG f1.1) j = i →
            gPerm (linG f2.1) j = i →
            blockProj8 k i (f1.1.1 (x + blockEmbed8 k j d)) =
            blockProj8 k i (f2.1.1 (x + blockEmbed8 k j d)) := by
          intro f1 f2 hf1 hf2
          have hlin1 : f1.1.1 (x + blockEmbed8 k j d) = x + linearPart f1.1.1 (blockEmbed8 k j d) := by
            rw [isom_apply_eq f1.1.1 (x + blockEmbed8 k j d), map_add, add_right_comm,
              ← isom_apply_eq f1.1.1 x, hx f1.1 f1.2]
          have hlin2 : f2.1.1 (x + blockEmbed8 k j d) = x + linearPart f2.1.1 (blockEmbed8 k j d) := by
            rw [isom_apply_eq f2.1.1 (x + blockEmbed8 k j d), map_add, add_right_comm,
              ← isom_apply_eq f2.1.1 x, hx f2.1 f2.2]
          rw [hlin1, hlin2, blockProj8_add, blockProj8_add]
          congr 1
          let g1 : pointGroup Γ := linG f1.1
          let g2 : pointGroup Γ := linG f2.1
          let frel : F := f2⁻¹ * f1
          have hfrel_lin : linG frel.1 = g2⁻¹ * g1 := by
            change linG (f2.1⁻¹ * f1.1) = _; rw [map_mul, map_inv]
          have hfrel_j : frel ∈ Fj := by
            change gPerm (linG frel.1) j = j
            rw [hfrel_lin, (hpiBar_mul g2⁻¹ g1).1]
            have hinv : gPerm g2⁻¹ = (gPerm g2)⁻¹ := congrArg WreathQ.perm (map_inv piBar g2)
            rw [hinv, Equiv.Perm.mul_apply, hf1, ← hf2]; exact Equiv.symm_apply_apply (gPerm g2) j
          have hfix_d : locLin ⟨frel, hfrel_j⟩ d = d := hd_fix _ ⟨⟨frel, hfrel_j⟩, rfl⟩
          have h21 : blockProj8 k i (g1.1 (blockEmbed8 k j d)) =
              blockProj8 k i (g2.1 ((g2⁻¹ * g1).1 (blockEmbed8 k j d))) := by simp
          change blockProj8 k i (g1.1 (blockEmbed8 k j d)) = blockProj8 k i (g2.1 (blockEmbed8 k j d))
          rw [h21]
          have hact_rel : blockProj8 k j ((g2⁻¹ * g1).1 (blockEmbed8 k j d)) = d := by
            have h := hgAct (g2⁻¹ * g1) (blockEmbed8 k j d) j
            rw [← hfrel_lin] at h ⊢
            rw [hfrel_j, blockProj8_embed_same] at h
            exact h.trans hfix_d
          have hact2a := hgAct g2 ((g2⁻¹ * g1).1 (blockEmbed8 k j d)) j
          have hact2b := hgAct g2 (blockEmbed8 k j d) j
          rw [hf2, hact_rel] at hact2a
          rw [hf2, blockProj8_embed_same] at hact2b
          exact hact2a.trans hact2b.symm
        refine ⟨fun f hf => ?_, fun hno => ?_⟩
        · ext a
          have hs := Equiv.symm_apply_apply (finProdFinEquiv (m := 8) (n := k)) (a, i)
          have hex : ∃ f : F, gPerm (linG f.1) j = i := ⟨f, hf⟩
          change (if hex' : ∃ f : F, gPerm (linG f.1) j = ((finProdFinEquiv (m := 8) (n := k)).symm
            (finProdFinEquiv (m := 8) (n := k) (a, i))).2 then _ else _) = _
          simp only [hs, hex, ↓reduceDIte]
          exact congrArg (fun w : Euc 8 => w a) (hindep (Classical.choose hex) f (Classical.choose_spec hex) hf)
        · ext a
          have hs := Equiv.symm_apply_apply (finProdFinEquiv (m := 8) (n := k)) (a, i)
          change (if hex' : ∃ f : F, gPerm (linG f.1) j = ((finProdFinEquiv (m := 8) (n := k)).symm
            (finProdFinEquiv (m := 8) (n := k) (a, i))).2 then _ else _) = _
          simp only [hs, hno, ↓reduceDIte]; rfl
      have hx'_fix : x' ∈ fixSet F := by
        intro f hf
        let gf : pointGroup Γ := linG f
        apply blockProj8_ext; intro i
        let i0 := (gPerm gf).symm i
        have hi0 : gPerm gf i0 = i := Equiv.apply_symm_apply _ i
        have hfx' : blockProj8 k i (f.1 x') =
            blockProj8 k i (f.1 x) + (c6ScalarZeta6 ^ (gM gf i0).1 * qOrth (gQ gf i0))
              (blockProj8 k i0 x' - blockProj8 k i0 x) := by
          have h1 : f.1 x' = f.1 x + gf.1 (x' - x) := by
            change f.1 x' = f.1 x + linearPart f.1 (x' - x)
            rw [isom_apply_eq f.1 x', isom_apply_eq f.1 x, map_sub]; abel
          rw [h1, blockProj8_add]
          congr 1
          have hact := hgAct gf (x' - x) i0
          rw [hi0] at hact; exact hact
        rw [hfx', hx f hf]
        by_cases hex0 : ∃ f0 : F, gPerm (linG f0.1) j = i0
        · rcases hex0 with ⟨f0, hf0⟩
          let ff0 : F := (⟨f, hf⟩ : F) * f0
          have hf_prod : gPerm (linG ff0.1) j = i := by
            change gPerm (linG (f * f0.1)) j = i
            rw [map_mul, (hpiBar_mul gf (linG f0.1)).1]; simp [Equiv.Perm.mul_apply, hf0, hi0]
          rw [(hx'_proj i0).1 f0 hf0, (hx'_proj i).1 ff0 hf_prod]
          have hlin0 : f0.1.1 (x + blockEmbed8 k j d) - x = linearPart f0.1.1 (blockEmbed8 k j d) := by
            rw [isom_apply_eq f0.1.1 (x + blockEmbed8 k j d), map_add, add_right_comm,
              ← isom_apply_eq f0.1.1 x, hx f0.1 f0.2]; abel
          have hlin1 : (f.1 * f0.1.1) (x + blockEmbed8 k j d) =
              x + gf.1 (linearPart f0.1.1 (blockEmbed8 k j d)) := by
            have hff : (f.1 * f0.1.1) x = x := hx (f * f0.1) (F.mul_mem hf f0.2)
            rw [isom_apply_eq (f.1 * f0.1.1) (x + blockEmbed8 k j d), map_add, add_right_comm,
              ← isom_apply_eq (f.1 * f0.1.1) x, hff]
            simp [gf, linG, map_mul]
          change blockProj8 k i x + (c6ScalarZeta6 ^ (gM gf i0).1 * qOrth (gQ gf i0))
              (blockProj8 k i0 (f0.1.1 (x + blockEmbed8 k j d) - x)) =
              blockProj8 k i ((f.1 * f0.1.1) (x + blockEmbed8 k j d))
          rw [hlin0, hlin1, blockProj8_add, ← hgAct gf (linearPart f0.1.1 (blockEmbed8 k j d)) i0, hi0]
        · have hno : ¬ ∃ f1 : F, gPerm (linG f1.1) j = i := by
            rintro ⟨f1, hf1⟩
            apply hex0
            refine ⟨(⟨f, hf⟩ : F)⁻¹ * f1, ?_⟩
            change gPerm (linG (f⁻¹ * f1.1)) j = i0
            rw [map_mul, map_inv, (hpiBar_mul gf⁻¹ (linG f1.1)).1]
            have hinv : gPerm gf⁻¹ = (gPerm gf)⁻¹ := congrArg WreathQ.perm (map_inv piBar gf)
            rw [hinv, Equiv.Perm.mul_apply, hf1]; rfl
          rw [(hx'_proj i0).2 hex0, (hx'_proj i).2 hno, sub_self, map_zero, add_zero]
      have hx'_j : blockProj8 k j x' = blockProj8 k j x + d := by
        have h1 := (hx'_proj j).1 1 (by change gPerm (linG 1) j = j; rw [map_one]; exact congrArg (fun w : WreathQ k => w.perm j) (map_one piBar))
        simpa [blockProj8_add, blockProj8_embed_same] using h1
      -- Construct pure block-j inversion fixing x' inside Γ!
      let negJ : Orth (8 * k) := pureZeta6 k (Function.update (fun _ => 0) j 3)
      have hnegJ_mem : negJ.toIsometryEquiv ∈ Γ := hSub.2.2.1 negJ (hSub.2.2.2.1 (pureZeta6_mem_kernel k _))
      have h2xj_lat : blockEmbed8 k j ((2 : ℝ) • blockProj8 k j x') ∈ transLattice Γ := by
        rw [show (_ ∈ transLattice Γ) ↔ _ ∈ (transLattice Γ : Set (Euc (8 * k))) from Iff.rfl, hSub.2.1]
        intro i
        by_cases hij : i = j
        · subst hij; rw [blockProj8_embed_same, hx'_j]; exact hd_bin
        · rw [blockProj8_embed_ne k hij]; exact c6BlockLatticeL1_zero
      let gNeg : Γ := ⟨transIsom (blockEmbed8 k j ((2 : ℝ) • blockProj8 k j x')) * negJ.toIsometryEquiv,
        Γ.mul_mem h2xj_lat hnegJ_mem⟩
      have hgNeg_fix : gNeg.1 x' = x' := by
        apply blockProj8_ext; intro i
        change blockProj8 k i (negJ x' + blockEmbed8 k j ((2 : ℝ) • blockProj8 k j x')) = blockProj8 k i x'
        rw [blockProj8_add, blockProj8_pureZeta6]
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self, blockProj8_embed_same, show (3 : Fin 6).1 = 3 from rfl]
          have hneg : (c6ScalarZeta6 ^ 3) (blockProj8 k i x') = -(blockProj8 k i x') := by
            apply c6_pair_ext; intro r; rw [pairOfEuc8_c6ScalarZeta6_pow]; ext <;> simp [cMul, zeta6Pow, pairOfEuc8]
          rw [hneg]; module
        · rw [Function.update_of_ne hij, blockProj8_embed_ne k hij]; simp
      have hgNeg_in_F : gNeg ∈ F := by
        have hle : F ≤ pointStab Γ x' := fun f hf => hx'_fix f hf
        have heq := hF.2 (pointStab Γ x') (pointStab_finite hΓ.1 x') hle
        rw [← heq]; exact hgNeg_fix
      have hgNeg_lin : linearPart gNeg.1 = negJ := by
        simp [gNeg, map_mul, linearPart_transIsom]
        apply LinearIsometryEquiv.ext; intro v
        simp [linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply]
      -- Now gNeg ∈ F has linearPart = negJ, so gNeg ∈ Fj and locLin gNeg = c6ScalarZeta6 ^ 3 ∈ Hj!
      have hgNeg_j : gPerm (linG gNeg) j = j ∧ gM (linG gNeg) j = 3 ∧ gQ (linG gNeg) j = 0 := by
        have hact_neg : ∀ (v : Euc (8 * k)) (i : Fin k),
            blockProj8 k ((1 : Equiv.Perm (Fin k)) i) ((linG gNeg).1 v) =
              (c6ScalarZeta6 ^ (Function.update (fun _ : Fin k => (0 : Fin 6)) j 3 i).1 * qOrth 0)
                (blockProj8 k i v) := fun v i => by
          change blockProj8 k i (linearPart gNeg.1 v) = _
          rw [hgNeg_lin, blockProj8_pureZeta6, qOrth_zero, mul_one]
        rcases wreath_data_unique (hgAct (linG gNeg)) hact_neg with ⟨hσ, hh⟩
        have hmq := c6_mq_unique (congrFun hh j)
        exact ⟨by rw [hσ]; rfl, by simpa using hmq.1, hmq.2⟩
      have h3_in_Hj : c6ScalarZeta6 ^ 3 ∈ Hj := by
        refine ⟨⟨⟨gNeg, hgNeg_in_F⟩, hgNeg_j.1⟩, ?_⟩
        change c6ScalarZeta6 ^ (gM (linG gNeg) j).1 * qOrth (gQ (linG gNeg) j) = c6ScalarZeta6 ^ 3
        rw [hgNeg_j.2.1, hgNeg_j.2.2, qOrth_zero, mul_one]; rfl
      have h3f := hHj_fix _ h3_in_Hj
      have hneg : (c6ScalarZeta6 ^ 3) (blockProj8 k j x) = -(blockProj8 k j x) := by
        apply c6_pair_ext; intro r; rw [pairOfEuc8_c6ScalarZeta6_pow]; ext <;> simp [cMul, zeta6Pow, pairOfEuc8]
      have h2x : (2 : ℝ) • blockProj8 k j x = -((c6ScalarZeta6 ^ 3) (blockProj8 k j x) - blockProj8 k j x) := by
        rw [hneg]; module
      rw [isBinPt, h2x]; exact c6BlockLatticeL1_neg h3f
  -- Now prove the injection [F] ↦ Gbar · y ∈ Adm/Gbar with 2^{fixDim F} ≤ tupleWeight y!
  have hcls_map : ∀ c : MaxFiniteClasses Γ,
      ∃ y : Fin k → Atom, y ∈ Adm ∧
        (2 : ℕ) ^ classDim c ≤ tupleWeight y ∧
        (∀ c' : MaxFiniteClasses Γ, ∀ y' : Fin k → Atom,
          (∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F) (x : Euc (8 * k)) (hx : x ∈ fixSet F),
            Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = c' ∧
            ∀ j, y' j = blockAtomOf (blockProj8 k j x)
              (by rcases hF_classify F hF x hx j with h | h | ⟨h, _⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))) →
          (∃ g ∈ Gbar, wreathAct g y = y') → c = c') ∧
        (∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F) (x : Euc (8 * k)) (hx : x ∈ fixSet F),
          Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = c ∧
          ∀ j, y j = blockAtomOf (blockProj8 k j x)
            (by rcases hF_classify F hF x hx j with h | h | ⟨h, _⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))) := by
    -- First prove the canonical conjugation lemma: ANY (F, hF, x ∈ fixSet F) with tuple y is Γ-conjugate to pointStab Γ (p0 y),
    -- and fixDim (pointStab Γ (p0 y)) ≤ 2 * #{j | atomIsExc (y j)}!
    let p0Of : (Fin k → Atom) → Euc (8 * k) := fun y =>
      WithLp.toLp 2 fun idx =>
        let p := (finProdFinEquiv (m := 8) (n := k)).symm idx
        atomBasePt (y p.2) p.1
    have hp0_proj : ∀ (y : Fin k → Atom) (j : Fin k), blockProj8 k j (p0Of y) = atomBasePt (y j) := by
      intro y j; ext a
      have hs := Equiv.symm_apply_apply (finProdFinEquiv (m := 8) (n := k)) (a, j)
      change atomBasePt (y ((finProdFinEquiv (m := 8) (n := k)).symm
        (finProdFinEquiv (m := 8) (n := k) (a, j))).2) _ = _
      rw [hs]
    have hconj_to_p0 : ∀ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F) (x : Euc (8 * k)) (hx : x ∈ fixSet F)
        (y : Fin k → Atom),
        (∀ j, y j = blockAtomOf (blockProj8 k j x)
          (by rcases hF_classify F hF x hx j with h | h | ⟨h, _⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))) →
        IsConjSubgroup F (pointStab Γ (p0Of y)) ∧ (2 : ℕ) ^ fixDim F ≤ tupleWeight y := by
      intro F hF x hx y hy_eq
      -- Step 1: On each block j, find m_j : Fin 6 and w_j ∈ L_1 aligning x_j to atomBasePt (y j) (modulo coord 3 on exc blocks!)
      have halign : ∀ j : Fin k, ∃ (mj : Fin 6) (wj : Euc 8), wj ∈ c6BlockLatticeL1 ∧
          (atomIsExc (y j) = false → (c6ScalarZeta6 ^ mj.1) (blockProj8 k j x) + wj = atomBasePt (y j)) ∧
          (atomIsExc (y j) = true → ∀ r : Fin 3,
            pairOfEuc8 ((c6ScalarZeta6 ^ mj.1) (blockProj8 k j x) + wj) r.castSucc =
            pairOfEuc8 (atomBasePt (y j)) r.castSucc) := by
        intro j
        set xj := blockProj8 k j x
        have hcl : isBinPt xj ∨ isTernPt xj ∨
            (isExcPt xj ∧ ∀ q : Q2, ∃ f ∈ F, gPerm (linG f) j = j ∧ gQ (linG f) j = q) :=
          hF_classify F hF x hx j
        have hyj : y j = blockAtomOf xj
            (by rcases hcl with h | h | ⟨h, _⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)) :=
          hy_eq j
        by_cases hb : isBinPt xj
        · simp only [blockAtomOf, hb, ↓reduceDIte] at hyj
          rw [hyj]
          let b0 : BinOrb := Quotient.mk binOrbSetoid (l1ToF4 ((2 : ℝ) • xj) hb)
          rcases atomBasePt_spec.1 b0 with ⟨hb0, hq0⟩
          have hrel := Quotient.exact hq0
          -- Find m ∈ {0, 1, 2} such that l1ToF4 (2 • (ζ_6^m xj)) = l1ToF4 (2 • basePt)
          have hex_m : ∃ m : Fin 6, l1ToF4 ((2 : ℝ) • (c6ScalarZeta6 ^ m.1) xj)
              (by rw [← map_smul]; exact c6BlockLatticeL1_zeta6_pow m.1 hb) =
              l1ToF4 ((2 : ℝ) • atomBasePt (Atom.bin b0)) hb0 := by
            rcases hrel with h0 | h1 | h2
            · exact ⟨0, (l1ToF4_eq_of_eq _ hb (by simp)).trans h0⟩
            · refine ⟨2, ?_⟩
              have hrew : (2 : ℝ) • (c6ScalarZeta6 ^ (2 : Fin 6).1) xj = c6ScalarZeta6 (c6ScalarZeta6 ((2 : ℝ) • xj)) := by
                rw [show (2 : Fin 6).1 = 2 from rfl, pow_two]
                change (2 : ℝ) • c6ScalarZeta6 (c6ScalarZeta6 xj) = _
                rw [← map_smul, ← map_smul]
              have h2' := l1ToF4_zeta6 (c6BlockLatticeL1_zeta6 hb)
              rw [l1ToF4_zeta6 hb, h1] at h2'
              exact (l1ToF4_eq_of_eq _ (c6BlockLatticeL1_zeta6 (c6BlockLatticeL1_zeta6 hb)) hrew).trans
                (h2'.trans (funext fun r => mulZeta6F4_cube _))
            · refine ⟨1, ?_⟩
              have hrew : (2 : ℝ) • (c6ScalarZeta6 ^ (1 : Fin 6).1) xj = c6ScalarZeta6 ((2 : ℝ) • xj) := by
                rw [Fin.val_one, pow_one, map_smul]
              have h1' := l1ToF4_zeta6 hb
              rw [h2] at h1'
              exact (l1ToF4_eq_of_eq _ (c6BlockLatticeL1_zeta6 hb) hrew).trans
                (h1'.trans (funext fun r => mulZeta6F4_cube _))
          rcases hex_m with ⟨m, hm⟩
          -- Difference 2 • (basePt - ζ_6^m xj) has l1ToF4 = 0, hence lies in 2 L_1, so basePt - ζ_6^m xj ∈ L_1!
          have h2mxj : (2 : ℝ) • (c6ScalarZeta6 ^ m.1) xj ∈ c6BlockLatticeL1 := by
            rw [← map_smul]; exact c6BlockLatticeL1_zeta6_pow m.1 hb
          have hdiff_2L1 : (2 : ℝ) • (atomBasePt (Atom.bin b0) - (c6ScalarZeta6 ^ m.1) xj) ∈ c6BlockLatticeL1 := by
            rw [smul_sub]; exact c6BlockLatticeL1_sub hb0 h2mxj
          have hdiff_f4 : l1ToF4 ((2 : ℝ) • (atomBasePt (Atom.bin b0) - (c6ScalarZeta6 ^ m.1) xj)) hdiff_2L1 = 0 := by
            have hadd := l1ToF4_add hdiff_2L1 h2mxj
            have hsum_eq : (2 : ℝ) • (atomBasePt (Atom.bin b0) - (c6ScalarZeta6 ^ m.1) xj) +
                (2 : ℝ) • (c6ScalarZeta6 ^ m.1) xj = (2 : ℝ) • atomBasePt (Atom.bin b0) := by module
            have heq : l1ToF4 ((2 : ℝ) • atomBasePt (Atom.bin b0)) hb0 =
                fun r => l1ToF4 _ hdiff_2L1 r + l1ToF4 _ h2mxj r :=
              (l1ToF4_eq_of_eq hb0 (c6BlockLatticeL1_add hdiff_2L1 h2mxj) hsum_eq.symm).trans hadd
            funext r
            have hr := congrFun heq r
            rw [← hm] at hr
            have h2z : ∀ z : F4, z + z = 0 := by
              have hZ2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
              rintro ⟨a, b⟩; rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl <;> decide
            have := congrArg (fun z : F4 => z + l1ToF4 _ h2mxj r) hr.symm
            simpa [add_assoc, h2z] using this
          rcases (l1ToF4_eq_zero_iff hdiff_2L1).mp hdiff_f4 with ⟨w, hwL1, h2w⟩
          have hw_eq : w = atomBasePt (Atom.bin b0) - (c6ScalarZeta6 ^ m.1) xj := by
            have : (2 : ℝ) • (atomBasePt (Atom.bin b0) - (c6ScalarZeta6 ^ m.1) xj - w) = 0 := by
              rw [smul_sub, h2w, sub_self]
            exact (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left (by norm_num))).symm
          refine ⟨m, w, hwL1, fun _ => by rw [hw_eq]; abel, fun h => by simp [atomIsExc] at h⟩
        · by_cases ht : isTernPt xj
          · simp only [blockAtomOf, hb, ht, ↓reduceDIte] at hyj
            rw [hyj]
            let t0 : TernOrb := Quotient.mk ternOrbSetoid ⟨ternVecOf ht.1, fun h0 => ht.2 ((ternVecOf_eq_zero_iff ht.1).mp h0)⟩
            rcases atomBasePt_spec.2.1 t0 with ⟨ht0, hq0⟩
            have hrel := Quotient.exact hq0
            have htm : ∀ m : Fin 6, (c6ScalarZeta6 ^ 2) ((c6ScalarZeta6 ^ m.1) xj) -
                (c6ScalarZeta6 ^ m.1) xj ∈ c6BlockLatticeL1 := fun m => by
              have : (c6ScalarZeta6 ^ 2) ((c6ScalarZeta6 ^ m.1) xj) - (c6ScalarZeta6 ^ m.1) xj =
                  (c6ScalarZeta6 ^ m.1) ((c6ScalarZeta6 ^ 2) xj - xj) := by
                rw [map_sub]; congr 1
                change (c6ScalarZeta6 ^ 2 * c6ScalarZeta6 ^ m.1) xj = (c6ScalarZeta6 ^ m.1 * c6ScalarZeta6 ^ 2) xj
                rw [← pow_add, ← pow_add, add_comm]
              rw [this]; exact c6BlockLatticeL1_zeta6_pow m.1 ht.1
            have hex_m : ∃ m : Fin 6, ternVecOf (htm m) = ternVecOf ht0.1 := by
              rcases hrel with h0 | h1
              · exact ⟨0, (ternVecOf_eq_of_eq (htm 0) ht.1 (by simp)).trans h0⟩
              · refine ⟨1, ?_⟩
                have hstep := ternVecOf_zeta6 ht.1
                have h1' : ternVecOf ht.1 = -ternVecOf ht0.1 := h1
                have hneg : -ternVecOf ht.1 = ternVecOf ht0.1 := by
                  conv_lhs => rw [h1']
                  exact neg_neg _
                exact (ternVecOf_eq_of_eq (htm 1) _ (by simp)).trans (hstep.trans hneg)
            rcases hex_m with ⟨m, hm⟩
            have hdiff_L1 : atomBasePt (Atom.tern t0) - (c6ScalarZeta6 ^ m.1) xj ∈ c6BlockLatticeL1 := by
              have hsub_mem : (c6ScalarZeta6 ^ 2) (atomBasePt (Atom.tern t0) - (c6ScalarZeta6 ^ m.1) xj) -
                  (atomBasePt (Atom.tern t0) - (c6ScalarZeta6 ^ m.1) xj) ∈ c6BlockLatticeL1 := by
                have : (c6ScalarZeta6 ^ 2) (atomBasePt (Atom.tern t0) - (c6ScalarZeta6 ^ m.1) xj) -
                    (atomBasePt (Atom.tern t0) - (c6ScalarZeta6 ^ m.1) xj) =
                    ((c6ScalarZeta6 ^ 2) (atomBasePt (Atom.tern t0)) - atomBasePt (Atom.tern t0)) -
                    ((c6ScalarZeta6 ^ 2) ((c6ScalarZeta6 ^ m.1) xj) - (c6ScalarZeta6 ^ m.1) xj) := by rw [map_sub]; abel
                rw [this]; exact c6BlockLatticeL1_sub ht0.1 (htm m)
              rw [← ternVecOf_eq_zero_iff hsub_mem, ternVecOf_sub ht0.1 (htm m), hm, sub_self]
            refine ⟨m, atomBasePt (Atom.tern t0) - (c6ScalarZeta6 ^ m.1) xj, hdiff_L1,
              fun _ => by abel, fun h => by simp [atomIsExc] at h⟩
          · have he : isExcPt xj := by rcases hcl with h | h | ⟨h, _⟩; exact absurd h hb; exact absurd h ht; exact h
            simp only [blockAtomOf, hb, ht, ↓reduceDIte] at hyj
            rw [hyj]
            set e := excOrbOf (excPlaneCoord he)
            rcases excPlane_same_orb_exists_m (excPlaneCoord he) (excPlaneCoord (excBasePt_isExc e))
              (excPlaneCoord_r_ne_zero he) (excPlaneCoord_r_ne_zero (excBasePt_isExc e))
              (excBasePt_orb e).2.symm with ⟨m, hm⟩
            have hpow_e : ∀ (r : ℕ) (z : Euc 8) (hz : isExcPt z),
                ∃ hzr : isExcPt ((c6ScalarZeta6 ^ r) z), excPlaneCoord hzr = (stepExcPlane^[r]) (excPlaneCoord hz) := by
              intro r; induction r with
              | zero => intro z hz; exact ⟨by simpa using hz, excPlaneCoord_eq_of_eq _ hz (by simp)⟩
              | succ r ih =>
                intro z hz; rcases ih z hz with ⟨hzr, hzc⟩; rcases isExcPt_zeta6_step hzr with ⟨hz1, hzc1⟩
                refine ⟨by simpa [pow_succ'] using hz1, ?_⟩
                rw [Function.iterate_succ_apply', ← hzc]
                exact (excPlaneCoord_eq_of_eq _ hz1 (by rw [pow_succ']; rfl)).trans hzc1
            rcases hpow_e m.1 xj he with ⟨hm_exc, hm_coord⟩
            rcases excPlane_diff_mem_L1 (excBasePt_isExc e) hm_exc (hm_coord.trans hm).symm with ⟨z3, hwL1, hw_eq⟩
            refine ⟨m, _, hwL1, fun h => by simp [atomIsExc] at h, fun _ r => ?_⟩
            change ((pairOfEuc8 ((c6ScalarZeta6 ^ m.1) xj) r.castSucc).1 + (pairOfEuc8 _ r.castSucc).1,
                    (pairOfEuc8 ((c6ScalarZeta6 ^ m.1) xj) r.castSucc).2 + (pairOfEuc8 _ r.castSucc).2) =
              pairOfEuc8 (excBasePt e) r.castSucc
            rw [← hw_eq r]
            ext
            · change (pairOfEuc8 _ r.castSucc).1 + ((pairOfEuc8 (excBasePt e) r.castSucc).1 -
                (pairOfEuc8 _ r.castSucc).1) = _; ring
            · change (pairOfEuc8 _ r.castSucc).2 + ((pairOfEuc8 (excBasePt e) r.castSucc).2 -
                (pairOfEuc8 _ r.castSucc).2) = _; ring
      choose mj wj hwjL1 halign_ord halign_exc using halign
      let wVec : Euc (8 * k) := WithLp.toLp 2 fun idx =>
        let p := (finProdFinEquiv (m := 8) (n := k)).symm idx; wj p.2 p.1
      have hwVec_proj : ∀ j : Fin k, blockProj8 k j wVec = wj j := by
        intro j; ext a
        have hs := Equiv.symm_apply_apply (finProdFinEquiv (m := 8) (n := k)) (a, j)
        change wj ((finProdFinEquiv (m := 8) (n := k)).symm (finProdFinEquiv (m := 8) (n := k) (a, j))).2 _ = _
        rw [hs]
      have hwVec_lat : wVec ∈ transLattice Γ := by
        rw [show (wVec ∈ transLattice Γ) ↔ wVec ∈ (transLattice Γ : Set (Euc (8 * k))) from Iff.rfl, hSub.2.1]
        intro j; rw [hwVec_proj j]; exact hwjL1 j
      let δ : Γ := ⟨transIsom wVec * (pureZeta6 k mj).toIsometryEquiv,
        Γ.mul_mem hwVec_lat (hSub.2.2.1 _ (hSub.2.2.2.1 (pureZeta6_mem_kernel k mj)))⟩
      let F1 : Subgroup Γ := F.map (MulAut.conj δ).toMonoidHom
      let x1 : Euc (8 * k) := δ.1 x
      have hx1_fix : x1 ∈ fixSet F1 := by
        rintro _ ⟨f, hf, rfl⟩
        change δ.1 (f.1 (δ.1⁻¹ (δ.1 x))) = δ.1 x
        simp [hx f hf]
      have hx1_ord : ∀ j, atomIsExc (y j) = false → blockProj8 k j x1 = atomBasePt (y j) := by
        intro j hj
        change blockProj8 k j (pureZeta6 k mj x + wVec) = _
        rw [blockProj8_add, blockProj8_pureZeta6, hwVec_proj j]; exact halign_ord j hj
      have hx1_exc : ∀ j, atomIsExc (y j) = true → ∀ r : Fin 3,
          pairOfEuc8 (blockProj8 k j x1) r.castSucc = pairOfEuc8 (atomBasePt (y j)) r.castSucc := by
        intro j hj r
        change pairOfEuc8 (blockProj8 k j (pureZeta6 k mj x + wVec)) r.castSucc = _
        rw [blockProj8_add, blockProj8_pureZeta6, hwVec_proj j]; exact halign_exc j hj r
      -- Step 2: Every f ∈ F1 has m_j(f) = 0 on every exceptional block j (by stepExcPlane_free!),
      -- so f acts by pure permutation + 𝒪-translation on coord 3 of exceptional blocks!
      have hF1_m0_exc : ∀ f ∈ F1, ∀ j : Fin k, atomIsExc (y j) = true →
          let gf : pointGroup Γ := ⟨linearPart f.1, ⟨f.1, f.2, rfl⟩⟩
          atomIsExc (y (gPerm gf j)) = true ∧ gM gf j = 0 ∧
          pairOfEuc8 (blockProj8 k (gPerm gf j) x1) 3 =
            ((pairOfEuc8 (blockProj8 k j x1) 3).1 + (pairOfEuc8 (blockProj8 k (gPerm gf j) (f.1 0)) 3).1,
             (pairOfEuc8 (blockProj8 k j x1) 3).2 + (pairOfEuc8 (blockProj8 k (gPerm gf j) (f.1 0)) 3).2) := by
        intro f hf j hj gf
        have hfx1 : f.1 x1 = x1 := hx1_fix f hf
        have hf0_lat : f.1 0 ∈ c6LatticeK k := by
          rw [← hSub.2.1]; show transIsom (f.1 0) ∈ Γ
          have heq : transIsom (f.1 0) = f.1 * gf.1.toIsometryEquiv⁻¹ := by
            apply IsometryEquiv.ext; intro z; have := isom_apply_eq f.1 (gf.1.symm z); simp [gf] at this; exact this.symm
          rw [heq]; exact Γ.mul_mem f.2 (Γ.inv_mem (hSub.2.2.1 gf.1 gf.2))
        -- Note x1_j lies on excBasePt e's plane (with coord ((1, 0), ...))!
        have hx1_j_exc : ∃ (e : Fin 2) (hxe : isExcPt (blockProj8 k j x1)),
            y j = Atom.exc e ∧ excPlaneCoord hxe = excPlaneCoord (excBasePt_isExc e) := by
          cases hyj : y j with
          | bin _ => simp [hyj, atomIsExc] at hj
          | tern _ => simp [hyj, atomIsExc] at hj
          | exc e =>
            have h3 := fun r : Fin 3 => by simpa [hyj, atomBasePt] using hx1_exc j hj r
            have h30 : pairOfEuc8 (blockProj8 k j x1) 0 = pairOfEuc8 (excBasePt e) 0 := h3 0
            have h31 : pairOfEuc8 (blockProj8 k j x1) 1 = pairOfEuc8 (excBasePt e) 1 := h3 1
            have h32 : pairOfEuc8 (blockProj8 k j x1) 2 = pairOfEuc8 (excBasePt e) 2 := h3 2
            have hxe : isExcPt (blockProj8 k j x1) := by
              have hb := excBasePt_isExc e
              refine ⟨fun r => by rw [h3 r]; exact hb.1 r,
                by rw [h30, h31]; exact hb.2.1,
                by rw [h30, h32]; exact hb.2.2.1,
                by rw [h30]; exact hb.2.2.2⟩
            refine ⟨e, hxe, rfl, ?_⟩
            rcases (excBasePt_isExc e).1 0 with ⟨a0, b0, h0a, h0b⟩
            rcases (excBasePt_isExc e).1 1 with ⟨a1, b1, h1a, h1b⟩
            rcases (excBasePt_isExc e).1 2 with ⟨a2, b2, h2a, h2b⟩
            simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] at h0a h0b h1a h1b h2a h2b
            rw [excPlaneCoord_eq_of_coords hxe (by rw [h30]; exact Prod.ext h0a h0b)
                  (by rw [h31]; exact Prod.ext h1a h1b) (by rw [h32]; exact Prod.ext h2a h2b),
                excPlaneCoord_eq_of_coords (excBasePt_isExc e) (Prod.ext h0a h0b) (Prod.ext h1a h1b) (Prod.ext h2a h2b)]
        rcases hx1_j_exc with ⟨e, hxe, hye, hcoord_j⟩
        -- Apply f to block j: lands on block j' := gPerm gf j, which must also be exc e!
        set j' := gPerm gf j
        have hproj_eq : blockProj8 k j' x1 = (c6ScalarZeta6 ^ (gM gf j).1 * qOrth (gQ gf j)) (blockProj8 k j x1) +
            blockProj8 k j' (f.1 0) := by
          have h1 := congrArg (blockProj8 k j') (isom_apply_eq f.1 x1)
          rw [hfx1, blockProj8_add, hgAct gf x1 j] at h1; exact h1
        -- Since blockProj8 k j x1 is exc e, blockProj8 k j' x1 is ALSO exc e!
        have hpow_e : ∀ (r : ℕ) (z : Euc 8) (hz : isExcPt z),
            ∃ hzr : isExcPt ((c6ScalarZeta6 ^ r) z), excPlaneCoord hzr = (stepExcPlane^[r]) (excPlaneCoord hz) := by
          intro r; induction r with
          | zero => intro z hz; exact ⟨by simpa using hz, excPlaneCoord_eq_of_eq _ hz (by simp)⟩
          | succ r ih =>
            intro z hz; rcases ih z hz with ⟨hzr, hzc⟩; rcases isExcPt_zeta6_step hzr with ⟨hz1, hzc1⟩
            refine ⟨by simpa [pow_succ'] using hz1, ?_⟩
            rw [Function.iterate_succ_apply', ← hzc]
            exact (excPlaneCoord_eq_of_eq _ hz1 (by rw [pow_succ']; rfl)).trans hzc1
        rcases isExcPt_qOrth_inv (gQ gf j) hxe with ⟨hqe, hqcoord⟩
        rcases hpow_e (gM gf j).1 _ hqe with ⟨hme, hmcoord⟩
        rcases isExcPt_add_L1 hme (hf0_lat j') with ⟨he', hcoord'⟩
        have he'_x1 : isExcPt (blockProj8 k j' x1) := hproj_eq ▸ he'
        have hyj'_exc : atomIsExc (y j') = true := by
          by_contra hnot
          have hfalse : atomIsExc (y j') = false := Bool.eq_false_iff.mpr hnot
          have hbase := hx1_ord j' hfalse
          cases hyj' : y j' with
          | bin b =>
            rcases atomBasePt_spec.1 b with ⟨hb0, _⟩
            rw [hyj'] at hbase; exact isExcPt_not_bin he'_x1 (hbase ▸ hb0)
          | tern t =>
            rcases atomBasePt_spec.2.1 t with ⟨ht0, _⟩
            rw [hyj'] at hbase; exact isExcPt_not_tern he'_x1 (hbase ▸ ht0)
          | exc _ => simp [hyj', atomIsExc] at hfalse
        -- Moreover, y j' = Atom.exc e' has e' = e (since orb is preserved by stepExcPlane), so excPlaneCoord = excBasePt e!
        have hcoord_j' : excPlaneCoord he'_x1 = excPlaneCoord (excBasePt_isExc e) := by
          cases hyj' : y j' with
          | bin _ => simp [hyj', atomIsExc] at hyj'_exc
          | tern _ => simp [hyj', atomIsExc] at hyj'_exc
          | exc e' =>
            have horb_eq : e' = e := by
              have h3 := fun r : Fin 3 => by simpa [hyj', atomBasePt] using hx1_exc j' hyj'_exc r
              have h30 : pairOfEuc8 (blockProj8 k j' x1) 0 = pairOfEuc8 (excBasePt e') 0 := h3 0
              have h31 : pairOfEuc8 (blockProj8 k j' x1) 1 = pairOfEuc8 (excBasePt e') 1 := h3 1
              have h32 : pairOfEuc8 (blockProj8 k j' x1) 2 = pairOfEuc8 (excBasePt e') 2 := h3 2
              rcases (excBasePt_isExc e').1 0 with ⟨a0, b0, h0a, h0b⟩
              rcases (excBasePt_isExc e').1 1 with ⟨a1, b1, h1a, h1b⟩
              rcases (excBasePt_isExc e').1 2 with ⟨a2, b2, h2a, h2b⟩
              simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] at h0a h0b h1a h1b h2a h2b
              have hc1 : excPlaneCoord he'_x1 = excPlaneCoord (excBasePt_isExc e') := by
                rw [excPlaneCoord_eq_of_coords he'_x1 (by rw [h30]; exact Prod.ext h0a h0b)
                      (by rw [h31]; exact Prod.ext h1a h1b) (by rw [h32]; exact Prod.ext h2a h2b),
                    excPlaneCoord_eq_of_coords (excBasePt_isExc e') (Prod.ext h0a h0b) (Prod.ext h1a h1b) (Prod.ext h2a h2b)]
              have hc2 : excPlaneCoord he'_x1 = (stepExcPlane^[(gM gf j).1]) (excPlaneCoord (excBasePt_isExc e)) := by
                have heq' : excPlaneCoord he'_x1 = excPlaneCoord he' := excPlaneCoord_eq_of_eq he'_x1 he' hproj_eq
                rw [heq', hcoord', hmcoord, hqcoord, hcoord_j]
              have horb_iter : ∀ (r : ℕ) (p : F4 × F4), p.1 ≠ 0 → excOrbOf ((stepExcPlane^[r]) p) = excOrbOf p := by
                intro r; induction r with
                | zero => intro _ _; rfl
                | succ r ih =>
                  intro p hp; rw [Function.iterate_succ_apply']
                  have hne : ((stepExcPlane^[r]) p).1 ≠ 0 := by
                    clear ih; induction r with
                    | zero => exact hp
                    | succ t iht => rw [Function.iterate_succ_apply']; dsimp only [stepExcPlane]; split_ifs <;> (dsimp only; decide)
                  rw [stepExcPlane_orb _ hne, ih p hp]
              calc e' = excOrbOf (excPlaneCoord (excBasePt_isExc e')) := (excBasePt_orb e').2.symm
                _ = excOrbOf (excPlaneCoord he'_x1) := by rw [hc1]
                _ = excOrbOf ((stepExcPlane^[(gM gf j).1]) (excPlaneCoord (excBasePt_isExc e))) := by rw [hc2]
                _ = excOrbOf (excPlaneCoord (excBasePt_isExc e)) := horb_iter _ _ (excPlaneCoord_r_ne_zero _)
                _ = e := (excBasePt_orb e).2
            subst horb_eq
            have h3 := fun r : Fin 3 => by simpa [hyj', atomBasePt] using hx1_exc j' hyj'_exc r
            have h30 : pairOfEuc8 (blockProj8 k j' x1) 0 = pairOfEuc8 (excBasePt e') 0 := h3 0
            have h31 : pairOfEuc8 (blockProj8 k j' x1) 1 = pairOfEuc8 (excBasePt e') 1 := h3 1
            have h32 : pairOfEuc8 (blockProj8 k j' x1) 2 = pairOfEuc8 (excBasePt e') 2 := h3 2
            rcases (excBasePt_isExc e').1 0 with ⟨a0, b0, h0a, h0b⟩
            rcases (excBasePt_isExc e').1 1 with ⟨a1, b1, h1a, h1b⟩
            rcases (excBasePt_isExc e').1 2 with ⟨a2, b2, h2a, h2b⟩
            simp only [Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl] at h0a h0b h1a h1b h2a h2b
            rw [excPlaneCoord_eq_of_coords he'_x1 (by rw [h30]; exact Prod.ext h0a h0b)
                  (by rw [h31]; exact Prod.ext h1a h1b) (by rw [h32]; exact Prod.ext h2a h2b),
                excPlaneCoord_eq_of_coords (excBasePt_isExc e') (Prod.ext h0a h0b) (Prod.ext h1a h1b) (Prod.ext h2a h2b)]
        have hm0 : gM gf j = 0 := by
          apply stepExcPlane_free (excPlaneCoord (excBasePt_isExc e)) (excPlaneCoord_r_ne_zero _)
          have heq' : excPlaneCoord he'_x1 = excPlaneCoord he' := excPlaneCoord_eq_of_eq he'_x1 he' hproj_eq
          calc (stepExcPlane^[(gM gf j).1]) (excPlaneCoord (excBasePt_isExc e))
              = (stepExcPlane^[(gM gf j).1]) (excPlaneCoord hxe) := by rw [hcoord_j]
            _ = (stepExcPlane^[(gM gf j).1]) (excPlaneCoord hqe) := by rw [hqcoord]
            _ = excPlaneCoord hme := hmcoord.symm
            _ = excPlaneCoord he' := hcoord'.symm
            _ = excPlaneCoord he'_x1 := heq'.symm
            _ = excPlaneCoord (excBasePt_isExc e) := hcoord_j'
        refine ⟨hyj'_exc, hm0, ?_⟩
        rw [hproj_eq, hm0, Fin.val_zero, pow_zero, one_mul]
        change ((pairOfEuc8 (qOrth (gQ gf j) (blockProj8 k j x1)) 3).1 + (pairOfEuc8 (blockProj8 k j' (f.1 0)) 3).1,
                (pairOfEuc8 (qOrth (gQ gf j) (blockProj8 k j x1)) 3).2 + (pairOfEuc8 (blockProj8 k j' (f.1 0)) 3).2) = _
        rw [pairOfEuc8_qOrth]; simp [qSign]
      -- Step 3: Orbit-shift conjugation on coord 3 of exceptional blocks sends F1 into pointStab Γ (p0Of y)!
      -- Pick one representative jRep(j) per F1-orbit on Fin k, and shift each exceptional block j by x1_{jRep, 3} - x1_{j, 3} ∈ 𝒪!
      let orbRel : Setoid (Fin k) :=
        { r := fun j1 j2 => ∃ f ∈ F1, gPerm (linG f) j1 = j2
          iseqv :=
            { refl := fun j => ⟨1, F1.one_mem, by rw [map_one]; exact congrArg (fun w : WreathQ k => w.perm j) (map_one piBar)⟩
              symm := by
                rintro j1 j2 ⟨f, hf, hfj⟩
                refine ⟨f⁻¹, F1.inv_mem hf, ?_⟩
                rw [map_inv]
                have hinv : gPerm (linG f)⁻¹ = (gPerm (linG f))⁻¹ := congrArg WreathQ.perm (map_inv piBar (linG f))
                rw [hinv, ← hfj]; exact Equiv.symm_apply_apply (gPerm (linG f)) j1
              trans := by
                rintro j1 j2 j3 ⟨f1, hf1, h1⟩ ⟨f2, hf2, h2⟩
                refine ⟨f2 * f1, F1.mul_mem hf2 hf1, ?_⟩
                rw [map_mul, (hpiBar_mul (linG f2) (linG f1)).1]; simp [Equiv.Perm.mul_apply, h1, h2] } }
      let jRep : Fin k → Fin k := fun j => Quotient.out (Quotient.mk orbRel j)
      have hjRep_rel : ∀ j : Fin k, orbRel.r (jRep j) j := fun j => Quotient.exact (Quotient.out_eq _)
      have hjRep_eq : ∀ (j1 j2 : Fin k), orbRel.r j1 j2 → jRep j1 = jRep j2 := fun j1 j2 h =>
        congrArg Quotient.out (Quotient.sound h)
      let uShift : Euc (8 * k) := WithLp.toLp 2 fun idx =>
        let p := (finProdFinEquiv (m := 8) (n := k)).symm idx
        let q := fin24.symm p.1
        if atomIsExc (y p.2) = true ∧ q.2 = 3 then
          if q.1 = 0 then (pairOfEuc8 (blockProj8 k (jRep p.2) x1) 3).1 - (pairOfEuc8 (blockProj8 k p.2 x1) 3).1
          else (pairOfEuc8 (blockProj8 k (jRep p.2) x1) 3).2 - (pairOfEuc8 (blockProj8 k p.2 x1) 3).2
        else 0
      have huShift_lat : uShift ∈ transLattice Γ := by
        rw [show (uShift ∈ transLattice Γ) ↔ uShift ∈ (transLattice Γ : Set (Euc (8 * k))) from Iff.rfl, hSub.2.1]
        intro j
        have hp_u : ∀ i : Fin 4, pairOfEuc8 (blockProj8 k j uShift) i =
            if atomIsExc (y j) = true ∧ i = 3 then
              ((pairOfEuc8 (blockProj8 k (jRep j) x1) 3).1 - (pairOfEuc8 (blockProj8 k j x1) 3).1,
               (pairOfEuc8 (blockProj8 k (jRep j) x1) 3).2 - (pairOfEuc8 (blockProj8 k j x1) 3).2)
            else (0, 0) := by
          intro i
          have hs0 := Equiv.symm_apply_apply (finProdFinEquiv (m := 8) (n := k)) (fin24 (0, i), j)
          have hs1 := Equiv.symm_apply_apply (finProdFinEquiv (m := 8) (n := k)) (fin24 (1, i), j)
          have hf0 := fin24.symm_apply_apply (0, i); have hf1 := fin24.symm_apply_apply (1, i)
          ext
          · change (if atomIsExc (y ((finProdFinEquiv (m := 8) (n := k)).symm _).2) = true ∧ _ then _ else _) = _
            simp only [hs0, hf0, ↓reduceIte]; split_ifs <;> rfl
          · change (if atomIsExc (y ((finProdFinEquiv (m := 8) (n := k)).symm _).2) = true ∧ _ then _ else _) = _
            simp only [hs1, hf1, Fin.reduceEq, ↓reduceIte]; split_ifs <;> rfl
        refine ⟨fun i => ?_, ?_⟩
        · rw [hp_u i]
          split_ifs with hcond
          · rcases hcond with ⟨hj_exc, rfl⟩
            rcases hjRep_rel j with ⟨f, hf, hfj⟩
            -- Since f maps jRep j to j and f⁻¹ maps j to jRep j, jRep j is also exc and diff ∈ 𝒪!
            have hf_inv := hF1_m0_exc f⁻¹ (F1.inv_mem hf) j hj_exc
            have hfj_inv : gPerm (linG f⁻¹) j = jRep j := by
              rw [map_inv]
              have hinv : gPerm (linG f)⁻¹ = (gPerm (linG f))⁻¹ := congrArg WreathQ.perm (map_inv piBar (linG f))
              rw [hinv]
              change (gPerm (linG f)).symm j = jRep j
              conv_lhs => rw [← hfj]
              exact Equiv.symm_apply_apply (gPerm (linG f)) (jRep j)
            have h3eq := hf_inv.2.2
            change pairOfEuc8 (blockProj8 k (gPerm (linG f⁻¹) j) x1) 3 =
              ((pairOfEuc8 (blockProj8 k j x1) 3).1 + (pairOfEuc8 (blockProj8 k (gPerm (linG f⁻¹) j) (f⁻¹.1 0)) 3).1,
               (pairOfEuc8 (blockProj8 k j x1) 3).2 + (pairOfEuc8 (blockProj8 k (gPerm (linG f⁻¹) j) (f⁻¹.1 0)) 3).2) at h3eq
            rw [hfj_inv] at h3eq
            have hlat_inv : f⁻¹.1 0 ∈ c6LatticeK k := by
              rw [← hSub.2.1]; show transIsom (f⁻¹.1 0) ∈ Γ
              let gf : pointGroup Γ := linG f⁻¹
              have heq : transIsom (f⁻¹.1 0) = f⁻¹.1 * gf.1.toIsometryEquiv⁻¹ := by
                apply IsometryEquiv.ext; intro z
                have h1 := isom_apply_eq f⁻¹.1 (gf.1.symm z)
                rw [show linearPart f⁻¹.1 = gf.1 from rfl, LinearIsometryEquiv.apply_symm_apply] at h1
                exact h1.symm
              rw [heq]; exact Γ.mul_mem f⁻¹.2 (Γ.inv_mem (hSub.2.2.1 gf.1 gf.2))
            convert (hlat_inv (jRep j)).1 3 using 1
            have ha := congrArg Prod.fst h3eq; have hb := congrArg Prod.snd h3eq
            dsimp only at ha hb
            ext <;> linarith
          · exact eisensteinO_zero
        · rw [hp_u 0, hp_u 1, hp_u 2]
          simp only [Fin.reduceEq, and_false, ↓reduceIte, add_zero]
          exact ⟨(0, 0), eisensteinO_zero, by ext <;> simp⟩
      let τu : Γ := ⟨transIsom uShift, huShift_lat⟩
      let F2 : Subgroup Γ := F1.map (MulAut.conj τu).toMonoidHom
      -- Every f ∈ F2 fixes p0Of y!
      have hF2_le_stab : F2 ≤ pointStab Γ (p0Of y) := by
        rintro _ ⟨f, hf, rfl⟩
        show (τu.1 * f.1 * τu.1⁻¹) (p0Of y) = p0Of y
        let gf : pointGroup Γ := ⟨linearPart f.1, ⟨f.1, f.2, rfl⟩⟩
        apply blockProj8_ext; intro j'
        let j := (gPerm gf).symm j'
        have hjj' : gPerm gf j = j' := Equiv.apply_symm_apply _ j'
        have hfx1 : f.1 x1 = x1 := hx1_fix f hf
        -- Check ordinary vs exceptional on j:
        by_cases hj_exc : atomIsExc (y j) = true
        · have hf_exc := hF1_m0_exc f hf j hj_exc
          dsimp only at hf_exc
          rw [hjj'] at hf_exc
          have hrep_eq : jRep j = jRep j' := hjRep_eq j j' ⟨f, hf, hjj'⟩
          -- On coords 0, 1, 2: uShift = 0, and p0Of y agrees with x1!
          -- On coord 3: p0Of y has (0, 0) on both j and j', and (τu * f * τu⁻¹)(0) has shift 0!
          have hp_u : ∀ (i : Fin k) (r : Fin 4), pairOfEuc8 (blockProj8 k i uShift) r =
              if atomIsExc (y i) = true ∧ r = 3 then
                ((pairOfEuc8 (blockProj8 k (jRep i) x1) 3).1 - (pairOfEuc8 (blockProj8 k i x1) 3).1,
                 (pairOfEuc8 (blockProj8 k (jRep i) x1) 3).2 - (pairOfEuc8 (blockProj8 k i x1) 3).2)
              else (0, 0) := by
            intro i r
            have hs0 := Equiv.symm_apply_apply (finProdFinEquiv (m := 8) (n := k)) (fin24 (0, r), i)
            have hs1 := Equiv.symm_apply_apply (finProdFinEquiv (m := 8) (n := k)) (fin24 (1, r), i)
            have hf0 := fin24.symm_apply_apply (0, r); have hf1 := fin24.symm_apply_apply (1, r)
            ext
            · change (if atomIsExc (y ((finProdFinEquiv (m := 8) (n := k)).symm _).2) = true ∧ _ then _ else _) = _
              simp only [hs0, hf0, ↓reduceIte]; split_ifs <;> rfl
            · change (if atomIsExc (y ((finProdFinEquiv (m := 8) (n := k)).symm _).2) = true ∧ _ then _ else _) = _
              simp only [hs1, hf1, Fin.reduceEq, ↓reduceIte]; split_ifs <;> rfl
          have hact_conj : blockProj8 k j' ((τu.1 * f.1 * τu.1⁻¹) (p0Of y)) =
              qOrth (gQ gf j) (blockProj8 k j (p0Of y) - blockProj8 k j uShift) +
              blockProj8 k j' (f.1 0) + blockProj8 k j' uShift := by
            change blockProj8 k j' (f.1 (p0Of y + -uShift) + uShift) = _
            rw [isom_apply_eq f.1 (p0Of y + -uShift), blockProj8_add, blockProj8_add]
            have hact1 : blockProj8 k j' (linearPart f.1 (p0Of y + -uShift)) =
                qOrth (gQ gf j) (blockProj8 k j (p0Of y) - blockProj8 k j uShift) := by
              rw [← hjj', show linearPart f.1 = gf.1 from rfl, hgAct gf _ j,
                hf_exc.2.1, Fin.val_zero, pow_zero, one_mul, blockProj8_add, blockProj8_neg, ← sub_eq_add_neg]
            rw [hact1]
          have hfx1_j' : blockProj8 k j' x1 =
              qOrth (gQ gf j) (blockProj8 k j x1) + blockProj8 k j' (f.1 0) := by
            have h1 := congrArg (blockProj8 k j') (isom_apply_eq f.1 x1)
            rw [hfx1, blockProj8_add] at h1
            have hact1 : blockProj8 k j' (linearPart f.1 x1) = qOrth (gQ gf j) (blockProj8 k j x1) := by
              rw [← hjj', show linearPart f.1 = gf.1 from rfl, hgAct gf x1 j,
                hf_exc.2.1, Fin.val_zero, pow_zero, one_mul]
            rw [hact1] at h1; exact h1
          rw [hact_conj]
          apply c6_pair_ext; intro r
          have hFin4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
          rcases hFin4 r with rfl | rfl | rfl | rfl
          · -- r = 0
            change ((pairOfEuc8 (qOrth (gQ gf j) (blockProj8 k j (p0Of y) - blockProj8 k j uShift)) 0).1 +
                (pairOfEuc8 (blockProj8 k j' (f.1 0)) 0).1 + (pairOfEuc8 (blockProj8 k j' uShift) 0).1,
                (pairOfEuc8 (qOrth (gQ gf j) (blockProj8 k j (p0Of y) - blockProj8 k j uShift)) 0).2 +
                (pairOfEuc8 (blockProj8 k j' (f.1 0)) 0).2 + (pairOfEuc8 (blockProj8 k j' uShift) 0).2) = _
            rw [pairOfEuc8_qOrth, hp_u j' 0]
            have hu0 : pairOfEuc8 (blockProj8 k j (p0Of y) - blockProj8 k j uShift) 0 = pairOfEuc8 (blockProj8 k j x1) 0 := by
              change ((pairOfEuc8 (blockProj8 k j (p0Of y)) 0).1 - (pairOfEuc8 (blockProj8 k j uShift) 0).1,
                      (pairOfEuc8 (blockProj8 k j (p0Of y)) 0).2 - (pairOfEuc8 (blockProj8 k j uShift) 0).2) = _
              have hx0 : pairOfEuc8 (blockProj8 k j x1) 0 = pairOfEuc8 (atomBasePt (y j)) 0 := hx1_exc j hj_exc 0
              rw [hp_u j 0, hp0_proj y j, ← hx0]; simp
            rw [hu0]
            have h1 := congrArg (fun w => pairOfEuc8 w 0) hfx1_j'
            have hx0' : pairOfEuc8 (blockProj8 k j' x1) 0 = pairOfEuc8 (atomBasePt (y j')) 0 := hx1_exc j' hf_exc.1 0
            rw [hx0', ← hp0_proj y j'] at h1
            rw [h1]; simp only [Fin.reduceEq, and_false, ↓reduceIte, add_zero]
            change _ = ((pairOfEuc8 (qOrth (gQ gf j) (blockProj8 k j x1)) 0).1 + (pairOfEuc8 (blockProj8 k j' (f.1 0)) 0).1,
                        (pairOfEuc8 (qOrth (gQ gf j) (blockProj8 k j x1)) 0).2 + (pairOfEuc8 (blockProj8 k j' (f.1 0)) 0).2)
            rw [pairOfEuc8_qOrth]
          · -- r = 1
            change ((pairOfEuc8 (qOrth (gQ gf j) (blockProj8 k j (p0Of y) - blockProj8 k j uShift)) 1).1 +
                (pairOfEuc8 (blockProj8 k j' (f.1 0)) 1).1 + (pairOfEuc8 (blockProj8 k j' uShift) 1).1,
                (pairOfEuc8 (qOrth (gQ gf j) (blockProj8 k j (p0Of y) - blockProj8 k j uShift)) 1).2 +
                (pairOfEuc8 (blockProj8 k j' (f.1 0)) 1).2 + (pairOfEuc8 (blockProj8 k j' uShift) 1).2) = _
            rw [pairOfEuc8_qOrth, hp_u j' 1]
            have hu1 : pairOfEuc8 (blockProj8 k j (p0Of y) - blockProj8 k j uShift) 1 = pairOfEuc8 (blockProj8 k j x1) 1 := by
              change ((pairOfEuc8 (blockProj8 k j (p0Of y)) 1).1 - (pairOfEuc8 (blockProj8 k j uShift) 1).1,
                      (pairOfEuc8 (blockProj8 k j (p0Of y)) 1).2 - (pairOfEuc8 (blockProj8 k j uShift) 1).2) = _
              have hx1' : pairOfEuc8 (blockProj8 k j x1) 1 = pairOfEuc8 (atomBasePt (y j)) 1 := hx1_exc j hj_exc 1
              rw [hp_u j 1, hp0_proj y j, ← hx1']; simp
            rw [hu1]
            have h1 := congrArg (fun w => pairOfEuc8 w 1) hfx1_j'
            have hx1'' : pairOfEuc8 (blockProj8 k j' x1) 1 = pairOfEuc8 (atomBasePt (y j')) 1 := hx1_exc j' hf_exc.1 1
            rw [hx1'', ← hp0_proj y j'] at h1
            rw [h1]; simp only [Fin.reduceEq, and_false, ↓reduceIte, add_zero]
            change _ = ((pairOfEuc8 (qOrth (gQ gf j) (blockProj8 k j x1)) 1).1 + (pairOfEuc8 (blockProj8 k j' (f.1 0)) 1).1,
                        (pairOfEuc8 (qOrth (gQ gf j) (blockProj8 k j x1)) 1).2 + (pairOfEuc8 (blockProj8 k j' (f.1 0)) 1).2)
            rw [pairOfEuc8_qOrth]
          · -- r = 2
            change ((pairOfEuc8 (qOrth (gQ gf j) (blockProj8 k j (p0Of y) - blockProj8 k j uShift)) 2).1 +
                (pairOfEuc8 (blockProj8 k j' (f.1 0)) 2).1 + (pairOfEuc8 (blockProj8 k j' uShift) 2).1,
                (pairOfEuc8 (qOrth (gQ gf j) (blockProj8 k j (p0Of y) - blockProj8 k j uShift)) 2).2 +
                (pairOfEuc8 (blockProj8 k j' (f.1 0)) 2).2 + (pairOfEuc8 (blockProj8 k j' uShift) 2).2) = _
            rw [pairOfEuc8_qOrth, hp_u j' 2]
            have hu2 : pairOfEuc8 (blockProj8 k j (p0Of y) - blockProj8 k j uShift) 2 = pairOfEuc8 (blockProj8 k j x1) 2 := by
              change ((pairOfEuc8 (blockProj8 k j (p0Of y)) 2).1 - (pairOfEuc8 (blockProj8 k j uShift) 2).1,
                      (pairOfEuc8 (blockProj8 k j (p0Of y)) 2).2 - (pairOfEuc8 (blockProj8 k j uShift) 2).2) = _
              have hx2' : pairOfEuc8 (blockProj8 k j x1) 2 = pairOfEuc8 (atomBasePt (y j)) 2 := hx1_exc j hj_exc 2
              rw [hp_u j 2, hp0_proj y j, ← hx2']; simp
            rw [hu2]
            have h1 := congrArg (fun w => pairOfEuc8 w 2) hfx1_j'
            have hx2'' : pairOfEuc8 (blockProj8 k j' x1) 2 = pairOfEuc8 (atomBasePt (y j')) 2 := hx1_exc j' hf_exc.1 2
            rw [hx2'', ← hp0_proj y j'] at h1
            rw [h1]; simp only [Fin.reduceEq, and_false, ↓reduceIte, add_zero]
            change _ = ((pairOfEuc8 (qOrth (gQ gf j) (blockProj8 k j x1)) 2).1 + (pairOfEuc8 (blockProj8 k j' (f.1 0)) 2).1,
                        (pairOfEuc8 (qOrth (gQ gf j) (blockProj8 k j x1)) 2).2 + (pairOfEuc8 (blockProj8 k j' (f.1 0)) 2).2)
            rw [pairOfEuc8_qOrth]
          · -- r = 3: both p0Of y at j and j' have coord 3 = (0, 0)!
            have hp0_3 : ∀ i, atomIsExc (y i) = true → pairOfEuc8 (blockProj8 k i (p0Of y)) 3 = (0, 0) := by
              intro i hi; rw [hp0_proj y i]
              cases hyi : y i with
              | bin _ => rw [hyi] at hi; simp [atomIsExc] at hi
              | tern _ => rw [hyi] at hi; simp [atomIsExc] at hi
              | exc e => simp [atomBasePt, pairOfEuc8_excBasePt]
            change ((pairOfEuc8 (qOrth (gQ gf j) (blockProj8 k j (p0Of y) - blockProj8 k j uShift)) 3).1 +
                (pairOfEuc8 (blockProj8 k j' (f.1 0)) 3).1 + (pairOfEuc8 (blockProj8 k j' uShift) 3).1,
                (pairOfEuc8 (qOrth (gQ gf j) (blockProj8 k j (p0Of y) - blockProj8 k j uShift)) 3).2 +
                (pairOfEuc8 (blockProj8 k j' (f.1 0)) 3).2 + (pairOfEuc8 (blockProj8 k j' uShift) 3).2) = _
            rw [pairOfEuc8_qOrth, hp0_3 j' hf_exc.1]
            have h3sub : pairOfEuc8 (blockProj8 k j (p0Of y) - blockProj8 k j uShift) 3 =
                (-(pairOfEuc8 (blockProj8 k j uShift) 3).1, -(pairOfEuc8 (blockProj8 k j uShift) 3).2) := by
              change ((pairOfEuc8 (blockProj8 k j (p0Of y)) 3).1 - (pairOfEuc8 (blockProj8 k j uShift) 3).1,
                      (pairOfEuc8 (blockProj8 k j (p0Of y)) 3).2 - (pairOfEuc8 (blockProj8 k j uShift) 3).2) = _
              rw [hp0_3 j hj_exc]; ext <;> simp
            rw [h3sub, hp_u j 3, hp_u j' 3]
            simp only [hj_exc, hf_exc.1, and_self, ↓reduceIte, show qSign (gQ gf j) 3 = 1 from rfl, hrep_eq]
            have h3a := congrArg Prod.fst hf_exc.2.2; have h3b := congrArg Prod.snd hf_exc.2.2
            dsimp only at h3a h3b
            ext <;> (push_cast; linarith)
        · -- Ordinary block j: j' must also be ordinary (else f⁻¹ maps exc j' to exc j!), and uShift = 0 on both!
          have hj_false : atomIsExc (y j) = false := Bool.eq_false_iff.mpr hj_exc
          have hj'_false : atomIsExc (y j') = false := by
            by_contra hnot
            have hj'_t : atomIsExc (y j') = true := by cases h : atomIsExc (y j') <;> simp_all
            have hinv := (hF1_m0_exc f⁻¹ (F1.inv_mem hf) j' hj'_t).1
            have hinv_p : gPerm (linG f⁻¹) j' = j := by
              rw [map_inv]
              have hi : gPerm (linG f)⁻¹ = (gPerm (linG f))⁻¹ := congrArg WreathQ.perm (map_inv piBar (linG f))
              rw [hi]
              change (gPerm (linG f)).symm j' = j
              rw [← hjj']; exact Equiv.symm_apply_apply (gPerm (linG f)) j
            change atomIsExc (y (gPerm (linG f⁻¹) j')) = true at hinv
            rw [hinv_p] at hinv; exact hj_exc hinv
          have hu_zero : ∀ i, atomIsExc (y i) = false → blockProj8 k i uShift = 0 := by
            intro i hi; ext a
            have hs := Equiv.symm_apply_apply (finProdFinEquiv (m := 8) (n := k)) (a, i)
            change (if atomIsExc (y ((finProdFinEquiv (m := 8) (n := k)).symm _).2) = true ∧ _ then _ else _) = 0
            rw [hs]; simp [hi]
          change blockProj8 k j' (f.1 (p0Of y + -uShift) + uShift) = blockProj8 k j' (p0Of y)
          rw [isom_apply_eq f.1 (p0Of y + -uShift), blockProj8_add, blockProj8_add]
          have hact1 : blockProj8 k j' (linearPart f.1 (p0Of y + -uShift)) =
              (c6ScalarZeta6 ^ (gM gf j).1 * qOrth (gQ gf j)) (blockProj8 k j x1) := by
            rw [← hjj', show linearPart f.1 = gf.1 from rfl, hgAct gf _ j,
              blockProj8_add, blockProj8_neg, hu_zero j hj_false, neg_zero, add_zero,
              hp0_proj y j, ← hx1_ord j hj_false]
          rw [hact1, hu_zero j' hj'_false, add_zero, hp0_proj y j', ← hx1_ord j' hj'_false]
          have h1 := congrArg (blockProj8 k j') (isom_apply_eq f.1 x1)
          rw [hfx1, blockProj8_add] at h1
          have hact2 : blockProj8 k j' (linearPart f.1 x1) =
              (c6ScalarZeta6 ^ (gM gf j).1 * qOrth (gQ gf j)) (blockProj8 k j x1) := by
            rw [← hjj', show linearPart f.1 = gf.1 from rfl, hgAct gf x1 j]
          rw [hact2] at h1
          exact h1.symm
      -- Since F2 is maximal finite (conjugate of F) and pointStab Γ (p0Of y) is finite, F2 = pointStab Γ (p0Of y)!
      have hconj_F_F2 : IsConjSubgroup F F2 := by
        refine ⟨τu * δ, fun g => ?_⟩
        constructor
        · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; simpa [MulAut.conj_apply, mul_assoc] using hf
        · intro hg; exact ⟨δ * ((τu * δ)⁻¹ * g * (τu * δ)) * δ⁻¹, ⟨_, hg, rfl⟩, by simp [MulAut.conj_apply, mul_assoc]⟩
      have hF2_max : IsMaximalFinite Γ F2 := by
        refine ⟨(hF.1.image _).image _, fun H hH hle => ?_⟩
        let H0 : Subgroup Γ := H.map (MulAut.conj (τu * δ)⁻¹).toMonoidHom
        have hFH0 : F ≤ H0 := fun f hf => ⟨(τu * δ) * f * (τu * δ)⁻¹,
          hle ⟨δ * f * δ⁻¹, ⟨f, hf, rfl⟩, by simp [MulAut.conj_apply, mul_assoc]⟩,
          by simp [mul_assoc]⟩
        have hH0eq := hF.2 H0 (hH.image _) hFH0
        apply le_antisymm _ hle
        intro h hh
        have : (τu * δ)⁻¹ * h * (τu * δ) ∈ F := by rw [← hH0eq]; exact ⟨h, hh, rfl⟩
        exact ⟨δ * ((τu * δ)⁻¹ * h * (τu * δ)) * δ⁻¹, ⟨_, this, rfl⟩, by simp [MulAut.conj_apply, mul_assoc]⟩
      have hF2_eq : pointStab Γ (p0Of y) = F2 := hF2_max.2 _ (pointStab_finite hΓ.1 (p0Of y)) hF2_le_stab
      -- Step 4: Bound fixDim F = fixDim F2 ≤ 2 * #{j | atomIsExc (y j)}!
      have hdim_bound : fixDim F ≤ 2 * (Finset.univ.filter (fun j : Fin k => atomIsExc (y j) = true)).card := by
        rw [fixDim_eq_of_isConjSubgroup hconj_F_F2, ← hF2_eq]
        -- Map fixDir (pointStab Γ (p0Of y)) injectively into ({j // atomIsExc (y j) = true} → ℝ × ℝ)!
        let S := {j : Fin k // atomIsExc (y j) = true}
        let proj3 : fixDir (pointStab Γ (p0Of y)) →ₗ[ℝ] (S → ℝ × ℝ) :=
          { toFun := fun v j => pairOfEuc8 (blockProj8 k j.1 v.1) 3
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hproj3_inj : Function.Injective proj3 := by
          rw [injective_iff_map_eq_zero]
          intro v hv
          apply Subtype.ext; apply blockProj8_ext; intro j
          cases hyj : y j with
          | bin b =>
            -- pureNegBlock j + shift 2 • atomBasePt (bin b) fixes p0Of y!
            rcases atomBasePt_spec.1 b with ⟨hb0, _⟩
            let negJ : Orth (8 * k) := pureZeta6 k (Function.update (fun _ => 0) j 3)
            have hlat : blockEmbed8 k j ((2 : ℝ) • atomBasePt (Atom.bin b)) ∈ transLattice Γ := by
              rw [show (_ ∈ transLattice Γ) ↔ _ ∈ (transLattice Γ : Set (Euc (8 * k))) from Iff.rfl, hSub.2.1]
              intro i; by_cases hij : i = j
              · subst hij; rw [blockProj8_embed_same]; exact hb0
              · rw [blockProj8_embed_ne k hij]; exact c6BlockLatticeL1_zero
            let gN : Γ := ⟨transIsom (blockEmbed8 k j ((2 : ℝ) • atomBasePt (Atom.bin b))) * negJ.toIsometryEquiv,
              Γ.mul_mem hlat (hSub.2.2.1 negJ (hSub.2.2.2.1 (pureZeta6_mem_kernel k _)))⟩
            have hgN_stab : gN ∈ pointStab Γ (p0Of y) := by
              apply blockProj8_ext; intro i
              change blockProj8 k i (negJ (p0Of y) + blockEmbed8 k j ((2 : ℝ) • atomBasePt (Atom.bin b))) = blockProj8 k i (p0Of y)
              rw [blockProj8_add, blockProj8_pureZeta6]
              by_cases hij : i = j
              · subst hij; rw [Function.update_self, blockProj8_embed_same, hp0_proj y i, hyj, show (3 : Fin 6).1 = 3 from rfl]
                have hneg : (c6ScalarZeta6 ^ 3) (atomBasePt (Atom.bin b)) = -(atomBasePt (Atom.bin b)) := by
                  apply c6_pair_ext; intro r; rw [pairOfEuc8_c6ScalarZeta6_pow]; ext <;> simp [cMul, zeta6Pow, pairOfEuc8]
                rw [hneg]; module
              · rw [Function.update_of_ne hij, blockProj8_embed_ne k hij]; simp
            have hfixv := congrArg (blockProj8 k j) (v.2 gN hgN_stab)
            have hlin_gN : linearPart gN.1 = negJ := by
              simp [gN, map_mul, linearPart_transIsom]; apply LinearIsometryEquiv.ext; intro z
              simp [linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply]
            rw [hlin_gN, blockProj8_pureZeta6, Function.update_self, show (3 : Fin 6).1 = 3 from rfl] at hfixv
            have hneg : (c6ScalarZeta6 ^ 3) (blockProj8 k j v.1) = -(blockProj8 k j v.1) := by
              apply c6_pair_ext; intro r; rw [pairOfEuc8_c6ScalarZeta6_pow]; ext <;> simp [cMul, zeta6Pow, pairOfEuc8]
            rw [hneg] at hfixv
            have h20 : (2 : ℝ) • blockProj8 k j v.1 = 0 := by
              have : (2 : ℝ) • blockProj8 k j v.1 = blockProj8 k j v.1 - -(blockProj8 k j v.1) := by module
              rw [this, hfixv, sub_self]
            exact (smul_eq_zero.mp h20).resolve_left (by norm_num)
          | tern t =>
            -- pureZeta6 (update 0 j 2) + shift (1 - ζ_6^2) basePt fixes p0Of y!
            rcases atomBasePt_spec.2.1 t with ⟨ht0, _⟩
            let z2J : Orth (8 * k) := pureZeta6 k (Function.update (fun _ => 0) j 2)
            have hlat : blockEmbed8 k j (atomBasePt (Atom.tern t) - (c6ScalarZeta6 ^ 2) (atomBasePt (Atom.tern t))) ∈ transLattice Γ := by
              rw [show (_ ∈ transLattice Γ) ↔ _ ∈ (transLattice Γ : Set (Euc (8 * k))) from Iff.rfl, hSub.2.1]
              intro i; by_cases hij : i = j
              · subst hij; rw [blockProj8_embed_same]
                have : atomBasePt (Atom.tern t) - (c6ScalarZeta6 ^ 2) (atomBasePt (Atom.tern t)) =
                    -((c6ScalarZeta6 ^ 2) (atomBasePt (Atom.tern t)) - atomBasePt (Atom.tern t)) := by abel
                rw [this]; exact c6BlockLatticeL1_neg ht0.1
              · rw [blockProj8_embed_ne k hij]; exact c6BlockLatticeL1_zero
            let gT : Γ := ⟨transIsom (blockEmbed8 k j (atomBasePt (Atom.tern t) - (c6ScalarZeta6 ^ 2) (atomBasePt (Atom.tern t)))) *
                z2J.toIsometryEquiv,
              Γ.mul_mem hlat (hSub.2.2.1 z2J (hSub.2.2.2.1 (pureZeta6_mem_kernel k _)))⟩
            have hgT_stab : gT ∈ pointStab Γ (p0Of y) := by
              apply blockProj8_ext; intro i
              change blockProj8 k i (z2J (p0Of y) + blockEmbed8 k j _) = blockProj8 k i (p0Of y)
              rw [blockProj8_add, blockProj8_pureZeta6]
              by_cases hij : i = j
              · subst hij; rw [Function.update_self, blockProj8_embed_same, hp0_proj y i, hyj, show (2 : Fin 6).1 = 2 from rfl]; abel
              · rw [Function.update_of_ne hij, blockProj8_embed_ne k hij]; simp
            have hfixv := congrArg (blockProj8 k j) (v.2 gT hgT_stab)
            have hlin_gT : linearPart gT.1 = z2J := by
              simp [gT, map_mul, linearPart_transIsom]; apply LinearIsometryEquiv.ext; intro z
              simp [linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply]
            rw [hlin_gT, blockProj8_pureZeta6, Function.update_self, show (2 : Fin 6).1 = 2 from rfl] at hfixv
            have h30 : (3 : ℝ) • blockProj8 k j v.1 = 0 := by
              rw [← zeta6_sq_sub_one_mul_inv (blockProj8 k j v.1), hfixv, sub_self, map_zero, sub_self]
            exact (smul_eq_zero.mp h30).resolve_left (by norm_num)
          | exc e =>
            -- Coords 0, 1, 2 are negated by q ∈ Q2 inside F2 = pointStab Γ (p0Of y), and coord 3 vanishes by hv!
            have hv3 : pairOfEuc8 (blockProj8 k j v.1) 3 = (0, 0) :=
              congrFun hv ⟨j, by simp [hyj, atomIsExc]⟩
            have hq_in_F2 : ∀ q : Q2, ∃ f ∈ pointStab Γ (p0Of y),
                gPerm ⟨linearPart f.1, ⟨f.1, f.2, rfl⟩⟩ j = j ∧
                gM ⟨linearPart f.1, ⟨f.1, f.2, rfl⟩⟩ j = 0 ∧
                gQ ⟨linearPart f.1, ⟨f.1, f.2, rfl⟩⟩ j = q := by
              intro q
              have hcl_j := hF_classify F hF x hx j
              have hq_F : ∃ f ∈ F, gPerm ⟨linearPart f.1, ⟨f.1, f.2, rfl⟩⟩ j = j ∧
                  gQ ⟨linearPart f.1, ⟨f.1, f.2, rfl⟩⟩ j = q := by
                rcases hcl_j with h | h | ⟨_, hall⟩
                · exfalso; have := hy_eq j; simp [blockAtomOf, h] at this; rw [hyj] at this; cases this
                · exfalso; have := hy_eq j
                  by_cases hb' : isBinPt (blockProj8 k j x)
                  · simp [blockAtomOf, hb'] at this; rw [hyj] at this; cases this
                  · simp [blockAtomOf, hb', h] at this; rw [hyj] at this; cases this
                · exact hall q
              rcases hq_F with ⟨f, hf, hfp, hfq⟩
              let f1 : Γ := δ * f * δ⁻¹
              let f2 : Γ := τu * f1 * τu⁻¹
              have hf1 : f1 ∈ F1 := ⟨f, hf, rfl⟩
              have hf2 : f2 ∈ pointStab Γ (p0Of y) := by rw [hF2_eq]; exact ⟨f1, hf1, rfl⟩
              have hpi_eq : piBar ⟨linearPart f2.1, ⟨f2.1, f2.2, rfl⟩⟩ =
                  piBar ⟨linearPart f.1, ⟨f.1, f.2, rfl⟩⟩ := by
                have hlin_τu : linearPart τu.1 = 1 := linearPart_transIsom uShift
                have hlin_δ : linearPart δ.1 = pureZeta6 k mj := by
                  simp [δ, map_mul, linearPart_transIsom]; apply LinearIsometryEquiv.ext; intro z
                  simp [linearPart, IsometryEquiv.toRealLinearIsometryEquiv_apply]
                have hpi_δ : piBar ⟨linearPart δ.1, ⟨δ.1, δ.2, rfl⟩⟩ = 1 := by
                  have hact_δ : ∀ (z : Euc (8 * k)) (i : Fin k),
                      blockProj8 k ((1 : Equiv.Perm (Fin k)) i) (linearPart δ.1 z) =
                        (c6ScalarZeta6 ^ (mj i).1 * qOrth 0) (blockProj8 k i z) := fun z i => by
                    rw [hlin_δ, blockProj8_pureZeta6, qOrth_zero, mul_one]; rfl
                  rcases wreath_data_unique (hgAct ⟨linearPart δ.1, ⟨δ.1, δ.2, rfl⟩⟩) hact_δ with ⟨hσ, hh⟩
                  exact WreathQ.ext hσ (funext fun i => (c6_mq_unique (congrFun hh i)).2)
                have hlin_f2 : (⟨linearPart f2.1, ⟨f2.1, f2.2, rfl⟩⟩ : pointGroup Γ) =
                    ⟨linearPart δ.1, ⟨δ.1, δ.2, rfl⟩⟩ * ⟨linearPart f.1, ⟨f.1, f.2, rfl⟩⟩ *
                    ⟨linearPart δ.1, ⟨δ.1, δ.2, rfl⟩⟩⁻¹ := by
                  apply Subtype.ext; change linearPart (τu.1 * (δ.1 * f.1 * δ.1⁻¹) * τu.1⁻¹) = _
                  simp [map_mul, map_inv, hlin_τu]
                rw [hlin_f2, map_mul, map_mul, map_inv, hpi_δ, one_mul, inv_one, mul_one]
              have hf1_m0 : gM ⟨linearPart f1.1, ⟨f1.1, f1.2, rfl⟩⟩ j = 0 :=
                (hF1_m0_exc f1 hf1 j (by simp [hyj, atomIsExc])).2.1
              have hlin_f2_f1 : (⟨linearPart f2.1, ⟨f2.1, f2.2, rfl⟩⟩ : pointGroup Γ) =
                  ⟨linearPart f1.1, ⟨f1.1, f1.2, rfl⟩⟩ := by
                apply Subtype.ext; change linearPart (τu.1 * f1.1 * τu.1⁻¹) = linearPart f1.1
                simp [map_mul, map_inv, show linearPart τu.1 = 1 from linearPart_transIsom uShift]
              refine ⟨f2, hf2, ?_, by rw [hlin_f2_f1]; exact hf1_m0, ?_⟩
              · exact (congrArg (fun w : WreathQ k => w.perm j) hpi_eq).trans hfp
              · exact (congrArg (fun w : WreathQ k => w.signs j) hpi_eq).trans hfq
            have hkill : ∀ (q : Q2) (r : Fin 4), qSign q r = -1 → pairOfEuc8 (blockProj8 k j v.1) r = (0, 0) := by
              intro q r hqr
              rcases hq_in_F2 q with ⟨f, hf, hfp, hfm, hfq⟩
              have hfixv := congrArg (blockProj8 k j) (v.2 f hf)
              have hact := hgAct ⟨linearPart f.1, ⟨f.1, f.2, rfl⟩⟩ v.1 j
              rw [hfp, hfm, hfq, Fin.val_zero, pow_zero, one_mul] at hact
              rw [hact] at hfixv
              have hr := congrArg (fun w : Euc 8 => pairOfEuc8 w r) hfixv
              rw [pairOfEuc8_qOrth, hqr] at hr
              have h1 := congrArg Prod.fst hr; have h2 := congrArg Prod.snd hr
              dsimp only at h1 h2
              ext <;> (simp at h1 h2 ⊢; linarith)
            apply c6_pair_ext; intro r
            have hFin4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
            rcases hFin4 r with rfl | rfl | rfl | rfl
            · exact hkill (1, 0) 0 (by decide)
            · exact hkill (0, 1) 1 (by decide)
            · exact hkill (0, 1) 2 (by decide)
            · exact hv3
        have hle := LinearMap.finrank_le_finrank_of_injective hproj3_inj
        have hfin_rhs : Module.finrank ℝ (S → ℝ × ℝ) = 2 * (Finset.univ.filter (fun j : Fin k => atomIsExc (y j) = true)).card := by
          rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_subtype,
            Module.finrank_prod, Module.finrank_self, smul_eq_mul, mul_comm]
        exact hle.trans_eq hfin_rhs
      have hw_eq : tupleWeight y = 4 ^ (Finset.univ.filter (fun j : Fin k => atomIsExc (y j) = true)).card := by
        unfold tupleWeight
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin k => atomIsExc (y j) = true)]
        have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin k => atomIsExc (y j) = true), atomWeight (y j) =
            4 ^ (Finset.univ.filter (fun j : Fin k => atomIsExc (y j) = true)).card := by
          have : ∀ j ∈ Finset.univ.filter (fun j : Fin k => atomIsExc (y j) = true), atomWeight (y j) = 4 := by
            intro j hj
            have hj' : atomIsExc (y j) = true := (Finset.mem_filter.mp hj).2
            cases hyj : y j with
            | bin _ => rw [hyj] at hj'; simp [atomIsExc] at hj'
            | tern _ => rw [hyj] at hj'; simp [atomIsExc] at hj'
            | exc _ => rfl
          rw [Finset.prod_congr rfl this, Finset.prod_const]
        have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin k => ¬ atomIsExc (y j) = true), atomWeight (y j) = 1 := by
          refine Finset.prod_eq_one fun j hj => ?_
          have hj' : ¬ atomIsExc (y j) = true := (Finset.mem_filter.mp hj).2
          cases hyj : y j with
          | bin _ => rfl
          | tern _ => rfl
          | exc _ => rw [hyj] at hj'; simp [atomIsExc] at hj'
        rw [h1, h2, mul_one]
      have hpow_le : (2 : ℕ) ^ fixDim F ≤ tupleWeight y := by
        rw [hw_eq, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) hdim_bound
      exact ⟨hF2_eq ▸ hconj_F_F2, hpow_le⟩
    -- Now assemble hcls_map for any c : MaxFiniteClasses Γ!
    intro c
    induction c using Quotient.inductionOn' with
    | h F =>
      rcases cartan_fixed_point F.1 F.2.1 with ⟨x, hx⟩
      let hcl := hF_classify F.1 F.2 x hx
      let y : Fin k → Atom := fun j => blockAtomOf (blockProj8 k j x)
        (by rcases hcl j with h | h | ⟨h, _⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
      have hy_Adm : y ∈ Adm := by
        intro j hj q
        have hq_F : ∃ f ∈ F.1, gPerm ⟨linearPart f.1, ⟨f.1, f.2, rfl⟩⟩ j = j ∧
            gQ ⟨linearPart f.1, ⟨f.1, f.2, rfl⟩⟩ j = q := by
          rcases hcl j with h | h | ⟨_, hall⟩
          · exfalso; simp [y, blockAtomOf, h, atomIsExc] at hj
          · exfalso
            by_cases hb' : isBinPt (blockProj8 k j x)
            · simp [y, blockAtomOf, hb', atomIsExc] at hj
            · simp [y, blockAtomOf, hb', h, atomIsExc] at hj
          · exact hall q
        rcases hq_F with ⟨f, hf, hfp, hfq⟩
        let gf : pointGroup Γ := ⟨linearPart f.1, ⟨f.1, f.2, rfl⟩⟩
        refine ⟨piBar gf, ⟨gf, rfl⟩, ?_, hfp, hfq⟩
        funext i
        let i0 := (gPerm gf).symm i
        have hi0 : gPerm gf i0 = i := Equiv.apply_symm_apply _ i
        have hf0_lat : f.1 0 ∈ c6LatticeK k := by
          rw [← hSub.2.1]; show transIsom (f.1 0) ∈ Γ
          have heq : transIsom (f.1 0) = f.1 * gf.1.toIsometryEquiv⁻¹ := by
            apply IsometryEquiv.ext; intro z; have := isom_apply_eq f.1 (gf.1.symm z); simp [gf] at this; exact this.symm
          rw [heq]; exact Γ.mul_mem f.2 (Γ.inv_mem (hSub.2.2.1 gf.1 gf.2))
        have hproj : blockProj8 k i x =
            (c6ScalarZeta6 ^ (gM gf i0).1 * qOrth (gQ gf i0)) (blockProj8 k i0 x) + blockProj8 k i (f.1 0) := by
          have h1 := congrArg (blockProj8 k i) (isom_apply_eq f.1 x)
          rw [hx f hf, blockProj8_add] at h1
          have hact1 : blockProj8 k i (linearPart f.1 x) =
              (c6ScalarZeta6 ^ (gM gf i0).1 * qOrth (gQ gf i0)) (blockProj8 k i0 x) := by
            rw [← hi0, show linearPart f.1 = gf.1 from rfl, hgAct gf x i0]
          rw [hact1] at h1; exact h1
        rcases hblockAtom_equiv (blockProj8 k i0 x) (blockProj8 k i (f.1 0)) (gM gf i0) (gQ gf i0)
          (by rcases hcl i0 with h | h | ⟨h, _⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
          (hf0_lat i) with ⟨hu', hequiv⟩
        change qActAtom (gQ gf i0) (y i0) = y i
        rw [← hequiv]
        simp only [y]
        congr 1; exact hproj.symm
      rcases hconj_to_p0 F.1 F.2 x hx y (fun _ => rfl) with ⟨hconjF, hpowF⟩
      refine ⟨y, hy_Adm, hpowF, ?_, ⟨F.1, F.2, x, hx, rfl, fun _ => rfl⟩⟩
      intro c' y' ⟨F', hF', x', hx', hc', hy'⟩ ⟨gb, hgb, hact_gb⟩
      rcases hgb with ⟨g, rfl⟩
      -- Conjugate F by g.1.toIsometryEquiv ∈ Γ so it yields y'!
      let γg : Γ := ⟨g.1.toIsometryEquiv, hSub.2.2.1 g.1 g.2⟩
      let Fg : Subgroup Γ := F.1.map (MulAut.conj γg).toMonoidHom
      have hFg_conj : IsConjSubgroup F.1 Fg := ⟨γg, fun z => by
        constructor
        · rintro ⟨f, hf, rfl⟩; simpa [MulAut.conj_apply, mul_assoc] using hf
        · intro hz; exact ⟨γg⁻¹ * z * γg, hz, by simp [MulAut.conj_apply, mul_assoc]⟩⟩
      have hFg_max : IsMaximalFinite Γ Fg := by
        refine ⟨F.2.1.image _, fun H hH hle => ?_⟩
        let H0 : Subgroup Γ := H.map (MulAut.conj γg⁻¹).toMonoidHom
        have hFH0 : F.1 ≤ H0 := fun f hf => ⟨γg * f * γg⁻¹, hle ⟨f, hf, rfl⟩, by simp [mul_assoc]⟩
        have hH0eq := F.2.2 H0 (hH.image _) hFH0
        apply le_antisymm _ hle; intro h hh
        have : γg⁻¹ * h * γg ∈ F.1 := by rw [← hH0eq]; exact ⟨h, hh, rfl⟩
        exact ⟨γg⁻¹ * h * γg, this, by simp [MulAut.conj_apply, mul_assoc]⟩
      have hxg_fix : γg.1 x ∈ fixSet Fg := by
        rintro _ ⟨f, hf, rfl⟩; change γg.1 (f.1 (γg.1⁻¹ (γg.1 x))) = γg.1 x; simp [hx f hf]
      have hy'_Fg : ∀ i, y' i = blockAtomOf (blockProj8 k i (γg.1 x))
          (by rcases hF_classify Fg hFg_max (γg.1 x) hxg_fix i with h | h | ⟨h, _⟩
              exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)) := by
        intro i
        rw [← hact_gb]
        let i0 := (gPerm g).symm i
        have hi0 : gPerm g i0 = i := Equiv.apply_symm_apply _ i
        change qActAtom (gQ g i0) (y i0) = _
        rcases hblockAtom_equiv (blockProj8 k i0 x) 0 (gM g i0) (gQ g i0)
          (by rcases hcl i0 with h | h | ⟨h, _⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
          c6BlockLatticeL1_zero with ⟨hu', hequiv⟩
        rw [← hequiv]
        have hproj : blockProj8 k i (γg.1 x) = (c6ScalarZeta6 ^ (gM g i0).1 * qOrth (gQ g i0)) (blockProj8 k i0 x) + 0 := by
          rw [add_zero]; change blockProj8 k i (g.1 x) = _; rw [← hi0, hgAct g x i0]
        congr 1; exact hproj.symm
      have h1 := (hconj_to_p0 Fg hFg_max (γg.1 x) hxg_fix y' hy'_Fg).1
      have h2 := (hconj_to_p0 F' hF' x' hx' y' hy').1
      rw [← hc']
      exact Quotient.sound (isConjSubgroup_trans (isConjSubgroup_trans hFg_conj h1) (isConjSubgroup_symm h2))
  -- Step 5: Assemble the weighted Burnside bound W Γ ≤ 127^k!
  choose yOf hyAdm hyW hyInj hyWit using hcls_map
  have hW_le : W Γ ≤ 127 ^ k := by
    classical
    let _ : Fintype (MaxFiniteClasses Γ) := Fintype.ofFinite _
    let orbOf : MaxFiniteClasses Γ → Finset (Fin k → Atom) :=
      fun c => Finset.univ.filter (fun z => ∃ g ∈ Gbar, wreathAct g (yOf c) = z)
    have horb_sub : ∀ c : MaxFiniteClasses Γ, orbOf c ⊆ Finset.univ.filter (· ∈ Adm) := by
      intro c z hz
      rcases (Finset.mem_filter.mp hz).2 with ⟨g, hg, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAdm_inv g hg (yOf c) (hyAdm c)⟩
    have horb_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (MaxFiniteClasses Γ)) : Set (MaxFiniteClasses Γ)) orbOf := by
      intro c1 _ c2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases (Finset.mem_filter.mp hz1).2 with ⟨g1, hg1, rfl⟩
      rcases (Finset.mem_filter.mp hz2).2 with ⟨g2, hg2, h2⟩
      apply hne
      refine hyInj c1 c2 (yOf c2) (hyWit c2) ⟨g2⁻¹ * g1, Gbar.mul_mem (Gbar.inv_mem hg2) hg1, ?_⟩
      rw [wreathAct_mul, ← h2, ← wreathAct_mul, inv_mul_cancel, wreathAct_one]
    have horb_size_eq : ∀ (c : MaxFiniteClasses Γ) (z : Fin k → Atom), z ∈ orbOf c →
        (Finset.univ.filter (fun w => ∃ g ∈ Gbar, wreathAct g z = w)).card = (orbOf c).card := by
      intro c z hz
      rcases (Finset.mem_filter.mp hz).2 with ⟨gz, hgz, rfl⟩
      congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, orbOf]
      constructor
      · rintro ⟨g, hg, rfl⟩; exact ⟨g * gz, Gbar.mul_mem hg hgz, wreathAct_mul g gz (yOf c)⟩
      · rintro ⟨g, hg, rfl⟩
        exact ⟨g * gz⁻¹, Gbar.mul_mem hg (Gbar.inv_mem hgz), by
          rw [← wreathAct_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
    have hreal : (W Γ : ℝ) ≤ (127 : ℝ) ^ k := by
      rw [W, finsum_eq_sum_of_fintype, Nat.cast_sum]
      calc ∑ c : MaxFiniteClasses Γ, ((2 ^ classDim c : ℕ) : ℝ)
          ≤ ∑ c : MaxFiniteClasses Γ,
              ∑ z ∈ orbOf c, (tupleWeight z : ℝ) / ((Finset.univ.filter (fun w => ∃ g ∈ Gbar, wreathAct g z = w)).card : ℝ) := by
            refine Finset.sum_le_sum fun c _ => ?_
            have hne : (orbOf c).Nonempty := ⟨yOf c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, Gbar.one_mem, wreathAct_one _⟩⟩⟩
            have hpos : (0 : ℝ) < ((orbOf c).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
            have hconst : ∑ z ∈ orbOf c, ((2 ^ classDim c : ℕ) : ℝ) / ((orbOf c).card : ℝ) = ((2 ^ classDim c : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; field_simp [ne_of_gt hpos]
            rw [← hconst]
            refine Finset.sum_le_sum fun z hz => ?_
            rw [horb_size_eq c z hz]
            rcases (Finset.mem_filter.mp hz).2 with ⟨gz, _, rfl⟩
            rw [tupleWeight_wreathAct]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hyW c) (le_of_lt hpos)
        _ = ∑ z ∈ Finset.univ.biUnion orbOf,
              (tupleWeight z : ℝ) / ((Finset.univ.filter (fun w => ∃ g ∈ Gbar, wreathAct g z = w)).card : ℝ) :=
            (Finset.sum_biUnion fun c1 h1 c2 h2 hne => horb_disj h1 h2 hne).symm
        _ ≤ ∑ z ∈ Finset.univ.filter (· ∈ Adm),
              (tupleWeight z : ℝ) / ((Finset.univ.filter (fun w => ∃ g ∈ Gbar, wreathAct g z = w)).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr fun c _ => horb_sub c)
              (fun _ _ _ => by positivity)
        _ ≤ (127 : ℝ) ^ k := amgm_weighted_burnside Gbar Adm hAdm_inv (fun y hy => hy)
    exact_mod_cast hreal
  exact ⟨hΓ, hfin, hW_le, hlt127, hnonab⟩

end LebedevaOrbifolds.Proofs
