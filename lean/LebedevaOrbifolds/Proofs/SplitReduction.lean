module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Basic
public import LebedevaOrbifolds.Defs.TorusAndDescent
public import LebedevaOrbifolds.Proofs.LaneBHelpers
public import LebedevaOrbifolds.Proofs.NormalizerDescent
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

/-!
# Proof of the Block-Stabilizer Split Reduction (Theorem 3.2, C28)

This module proves `C28` (`thm_3_2_split_reduction_proved`):
under the block-stabilizer hypothesis on `E^{dk}` (`d ≥ 1, k ≥ 1`):
1. Each pure block subgroup `B_j` is cocompact crystallographic on `E^d`,
   `permHom.ker ≃* ∏ B_j`, and `Γ → P` admits a group section `sec : P →* Γ`.
2. If every `B_j` is torsion-free, then `M(Γ) = 1` and `W(Γ) = 2^{d * orbCount}` unconditionally.
3. If `k ≥ 2`, some `B_j` has torsion, and `IHW (d * k)` holds, then
   `W(Γ) ≤ ∏_j W(B_j) ≤ 2^{d * k}`.
-/

namespace LebedevaOrbifolds.Proofs

open LebedevaOrbifolds
open LebedevaOrbifolds.Proofs.LaneB

private theorem perm_inv_apply_self {α : Type*} (p : Equiv.Perm α) (x : α) : p⁻¹ (p x) = x :=
  p.symm_apply_apply x

private theorem perm_apply_inv_self {α : Type*} (p : Equiv.Perm α) (x : α) : p (p⁻¹ x) = x :=
  p.apply_symm_apply x

/-! ### 1. Block Projection, Assembly, and `blockAct` API -/

/-- Assemble `k` vectors in `Euc d` into a single vector in `Euc (d * k)`. -/
private noncomputable def blockAssemble {d k : ℕ} (f : Fin k → Euc d) : Euc (d * k) :=
  WithLp.toLp 2 (fun idx =>
    let p := (finProdFinEquiv (m := d) (n := k)).symm idx
    f p.2 p.1)

private theorem blockProj_blockAssemble {d k : ℕ} (f : Fin k → Euc d) (j : Fin k) :
    blockProj j (blockAssemble f) = f j := by
  ext m
  change (WithLp.toLp 2 fun idx =>
    let p := (finProdFinEquiv (m := d) (n := k)).symm idx
    f p.2 p.1) (finProdFinEquiv (m := d) (n := k) (m, j)) = f j m
  dsimp only [WithLp.ofLp_toLp]
  rw [Equiv.symm_apply_apply]

private theorem blockAssemble_blockProj {d k : ℕ} (v : Euc (d * k)) :
    blockAssemble (fun j => blockProj j v) = v := by
  ext idx
  dsimp only [blockAssemble, blockProj, WithLp.ofLp_toLp]
  set e := finProdFinEquiv (m := d) (n := k)
  change v (e ((e.symm idx).1, (e.symm idx).2)) = v idx
  rw [Prod.mk.eta, e.apply_symm_apply]

private theorem blockProj_ext {d k : ℕ} {u v : Euc (d * k)}
    (h : ∀ j : Fin k, blockProj j u = blockProj j v) : u = v := by
  rw [← blockAssemble_blockProj u, ← blockAssemble_blockProj v]
  congr 1; funext j; exact h j

private theorem blockProj_add {d k : ℕ} (j : Fin k) (u v : Euc (d * k)) :
    blockProj j (u + v) = blockProj j u + blockProj j v := by
  ext m; rfl

private theorem blockProj_sub {d k : ℕ} (j : Fin k) (u v : Euc (d * k)) :
    blockProj j (u - v) = blockProj j u - blockProj j v := by
  ext m; rfl

private theorem blockProj_smul {d k : ℕ} (j : Fin k) (c : ℝ) (v : Euc (d * k)) :
    blockProj j (c • v) = c • blockProj j v := by
  ext m; rfl

private theorem blockProj_zero {d k : ℕ} (j : Fin k) :
    blockProj j (0 : Euc (d * k)) = 0 := by
  ext m; rfl

private theorem blockProj_blockEmbed_self {d k : ℕ} (j : Fin k) (u : Euc d) :
    blockProj j (blockEmbed j u) = u := by
  ext m
  change (WithLp.toLp 2 fun idx =>
    let p := (finProdFinEquiv (m := d) (n := k)).symm idx
    if p.2 = j then u p.1 else 0) (finProdFinEquiv (m := d) (n := k) (m, j)) = u m
  dsimp only [WithLp.ofLp_toLp]
  rw [Equiv.symm_apply_apply]; simp

private theorem blockProj_blockEmbed_ne {d k : ℕ} {i j : Fin k} (hij : i ≠ j) (u : Euc d) :
    blockProj i (blockEmbed j u) = 0 := by
  ext m
  change (WithLp.toLp 2 fun idx =>
    let p := (finProdFinEquiv (m := d) (n := k)).symm idx
    if p.2 = j then u p.1 else 0) (finProdFinEquiv (m := d) (n := k) (m, i)) = 0
  dsimp only [WithLp.ofLp_toLp]
  rw [Equiv.symm_apply_apply]; simp [hij]

private theorem blockProj_pureBlockIsom_self {d k : ℕ} (j : Fin k) (b : EucIsom d) (v : Euc (d * k)) :
    blockProj j (pureBlockIsom j b v) = b (blockProj j v) := by
  ext m
  change pureBlockIsom j b v (finProdFinEquiv (m := d) (n := k) (m, j)) = b (blockProj j v) m
  rw [pureBlockIsom_apply, Equiv.symm_apply_apply]; simp

private theorem blockProj_pureBlockIsom_ne {d k : ℕ} {i j : Fin k} (hij : i ≠ j)
    (b : EucIsom d) (v : Euc (d * k)) :
    blockProj i (pureBlockIsom j b v) = blockProj i v := by
  ext m
  change pureBlockIsom j b v (finProdFinEquiv (m := d) (n := k) (m, i)) = _
  rw [pureBlockIsom_apply, Equiv.symm_apply_apply]; simp [hij]; rfl

private theorem pureBlockIsom_inj {d k : ℕ} (j : Fin k) :
    Function.Injective (pureBlockIsom (d := d) (k := k) j) := by
  intro b₁ b₂ h
  apply IsometryEquiv.ext; intro u
  have h1 := congrArg (fun f : EucIsom (d * k) => blockProj j (f (blockEmbed j u))) h
  simpa [blockProj_pureBlockIsom_self, blockProj_blockEmbed_self] using h1

/-- Assemble `k` independent block isometries `f : Fin k → EucIsom d` into a single
isometry of `Euc (d * k)`. -/
private noncomputable def tupleIsom {d k : ℕ} (f : Fin k → EucIsom d) : EucIsom (d * k) where
  toFun v := blockAssemble (fun j => f j (blockProj j v))
  invFun v := blockAssemble (fun j => (f j)⁻¹ (blockProj j v))
  left_inv v := by
    apply blockProj_ext; intro j
    rw [blockProj_blockAssemble, blockProj_blockAssemble]
    exact (f j).symm_apply_apply _
  right_inv v := by
    apply blockProj_ext; intro j
    rw [blockProj_blockAssemble, blockProj_blockAssemble]
    exact (f j).apply_symm_apply _
  isometry_toFun u v := by
    rw [edist_dist, edist_dist]; congr 1
    rw [dist_eq_norm, dist_eq_norm]
    simp only [EuclideanSpace.norm_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    congr 1
    let e := finProdFinEquiv (m := d) (n := k)
    rw [← e.sum_comp, ← e.sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro j _
    have hdist : ‖f j (blockProj j u) - f j (blockProj j v)‖ = ‖blockProj j u - blockProj j v‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, (f j).dist_eq]
    have hsq : ‖f j (blockProj j u) - f j (blockProj j v)‖ ^ 2 = ‖blockProj j u - blockProj j v‖ ^ 2 := by
      rw [hdist]
    simp only [EuclideanSpace.norm_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    convert hsq using 2 with m
    · have hs : e.symm (e (m, j)) = (m, j) := e.symm_apply_apply (m, j)
      change (blockAssemble (fun i => f i (blockProj i u)) (e (m, j)) -
        blockAssemble (fun i => f i (blockProj i v)) (e (m, j))) ^ 2 = _
      simp only [blockAssemble, WithLp.ofLp_toLp]
      change ((f (e.symm (e (m, j))).2 (blockProj (e.symm (e (m, j))).2 u)) (e.symm (e (m, j))).1 -
        (f (e.symm (e (m, j))).2 (blockProj (e.symm (e (m, j))).2 v)) (e.symm (e (m, j))).1) ^ 2 = _
      rw [hs]
    · rfl

private theorem blockProj_tupleIsom {d k : ℕ} (f : Fin k → EucIsom d) (j : Fin k) (v : Euc (d * k)) :
    blockProj j (tupleIsom f v) = f j (blockProj j v) :=
  blockProj_blockAssemble (fun i => f i (blockProj i v)) j

private theorem tupleIsom_eq_listProd {d k : ℕ} (f : Fin k → EucIsom d) :
    tupleIsom f = ((List.finRange k).map (fun j => pureBlockIsom j (f j))).prod := by
  have hlist : ∀ (l : List (Fin k)), l.Nodup → ∀ (j : Fin k) (v : Euc (d * k)),
      blockProj j ((l.map (fun i => pureBlockIsom i (f i))).prod v) =
        if j ∈ l then f j (blockProj j v) else blockProj j v := by
    intro l
    induction l with
    | nil => intro _ j v; simp
    | cons a t ih =>
      intro hnd j v
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.prod_cons, IsometryEquiv.mul_apply, List.mem_cons]
      by_cases hja : j = a
      · subst hja
        simp only [true_or, ↓reduceIte, hnd.1, blockProj_pureBlockIsom_self, ih hnd.2 j v]
      · rw [blockProj_pureBlockIsom_ne hja, ih hnd.2 j v]
        simp [hja]
  apply IsometryEquiv.ext; intro v
  apply blockProj_ext; intro j
  rw [blockProj_tupleIsom, hlist (List.finRange k) (List.nodup_finRange k) j v]
  simp [List.mem_finRange]

private theorem tupleIsom_mem {d k : ℕ} {Γ : Subgroup (EucIsom (d * k))}
    (f : Fin k → EucIsom d) (hf : ∀ j : Fin k, f j ∈ pureBlockSubgroup Γ j) :
    tupleIsom f ∈ Γ := by
  rw [tupleIsom_eq_listProd]
  apply Γ.list_prod_mem
  intro x hx
  rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
  exact hf j

/-- Any element of `Γ` preserving every block coordinate individually lies in `permHom.ker`. -/
private theorem permHom_eq_one_of_block_preserved {d k : ℕ} (hd : 1 ≤ d)
    {Γ : Subgroup (EucIsom (d * k))} {permHom : Γ →* Equiv.Perm (Fin k)}
    (hsplit : IsBlockSplitGroup Γ permHom) {γ : Γ}
    (hpres : ∀ i : Fin k, ∃ c : EucIsom d, ∀ v : Euc (d * k), blockProj i (γ.1 v) = c (blockProj i v)) :
    permHom γ = 1 := by
  apply Equiv.ext; intro i
  by_contra hne
  change permHom γ i ≠ i at hne
  rcases hsplit.1 γ i with ⟨a, ha⟩
  rcases hpres (permHom γ i) with ⟨c, hc⟩
  let u₁ : Euc d := 0
  let u₂ : Euc d := WithLp.toLp 2 (fun _ : Fin d => (1 : ℝ))
  have hu_ne : u₁ ≠ u₂ := by
    intro h
    have h0 := congrArg (fun w : Euc d => w ⟨0, hd⟩) h
    change (0 : ℝ) = 1 at h0
    norm_num at h0
  have h1 := ha (blockEmbed i u₁)
  have h2 := ha (blockEmbed i u₂)
  rw [blockProj_blockEmbed_self] at h1 h2
  rw [hc (blockEmbed i u₁), blockProj_blockEmbed_ne hne u₁] at h1
  rw [hc (blockEmbed i u₂), blockProj_blockEmbed_ne hne u₂] at h2
  exact hu_ne (a.injective (h1.symm.trans h2))

/-- The block isometry `b : EucIsom d` induced by `γ ∈ Γ` from block `j` to block `permHom γ j`. -/
private noncomputable def blockAct {d k : ℕ} {Γ : Subgroup (EucIsom (d * k))}
    {permHom : Γ →* Equiv.Perm (Fin k)} (hsplit : IsBlockSplitGroup Γ permHom)
    (γ : Γ) (j : Fin k) : EucIsom d :=
  (hsplit.1 γ j).choose

private theorem blockProj_apply_eq {d k : ℕ} {Γ : Subgroup (EucIsom (d * k))}
    {permHom : Γ →* Equiv.Perm (Fin k)} (hsplit : IsBlockSplitGroup Γ permHom)
    (γ : Γ) (j : Fin k) (v : Euc (d * k)) :
    blockProj (permHom γ j) (γ.1 v) = blockAct hsplit γ j (blockProj j v) :=
  (hsplit.1 γ j).choose_spec v

private theorem blockAct_unique {d k : ℕ} {Γ : Subgroup (EucIsom (d * k))}
    {permHom : Γ →* Equiv.Perm (Fin k)} (hsplit : IsBlockSplitGroup Γ permHom)
    (γ : Γ) (j : Fin k) {b : EucIsom d}
    (hb : ∀ v : Euc (d * k), blockProj (permHom γ j) (γ.1 v) = b (blockProj j v)) :
    blockAct hsplit γ j = b := by
  apply IsometryEquiv.ext; intro u
  have h1 := blockProj_apply_eq hsplit γ j (blockEmbed j u)
  have h2 := hb (blockEmbed j u)
  rw [blockProj_blockEmbed_self] at h1 h2
  exact h1.symm.trans h2

private theorem blockAct_one {d k : ℕ} {Γ : Subgroup (EucIsom (d * k))}
    {permHom : Γ →* Equiv.Perm (Fin k)} (hsplit : IsBlockSplitGroup Γ permHom)
    (j : Fin k) : blockAct hsplit 1 j = 1 :=
  blockAct_unique hsplit 1 j (fun v => by simp)

private theorem blockAct_mul {d k : ℕ} {Γ : Subgroup (EucIsom (d * k))}
    {permHom : Γ →* Equiv.Perm (Fin k)} (hsplit : IsBlockSplitGroup Γ permHom)
    (γ₁ γ₂ : Γ) (j : Fin k) :
    blockAct hsplit (γ₁ * γ₂) j = blockAct hsplit γ₁ (permHom γ₂ j) * blockAct hsplit γ₂ j :=
  blockAct_unique hsplit (γ₁ * γ₂) j (fun v => by
    rw [map_mul, Equiv.Perm.mul_apply]
    change blockProj (permHom γ₁ (permHom γ₂ j)) (γ₁.1 (γ₂.1 v)) = _
    rw [blockProj_apply_eq hsplit γ₁, blockProj_apply_eq hsplit γ₂]; rfl)

private theorem blockAct_inv {d k : ℕ} {Γ : Subgroup (EucIsom (d * k))}
    {permHom : Γ →* Equiv.Perm (Fin k)} (hsplit : IsBlockSplitGroup Γ permHom)
    (γ : Γ) (j : Fin k) :
    blockAct hsplit γ⁻¹ (permHom γ j) = (blockAct hsplit γ j)⁻¹ := by
  have h1 := blockAct_mul hsplit γ⁻¹ γ j
  rw [inv_mul_cancel, blockAct_one] at h1
  have h2 := congrArg (· * (blockAct hsplit γ j)⁻¹) h1.symm
  simpa [mul_assoc] using h2

private theorem blockAct_mem_pureBlock {d k : ℕ} {Γ : Subgroup (EucIsom (d * k))}
    {permHom : Γ →* Equiv.Perm (Fin k)} (hsplit : IsBlockSplitGroup Γ permHom)
    (γ : Γ) (j : Fin k) (hfix : permHom γ j = j) :
    blockAct hsplit γ j ∈ pureBlockSubgroup Γ j := by
  rcases hsplit.2 γ j hfix with ⟨b, hbB, hbeq⟩
  have huniq : blockAct hsplit γ j = b := blockAct_unique hsplit γ j (fun v => by rw [hfix]; exact hbeq v)
  rwa [huniq]

private theorem gamma_eq_of_perm_and_blockAct {d k : ℕ} {Γ : Subgroup (EucIsom (d * k))}
    {permHom : Γ →* Equiv.Perm (Fin k)} (hsplit : IsBlockSplitGroup Γ permHom)
    {γ₁ γ₂ : Γ} (hperm : permHom γ₁ = permHom γ₂)
    (hact : ∀ j : Fin k, blockAct hsplit γ₁ j = blockAct hsplit γ₂ j) :
    γ₁ = γ₂ := by
  apply Subtype.ext; apply IsometryEquiv.ext; intro v
  apply blockProj_ext; intro i
  let j := (permHom γ₁)⁻¹ i
  have hj1 : permHom γ₁ j = i := (permHom γ₁).apply_symm_apply i
  have hj2 : permHom γ₂ j = i := by rw [← hperm]; exact hj1
  rw [← hj1, blockProj_apply_eq hsplit γ₁ j v, hact j, ← blockProj_apply_eq hsplit γ₂ j v, hj2, hj1]

private theorem conj_pureBlock_eq {d k : ℕ} {Γ : Subgroup (EucIsom (d * k))}
    {permHom : Γ →* Equiv.Perm (Fin k)} (hsplit : IsBlockSplitGroup Γ permHom)
    (γ : Γ) (j : Fin k) (b : EucIsom d) :
    γ.1 * pureBlockIsom j b * γ.1⁻¹ =
      pureBlockIsom (permHom γ j) (blockAct hsplit γ j * b * (blockAct hsplit γ j)⁻¹) := by
  apply IsometryEquiv.ext; intro v
  apply blockProj_ext; intro i
  let m := (permHom γ)⁻¹ i
  have hm : permHom γ m = i := (permHom γ).apply_symm_apply i
  change blockProj i (γ.1 (pureBlockIsom j b (γ.1⁻¹ v))) = _
  rw [← hm, blockProj_apply_eq hsplit γ m]
  by_cases hmj : m = j
  · subst hmj
    rw [blockProj_pureBlockIsom_self, blockProj_pureBlockIsom_self]
    have hinv : blockProj m (γ.1⁻¹ v) = (blockAct hsplit γ m)⁻¹ (blockProj (permHom γ m) v) := by
      have h1 := blockProj_apply_eq hsplit γ⁻¹ (permHom γ m) v
      rw [map_inv, perm_inv_apply_self, blockAct_inv] at h1
      exact h1
    rw [hinv]; rfl
  · have hine : permHom γ m ≠ permHom γ j := fun h => hmj ((permHom γ).injective h)
    rw [blockProj_pureBlockIsom_ne hmj, blockProj_pureBlockIsom_ne hine]
    have hinv : blockProj m (γ.1⁻¹ v) = (blockAct hsplit γ m)⁻¹ (blockProj (permHom γ m) v) := by
      have h1 := blockProj_apply_eq hsplit γ⁻¹ (permHom γ m) v
      rw [map_inv, perm_inv_apply_self, blockAct_inv] at h1
      exact h1
    rw [hinv]
    exact (blockAct hsplit γ m).apply_symm_apply _

/-! ### 2. Part (1a): Cocompactness of `B_j` and Kernel Splitting `permHom.ker ≃* ∏ B_j` -/

private theorem split_part1_cocompact_and_ker {d k : ℕ} (hd : 1 ≤ d)
    (Γ : Subgroup (EucIsom (d * k))) (hΓ : IsCocompactCryst Γ)
    (permHom : Γ →* Equiv.Perm (Fin k)) (hsplit : IsBlockSplitGroup Γ permHom) :
    (∀ j : Fin k, IsCocompactCryst (pureBlockSubgroup Γ j)) ∧
    Nonempty (permHom.ker ≃* (∀ j : Fin k, pureBlockSubgroup Γ j)) := by
  -- Kernel splitting equiv
  let eKer : permHom.ker ≃* (∀ j : Fin k, pureBlockSubgroup Γ j) :=
    { toFun := fun γ j => ⟨blockAct hsplit γ.1 j, blockAct_mem_pureBlock hsplit γ.1 j (by rw [γ.2]; rfl)⟩
      invFun := fun f =>
        ⟨⟨tupleIsom (fun j => (f j).1), tupleIsom_mem (fun j => (f j).1) (fun j => (f j).2)⟩,
          permHom_eq_one_of_block_preserved hd hsplit (fun i => ⟨(f i).1, fun v => blockProj_tupleIsom _ i v⟩)⟩
      left_inv := fun γ => by
        apply Subtype.ext
        apply gamma_eq_of_perm_and_blockAct hsplit
        · exact (permHom_eq_one_of_block_preserved hd hsplit
            (fun i => ⟨blockAct hsplit γ.1 i, fun v => blockProj_tupleIsom _ i v⟩)).trans γ.2.symm
        · intro j
          apply blockAct_unique hsplit
          intro v
          have hp : permHom ⟨tupleIsom (fun i => blockAct hsplit γ.1 i),
              tupleIsom_mem _ (fun i => blockAct_mem_pureBlock hsplit γ.1 i (by rw [γ.2]; rfl))⟩ = 1 :=
            permHom_eq_one_of_block_preserved hd hsplit
              (fun i => ⟨blockAct hsplit γ.1 i, fun v => blockProj_tupleIsom _ i v⟩)
          rw [hp, Equiv.Perm.one_apply]
          exact blockProj_tupleIsom _ j v
      right_inv := fun f => by
        funext j; apply Subtype.ext
        apply blockAct_unique hsplit
        intro v
        have hp : permHom ⟨tupleIsom (fun i => (f i).1),
            tupleIsom_mem (fun i => (f i).1) (fun i => (f i).2)⟩ = 1 :=
          permHom_eq_one_of_block_preserved hd hsplit (fun i => ⟨(f i).1, fun v => blockProj_tupleIsom _ i v⟩)
        rw [hp, Equiv.Perm.one_apply]
        exact blockProj_tupleIsom _ j v
      map_mul' := fun γ₁ γ₂ => by
        funext j; apply Subtype.ext
        change blockAct hsplit (γ₁.1 * γ₂.1) j = blockAct hsplit γ₁.1 j * blockAct hsplit γ₂.1 j
        rw [blockAct_mul, show permHom γ₂.1 j = j by rw [γ₂.2]; rfl] }
  refine ⟨fun j => ⟨?_, ?_, ?_⟩, ⟨eKer⟩⟩
  · -- Discreteness of B_j: ‖pureBlockIsom j b 0‖ = ‖b 0‖!
    intro R
    have hnorm : ∀ b : EucIsom d, ‖pureBlockIsom (d := d) (k := k) j b 0‖ = ‖b 0‖ := fun b => by
      have hsq : ‖pureBlockIsom (d := d) (k := k) j b 0‖ ^ 2 = ‖b 0‖ ^ 2 := by
        simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        let e := finProdFinEquiv (m := d) (n := k)
        rw [← e.sum_comp, Fintype.sum_prod_type_right, Finset.sum_eq_single j]
        · apply Finset.sum_congr rfl; intro m _
          rw [pureBlockIsom_apply, Equiv.symm_apply_apply]; simp [blockProj_zero]
        · intro i _ hij
          apply Finset.sum_eq_zero; intro m _
          rw [pureBlockIsom_apply, Equiv.symm_apply_apply]; simp [hij]
        · intro h; exact (h (Finset.mem_univ j)).elim
      nlinarith [norm_nonneg (pureBlockIsom (d := d) (k := k) j b 0), norm_nonneg (b 0)]
    refine Set.Finite.of_finite_image (f := fun b : pureBlockSubgroup Γ j => (⟨pureBlockIsom j b.1, b.2⟩ : Γ))
      ?_ (fun a _ b _ h => Subtype.ext (pureBlockIsom_inj j (congrArg Subtype.val h)))
    refine (hΓ.1 R).subset ?_
    rintro _ ⟨b, hbR, rfl⟩
    change ‖pureBlockIsom j b.1 0‖ ≤ R
    rw [hnorm]; exact hbR
  · -- Full-rank translation lattice of B_j: every v ∈ transLattice Γ gives blockProj j v ∈ transLattice B_j!
    rw [eq_top_iff]; rintro u _
    have hv_proj : ∀ v ∈ transLattice Γ, blockProj j v ∈ transLattice (pureBlockSubgroup Γ j) := fun v hv => by
      have hperm1 : permHom ⟨transIsom v, hv⟩ = 1 :=
        permHom_eq_one_of_block_preserved hd hsplit (fun i => ⟨transIsom (blockProj i v), fun w => by
          change blockProj i (w + v) = blockProj i w + blockProj i v
          exact blockProj_add i w v⟩)
      have hact : blockAct hsplit ⟨transIsom v, hv⟩ j = transIsom (blockProj j v) :=
        blockAct_unique hsplit ⟨transIsom v, hv⟩ j (fun w => by
          rw [hperm1, Equiv.Perm.one_apply]
          exact blockProj_add j w v)
      show transIsom (blockProj j v) ∈ pureBlockSubgroup Γ j
      rw [← hact]
      exact blockAct_mem_pureBlock hsplit ⟨transIsom v, hv⟩ j (by rw [hperm1]; rfl)
    let pLin : Euc (d * k) →ₗ[ℝ] Euc d :=
      { toFun := blockProj j
        map_add' := blockProj_add j
        map_smul' := blockProj_smul j }
    have hmem : blockEmbed j u ∈ Submodule.span ℝ (transLattice Γ : Set (Euc (d * k))) := by
      rw [hΓ.2.1]; exact Submodule.mem_top
    have hu_eq : pLin (blockEmbed j u) = u := blockProj_blockEmbed_self j u
    rw [← hu_eq]
    refine Submodule.span_induction
      (p := fun w _ => pLin w ∈ Submodule.span ℝ (transLattice (pureBlockSubgroup Γ j) : Set (Euc d)))
      (fun w hw => Submodule.subset_span (hv_proj w hw))
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha)
      hmem
  · -- Finite point group of B_j: linearPart (pureBlockIsom j b) uniquely determines linearPart b!
    have hlin_inj : ∀ b₁ b₂ : EucIsom d,
        linearPart (pureBlockIsom (d := d) (k := k) j b₁) = linearPart (pureBlockIsom j b₂) →
        linearPart b₁ = linearPart b₂ := by
      intro b₁ b₂ h
      apply LinearIsometryEquiv.ext; intro u
      have h1 := congrArg (fun f : Orth (d * k) => blockProj j (f (blockEmbed j u))) h
      have hlin_pb : ∀ b : EucIsom d, blockProj j (linearPart (pureBlockIsom j b) (blockEmbed j u)) =
          linearPart b u := fun b => by
        have hsub := isom_sub_eq_linearPart (pureBlockIsom j b) (blockEmbed j u) 0
        rw [sub_zero] at hsub
        rw [← hsub, blockProj_sub, blockProj_pureBlockIsom_self, blockProj_pureBlockIsom_self,
          blockProj_blockEmbed_self, blockProj_zero]
        have hsub2 := isom_sub_eq_linearPart b u 0
        simpa using hsub2
      rwa [hlin_pb b₁, hlin_pb b₂] at h1
    have hfin_G : (pointGroup Γ : Set (Orth (d * k))).Finite := hΓ.2.2
    -- Map each g ∈ pointGroup (B_j) to linearPart (pureBlockIsom j b) ∈ pointGroup Γ!
    have hex : ∀ g : pointGroup (pureBlockSubgroup Γ j),
        ∃ b ∈ pureBlockSubgroup Γ j, linearPart b = g.1 := fun g => g.2
    let emb : pointGroup (pureBlockSubgroup Γ j) → pointGroup Γ := fun g =>
      let b := (hex g).choose
      ⟨linearPart (pureBlockIsom j b), ⟨pureBlockIsom j b, (hex g).choose_spec.1, rfl⟩⟩
    have hemb_inj : Function.Injective emb := fun g₁ g₂ heq => by
      apply Subtype.ext
      rw [← (hex g₁).choose_spec.2, ← (hex g₂).choose_spec.2]
      exact hlin_inj _ _ (congrArg Subtype.val heq)
    have : Finite (pointGroup Γ) := hfin_G.to_subtype
    have : Finite (pointGroup (pureBlockSubgroup Γ j)) := Finite.of_injective emb hemb_inj
    exact Set.toFinite _

/-! ### 3. Part (1b): Group Section `sec : P →* Γ` via Orbit Transports -/

/-- Orbit-transport group section `sec : P →* Γ` with explicit block-action formula
`blockAct (sec p) m = ψ (p m) * (ψ m)⁻¹`. -/
private theorem split_part1_section {d k : ℕ} (hd : 1 ≤ d)
    (Γ : Subgroup (EucIsom (d * k)))
    (permHom : Γ →* Equiv.Perm (Fin k)) (hsplit : IsBlockSplitGroup Γ permHom) :
    ∃ (sec : permHom.range →* Γ) (ψ : Fin k → EucIsom d),
      (∀ p : permHom.range, permHom (sec p) = p.1) ∧
      (∀ (p : permHom.range) (m : Fin k), blockAct hsplit (sec p) m = ψ (p.1 m) * (ψ m)⁻¹) := by
  classical
  let P := permHom.range
  -- For each P-orbit, pick representative rep i ∈ Fin k
  let rep : Fin k → Fin k := fun i => Quotient.out (Quotient.mk (MulAction.orbitRel P (Fin k)) i)
  have hrep_same : ∀ (p : P) (m : Fin k), rep (p.1 m) = rep m := fun p m => by
    dsimp only [rep]
    congr 1
    exact Quotient.sound ⟨p, rfl⟩
  have hex_trans : ∀ i : Fin k, ∃ γ : Γ, permHom γ (rep i) = i := fun i => by
    have hrel : (MulAction.orbitRel P (Fin k)).r (rep i) i :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel P (Fin k)) i))
    rcases hrel with ⟨p, hp⟩
    rcases p.2 with ⟨γ, hγ⟩
    refine ⟨γ⁻¹, ?_⟩
    have hp' : permHom γ i = rep i := by rw [hγ]; exact hp
    rw [map_inv, ← hp']
    exact (permHom γ).symm_apply_apply i
  let γT : Fin k → Γ := fun i => (hex_trans i).choose
  have hγT_perm : ∀ i : Fin k, permHom (γT i) (rep i) = i := fun i => (hex_trans i).choose_spec
  let ψ : Fin k → EucIsom d := fun i => blockAct hsplit (γT i) (rep i)
  -- For each p : P, pick a lift γp ∈ Γ with permHom γp = p.1 and correct each block m!
  have hsec_ex : ∀ p : P, ∃ s : Γ, permHom s = p.1 ∧
      ∀ m : Fin k, blockAct hsplit s m = ψ (p.1 m) * (ψ m)⁻¹ := by
    intro p
    rcases p.2 with ⟨γp, hγp⟩
    -- Discrepancy on block m: γT(p m)⁻¹ * γp * γT(m) stabilizes rep m!
    have hb_mem : ∀ m : Fin k,
        (ψ (p.1 m))⁻¹ * blockAct hsplit γp m * ψ m ∈ pureBlockSubgroup Γ (rep m) := fun m => by
      let δ : Γ := (γT (p.1 m))⁻¹ * γp * γT m
      have hδfix : permHom δ (rep m) = rep m := by
        simp only [δ, map_mul, map_inv, Equiv.Perm.mul_apply, hγT_perm m, hγp]
        rw [← hrep_same p m]
        have h1 := perm_inv_apply_self (permHom (γT (p.1 m))) (rep (p.1 m))
        rwa [hγT_perm (p.1 m)] at h1
      have hδact : blockAct hsplit δ (rep m) = (ψ (p.1 m))⁻¹ * blockAct hsplit γp m * ψ m := by
        dsimp only [δ]
        rw [blockAct_mul, blockAct_mul, hγT_perm m, hγp]
        have hinv : blockAct hsplit (γT (p.1 m))⁻¹ (p.1 m) = (ψ (p.1 m))⁻¹ := by
          have h1 := blockAct_inv hsplit (γT (p.1 m)) (rep (p.1 m))
          rw [hγT_perm (p.1 m)] at h1
          exact h1
        rw [hinv, mul_assoc]
      rw [← hδact]
      exact blockAct_mem_pureBlock hsplit δ (rep m) hδfix
    -- Conjugate into block p m via γT (p m): c_m := ψ(p m) * b_m * ψ(p m)⁻¹ ∈ B_{p m}!
    have hc_mem : ∀ m : Fin k,
        blockAct hsplit γp m * ψ m * (ψ (p.1 m))⁻¹ ∈ pureBlockSubgroup Γ (p.1 m) := fun m => by
      let b := (ψ (p.1 m))⁻¹ * blockAct hsplit γp m * ψ m
      have hconj := conj_pureBlock_eq hsplit (γT (p.1 m)) (rep m) b
      rw [← hrep_same p m, hγT_perm (p.1 m)] at hconj
      have hmem : (γT (p.1 m)).1 * pureBlockIsom (rep m) b * (γT (p.1 m)).1⁻¹ ∈ Γ :=
        Γ.mul_mem (Γ.mul_mem (γT (p.1 m)).2 (hb_mem m)) (Γ.inv_mem (γT (p.1 m)).2)
      rw [← hrep_same p m] at hmem
      rw [hconj] at hmem
      have hsimp : blockAct hsplit (γT (p.1 m)) (rep (p.1 m)) * b *
          (blockAct hsplit (γT (p.1 m)) (rep (p.1 m)))⁻¹ =
          blockAct hsplit γp m * ψ m * (ψ (p.1 m))⁻¹ := by
        change ψ (p.1 m) * ((ψ (p.1 m))⁻¹ * blockAct hsplit γp m * ψ m) * (ψ (p.1 m))⁻¹ = _
        group
      have hmem' : pureBlockIsom (p.1 m) (blockAct hsplit γp m * ψ m * (ψ (p.1 m))⁻¹) ∈ Γ := by
        simpa only [← hrep_same p m, hsimp] using hmem
      exact hmem'
    -- Assemble correction tuple c_inv : Fin k → EucIsom d indexed by i = p m!
    let cInv : Fin k → EucIsom d := fun i =>
      (blockAct hsplit γp (p.1⁻¹ i) * ψ (p.1⁻¹ i) * (ψ i)⁻¹)⁻¹
    have hcInv_mem : ∀ i : Fin k, cInv i ∈ pureBlockSubgroup Γ i := fun i => by
      have h := (pureBlockSubgroup Γ i).inv_mem (by
        have h1 := hc_mem (p.1⁻¹ i)
        simpa [perm_apply_inv_self] using h1)
      exact h
    let cEl : Γ := ⟨tupleIsom cInv, tupleIsom_mem cInv hcInv_mem⟩
    have hcEl_perm : permHom cEl = 1 :=
      permHom_eq_one_of_block_preserved hd hsplit (fun i => ⟨cInv i, fun v => blockProj_tupleIsom cInv i v⟩)
    have hcEl_act : ∀ i : Fin k, blockAct hsplit cEl i = cInv i := fun i =>
      blockAct_unique hsplit cEl i (fun v => by rw [hcEl_perm, Equiv.Perm.one_apply]; exact blockProj_tupleIsom cInv i v)
    refine ⟨cEl * γp, by rw [map_mul, hcEl_perm, one_mul, hγp], fun m => ?_⟩
    rw [blockAct_mul, hγp, hcEl_act (p.1 m)]
    simp only [cInv, perm_inv_apply_self]
    group
  choose secFun hsec_perm hsec_act using hsec_ex
  let sec : P →* Γ :=
    { toFun := secFun
      map_one' := gamma_eq_of_perm_and_blockAct hsplit (by rw [hsec_perm 1, map_one]; rfl) (fun m => by
        rw [hsec_act 1 m, blockAct_one]; simp)
      map_mul' := fun p q => gamma_eq_of_perm_and_blockAct hsplit
        (by rw [hsec_perm (p * q), map_mul, hsec_perm p, hsec_perm q]; rfl)
        (fun m => by
          rw [hsec_act (p * q) m, blockAct_mul, hsec_perm q, hsec_act p (q.1 m), hsec_act q m]
          change ψ (p.1 (q.1 m)) * (ψ m)⁻¹ = (ψ (p.1 (q.1 m)) * (ψ (q.1 m))⁻¹) * (ψ (q.1 m) * (ψ m)⁻¹)
          group) }
  exact ⟨sec, ψ, hsec_perm, hsec_act⟩

/-! ### 4. Part (2): Torsion-Free Pure Blocks (`M(Γ) = 1`, `W(Γ) = 2^{d * orbCount}`) -/

private theorem split_part2_torsionFree {d k : ℕ} (hd : 1 ≤ d)
    (Γ : Subgroup (EucIsom (d * k))) (hΓ : IsCocompactCryst Γ)
    (permHom : Γ →* Equiv.Perm (Fin k)) (hsplit : IsBlockSplitGroup Γ permHom)
    (sec : permHom.range →* Γ) (ψ : Fin k → EucIsom d)
    (hsec_perm : ∀ p : permHom.range, permHom (sec p) = p.1)
    (hsec_act : ∀ (p : permHom.range) (m : Fin k), blockAct hsplit (sec p) m = ψ (p.1 m) * (ψ m)⁻¹)
    (hTF : ∀ j : Fin k, IsTorsionFree (pureBlockSubgroup Γ j)) :
    let P := permHom.range
    let orbCount := Nat.card (MulAction.orbitRel.Quotient P (Fin k))
    Finite (MaxFiniteClasses Γ) ∧
    M Γ = 1 ∧
    W Γ = 2 ^ (d * orbCount) := by
  classical
  intro P orbCount
  have hFinM : Finite (MaxFiniteClasses Γ) := finite_maxFiniteClasses_of_cocompact hΓ
  have hker_TF : ∀ γ : Γ, IsOfFinOrder γ → γ ∈ permHom.ker → γ = 1 := by
    intro γ hord hker
    apply gamma_eq_of_perm_and_blockAct hsplit (by rw [hker, map_one])
    intro j
    have hbj : blockAct hsplit γ j ∈ pureBlockSubgroup Γ j :=
      blockAct_mem_pureBlock hsplit γ j (by rw [hker]; rfl)
    rcases isOfFinOrder_iff_pow_eq_one.mp hord with ⟨m, hmpos, hm1⟩
    have hpow : (⟨blockAct hsplit γ j, hbj⟩ : pureBlockSubgroup Γ j) ^ m = 1 := by
      apply Subtype.ext
      have h1 : ∀ t : ℕ, blockAct hsplit (γ ^ t) j = (blockAct hsplit γ j) ^ t := fun t => by
        induction t with
        | zero => exact blockAct_one hsplit j
        | succ t iht =>
          rw [pow_succ, pow_succ, blockAct_mul, show permHom γ j = j by rw [hker]; rfl, iht]
      have h2 := h1 m
      rw [hm1, blockAct_one] at h2
      exact h2.symm
    have h1 := hTF j ⟨blockAct hsplit γ j, hbj⟩ (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hmpos, hpow⟩)
    rw [blockAct_one]
    exact congrArg Subtype.val h1
  -- Every finite subgroup F ≤ Γ is conjugate into sec.range!
  have hconj_into : ∀ (F : Subgroup Γ), (F : Set Γ).Finite →
      ∃ u : Γ, ∀ f ∈ F, u⁻¹ * f * u = sec ⟨permHom f, ⟨f, rfl⟩⟩ := by
    intro F hFfin
    let Q : Subgroup (Equiv.Perm (Fin k)) := (F.map permHom)
    let repQ : Fin k → Fin k := fun i => Quotient.out (Quotient.mk (MulAction.orbitRel Q (Fin k)) i)
    have hrepQ_same : ∀ (f : F) (m : Fin k), repQ (permHom f.1 m) = repQ m := fun f m => by
      dsimp only [repQ]; congr 1
      exact Quotient.sound ⟨⟨permHom f.1, ⟨f.1, f.2, rfl⟩⟩, rfl⟩
    have hex_f : ∀ i : Fin k, ∃ f : F, permHom f.1 (repQ i) = i := fun i => by
      have hrel : (MulAction.orbitRel Q (Fin k)).r (repQ i) i :=
        Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel Q (Fin k)) i))
      rcases hrel with ⟨⟨q, ⟨f, hfF, rfl⟩⟩, hq⟩
      refine ⟨⟨f⁻¹, F.inv_mem hfF⟩, ?_⟩
      have hq' : permHom f i = repQ i := hq
      rw [map_inv, ← hq']
      exact (permHom f).symm_apply_apply i
    let fT : Fin k → F := fun i => (hex_f i).choose
    have hfT_perm : ∀ i : Fin k, permHom (fT i).1 (repQ i) = i := fun i => (hex_f i).choose_spec
    let α : Fin k → EucIsom d := fun i => blockAct hsplit (fT i).1 (repQ i)
    -- Every f ∈ F acts on block m as α(f m) * (α m)⁻¹!
    have hf_act : ∀ (f : F) (m : Fin k), blockAct hsplit f.1 m = α (permHom f.1 m) * (α m)⁻¹ := by
      intro f m
      let δ : F := (fT (permHom f.1 m))⁻¹ * f * fT m
      have hδfix : permHom δ.1 (repQ m) = repQ m := by
        simp only [δ, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, Equiv.Perm.mul_apply, hfT_perm m]
        rw [← hrepQ_same f m]
        have h1 := perm_inv_apply_self (permHom (fT (permHom f.1 m)).1) (repQ (permHom f.1 m))
        rwa [hfT_perm (permHom f.1 m)] at h1
      have hδ_ord : IsOfFinOrder δ.1 := by
        have : Finite F := hFfin.to_subtype
        rcases isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite δ) with ⟨r, hrpos, hr1⟩
        exact isOfFinOrder_iff_pow_eq_one.mpr ⟨r, hrpos, congrArg Subtype.val hr1⟩
      have hδ_act1 : blockAct hsplit δ.1 (repQ m) = 1 := by
        have hbm := blockAct_mem_pureBlock hsplit δ.1 (repQ m) hδfix
        rcases isOfFinOrder_iff_pow_eq_one.mp hδ_ord with ⟨r, hrpos, hr1⟩
        have hpow : (⟨blockAct hsplit δ.1 (repQ m), hbm⟩ : pureBlockSubgroup Γ (repQ m)) ^ r = 1 := by
          apply Subtype.ext
          have h1 : ∀ t : ℕ, blockAct hsplit (δ.1 ^ t) (repQ m) = (blockAct hsplit δ.1 (repQ m)) ^ t := fun t => by
            induction t with
            | zero => exact blockAct_one hsplit _
            | succ t iht =>
              rw [pow_succ, pow_succ, blockAct_mul, hδfix, iht]
          have h2 := h1 r
          rw [hr1, blockAct_one] at h2
          exact h2.symm
        exact congrArg Subtype.val (hTF (repQ m) ⟨_, hbm⟩ (isOfFinOrder_iff_pow_eq_one.mpr ⟨r, hrpos, hpow⟩))
      have hδ_comp : blockAct hsplit δ.1 (repQ m) = (α (permHom f.1 m))⁻¹ * blockAct hsplit f.1 m * α m := by
        dsimp only [δ]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [blockAct_mul, blockAct_mul, hfT_perm m]
        have hinv : blockAct hsplit (fT (permHom f.1 m)).1⁻¹ (permHom f.1 m) = (α (permHom f.1 m))⁻¹ := by
          have h1 := blockAct_inv hsplit (fT (permHom f.1 m)).1 (repQ (permHom f.1 m))
          rw [hfT_perm (permHom f.1 m)] at h1
          exact h1
        rw [hinv, mul_assoc]
      rw [hδ_act1] at hδ_comp
      have h2 := congrArg (fun z => α (permHom f.1 m) * z * (α m)⁻¹) hδ_comp.symm
      simpa [mul_assoc] using h2
    -- Discrepancy u_i := α i * ψ (repQ i) * (ψ i)⁻¹ ∈ B_i!
    let uVec : Fin k → EucIsom d := fun i => α i * ψ (repQ i) * (ψ i)⁻¹
    have huVec_mem : ∀ i : Fin k, uVec i ∈ pureBlockSubgroup Γ i := fun i => by
      let δ : Γ := (fT i).1 * (sec ⟨permHom (fT i).1, ⟨(fT i).1, rfl⟩⟩)⁻¹
      have hδfix : permHom δ i = i := by
        rw [map_mul, map_inv, Equiv.Perm.mul_apply, hsec_perm]
        exact (permHom (fT i).1).apply_symm_apply i
      have hδact : blockAct hsplit δ i = uVec i := by
        dsimp only [δ]
        rw [blockAct_mul, map_inv, hsec_perm]
        have h1 : (permHom (fT i).1)⁻¹ i = repQ i := by
          have h2 := perm_inv_apply_self (permHom (fT i).1) (repQ i)
          rwa [hfT_perm i] at h2
        rw [h1]
        have hinv : blockAct hsplit (sec ⟨permHom (fT i).1, ⟨(fT i).1, rfl⟩⟩)⁻¹ i =
            (ψ i * (ψ (repQ i))⁻¹)⁻¹ := by
          have h2 := blockAct_inv hsplit (sec ⟨permHom (fT i).1, ⟨(fT i).1, rfl⟩⟩) (repQ i)
          rw [hsec_perm, hfT_perm i, hsec_act] at h2
          simpa [hfT_perm i] using h2
        rw [hinv]
        change α i * (ψ i * (ψ (repQ i))⁻¹)⁻¹ = α i * ψ (repQ i) * (ψ i)⁻¹
        group
      rw [← hδact]
      exact blockAct_mem_pureBlock hsplit δ i hδfix
    let u : Γ := ⟨tupleIsom uVec, tupleIsom_mem uVec huVec_mem⟩
    have hu_perm : permHom u = 1 :=
      permHom_eq_one_of_block_preserved hd hsplit (fun i => ⟨uVec i, fun v => blockProj_tupleIsom uVec i v⟩)
    have hu_act : ∀ i : Fin k, blockAct hsplit u i = uVec i := fun i =>
      blockAct_unique hsplit u i (fun v => by rw [hu_perm, Equiv.Perm.one_apply]; exact blockProj_tupleIsom uVec i v)
    refine ⟨u, fun f hf => ?_⟩
    apply gamma_eq_of_perm_and_blockAct hsplit
    · rw [map_mul, map_mul, map_inv, hu_perm, hsec_perm]; simp
    · intro m
      rw [blockAct_mul, blockAct_mul, hu_perm, Equiv.Perm.one_apply]
      have huinv : blockAct hsplit u⁻¹ (permHom f m) = (uVec (permHom f m))⁻¹ := by
        have h1 := blockAct_inv hsplit u (permHom f m)
        rw [hu_perm, Equiv.Perm.one_apply, hu_act] at h1
        exact h1
      rw [huinv, hu_act m, hf_act ⟨f, hf⟩ m, hsec_act]
      dsimp only [uVec]
      rw [hrepQ_same ⟨f, hf⟩ m]
      group
  -- sec.range is maximal finite in Γ!
  have hsec_max : IsMaximalFinite Γ sec.range := by
    refine ⟨Set.finite_range sec, fun H hHfin hle => ?_⟩
    apply le_antisymm _ hle
    intro x hxH
    -- Check x * (sec ⟨permHom x, ...⟩)⁻¹ ∈ H ∩ permHom.ker = ⊥!
    have hsec_in : sec ⟨permHom x, ⟨x, rfl⟩⟩ ∈ H := hle ⟨⟨permHom x, ⟨x, rfl⟩⟩, rfl⟩
    have hdiff_H : x * (sec ⟨permHom x, ⟨x, rfl⟩⟩)⁻¹ ∈ H := H.mul_mem hxH (H.inv_mem hsec_in)
    have hdiff_ker : x * (sec ⟨permHom x, ⟨x, rfl⟩⟩)⁻¹ ∈ permHom.ker := by
      show permHom (x * (sec ⟨permHom x, ⟨x, rfl⟩⟩)⁻¹) = 1
      rw [map_mul, map_inv, hsec_perm, mul_inv_cancel]
    have hdiff_ord : IsOfFinOrder (x * (sec ⟨permHom x, ⟨x, rfl⟩⟩)⁻¹) := by
      have : Finite H := hHfin.to_subtype
      rcases isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨_, hdiff_H⟩ : H)) with ⟨r, hrpos, hr1⟩
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨r, hrpos, congrArg Subtype.val hr1⟩
    have hdiff1 := hker_TF _ hdiff_ord hdiff_ker
    have hx_eq : x = sec ⟨permHom x, ⟨x, rfl⟩⟩ := mul_inv_eq_one.mp hdiff1
    exact ⟨⟨permHom x, ⟨x, rfl⟩⟩, hx_eq.symm⟩
  -- Every maximal finite subgroup F is conjugate to sec.range!
  let c0 : MaxFiniteClasses Γ := Quotient.mk (conjSetoid Γ) ⟨sec.range, hsec_max⟩
  have hall_eq : ∀ c : MaxFiniteClasses Γ, c = c0 := by
    intro c
    induction c using Quotient.inductionOn' with
    | h Fp =>
      rcases hconj_into Fp.1 Fp.2.1 with ⟨u, hu⟩
      -- u⁻¹ * Fp * u ≤ sec.range is also maximal finite, hence equals sec.range!
      let F' : Subgroup Γ := Fp.1.map (MulAut.conj u⁻¹).toMonoidHom
      have hF'_le : F' ≤ sec.range := by
        rintro _ ⟨f, hf, rfl⟩
        exact ⟨⟨permHom f, ⟨f, rfl⟩⟩, (hu f hf).symm⟩
      have hF'_max : IsMaximalFinite Γ F' := by
        refine ⟨Fp.2.1.image _, fun H hH hle => ?_⟩
        let H0 : Subgroup Γ := H.map (MulAut.conj u).toMonoidHom
        have hle0 : Fp.1 ≤ H0 := fun f hf =>
          ⟨u⁻¹ * f * u, hle ⟨f, hf, by simp⟩, by simp [mul_assoc]⟩
        have hH0 := Fp.2.2 H0 (hH.image _) hle0
        apply le_antisymm _ hle
        intro x hx
        have hx0 : u * x * u⁻¹ ∈ Fp.1 := hH0 ▸ ⟨x, hx, by simp⟩
        exact ⟨u * x * u⁻¹, hx0, by simp [mul_assoc]⟩
      have hF'_eq : F' = sec.range := (hF'_max.2 sec.range hsec_max.1 hF'_le).symm
      apply Quotient.sound
      refine ⟨u⁻¹, fun x => ?_⟩
      change x ∈ sec.range ↔ (u⁻¹)⁻¹ * x * u⁻¹ ∈ Fp.1
      rw [← hF'_eq]
      change (∃ f ∈ Fp.1, (MulAut.conj u⁻¹) f = x) ↔ (u⁻¹)⁻¹ * x * u⁻¹ ∈ Fp.1
      simp only [MulAut.conj_apply, inv_inv]
      constructor
      · rintro ⟨f, hf, rfl⟩; simpa [mul_assoc] using hf
      · intro h; exact ⟨u * x * u⁻¹, h, by group⟩
  have hM1 : M Γ = 1 := by
    let _ : Unique (MaxFiniteClasses Γ) := ⟨⟨c0⟩, hall_eq⟩
    rw [M, Nat.card_unique]
  -- Compute fixDim sec.range = d * orbCount via linear equiv with (OrbitQuotient → Euc d)!
  have hlin_sec : ∀ (p : P) (m : Fin k) (v : Euc (d * k)),
      blockProj (p.1 m) (linearPart (sec p).1 v) =
        linearPart (ψ (p.1 m) * (ψ m)⁻¹) (blockProj m v) := fun p m v => by
    have h1 := isom_sub_eq_linearPart (sec p).1 v 0
    rw [sub_zero] at h1
    rw [← h1, blockProj_sub]
    have hp1 := blockProj_apply_eq hsplit (sec p) m v
    have hp0 := blockProj_apply_eq hsplit (sec p) m 0
    rw [hsec_perm p, hsec_act p m] at hp1 hp0
    rw [hp1, hp0, blockProj_zero]
    have h2 := isom_sub_eq_linearPart (ψ (p.1 m) * (ψ m)⁻¹) (blockProj m v) 0
    simpa using h2
  have hfixDim : fixDim sec.range = d * orbCount := by
    let Q := MulAction.orbitRel.Quotient P (Fin k)
    let eFix : fixDir sec.range ≃ₗ[ℝ] (Q → Euc d) :=
      { toFun := fun v q =>
          (linearPart (ψ (Quotient.out q)))⁻¹ (blockProj (Quotient.out q) v.1)
        invFun := fun f =>
          ⟨blockAssemble (fun m => linearPart (ψ m) (f (Quotient.mk (MulAction.orbitRel P (Fin k)) m))),
           by
            rintro _ ⟨p, rfl⟩
            apply blockProj_ext; intro i
            let m := p.1⁻¹ i
            have hm : p.1 m = i := p.1.apply_symm_apply i
            rw [← hm, hlin_sec p m, blockProj_blockAssemble, blockProj_blockAssemble,
              map_mul, map_inv]
            change linearPart (ψ (p.1 m)) ((linearPart (ψ m)).symm (linearPart (ψ m) (f _))) =
              linearPart (ψ (p.1 m)) (f _)
            rw [LinearIsometryEquiv.symm_apply_apply]
            congr 2
            exact Quotient.sound ⟨p⁻¹, by change p.1⁻¹ (p.1 m) = m; exact perm_inv_apply_self p.1 m⟩⟩
        map_add' := fun u v => by
          funext q; rw [Submodule.coe_add, blockProj_add, map_add]; rfl
        map_smul' := fun c v => by
          funext q; rw [Submodule.coe_smul, blockProj_smul, map_smul]; rfl
        left_inv := fun v => by
          apply Subtype.ext; apply blockProj_ext; intro m
          rw [blockProj_blockAssemble]
          let q := Quotient.mk (MulAction.orbitRel P (Fin k)) m
          have hrel : (MulAction.orbitRel P (Fin k)).r (Quotient.out q) m :=
            Quotient.exact (Quotient.out_eq q)
          rcases hrel with ⟨p, hp⟩
          have hpm : (p⁻¹).1 (Quotient.out q) = m := by
            have hp' : p.1 m = Quotient.out q := hp
            change p.1⁻¹ (Quotient.out q) = m
            rw [← hp']; exact p.1.symm_apply_apply m
          have hvfix := v.2 (sec p⁻¹) ⟨p⁻¹, rfl⟩
          have hproj := congrArg (blockProj ((p⁻¹).1 (Quotient.out q))) hvfix
          rw [hlin_sec p⁻¹ (Quotient.out q) v.1, map_mul, map_inv, hpm] at hproj
          exact hproj
        right_inv := fun f => by
          funext q
          dsimp only
          rw [blockProj_blockAssemble]
          change (linearPart (ψ (Quotient.out q))).symm (linearPart (ψ (Quotient.out q)) (f _)) = f q
          rw [LinearIsometryEquiv.symm_apply_apply, Quotient.out_eq] }
    rw [fixDim, eFix.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      finrank_euclideanSpace_fin, smul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]
  have hW : W Γ = 2 ^ (d * orbCount) := by
    let _ : Unique (MaxFiniteClasses Γ) := ⟨⟨c0⟩, hall_eq⟩
    rw [W, finsum_eq_sum_of_fintype, Fintype.sum_unique]
    change 2 ^ fixDim sec.range = 2 ^ (d * orbCount)
    rw [hfixDim]
  exact ⟨hFinM, hM1, hW⟩

/-! ### 5. Part (3): Torsion in Some Block (`W(Γ) ≤ ∏ W(B_j) ≤ 2^{dk}`) -/

private theorem split_part3_torsion {d k : ℕ} (hd : 1 ≤ d) (hk2 : 2 ≤ k)
    (Γ : Subgroup (EucIsom (d * k))) (hΓ : IsCocompactCryst Γ)
    (permHom : Γ →* Equiv.Perm (Fin k)) (hsplit : IsBlockSplitGroup Γ permHom)
    (hB_cryst : ∀ j : Fin k, IsCocompactCryst (pureBlockSubgroup Γ j))
    (htor : ∃ j : Fin k, ¬ IsTorsionFree (pureBlockSubgroup Γ j))
    (hIHW : IHW (d * k)) :
    Finite (MaxFiniteClasses Γ) ∧
    W Γ ≤ ∏ j : Fin k, W (pureBlockSubgroup Γ j) ∧
    ∏ j : Fin k, W (pureBlockSubgroup Γ j) ≤ 2 ^ (d * k) := by
  classical
  have hFinM : Finite (MaxFiniteClasses Γ) := finite_maxFiniteClasses_of_cocompact hΓ
  have hFinB : ∀ j : Fin k, Finite (MaxFiniteClasses (pureBlockSubgroup Γ j)) :=
    fun j => finite_maxFiniteClasses_of_cocompact (hB_cryst j)
  let _ : Fintype (MaxFiniteClasses Γ) := Fintype.ofFinite _
  let _ : ∀ j : Fin k, Fintype (MaxFiniteClasses (pureBlockSubgroup Γ j)) :=
    fun j => @Fintype.ofFinite _ (hFinB j)
  -- Helper: assemble a tuple of subgroups S j ≤ B_j into H_B(S) ≤ permHom.ker ≤ Γ
  let prodSub (S : ∀ j : Fin k, Subgroup (pureBlockSubgroup Γ j)) : Subgroup Γ :=
    { carrier := {γ : Γ | ∃ h1 : permHom γ = 1, ∀ j : Fin k,
        (⟨blockAct hsplit γ j, blockAct_mem_pureBlock hsplit γ j (by rw [h1]; rfl)⟩ :
          pureBlockSubgroup Γ j) ∈ S j}
      one_mem' := ⟨map_one permHom, fun j => by
        have : (⟨blockAct hsplit 1 j, blockAct_mem_pureBlock hsplit 1 j (by rw [map_one]; rfl)⟩ :
            pureBlockSubgroup Γ j) = 1 := Subtype.ext (blockAct_one hsplit j)
        rw [this]; exact (S j).one_mem⟩
      mul_mem' := fun {a b} ha hb => ⟨by rw [map_mul, ha.1, hb.1, mul_one], fun j => by
        have heq : (⟨blockAct hsplit (a * b) j,
            blockAct_mem_pureBlock hsplit (a * b) j (by rw [map_mul, ha.1, hb.1, mul_one]; rfl)⟩ :
            pureBlockSubgroup Γ j) =
            ⟨blockAct hsplit a j, blockAct_mem_pureBlock hsplit a j (by rw [ha.1]; rfl)⟩ *
            ⟨blockAct hsplit b j, blockAct_mem_pureBlock hsplit b j (by rw [hb.1]; rfl)⟩ := by
          apply Subtype.ext; change blockAct hsplit (a * b) j = blockAct hsplit a j * blockAct hsplit b j
          rw [blockAct_mul, hb.1, Equiv.Perm.one_apply]
        rw [heq]; exact (S j).mul_mem (ha.2 j) (hb.2 j)⟩
      inv_mem' := fun {a} ha => ⟨by rw [map_inv, ha.1, inv_one], fun j => by
        have heq : (⟨blockAct hsplit a⁻¹ j,
            blockAct_mem_pureBlock hsplit a⁻¹ j (by rw [map_inv, ha.1, inv_one]; rfl)⟩ :
            pureBlockSubgroup Γ j) =
            (⟨blockAct hsplit a j, blockAct_mem_pureBlock hsplit a j (by rw [ha.1]; rfl)⟩)⁻¹ := by
          apply Subtype.ext
          have h1 := blockAct_inv hsplit a j
          rwa [ha.1, Equiv.Perm.one_apply] at h1
        rw [heq]; exact (S j).inv_mem (ha.2 j)⟩ }
  -- For any tuple of finite subgroups S j ≤ B_j, prodSub S is finite and fixDim (prodSub S) = ∑ j, fixDim (S j)!
  have hprod_props : ∀ (S : ∀ j : Fin k, Subgroup (pureBlockSubgroup Γ j)),
      (∀ j, (S j : Set (pureBlockSubgroup Γ j)).Finite) →
      (prodSub S : Set Γ).Finite ∧ fixDim (prodSub S) = ∑ j : Fin k, fixDim (S j) := by
    intro S hSfin
    refine ⟨?_, ?_⟩
    · have : ∀ j, Finite (S j) := fun j => (hSfin j).to_subtype
      let toTuple : prodSub S → (∀ j : Fin k, S j) := fun γ j =>
        ⟨⟨blockAct hsplit γ.1 j, blockAct_mem_pureBlock hsplit γ.1 j (by rw [γ.2.1]; rfl)⟩, γ.2.2 j⟩
      have hinj : Function.Injective toTuple := fun γ₁ γ₂ h => by
        apply Subtype.ext
        apply gamma_eq_of_perm_and_blockAct hsplit (γ₁.2.1.trans γ₂.2.1.symm)
        intro j
        exact congrArg (fun f => (f j).1.1) h
      have : Finite (prodSub S) := Finite.of_injective toTuple hinj
      exact Set.toFinite _
    · -- Linear equiv fixDir (prodSub S) ≃ₗ[ℝ] (∀ j, fixDir (S j))
      have hlin_block : ∀ (j : Fin k) (b : EucIsom d) (v : Euc (d * k)),
          blockProj j (linearPart (pureBlockIsom j b) v) = linearPart b (blockProj j v) := fun j b v => by
        have h1 := isom_sub_eq_linearPart (pureBlockIsom j b) v 0
        rw [sub_zero] at h1
        rw [← h1, blockProj_sub, blockProj_pureBlockIsom_self, blockProj_pureBlockIsom_self, blockProj_zero]
        have h2 := isom_sub_eq_linearPart b (blockProj j v) 0
        simpa using h2
      have hlin_ker : ∀ (γ : Γ) (hker : permHom γ = 1) (j : Fin k) (v : Euc (d * k)),
          blockProj j (linearPart γ.1 v) = linearPart (blockAct hsplit γ j) (blockProj j v) := fun γ hker j v => by
        have h1 := isom_sub_eq_linearPart γ.1 v 0
        rw [sub_zero] at h1
        rw [← h1, blockProj_sub]
        have hp1 := blockProj_apply_eq hsplit γ j v
        have hp0 := blockProj_apply_eq hsplit γ j 0
        rw [hker, Equiv.Perm.one_apply] at hp1 hp0
        rw [hp1, hp0, blockProj_zero]
        have h2 := isom_sub_eq_linearPart (blockAct hsplit γ j) (blockProj j v) 0
        simpa using h2
      let eDir : fixDir (prodSub S) ≃ₗ[ℝ] (∀ j : Fin k, fixDir (S j)) :=
        { toFun := fun v j => ⟨blockProj j v.1, fun s hs => by
            let γs : Γ := ⟨pureBlockIsom j s.1, s.2⟩
            have hγs_mem : γs ∈ prodSub S := by
              have hp1 : permHom γs = 1 :=
                permHom_eq_one_of_block_preserved hd hsplit (fun i =>
                  if hij : i = j then ⟨s.1, fun w => by subst hij; exact blockProj_pureBlockIsom_self i s.1 w⟩
                  else ⟨1, fun w => blockProj_pureBlockIsom_ne hij s.1 w⟩)
              refine ⟨hp1, fun i => ?_⟩
              by_cases hij : i = j
              · subst hij
                have hact : blockAct hsplit γs i = s.1 := blockAct_unique hsplit γs i (fun w => by
                  rw [hp1, Equiv.Perm.one_apply]; exact blockProj_pureBlockIsom_self i s.1 w)
                have heq : (⟨blockAct hsplit γs i, blockAct_mem_pureBlock hsplit γs i (by rw [hp1]; rfl)⟩ : pureBlockSubgroup Γ i) = s := Subtype.ext hact
                rwa [heq]
              · have hact : blockAct hsplit γs i = 1 := blockAct_unique hsplit γs i (fun w => by
                  rw [hp1, Equiv.Perm.one_apply]; exact blockProj_pureBlockIsom_ne hij s.1 w)
                have heq : (⟨blockAct hsplit γs i, blockAct_mem_pureBlock hsplit γs i (by rw [hp1]; rfl)⟩ : pureBlockSubgroup Γ i) = 1 := Subtype.ext hact
                rw [heq]; exact (S i).one_mem
            have hfix := v.2 γs hγs_mem
            have hproj := congrArg (blockProj j) hfix
            rwa [hlin_block j s.1 v.1] at hproj⟩
          invFun := fun f => ⟨blockAssemble (fun j => (f j).1), fun γ hγ => by
            apply blockProj_ext; intro j
            rw [hlin_ker γ hγ.1 j, blockProj_blockAssemble]
            exact (f j).2 ⟨blockAct hsplit γ j, blockAct_mem_pureBlock hsplit γ j (by rw [hγ.1]; rfl)⟩ (hγ.2 j)⟩
          map_add' := fun u v => by funext j; apply Subtype.ext; exact blockProj_add j u.1 v.1
          map_smul' := fun c v => by funext j; apply Subtype.ext; exact blockProj_smul j c v.1
          left_inv := fun v => Subtype.ext (blockAssemble_blockProj v.1)
          right_inv := fun f => by funext j; apply Subtype.ext; dsimp only; exact blockProj_blockAssemble (fun i => (f i).1) j }
      rw [fixDim, eDir.finrank_eq, Module.finrank_pi_fintype]; rfl
  -- For any tuple c : ∀ j, MaxFiniteClasses (B_j), let H_B(c) := prodSub (fun j => (Quotient.out (c j)).1).
  -- Show fixDim H_B(c) < d * k!
  have hdim_lt : ∀ c : (∀ j : Fin k, MaxFiniteClasses (pureBlockSubgroup Γ j)),
      ∑ j : Fin k, classDim (c j) < d * k := by
    intro c
    rcases htor with ⟨j₀, hj₀⟩
    have hle_all : ∀ j : Fin k, classDim (c j) ≤ d := fun j => by
      have h1 : fixDim (Quotient.out (c j)).1 ≤ Module.finrank ℝ (Euc d) := Submodule.finrank_le _
      rw [finrank_euclideanSpace_fin] at h1
      have hc : classDim (c j) = fixDim (Quotient.out (c j)).1 := by
        conv_lhs => rw [← Quotient.out_eq (c j)]
        rfl
      rwa [hc]
    have hlt_j0 : classDim (c j₀) < d := by
      set S₀ := (Quotient.out (c j₀)).1
      set hS₀ := (Quotient.out (c j₀)).2
      have hc0 : classDim (c j₀) = fixDim S₀ := by
        conv_lhs => rw [← Quotient.out_eq (c j₀)]
        rfl
      rw [hc0]
      -- S₀ cannot be ⊥ since B_{j₀} has a nontrivial finite-order element!
      have hS₀_ne_bot : ∃ s ∈ S₀, s ≠ 1 := by
        by_contra hall
        push Not at hall
        have hbot : S₀ = ⊥ := by
          rw [eq_bot_iff]; intro s hs; exact hall s hs
        unfold IsTorsionFree at hj₀
        push Not at hj₀
        rcases hj₀ with ⟨γ₀, hord₀, hne1⟩
        let K : Subgroup (pureBlockSubgroup Γ j₀) := Subgroup.closure ({γ₀} : Set _)
        rcases isOfFinOrder_iff_pow_eq_one.mp hord₀ with ⟨m, hmpos, hm1⟩
        have hK_fin : (K : Set (pureBlockSubgroup Γ j₀)).Finite := by
          have hfin : (Set.range (fun r : Fin m => γ₀ ^ r.1)).Finite := Set.finite_range _
          refine hfin.subset ?_
          intro x hx
          refine Subgroup.closure_induction (p := fun z _ => z ∈ Set.range (fun r : Fin m => γ₀ ^ r.1))
            (fun z hz => by
              rw [Set.mem_singleton_iff.mp hz]
              by_cases hm1' : m = 1
              · subst hm1'; exact ⟨⟨0, by omega⟩, by simpa using hm1.symm⟩
              · exact ⟨⟨1, by omega⟩, by simp⟩)
            ⟨⟨0, hmpos⟩, by simp⟩
            (fun a b _ _ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ => by
              refine ⟨⟨(r₁.1 + r₂.1) % m, Nat.mod_lt _ hmpos⟩, ?_⟩
              rw [← hr₁, ← hr₂, ← pow_add]
              conv_rhs => rw [← Nat.div_add_mod (r₁.1 + r₂.1) m]
              rw [pow_add, pow_mul, hm1, one_pow, one_mul])
            (fun a _ ⟨r, hr⟩ => by
              rw [← hr]
              by_cases hr0 : r.1 = 0
              · exact ⟨⟨0, hmpos⟩, by simp [hr0]⟩
              · refine ⟨⟨m - r.1, by have := r.2; omega⟩, ?_⟩
                have hadd : γ₀ ^ (m - r.1) * γ₀ ^ r.1 = 1 := by
                  rw [← pow_add, Nat.sub_add_cancel (le_of_lt r.2), hm1]
                exact eq_inv_of_mul_eq_one_left hadd)
            hx
        have hK_eq : K = S₀ := hS₀.2 K hK_fin (by change S₀ ≤ K; rw [hbot]; exact bot_le)
        have hmem : γ₀ ∈ S₀ := hK_eq ▸ Subgroup.subset_closure rfl
        exact hne1 (hall γ₀ hmem)
      rcases hS₀_ne_bot with ⟨s, hsS, hsne1⟩
      have hlin_ne : linearPart s.1 ≠ 1 := fun h1 =>
        hsne1 (linearPart_injective_on_finite hS₀.1 s hsS 1 S₀.one_mem (by rw [h1]; simp))
      have hne_top : fixDir S₀ ≠ ⊤ := by
        intro htop
        apply hlin_ne
        apply LinearIsometryEquiv.ext; intro v
        have hv : v ∈ fixDir S₀ := htop ▸ Submodule.mem_top
        exact hv s hsS
      have hlt := Submodule.finrank_lt hne_top
      rwa [finrank_euclideanSpace_fin] at hlt
    calc ∑ j : Fin k, classDim (c j)
        < ∑ _j : Fin k, d :=
          Finset.sum_lt_sum (fun j _ => hle_all j) ⟨j₀, Finset.mem_univ j₀, hlt_j0⟩
      _ = d * k := by simp [mul_comm]
  -- Helper: for any maximal finite F ≤ Γ, the block-j stabilizer restriction S_j is maximal finite in B_j
  -- and F ⊓ permHom.ker = prodSub S!
  have hF_decomp : ∀ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F),
      ∃ (S : ∀ j : Fin k, Subgroup (pureBlockSubgroup Γ j))
        (_ : ∀ j : Fin k, IsMaximalFinite (pureBlockSubgroup Γ j) (S j)),
        prodSub S ≤ F ∧ ∀ f ∈ F, ∀ h ∈ prodSub S, f * h * f⁻¹ ∈ prodSub S := by
    intro F hF
    let S : ∀ j : Fin k, Subgroup (pureBlockSubgroup Γ j) := fun j =>
      { carrier := {b | ∃ f ∈ F, permHom f j = j ∧ blockAct hsplit f j = b.1}
        one_mem' := ⟨1, F.one_mem, by simp, blockAct_one hsplit j⟩
        mul_mem' := fun {a b} ⟨fa, hfa, hpa, hea⟩ ⟨fb, hfb, hpb, heb⟩ =>
          ⟨fa * fb, F.mul_mem hfa hfb, by rw [map_mul, Equiv.Perm.mul_apply, hpb, hpa],
           by rw [blockAct_mul, hpb, hea, heb]; rfl⟩
        inv_mem' := fun {a} ⟨fa, hfa, hpa, hea⟩ =>
          ⟨fa⁻¹, F.inv_mem hfa, by rw [map_inv]; exact Equiv.Perm.inv_eq_iff_eq.mpr hpa.symm,
           by have h1 := blockAct_inv hsplit fa j; rw [hpa, hea] at h1; exact h1⟩ }
    have hS_fin : ∀ j : Fin k, (S j : Set (pureBlockSubgroup Γ j)).Finite := fun j => by
      have : Finite F := hF.1.to_subtype
      let toB : F → Option (pureBlockSubgroup Γ j) := fun f =>
        if h : permHom f.1 j = j then some ⟨blockAct hsplit f.1 j, blockAct_mem_pureBlock hsplit f.1 j h⟩ else none
      refine Set.Finite.of_finite_image (f := some) ((Set.finite_range toB).subset ?_)
        (fun _ _ _ _ h => Option.some.inj h)
      rintro _ ⟨b, ⟨f, hfF, hpf, hbf⟩, rfl⟩
      refine ⟨⟨f, hfF⟩, ?_⟩
      simp only [toB, hpf, ↓reduceDIte]
      congr 1; exact Subtype.ext hbf
    -- Every b ∈ S j gives pureBlockIsom j b ∈ F!
    have hS_pure_mem : ∀ (j : Fin k) (b : pureBlockSubgroup Γ j),
        b ∈ S j → (⟨pureBlockIsom j b.1, b.2⟩ : Γ) ∈ F := by
      intro j b ⟨f, hfF, hpf, hbf⟩
      rcases exists_mem_fixSet_of_finite hF.1 with ⟨x₀, hx₀⟩
      have hFeq : F = pointStab Γ x₀ := isMaximalFinite_eq_pointStab hΓ.1 hF hx₀
      rw [hFeq]
      change pureBlockIsom j b.1 x₀ = x₀
      apply blockProj_ext; intro i
      by_cases hij : i = j
      · subst hij
        rw [blockProj_pureBlockIsom_self, ← hbf, ← blockProj_apply_eq hsplit f i x₀, hpf, hx₀ f hfF]
      · exact blockProj_pureBlockIsom_ne hij b.1 x₀
    have hprod_le_F : prodSub S ≤ F := by
      intro γ hγ
      have hγ_eq : γ = ⟨tupleIsom (fun j => blockAct hsplit γ j),
          tupleIsom_mem _ (fun j => blockAct_mem_pureBlock hsplit γ j (by rw [hγ.1]; rfl))⟩ := by
        apply gamma_eq_of_perm_and_blockAct hsplit
        · exact hγ.1.trans (permHom_eq_one_of_block_preserved hd hsplit
            (fun i => ⟨blockAct hsplit γ i, fun v => blockProj_tupleIsom _ i v⟩)).symm
        · intro j
          symm
          apply blockAct_unique hsplit
          intro v
          have hp1 : permHom ⟨tupleIsom (fun i => blockAct hsplit γ i),
              tupleIsom_mem _ (fun i => blockAct_mem_pureBlock hsplit γ i (by rw [hγ.1]; rfl))⟩ = 1 :=
            permHom_eq_one_of_block_preserved hd hsplit
              (fun i => ⟨blockAct hsplit γ i, fun v => blockProj_tupleIsom _ i v⟩)
          rw [hp1, Equiv.Perm.one_apply]
          exact blockProj_tupleIsom _ j v
      have hlist_mem : ((List.finRange k).map (fun j =>
          (⟨pureBlockIsom j (blockAct hsplit γ j),
            blockAct_mem_pureBlock hsplit γ j (by rw [hγ.1]; rfl)⟩ : Γ))).prod ∈ F := by
        apply F.list_prod_mem
        intro x hx
        rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
        exact hS_pure_mem j _ (hγ.2 j)
      have hlist_eq : ((List.finRange k).map (fun j =>
          (⟨pureBlockIsom j (blockAct hsplit γ j),
            blockAct_mem_pureBlock hsplit γ j (by rw [hγ.1]; rfl)⟩ : Γ))).prod = γ := by
        apply Subtype.ext
        have hcoe : ∀ (l : List Γ), (l.prod : EucIsom (d * k)) = (l.map Subtype.val).prod := fun l => by
          induction l with
          | nil => rfl
          | cons a t ih => simp
        rw [hcoe, List.map_map]
        have hfun : (Subtype.val ∘ fun j : Fin k => (⟨pureBlockIsom j (blockAct hsplit γ j), blockAct_mem_pureBlock hsplit γ j (by rw [hγ.1]; rfl)⟩ : Γ)) = fun j => pureBlockIsom j (blockAct hsplit γ j) := rfl
        rw [hfun, ← tupleIsom_eq_listProd]
        exact (congrArg Subtype.val hγ_eq).symm
      rwa [← hlist_eq]
    have hprod_eq_inf : ∀ γ : Γ, γ ∈ prodSub S ↔ γ ∈ F ∧ permHom γ = 1 := fun γ =>
      ⟨fun h => ⟨hprod_le_F h, h.1⟩, fun ⟨hFγ, hker⟩ => ⟨hker, fun j => ⟨γ, hFγ, by rw [hker]; rfl, rfl⟩⟩⟩
    have hprod_norm : ∀ f ∈ F, ∀ h ∈ prodSub S, f * h * f⁻¹ ∈ prodSub S := by
      intro f hf h hh
      rw [hprod_eq_inf] at hh ⊢
      exact ⟨F.mul_mem (F.mul_mem hf hh.1) (F.inv_mem hf), by rw [map_mul, map_mul, map_inv, hh.2]; simp⟩
    -- Each S j is MAXIMAL finite in B_j via orbit propagation of fixed point!
    have hS_max : ∀ j : Fin k, IsMaximalFinite (pureBlockSubgroup Γ j) (S j) := fun j => by
      refine ⟨hS_fin j, fun K hKfin hle => ?_⟩
      apply le_antisymm _ hle
      rcases exists_mem_fixSet_of_finite hKfin with ⟨yj, hyj⟩
      rcases exists_mem_fixSet_of_finite hF.1 with ⟨x₀, hx₀⟩
      -- Orbit-propagated tuple y : Euc (d * k)
      let yVec : Fin k → Euc d := fun i =>
        if h : ∃ f ∈ F, permHom f j = i then
          blockAct hsplit h.choose j yj
        else blockProj i x₀
      have hyVec_orb : ∀ (f : Γ) (hf : f ∈ F), yVec (permHom f j) = blockAct hsplit f j yj := by
        intro f hf
        have hex : ∃ g ∈ F, permHom g j = permHom f j := ⟨f, hf, rfl⟩
        dsimp only [yVec]
        simp only [hex, ↓reduceDIte]
        set g := hex.choose
        have hgF : g ∈ F := hex.choose_spec.1
        have hpg : permHom g j = permHom f j := hex.choose_spec.2
        have hfix : permHom (g⁻¹ * f) j = j := by
          rw [map_mul, map_inv, Equiv.Perm.mul_apply, ← hpg, perm_inv_apply_self]
        have hmemS : (⟨blockAct hsplit (g⁻¹ * f) j, blockAct_mem_pureBlock hsplit _ j hfix⟩ :
            pureBlockSubgroup Γ j) ∈ S j := ⟨g⁻¹ * f, F.mul_mem (F.inv_mem hgF) hf, hfix, rfl⟩
        have hfix_yj : blockAct hsplit (g⁻¹ * f) j yj = yj := hyj _ (hle hmemS)
        rw [blockAct_mul] at hfix_yj
        have hinv : blockAct hsplit g⁻¹ (permHom f j) = (blockAct hsplit g j)⁻¹ := by
          rw [← hpg]; exact blockAct_inv hsplit g j
        rw [hinv] at hfix_yj
        have h1 := congrArg (blockAct hsplit g j) hfix_yj
        simpa [IsometryEquiv.mul_apply] using h1.symm
      let y : Euc (d * k) := blockAssemble yVec
      have hy_fixF : y ∈ fixSet F := by
        intro f hf
        apply blockProj_ext; intro i
        let m := (permHom f)⁻¹ i
        have hm : permHom f m = i := (permHom f).apply_symm_apply i
        rw [← hm, blockProj_apply_eq hsplit f m y, blockProj_blockAssemble, blockProj_blockAssemble]
        by_cases horb : ∃ g ∈ F, permHom g j = m
        · rcases horb with ⟨g, hgF, hgm⟩
          rw [← hgm, hyVec_orb g hgF]
          have hfg : permHom (f * g) j = permHom f (permHom g j) := by rw [map_mul]; rfl
          rw [← hfg, hyVec_orb (f * g) (F.mul_mem hf hgF), blockAct_mul, hgm]; rfl
        · have hnoti : ¬ ∃ g ∈ F, permHom g j = permHom f m := by
            rintro ⟨g, hgF, hgi⟩
            apply horb
            exact ⟨f⁻¹ * g, F.mul_mem (F.inv_mem hf) hgF, by
              rw [map_mul, map_inv, Equiv.Perm.mul_apply, hgi, perm_inv_apply_self]⟩
          dsimp only [yVec]
          simp only [horb, hnoti, ↓reduceDIte]; rw [ ← blockProj_apply_eq hsplit f m x₀, hx₀ f hf]
      have hFeq : F = pointStab Γ y := isMaximalFinite_eq_pointStab hΓ.1 hF hy_fixF
      intro b hbK
      have hb_fixy : pureBlockIsom j b.1 y = y := by
        apply blockProj_ext; intro i
        by_cases hij : i = j
        · subst hij
          rw [blockProj_pureBlockIsom_self, blockProj_blockAssemble]
          have hyj_eq : yVec i = yj := by
            have h1 := hyVec_orb 1 F.one_mem
            rw [map_one, Equiv.Perm.one_apply, blockAct_one] at h1
            exact h1
          rw [hyj_eq]; exact hyj b hbK
        · exact blockProj_pureBlockIsom_ne hij b.1 y
      have hb_inF : (⟨pureBlockIsom j b.1, b.2⟩ : Γ) ∈ F := by rw [hFeq]; exact hb_fixy
      have hp1 : permHom ⟨pureBlockIsom j b.1, b.2⟩ = 1 :=
        permHom_eq_one_of_block_preserved hd hsplit (fun i =>
          if hij : i = j then ⟨b.1, fun w => by subst hij; exact blockProj_pureBlockIsom_self i b.1 w⟩
          else ⟨1, fun w => blockProj_pureBlockIsom_ne hij b.1 w⟩)
      refine ⟨⟨pureBlockIsom j b.1, b.2⟩, hb_inF, by rw [hp1]; rfl, ?_⟩
      exact blockAct_unique hsplit ⟨pureBlockIsom j b.1, b.2⟩ j (fun w => by
        rw [hp1, Equiv.Perm.one_apply]; exact blockProj_pureBlockIsom_self j b.1 w)
    exact ⟨S, hS_max, hprod_le_F, hprod_norm⟩
  -- Define buckets indexed by tuples c : ∀ j, MaxFiniteClasses (B_j)
  let T := ∀ j : Fin k, MaxFiniteClasses (pureBlockSubgroup Γ j)
  let bucket (c : T) : Finset (MaxFiniteClasses Γ) :=
    let Hc := prodSub (fun j => (Quotient.out (c j)).1)
    Finset.univ.filter (fun m => ∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F),
      Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = m ∧ Hc ≤ F ∧ ∀ f ∈ F, ∀ h ∈ Hc, f * h * f⁻¹ ∈ Hc)
  have hbucket_le : ∀ c : T, ∑ m ∈ bucket c, (2 : ℕ) ^ classDim m ≤ ∏ j : Fin k, (2 : ℕ) ^ classDim (c j) := by
    intro c
    let Hc := prodSub (fun j => (Quotient.out (c j)).1)
    have hHc := hprod_props (fun j => (Quotient.out (c j)).1) (fun j => (Quotient.out (c j)).2.1)
    have hdim_eq : fixDim Hc = ∑ j : Fin k, classDim (c j) := by
      rw [hHc.2]
      apply Finset.sum_congr rfl; intro j _
      conv_rhs => rw [← Quotient.out_eq (c j)]
      rfl
    have hbd := normalizer_weight_bound_of_IHW hΓ hIHW Hc hHc.1 (hdim_eq ▸ hdim_lt c)
    rw [hdim_eq, ← Finset.prod_pow_eq_pow_sum] at hbd
    let Sset : Set (MaxFiniteClasses Γ) :=
      {m | ∃ (F : Subgroup Γ) (hF : IsMaximalFinite Γ F),
        Quotient.mk (conjSetoid Γ) ⟨F, hF⟩ = m ∧ Hc ≤ F ∧ ∀ f ∈ F, ∀ h ∈ Hc, f * h * f⁻¹ ∈ Hc}
    have hsum_eq : ∑ m ∈ bucket c, (2 : ℕ) ^ classDim m = ∑ᶠ m : Sset, (2 : ℕ) ^ classDim m.1 := by
      let _ : Fintype Sset := Fintype.ofFinite _
      rw [finsum_eq_sum_of_fintype]
      have hcoe : (bucket c : Set (MaxFiniteClasses Γ)) = Sset := by
        ext m; dsimp only [bucket, Sset, Hc]; simp
      rw [← Finset.sum_coe_sort (bucket c)]
      let e : ↥(bucket c) ≃ ↥Sset :=
        { toFun := fun m => ⟨m.1, (Set.ext_iff.mp hcoe m.1).mp (Finset.mem_coe.mpr m.2)⟩
          invFun := fun m => ⟨m.1, Finset.mem_coe.mp ((Set.ext_iff.mp hcoe m.1).mpr m.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum_eq]; exact hbd
  -- Coverage: every m : MaxFiniteClasses Γ belongs to bucket c for some c : T!
  have hcov : ∀ m : MaxFiniteClasses Γ, ∃ c : T, m ∈ bucket c := by
    intro m
    induction m using Quotient.inductionOn' with
    | h Fp =>
      rcases hF_decomp Fp.1 Fp.2 with ⟨S, hSmax, hprod_le, hprod_norm⟩
      let c : T := fun j => Quotient.mk (conjSetoid (pureBlockSubgroup Γ j)) ⟨S j, hSmax j⟩
      have hconj_j : ∀ j : Fin k, ∃ γj : pureBlockSubgroup Γ j,
          ∀ x : pureBlockSubgroup Γ j, x ∈ (Quotient.out (c j)).1 ↔ γj⁻¹ * x * γj ∈ S j := fun j =>
        Quotient.exact (Quotient.out_eq (c j)).symm
      choose γj hγj using hconj_j
      let u : Γ := ⟨tupleIsom (fun j => (γj j).1), tupleIsom_mem _ (fun j => (γj j).2)⟩
      have hu_perm : permHom u = 1 :=
        permHom_eq_one_of_block_preserved hd hsplit (fun i => ⟨(γj i).1, fun v => blockProj_tupleIsom _ i v⟩)
      have hu_act : ∀ j : Fin k, blockAct hsplit u j = (γj j).1 := fun j =>
        blockAct_unique hsplit u j (fun v => by rw [hu_perm, Equiv.Perm.one_apply]; exact blockProj_tupleIsom _ j v)
      let F' : Subgroup Γ := Fp.1.map (MulAut.conj u).toMonoidHom
      have hF'conj : IsConjSubgroup Fp.1 F' := ⟨u, fun x => by
        simp only [F', Subgroup.mem_map, MulAut.conj_apply, MulEquiv.coe_toMonoidHom]
        constructor
        · rintro ⟨y, hy, rfl⟩; simpa [mul_assoc] using hy
        · intro hx; exact ⟨u⁻¹ * x * u, hx, by group⟩⟩
      have hF'max : IsMaximalFinite Γ F' := by
        refine ⟨Fp.2.1.image _, fun H hH hle => ?_⟩
        let H0 : Subgroup Γ := H.map (MulAut.conj u⁻¹).toMonoidHom
        have hle0 : Fp.1 ≤ H0 := fun x hx =>
          ⟨u * x * u⁻¹, hle ⟨x, hx, rfl⟩, by simp [mul_assoc]⟩
        have hH0 := Fp.2.2 H0 (hH.image _) hle0
        apply le_antisymm _ hle
        intro x hx
        have hx0 : u⁻¹ * x * u ∈ Fp.1 := hH0 ▸ ⟨x, hx, by simp⟩
        exact ⟨u⁻¹ * x * u, hx0, by simp [mul_assoc]⟩
      -- Show u * prodSub S * u⁻¹ = prodSub (fun j => (Quotient.out (c j)).1)!
      let Hc := prodSub (fun j => (Quotient.out (c j)).1)
      have hHc_iff : ∀ x : Γ, x ∈ Hc ↔ u⁻¹ * x * u ∈ prodSub S := fun x => by
        have hp_iff : permHom x = 1 ↔ permHom (u⁻¹ * x * u) = 1 := by
          rw [map_mul, map_mul, map_inv, hu_perm]; simp
        constructor
        · intro hx
          have hpx : permHom (u⁻¹ * x * u) = 1 := hp_iff.mp hx.1
          refine ⟨hpx, fun j => ?_⟩
          have hact : blockAct hsplit (u⁻¹ * x * u) j = (γj j).1⁻¹ * blockAct hsplit x j * (γj j).1 := by
            rw [blockAct_mul, blockAct_mul, hu_perm, Equiv.Perm.one_apply, hx.1, Equiv.Perm.one_apply]
            have huinv : blockAct hsplit u⁻¹ j = (γj j).1⁻¹ := by
              have h1 := blockAct_inv hsplit u j
              rw [hu_perm, Equiv.Perm.one_apply, hu_act] at h1; exact h1
            rw [huinv, hu_act j, mul_assoc]
          have hmem : (⟨blockAct hsplit (u⁻¹ * x * u) j,
              blockAct_mem_pureBlock hsplit (u⁻¹ * x * u) j (by rw [hpx]; rfl)⟩ : pureBlockSubgroup Γ j) =
              (γj j)⁻¹ * ⟨blockAct hsplit x j, blockAct_mem_pureBlock hsplit x j (by rw [hx.1]; rfl)⟩ * γj j :=
            Subtype.ext hact
          rw [hmem]
          exact (hγj j _).mp (hx.2 j)
        · intro hx
          have hpx : permHom x = 1 := hp_iff.mpr hx.1
          refine ⟨hpx, fun j => ?_⟩
          rw [hγj j]
          have hact : blockAct hsplit (u⁻¹ * x * u) j = (γj j).1⁻¹ * blockAct hsplit x j * (γj j).1 := by
            rw [blockAct_mul, blockAct_mul, hu_perm, Equiv.Perm.one_apply, hpx, Equiv.Perm.one_apply]
            have huinv : blockAct hsplit u⁻¹ j = (γj j).1⁻¹ := by
              have h1 := blockAct_inv hsplit u j
              rw [hu_perm, Equiv.Perm.one_apply, hu_act] at h1; exact h1
            rw [huinv, hu_act j, mul_assoc]
          have hmem : (γj j)⁻¹ * ⟨blockAct hsplit x j, blockAct_mem_pureBlock hsplit x j (by rw [hpx]; rfl)⟩ * γj j =
              ⟨blockAct hsplit (u⁻¹ * x * u) j,
                blockAct_mem_pureBlock hsplit (u⁻¹ * x * u) j (by rw [hx.1]; rfl)⟩ :=
            Subtype.ext hact.symm
          rw [hmem]; exact hx.2 j
      have hHc_le : Hc ≤ F' := fun x hx =>
        ⟨u⁻¹ * x * u, hprod_le ((hHc_iff x).mp hx), by simp [mul_assoc]⟩
      have hHc_norm : ∀ f ∈ F', ∀ h ∈ Hc, f * h * f⁻¹ ∈ Hc := by
        rintro _ ⟨f0, hf0, rfl⟩ h hh
        rw [hHc_iff]
        have hmul : u⁻¹ * ((MulAut.conj u f0) * h * (MulAut.conj u f0)⁻¹) * u =
            f0 * (u⁻¹ * h * u) * f0⁻¹ := by simp only [MulAut.conj_apply]; group
        change u⁻¹ * ((MulAut.conj u f0) * h * (MulAut.conj u f0)⁻¹) * u ∈ prodSub S
        rw [hmul]
        exact hprod_norm f0 hf0 _ ((hHc_iff h).mp hh)
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, F', hF'max,
        Quotient.sound (isConjSubgroup_symm hF'conj), hHc_le, hHc_norm⟩⟩
  -- Sum over all tuples c : T!
  have hW_le_prod : W Γ ≤ ∏ j : Fin k, W (pureBlockSubgroup Γ j) := by
    rw [W, finsum_eq_sum_of_fintype]
    have hterm : ∀ m : MaxFiniteClasses Γ,
        (2 : ℕ) ^ classDim m ≤ ∑ c : T, (if m ∈ bucket c then (2 : ℕ) ^ classDim m else 0) := by
      intro m
      rcases hcov m with ⟨c₀, hc₀⟩
      calc (2 : ℕ) ^ classDim m
          = (if m ∈ bucket c₀ then (2 : ℕ) ^ classDim m else 0) := by simp [hc₀]
        _ ≤ _ := Finset.single_le_sum (f := fun c : T => if m ∈ bucket c then (2 : ℕ) ^ classDim m else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ c₀)
    calc ∑ m : MaxFiniteClasses Γ, (2 : ℕ) ^ classDim m
        ≤ ∑ m : MaxFiniteClasses Γ, ∑ c : T, (if m ∈ bucket c then (2 : ℕ) ^ classDim m else 0) :=
          Finset.sum_le_sum (fun m _ => hterm m)
      _ = ∑ c : T, ∑ m : MaxFiniteClasses Γ, (if m ∈ bucket c then (2 : ℕ) ^ classDim m else 0) :=
          Finset.sum_comm
      _ = ∑ c : T, ∑ m ∈ bucket c, (2 : ℕ) ^ classDim m := by
          apply Finset.sum_congr rfl; intro c _; rw [← Finset.sum_filter]; simp
      _ ≤ ∑ c : T, ∏ j : Fin k, (2 : ℕ) ^ classDim (c j) :=
          Finset.sum_le_sum (fun c _ => hbucket_le c)
      _ = ∏ j : Fin k, ∑ x : MaxFiniteClasses (pureBlockSubgroup Γ j), (2 : ℕ) ^ classDim x :=
          (Fintype.prod_sum (fun j x => (2 : ℕ) ^ classDim x)).symm
      _ = ∏ j : Fin k, W (pureBlockSubgroup Γ j) := by
          apply Finset.prod_congr rfl; intro j _; rw [W, finsum_eq_sum_of_fintype]
  have hprod_le_pow : ∏ j : Fin k, W (pureBlockSubgroup Γ j) ≤ 2 ^ (d * k) := by
    have hdlt : d < d * k := by nlinarith
    calc ∏ j : Fin k, W (pureBlockSubgroup Γ j)
        ≤ ∏ _j : Fin k, 2 ^ d :=
          Finset.prod_le_prod (fun j _ => (hIHW d hdlt (pureBlockSubgroup Γ j) (hB_cryst j)).2)
      _ = (2 ^ d) ^ k := by simp
      _ = 2 ^ (d * k) := (pow_mul 2 d k).symm
  exact ⟨hFinM, hW_le_prod, hprod_le_pow⟩

/-! ### 6. Main Theorem `thm_3_2_split_reduction_proved` (C28) -/

/-- **C28 (Theorem 3.2 — Block-Stabilizer Split Reduction):**
complete proof of parts (1), (2), and (3). -/
theorem thm_3_2_split_reduction_proved {d k : ℕ} (hd : 1 ≤ d) (_hk : 1 ≤ k)
    (Γ : Subgroup (EucIsom (d * k)))
    (hΓ : IsCocompactCryst Γ)
    (permHom : Γ →* Equiv.Perm (Fin k))
    (hsplit : IsBlockSplitGroup Γ permHom) :
    let P := permHom.range
    let orbCount := Nat.card (MulAction.orbitRel.Quotient P (Fin k))
    (∀ j : Fin k, IsCocompactCryst (pureBlockSubgroup Γ j)) ∧
    Nonempty (permHom.ker ≃* (∀ j : Fin k, pureBlockSubgroup Γ j)) ∧
    (∃ sec : P →* Γ, ∀ p : P, permHom (sec p) = p.1) ∧
    ((∀ j : Fin k, IsTorsionFree (pureBlockSubgroup Γ j)) →
      Finite (MaxFiniteClasses Γ) ∧
      M Γ = 1 ∧
      W Γ = 2 ^ (d * orbCount)) ∧
    (2 ≤ k → (∃ j : Fin k, ¬ IsTorsionFree (pureBlockSubgroup Γ j)) → IHW (d * k) →
      Finite (MaxFiniteClasses Γ) ∧
      W Γ ≤ ∏ j : Fin k, W (pureBlockSubgroup Γ j) ∧
      ∏ j : Fin k, W (pureBlockSubgroup Γ j) ≤ 2 ^ (d * k)) := by
  rcases split_part1_cocompact_and_ker hd Γ hΓ permHom hsplit with ⟨hB_cryst, hKer⟩
  rcases split_part1_section hd Γ permHom hsplit with ⟨sec, ψ, hsec_perm, hsec_act⟩
  exact ⟨hB_cryst, hKer, ⟨sec, hsec_perm⟩,
    fun hTF => split_part2_torsionFree hd Γ hΓ permHom hsplit sec ψ hsec_perm hsec_act hTF,
    fun hk2 htor hIHW => split_part3_torsion hd hk2 Γ hΓ permHom hsplit hB_cryst htor hIHW⟩

end LebedevaOrbifolds.Proofs
