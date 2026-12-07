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
public import LebedevaOrbifolds.Proofs.CubicLattice
public import LebedevaOrbifolds.Proofs.CubicSubgroups
public import LebedevaOrbifolds.Proofs.CubicTorusBounds

@[expose] public section

/-!
# Theorem 2.11: Computer-Free 3D Cubic Bound (`C22`) and `n ≤ 3` Resolution (`C23`)

This module assembles the 3D cubic bound and `n ≤ 3` resolution theorems of the focused paper:
- **`C22` (`thm_2_11_dim3_cubic_of`):** every `ℚ`-irreducible 3-dimensional cubic
  crystallographic group satisfies `Finite (MaxFiniteClasses Γ) ∧ M Γ ≤ 7`, proved
  computer-free via the 5-group case split (`A_4, T_h, T_d, O, O_h`) on the three
  cubic Bravais lattices (`L_P, L_I, L_F`).
- **`C23` (`thm_2_11_dim_le_3_of`):** every discrete isometric subgroup `Γ ≤ Isom(E^n)`
  with `n ≤ 3` satisfies `Finite (MaxFiniteClasses Γ) ∧ M Γ ≤ 2 ^ n`, combining
  cocompact reduction, 1D exact bound, `ℚ`-reducible fibration, `lem_2_9_dim_obs_proved`
  for `ℚ`-irreducible 2D, and `C22` for `ℚ`-irreducible 3D.
-/

namespace LebedevaOrbifolds.Proofs

open LebedevaOrbifolds
open LebedevaOrbifolds.Proofs.LaneB

/-! ### 1. General Cardinality & Minimal-Subtorus Orbit Helpers -/

private theorem card_le_one_of_subsingleton {α : Type*} [Subsingleton α] :
    Nat.card α ≤ 1 := by
  have _ : Finite α := Finite.of_subsingleton
  have _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance

private theorem card_le_add_of_union {α : Type*} [Finite α] (S T : Set α)
    (hcov : ∀ x : α, x ∈ S ∨ x ∈ T) :
    Nat.card α ≤ Nat.card S + Nat.card T := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  have _ : Fintype S := Fintype.ofFinite S
  have _ : Fintype T := Fintype.ofFinite T
  let f : α → S ⊕ T := fun x =>
    if hx : x ∈ S then Sum.inl ⟨x, hx⟩
    else Sum.inr ⟨x, (hcov x).resolve_left hx⟩
  have hinj : Function.Injective f := by
    intro x y h
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp only [f, hx, hy, ↓reduceDIte] at h
      exact congrArg (fun z : S => z.1) (Sum.inl.inj h)
    · simp only [f, hx, hy, ↓reduceDIte] at h
      exact nomatch h
    · simp only [f, hx, hy, ↓reduceDIte] at h
      exact nomatch h
    · simp only [f, hx, hy, ↓reduceDIte] at h
      exact congrArg (fun z : T => z.1) (Sum.inr.inj h)
  have hle := Nat.card_le_card_of_injective f hinj
  simpa [Nat.card_sum] using hle

private theorem card_set_union_le {α : Type*} [Finite α] (S T : Set α) :
    Nat.card (↥(S ∪ T)) ≤ Nat.card S + Nat.card T := by
  have h := card_le_add_of_union (α := ↥(S ∪ T))
    ({x : ↥(S ∪ T) | x.1 ∈ S}) ({x : ↥(S ∪ T) | x.1 ∈ T})
    (fun x => x.2)
  have hS : Nat.card {x : ↥(S ∪ T) | x.1 ∈ S} = Nat.card S := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, Or.inl y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hT : Nat.card {x : ↥(S ∪ T) | x.1 ∈ T} = Nat.card T := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, Or.inr y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hS, hT] at h
  exact h

private theorem card_le_of_set_surj_list {α β : Type*} [Finite β]
    (S : Set β) (L : List α) (f : α → β)
    (hcov : ∀ b ∈ S, ∃ a ∈ L, f a = b) :
    Nat.card S ≤ L.length := by
  have hsub : ∀ b ∈ S, b ∈ L.map f := fun b hb => by
    rcases hcov b hb with ⟨a, ha, rfl⟩
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
  have h := (finite_and_card_le_of_subset_list S (L.map f) hsub).2
  simpa using h

/-- Stabilizer of a translated/acted torus point `g(t)` is the conjugate `g * (torusStab t) * g⁻¹`. -/
private theorem torusStab_torusAct {n : ℕ} (Γ : Subgroup (EucIsom n))
    (g : pointGroup Γ) (t : Torus Γ) :
    torusStab Γ (torusAct Γ g t) = (torusStab Γ t).map (MulAut.conj g).toMonoidHom := by
  ext h
  simp only [torusStab, Subgroup.mem_mk, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  constructor
  · intro hh
    refine ⟨g⁻¹ * h * g, ?_, by group⟩
    show torusAct Γ (g⁻¹ * h * g) t = t
    rw [torusAct_mul, torusAct_mul, hh, torusAct_inv_apply]
  · rintro ⟨k, hk, rfl⟩
    show torusAct Γ (g * k * g⁻¹) (torusAct Γ g t) = torusAct Γ g t
    rw [torusAct_mul, torusAct_mul, torusAct_inv_apply, hk]

/-- Acting by `g : pointGroup Γ` sends any minimal fixed subtorus to a minimal fixed subtorus
in the same `minSubtorusOrbitSetoid` orbit, conjugating its stabilizer by `g`. -/
private theorem isMinimalFixedSubtorus_image {n : ℕ} (Γ : Subgroup (EucIsom n))
    (g : pointGroup Γ) {C : Set (Torus Γ)} (hC : IsMinimalFixedSubtorus Γ C) :
    IsMinimalFixedSubtorus Γ (torusAct Γ g '' C) := by
  rcases hC with ⟨H, t₀, ht₀, rfl, hmin⟩
  let H' : Subgroup (pointGroup Γ) := H.map (MulAut.conj g).toMonoidHom
  refine ⟨H', torusAct Γ g t₀, ?_, ?_, ?_⟩
  · rintro _ ⟨h, hh, rfl⟩
    show torusAct Γ (g * h * g⁻¹) (torusAct Γ g t₀) = torusAct Γ g t₀
    rw [torusAct_mul, torusAct_mul, torusAct_inv_apply, ht₀ h hh]
  · ext t; constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨g.1 v, ?_, torusAct_add_mk Γ g t₀ v⟩
      rw [(pointFixSubspace_conj g H).1]; simpa using hv
    · rintro ⟨w, hw, rfl⟩
      have hw' : g.1⁻¹ w ∈ pointFixSubspace H := (pointFixSubspace_conj g H).1 w |>.mp hw
      refine ⟨t₀ + QuotientAddGroup.mk (g.1⁻¹ w), ⟨g.1⁻¹ w, hw', rfl⟩, ?_⟩
      rw [torusAct_add_mk]
      have hgw : g.1 (g.1⁻¹ w) = w := g.1.apply_symm_apply w
      rw [hgw]
  · rintro _ ⟨t, ht, rfl⟩
    rw [torusStab_torusAct, hmin t ht]

/-- A singleton `{t}` is a minimal fixed subtorus whenever `pointFixSubspace (torusStab Γ t) = ⊥`. -/
private theorem isMinimalFixedSubtorus_singleton {n : ℕ} (Γ : Subgroup (EucIsom n))
    (t : Torus Γ) (hdim : Module.finrank ℝ (pointFixSubspace (torusStab Γ t)) = 0) :
    IsMinimalFixedSubtorus Γ {t} := by
  have hbot : pointFixSubspace (torusStab Γ t) = ⊥ := Submodule.finrank_eq_zero.mp hdim
  refine ⟨torusStab Γ t, t, fun g hg => hg, ?_, fun s hs => by rw [Set.mem_singleton_iff.mp hs]⟩
  ext s; simp [hbot]

/-- Orbit in `Quotient (minSubtorusOrbitSetoid Γ)` of a 0D torus point `t`. -/
private noncomputable def orbOfPoint {n : ℕ} (Γ : Subgroup (EucIsom n))
    (t : Torus Γ) (hdim : Module.finrank ℝ (pointFixSubspace (torusStab Γ t)) = 0) :
    Quotient (minSubtorusOrbitSetoid Γ) :=
  Quotient.mk (minSubtorusOrbitSetoid Γ) ⟨{t}, isMinimalFixedSubtorus_singleton Γ t hdim⟩

private theorem orbOfPoint_torusAct {n : ℕ} (Γ : Subgroup (EucIsom n))
    (g : pointGroup Γ) (t : Torus Γ)
    (hdim : Module.finrank ℝ (pointFixSubspace (torusStab Γ t)) = 0)
    (hdim' : Module.finrank ℝ (pointFixSubspace (torusStab Γ (torusAct Γ g t))) = 0) :
    orbOfPoint Γ (torusAct Γ g t) hdim' = orbOfPoint Γ t hdim := by
  apply Quotient.sound
  exact ⟨g⁻¹, by simp [torusAct_inv_apply]⟩

/-- Each of the 5 minimal 0D cubic subgroups has `pointFixSubspace = ⊥` (finrank `0`). -/
private theorem finrank_zero_of_neg {Γ : Subgroup (EucIsom 3)} {t : Torus Γ}
    (hneg : negOrth 3 ∈ pointGroup Γ)
    (ht : torusAct Γ ⟨negOrth 3, hneg⟩ t = t) :
    Module.finrank ℝ (pointFixSubspace (torusStab Γ t)) = 0 := by
  rw [Submodule.finrank_eq_zero, eq_bot_iff]; intro v hv
  have h1 := hv ⟨negOrth 3, hneg⟩ ht
  change -v = v at h1
  rw [Submodule.mem_bot]
  have h2 : (2 : ℝ) • v = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h1.symm
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem finrank_zero_of_V4 {Γ : Subgroup (EucIsom 3)} {t : Torus Γ}
    (hrx : cubicRx ∈ pointGroup Γ) (hry : cubicRy ∈ pointGroup Γ)
    (htx : torusAct Γ ⟨cubicRx, hrx⟩ t = t) (hty : torusAct Γ ⟨cubicRy, hry⟩ t = t) :
    Module.finrank ℝ (pointFixSubspace (torusStab Γ t)) = 0 := by
  rw [Submodule.finrank_eq_zero, eq_bot_iff]; intro v hv
  have hx := hv ⟨cubicRx, hrx⟩ htx
  have hy := hv ⟨cubicRy, hry⟩ hty
  rw [Submodule.mem_bot]
  ext i; fin_cases i
  · have h0 := congrArg (fun z : Euc 3 => z 0) hy
    rw [(cubicRy_apply v).1] at h0; change v 0 = 0; linarith
  · have h1 := congrArg (fun z : Euc 3 => z 1) hx
    rw [(cubicRx_apply v).2.1] at h1; change v 1 = 0; linarith
  · have h2 := congrArg (fun z : Euc 3 => z 2) hx
    rw [(cubicRx_apply v).2.2] at h2; change v 2 = 0; linarith

private theorem finrank_zero_of_bar4z {Γ : Subgroup (EucIsom 3)} {t : Torus Γ}
    (hb : cubicBar4z ∈ pointGroup Γ)
    (ht : torusAct Γ ⟨cubicBar4z, hb⟩ t = t) :
    Module.finrank ℝ (pointFixSubspace (torusStab Γ t)) = 0 := by
  rw [Submodule.finrank_eq_zero, eq_bot_iff]; intro v hv
  have h := hv ⟨cubicBar4z, hb⟩ ht
  have h0 := congrArg (fun z : Euc 3 => z 0) h
  have h1 := congrArg (fun z : Euc 3 => z 1) h
  have h2 := congrArg (fun z : Euc 3 => z 2) h
  rw [(cubicBar4z_apply v).1] at h0
  rw [(cubicBar4z_apply v).2.1] at h1
  rw [(cubicBar4z_apply v).2.2] at h2
  rw [Submodule.mem_bot]
  ext i; fin_cases i
  · change v 0 = 0; linarith
  · change v 1 = 0; linarith
  · change v 2 = 0; linarith

private theorem finrank_zero_of_D2p {Γ : Subgroup (EucIsom 3)} {t : Torus Γ}
    (hg : cubicG110 ∈ pointGroup Γ) (hgm : cubicG1m10 ∈ pointGroup Γ)
    (htg : torusAct Γ ⟨cubicG110, hg⟩ t = t) (htgm : torusAct Γ ⟨cubicG1m10, hgm⟩ t = t) :
    Module.finrank ℝ (pointFixSubspace (torusStab Γ t)) = 0 := by
  rw [Submodule.finrank_eq_zero, eq_bot_iff]; intro v hv
  have h1 := hv ⟨cubicG110, hg⟩ htg
  have h2 := hv ⟨cubicG1m10, hgm⟩ htgm
  have h10 := congrArg (fun z : Euc 3 => z 0) h1
  have h12 := congrArg (fun z : Euc 3 => z 2) h1
  have h20 := congrArg (fun z : Euc 3 => z 0) h2
  rw [(cubicG110_apply v).1] at h10
  rw [(cubicG110_apply v).2.2] at h12
  rw [(cubicG1m10_apply v).1] at h20
  rw [Submodule.mem_bot]
  ext i; fin_cases i
  · change v 0 = 0; linarith
  · change v 1 = 0; linarith
  · change v 2 = 0; linarith

private theorem finrank_zero_of_D3 {Γ : Subgroup (EucIsom 3)} {t : Torus Γ}
    (hs : cubicS ∈ pointGroup Γ) (hgm : cubicG1m10 ∈ pointGroup Γ)
    (hts : torusAct Γ ⟨cubicS, hs⟩ t = t) (htgm : torusAct Γ ⟨cubicG1m10, hgm⟩ t = t) :
    Module.finrank ℝ (pointFixSubspace (torusStab Γ t)) = 0 := by
  rw [Submodule.finrank_eq_zero, eq_bot_iff]; intro v hv
  have h1 := hv ⟨cubicS, hs⟩ hts
  have h2 := hv ⟨cubicG1m10, hgm⟩ htgm
  have h10 := congrArg (fun z : Euc 3 => z 0) h1
  have h11 := congrArg (fun z : Euc 3 => z 1) h1
  have h20 := congrArg (fun z : Euc 3 => z 0) h2
  rw [(cubicS_apply v).1] at h10
  rw [(cubicS_apply v).2.1] at h11
  rw [(cubicG1m10_apply v).1] at h20
  rw [Submodule.mem_bot]
  ext i; fin_cases i
  · change v 0 = 0; linarith
  · change v 1 = 0; linarith
  · change v 2 = 0; linarith

/-- General 0D sector bounds (`≤ |P|`, free pair `2 * |S| ≤ |P|`, free four `4 * |S| ≤ |P|`). -/
private theorem card_zeroDim_sector_le {Γ : Subgroup (EucIsom 3)}
    (P : Set (Torus Γ)) (hPfin : P.Finite)
    (hP0 : ∀ t ∈ P, Module.finrank ℝ (pointFixSubspace (torusStab Γ t)) = 0)
    (S : Set (Quotient (minSubtorusOrbitSetoid Γ)))
    (hS : ∀ ω ∈ S, ∃ (t : Torus Γ) (ht : t ∈ P), ω = orbOfPoint Γ t (hP0 t ht)) :
    Nat.card S ≤ Nat.card P := by
  classical
  have _ : Finite P := hPfin.to_subtype
  let f : S → P := fun ω =>
    let h := hS ω.1 ω.2
    ⟨h.choose, h.choose_spec.choose⟩
  have hinj : Function.Injective f := fun ω₁ ω₂ h => by
    apply Subtype.ext
    have ht : (hS ω₁.1 ω₁.2).choose = (hS ω₂.1 ω₂.2).choose := congrArg Subtype.val h
    have h1 := (hS ω₁.1 ω₁.2).choose_spec.choose_spec
    have h2 := (hS ω₂.1 ω₂.2).choose_spec.choose_spec
    rw [h1, h2]
    dsimp only [orbOfPoint]
    congr 1; apply Subtype.ext; exact congrArg Singleton.singleton ht
  exact Nat.card_le_card_of_injective f hinj

private theorem card_zeroDim_sector_free_pair {Γ : Subgroup (EucIsom 3)}
    (P : Set (Torus Γ)) (hPfin : P.Finite)
    (hP0 : ∀ t ∈ P, Module.finrank ℝ (pointFixSubspace (torusStab Γ t)) = 0)
    (S : Set (Quotient (minSubtorusOrbitSetoid Γ)))
    (hS : ∀ ω ∈ S, ∃ (t : Torus Γ) (ht : t ∈ P), ω = orbOfPoint Γ t (hP0 t ht))
    (r : pointGroup Γ) (hr_pres : ∀ t ∈ P, torusAct Γ r t ∈ P)
    (hr_free : ∀ t ∈ P, torusAct Γ r t ≠ t) :
    2 * Nat.card S ≤ Nat.card P := by
  classical
  have _ : Finite P := hPfin.to_subtype
  let proj : P → Quotient (minSubtorusOrbitSetoid Γ) := fun t => orbOfPoint Γ t.1 (hP0 t.1 t.2)
  let rep : S → P := fun ω => ⟨(hS ω.1 ω.2).choose, (hS ω.1 ω.2).choose_spec.choose⟩
  let part : S → P := fun ω => ⟨torusAct Γ r (rep ω).1, hr_pres _ (rep ω).2⟩
  have hproj_rep : ∀ ω : S, proj (rep ω) = ω.1 := fun ω => (hS ω.1 ω.2).choose_spec.choose_spec.symm
  have hproj_part : ∀ ω : S, proj (part ω) = ω.1 := fun ω => by
    change orbOfPoint Γ (torusAct Γ r (rep ω).1) _ = ω.1
    rw [orbOfPoint_torusAct Γ r (rep ω).1 (hP0 _ (rep ω).2)]
    exact hproj_rep ω
  have hne : ∀ ω : S, part ω ≠ rep ω := fun ω h =>
    hr_free (rep ω).1 (rep ω).2 (congrArg Subtype.val h)
  let emb : S × Bool → P := fun p => if p.2 then part p.1 else rep p.1
  have hinj : Function.Injective emb := by
    rintro ⟨ω₁, s₁⟩ ⟨ω₂, s₂⟩ h
    have hω : ω₁ = ω₂ := by
      apply Subtype.ext
      have hp := congrArg proj h
      cases s₁ <;> cases s₂ <;> simpa [emb, hproj_rep, hproj_part] using hp
    subst hω
    cases s₁ <;> cases s₂
    · rfl
    · exact absurd h.symm (hne ω₁)
    · exact absurd h (hne ω₁)
    · rfl
  have _ : Finite (S × Bool) := Finite.of_injective emb hinj
  have hle := Nat.card_le_card_of_injective emb hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm] at hle
  exact hle

private theorem card_zeroDim_sector_free_four {Γ : Subgroup (EucIsom 3)}
    (P : Set (Torus Γ)) (hPfin : P.Finite)
    (hP0 : ∀ t ∈ P, Module.finrank ℝ (pointFixSubspace (torusStab Γ t)) = 0)
    (S : Set (Quotient (minSubtorusOrbitSetoid Γ)))
    (hS : ∀ ω ∈ S, ∃ (t : Torus Γ) (ht : t ∈ P), ω = orbOfPoint Γ t (hP0 t ht))
    (g : Fin 4 → pointGroup Γ)
    (hg_pres : ∀ i, ∀ t ∈ P, torusAct Γ (g i) t ∈ P)
    (hg_free : ∀ t ∈ P, ∀ i j : Fin 4, i ≠ j → torusAct Γ (g i) t ≠ torusAct Γ (g j) t) :
    4 * Nat.card S ≤ Nat.card P := by
  classical
  have _ : Finite P := hPfin.to_subtype
  let proj : P → Quotient (minSubtorusOrbitSetoid Γ) := fun t => orbOfPoint Γ t.1 (hP0 t.1 t.2)
  let rep : S → P := fun ω => ⟨(hS ω.1 ω.2).choose, (hS ω.1 ω.2).choose_spec.choose⟩
  let act : Fin 4 → S → P := fun i ω => ⟨torusAct Γ (g i) (rep ω).1, hg_pres i _ (rep ω).2⟩
  have hproj : ∀ i (ω : S), proj (act i ω) = ω.1 := fun i ω => by
    change orbOfPoint Γ (torusAct Γ (g i) (rep ω).1) _ = ω.1
    rw [orbOfPoint_torusAct Γ (g i) (rep ω).1 (hP0 _ (rep ω).2)]
    exact (hS ω.1 ω.2).choose_spec.choose_spec.symm
  let emb : S × Fin 4 → P := fun p => act p.2 p.1
  have hinj : Function.Injective emb := by
    rintro ⟨ω₁, i₁⟩ ⟨ω₂, i₂⟩ h
    have hω : ω₁ = ω₂ := by
      apply Subtype.ext
      have hp := congrArg proj h
      simpa [emb, hproj] using hp
    subst hω
    by_contra hne'
    have hi : i₁ ≠ i₂ := fun hi => hne' (congrArg (Prod.mk ω₁) hi)
    exact hg_free (rep ω₁).1 (rep ω₁).2 i₁ i₂ hi (congrArg Subtype.val h)
  have _ : Finite (S × Fin 4) := Finite.of_injective emb hinj
  have hle := Nat.card_le_card_of_injective emb hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 4), Fintype.card_fin, mul_comm] at hle
  exact hle

/-! ### 2. 1D Sector Definitions and Exact Bounds (`M_1^{3-fold}`, `M_1^{edge}`, `M_1^{face}`) -/

/-- Set of `G`-orbits of 1D minimal fixed subtori represented by a component of `Fix_T(g₀)`. -/
private def S1Of {Γ : Subgroup (EucIsom 3)} (g₀ : pointGroup Γ) :
    Set (Quotient (minSubtorusOrbitSetoid Γ)) :=
  {ω | ∃ C : {S : Set (Torus Γ) // IsMinimalFixedSubtorus Γ S},
    ω = Quotient.mk (minSubtorusOrbitSetoid Γ) C ∧
    ∃ (H : Subgroup (pointGroup Γ)) (t₀ : Torus Γ),
      g₀ ∈ H ∧
      pointFixSubspace H = pointFixSubspace (Subgroup.closure ({g₀} : Set (pointGroup Γ))) ∧
      t₀ ∈ torusFix Γ H ∧
      C.1 = {t : Torus Γ | ∃ v ∈ pointFixSubspace H, t = t₀ + QuotientAddGroup.mk v} ∧
      ∀ t ∈ C.1, torusStab Γ t = H}

/-- **Master 1D Paired-Component Bound:**
given `g₀ ∈ pointGroup Γ`, a reversing normalizer `r ∈ pointGroup Γ` (`r g₀ r⁻¹ ∈ {g₀, g₀⁻¹}`,
`r = -1` on `Fix(g₀)`, `u₀ ∈ Fix(g₀)` nonzero), a shift function `sh : Fin m → Euc 3` covering
all components of `Fix_T(g₀)` relative to any basepoint `t₀ ∈ Fix_T(g₀)`, and a list `B` of
blocked points in distinct `g₀`-components with 0D stabilizer, we have
`2 * Nat.card (S1Of g₀) + B.length ≤ m`. -/
private theorem s1_paired_bound_with_blocked {Γ : Subgroup (EucIsom 3)}
    (g₀ r : pointGroup Γ)
    (hr_norm : r * g₀ * r⁻¹ = g₀ ∨ r * g₀ * r⁻¹ = g₀⁻¹)
    {u₀ : Euc 3} (hu₀ : u₀ ∈ pointFixSubspace (Subgroup.closure ({g₀} : Set (pointGroup Γ))))
    (hu₀_ne : u₀ ≠ 0)
    (hr_neg : ∀ v ∈ pointFixSubspace (Subgroup.closure ({g₀} : Set (pointGroup Γ))), r.1 v = -v)
    {m : ℕ} (sh : Fin m → Euc 3)
    (hcov : ∀ (x₀ : Euc 3),
      torusAct Γ g₀ (QuotientAddGroup.mk x₀) = QuotientAddGroup.mk x₀ →
      ∀ t : Torus Γ, torusAct Γ g₀ t = t →
        ∃ i : Fin m, ∃ v ∈ pointFixSubspace (Subgroup.closure ({g₀} : Set (pointGroup Γ))),
          t = QuotientAddGroup.mk (x₀ + sh i) + QuotientAddGroup.mk v)
    (B : List (Torus Γ))
    (hB_fix : ∀ b ∈ B, torusAct Γ g₀ b = b)
    (hB_zero : ∀ b ∈ B, Module.finrank ℝ (pointFixSubspace (torusStab Γ b)) = 0)
    (hB_disj : ∀ (i j : Fin B.length), i ≠ j →
      ∀ v ∈ pointFixSubspace (Subgroup.closure ({g₀} : Set (pointGroup Γ))),
        B.get j ≠ B.get i + QuotientAddGroup.mk v) :
    2 * Nat.card (S1Of g₀) + B.length ≤ m := by
  classical
  let V := pointFixSubspace (Subgroup.closure ({g₀} : Set (pointGroup Γ)))
  have hr_inv_neg : ∀ v ∈ V, (r⁻¹).1 v = -v := by
    intro v hv
    have h1 := congrArg (r⁻¹).1 (hr_neg v hv)
    have hlhs : (r⁻¹).1 (r.1 v) = v := by
      change (r⁻¹ * r).1 v = v; rw [inv_mul_cancel]; rfl
    rw [hlhs, map_neg] at h1
    have h2 := congrArg Neg.neg h1
    simpa using h2.symm
  by_cases hne : (S1Of g₀).Nonempty
  · rcases hne with ⟨ω₀, C₀, _, H₀, t₀_base, hg₀H₀, _, ht₀H₀, _, _⟩
    obtain ⟨x₀, hx₀eq⟩ := QuotientAddGroup.mk_surjective t₀_base
    have hx₀_fix : torusAct Γ g₀ (QuotientAddGroup.mk x₀) = QuotientAddGroup.mk x₀ := by
      rw [hx₀eq]; exact ht₀H₀ g₀ hg₀H₀
    let sameComp (t₁ t₂ : Torus Γ) : Prop := ∃ v ∈ V, t₂ = t₁ + QuotientAddGroup.mk v
    have hsame_symm : ∀ {t₁ t₂}, sameComp t₁ t₂ → sameComp t₂ t₁ := fun ⟨v, hv, h⟩ =>
      ⟨-v, V.neg_mem hv, by rw [h, add_assoc, ← QuotientAddGroup.mk_add, add_neg_cancel, QuotientAddGroup.mk_zero, add_zero]⟩
    have hsame_trans : ∀ {t₁ t₂ t₃}, sameComp t₁ t₂ → sameComp t₂ t₃ → sameComp t₁ t₃ :=
      fun ⟨v₁, hv₁, h₁⟩ ⟨v₂, hv₂, h₂⟩ => ⟨v₁ + v₂, V.add_mem hv₁ hv₂, by rw [h₂, h₁, add_assoc, ← QuotientAddGroup.mk_add]⟩
    let idxOf (t : Torus Γ) (ht : torusAct Γ g₀ t = t) : Fin m :=
      (hcov x₀ hx₀_fix t ht).choose
    have hidx_same : ∀ (t : Torus Γ) (ht : torusAct Γ g₀ t = t),
        sameComp (QuotientAddGroup.mk (x₀ + sh (idxOf t ht))) t :=
      fun t ht => (hcov x₀ hx₀_fix t ht).choose_spec
    have hsame_of_idx : ∀ {t₁ t₂} (h₁ : torusAct Γ g₀ t₁ = t₁) (h₂ : torusAct Γ g₀ t₂ = t₂),
        idxOf t₁ h₁ = idxOf t₂ h₂ → sameComp t₁ t₂ := by
      intro t₁ t₂ h₁ h₂ heq
      have ha := hidx_same t₁ h₁
      have hb := hidx_same t₂ h₂
      rw [heq] at ha
      exact hsame_trans (hsame_symm ha) hb
    let repC (ω : S1Of g₀) := ω.2.choose
    let repH (ω : S1Of g₀) := ω.2.choose_spec.2.choose
    let ptOf (ω : S1Of g₀) : Torus Γ := ω.2.choose_spec.2.choose_spec.choose
    have hrep_spec : ∀ ω : S1Of g₀,
        ω.1 = Quotient.mk (minSubtorusOrbitSetoid Γ) (repC ω) ∧
        g₀ ∈ repH ω ∧
        pointFixSubspace (repH ω) = V ∧
        ptOf ω ∈ torusFix Γ (repH ω) ∧
        (repC ω).1 = {t : Torus Γ | ∃ v ∈ pointFixSubspace (repH ω), t = ptOf ω + QuotientAddGroup.mk v} ∧
        ∀ t ∈ (repC ω).1, torusStab Γ t = repH ω := fun ω =>
      ⟨ω.2.choose_spec.1, ω.2.choose_spec.2.choose_spec.choose_spec⟩
    have hpt_fix : ∀ ω : S1Of g₀, torusAct Γ g₀ (ptOf ω) = ptOf ω := fun ω =>
      (hrep_spec ω).2.2.2.1 g₀ (hrep_spec ω).2.1
    have hrpt_fix : ∀ ω : S1Of g₀, torusAct Γ g₀ (torusAct Γ r (ptOf ω)) = torusAct Γ r (ptOf ω) := by
      intro ω
      have h1 : g₀ * r = r * (r⁻¹ * g₀ * r) := by group
      have hconj : r⁻¹ * g₀ * r = g₀ ∨ r⁻¹ * g₀ * r = g₀⁻¹ := by
        rcases hr_norm with h | h
        · left; have := congrArg (fun z => r⁻¹ * z * r) h; simpa [mul_assoc] using this.symm
        · right
          have h1' := congrArg (fun z => r⁻¹ * z * r) h
          have h2' : g₀ = r⁻¹ * g₀⁻¹ * r := by simpa [mul_assoc] using h1'
          have h3' := congrArg Inv.inv h2'
          simpa [mul_assoc] using h3'.symm
      rw [← torusAct_mul, h1, torusAct_mul]
      rcases hconj with hc | hc
      · rw [hc, hpt_fix ω]
      · rw [hc]
        have hinv : torusAct Γ g₀⁻¹ (ptOf ω) = ptOf ω := by
          conv_lhs => rw [← hpt_fix ω]
          exact torusAct_inv_apply Γ g₀ (ptOf ω)
        rw [hinv]
    let emb : (S1Of g₀ × Bool) ⊕ Fin B.length → Fin m := fun x =>
      match x with
      | Sum.inl (ω, false) => idxOf (ptOf ω) (hpt_fix ω)
      | Sum.inl (ω, true) => idxOf (torusAct Γ r (ptOf ω)) (hrpt_fix ω)
      | Sum.inr k => idxOf (B.get k) (hB_fix (B.get k) (List.get_mem B k))
    have hmem_C : ∀ (ω : S1Of g₀) {t : Torus Γ}, sameComp (ptOf ω) t →
        t ∈ (repC ω).1 ∧ torusStab Γ t = repH ω := by
      intro ω t ⟨v, hv, ht⟩
      have hsp := hrep_spec ω
      have hvH : v ∈ pointFixSubspace (repH ω) := hsp.2.2.1.symm ▸ hv
      have htC : t ∈ (repC ω).1 := hsp.2.2.2.2.1.symm ▸ ⟨v, hvH, ht⟩
      exact ⟨htC, hsp.2.2.2.2.2 t htC⟩
    have hC_eq_of_same : ∀ (ω₁ ω₂ : S1Of g₀), sameComp (ptOf ω₁) (ptOf ω₂) → ω₁ = ω₂ := by
      intro ω₁ ω₂ hsame
      apply Subtype.ext
      have h1 := hrep_spec ω₁; have h2 := hrep_spec ω₂
      have hCeq : (repC ω₁).1 = (repC ω₂).1 := by
        rw [h1.2.2.2.2.1, h2.2.2.2.2.1, h1.2.2.1, h2.2.2.1]
        ext t; exact ⟨fun ht => hsame_trans (hsame_symm hsame) ht, fun ht => hsame_trans hsame ht⟩
      rw [h1.1, h2.1]; congr 1; exact Subtype.ext hCeq
    have hC_eq_of_same_r : ∀ (ω₁ ω₂ : S1Of g₀), sameComp (torusAct Γ r (ptOf ω₁)) (ptOf ω₂) → ω₁ = ω₂ := by
      intro ω₁ ω₂ hsame
      apply Subtype.ext
      have h1 := hrep_spec ω₁; have h2 := hrep_spec ω₂
      have hIm : (repC ω₂).1 = torusAct Γ r '' (repC ω₁).1 := by
        ext t; rw [h1.2.2.2.2.1, h2.2.2.2.2.1, h1.2.2.1, h2.2.2.1]
        constructor
        · rintro ⟨w, hw, rfl⟩
          rcases hsame_trans hsame ⟨w, hw, rfl⟩ with ⟨u, hu, htu⟩
          refine ⟨ptOf ω₁ + QuotientAddGroup.mk (-u), ⟨-u, V.neg_mem hu, rfl⟩, ?_⟩
          rw [torusAct_add_mk, hr_neg (-u) (V.neg_mem hu), neg_neg, htu]
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          rw [torusAct_add_mk, hr_neg v hv]
          exact hsame_trans (hsame_symm hsame) ⟨-v, V.neg_mem hv, rfl⟩
      rw [h1.1, h2.1]
      exact Quotient.sound ⟨r, hIm⟩
    have hnot_same_r : ∀ ω : S1Of g₀, ¬ sameComp (ptOf ω) (torusAct Γ r (ptOf ω)) := by
      intro ω ⟨v, hv, hrt⟩
      have hsp := hrep_spec ω
      have hmin' : ∀ t ∈ {t : Torus Γ | ∃ v ∈ pointFixSubspace (repH ω), t = ptOf ω + QuotientAddGroup.mk v},
          torusStab Γ t = repH ω := fun t ht => hsp.2.2.2.2.2 t (hsp.2.2.2.2.1.symm ▸ ht)
      have hobs := not_mem_of_torusAct_neg_on_minSubtorus hmin'
        (hsp.2.2.1.symm ▸ hu₀) hu₀_ne r (fun w hw => hr_neg w (show w ∈ V from hsp.2.2.1 ▸ hw))
      exact hobs ⟨v, hsp.2.2.1.symm ▸ hv, hrt⟩
    have hnot_same_B : ∀ (ω : S1Of g₀) (k : Fin B.length),
        ¬ sameComp (ptOf ω) (B.get k) ∧ ¬ sameComp (torusAct Γ r (ptOf ω)) (B.get k) := by
      intro ω k
      have hbk0 : Module.finrank ℝ (pointFixSubspace (torusStab Γ (B.get k))) = 0 :=
        hB_zero (B.get k) (List.get_mem B k)
      have hdimH_pos : Module.finrank ℝ (pointFixSubspace (repH ω)) ≠ 0 := by
        intro h0
        have hbot : pointFixSubspace (repH ω) = ⊥ := Submodule.finrank_eq_zero.mp h0
        have huH : u₀ ∈ pointFixSubspace (repH ω) := (hrep_spec ω).2.2.1.symm ▸ hu₀
        rw [hbot, Submodule.mem_bot] at huH
        exact hu₀_ne huH
      refine ⟨fun hs => ?_, fun hs => ?_⟩
      · have hst := (hmem_C ω hs).2
        rw [hst] at hbk0; exact hdimH_pos hbk0
      · have hs' : sameComp (ptOf ω) (torusAct Γ r⁻¹ (B.get k)) := by
          rcases hs with ⟨v, hv, hbk⟩
          refine ⟨-v, V.neg_mem hv, ?_⟩
          have h1 := congrArg (torusAct Γ r⁻¹) hbk
          rw [torusAct_add_mk, torusAct_inv_apply, hr_inv_neg v hv] at h1
          exact h1
        have hst := (hmem_C ω hs').2
        rw [torusStab_torusAct] at hst
        have hdim_eq := (pointFixSubspace_conj r⁻¹ (torusStab Γ (B.get k))).2
        rw [hst, hbk0] at hdim_eq
        exact hdimH_pos hdim_eq
    have hinj : Function.Injective emb := by
      rintro (⟨ω₁, b₁⟩ | k₁) (⟨ω₂, b₂⟩ | k₂) h
      · cases b₁ <;> cases b₂
        · have hs := hsame_of_idx (hpt_fix ω₁) (hpt_fix ω₂) h
          exact congrArg Sum.inl (Prod.ext (hC_eq_of_same ω₁ ω₂ hs) rfl)
        · have hs := hsame_of_idx (hpt_fix ω₁) (hrpt_fix ω₂) h
          have hω := hC_eq_of_same_r ω₂ ω₁ (hsame_symm hs)
          subst hω
          exact absurd hs (hnot_same_r ω₂)
        · have hs := hsame_of_idx (hrpt_fix ω₁) (hpt_fix ω₂) h
          have hω := hC_eq_of_same_r ω₁ ω₂ hs
          subst hω
          exact absurd (hsame_symm hs) (hnot_same_r ω₁)
        · have hs := hsame_of_idx (hrpt_fix ω₁) (hrpt_fix ω₂) h
          have hs' : sameComp (ptOf ω₁) (ptOf ω₂) := by
            rcases hs with ⟨v, hv, heq⟩
            refine ⟨-v, V.neg_mem hv, ?_⟩
            have h1 := congrArg (torusAct Γ r⁻¹) heq
            rw [torusAct_add_mk, torusAct_inv_apply, torusAct_inv_apply, hr_inv_neg v hv] at h1
            exact h1
          exact congrArg Sum.inl (Prod.ext (hC_eq_of_same ω₁ ω₂ hs') rfl)
      · cases b₁
        · exact absurd (hsame_of_idx (hpt_fix ω₁) (hB_fix (B.get k₂) (List.get_mem B k₂)) h) (hnot_same_B ω₁ k₂).1
        · exact absurd (hsame_of_idx (hrpt_fix ω₁) (hB_fix (B.get k₂) (List.get_mem B k₂)) h) (hnot_same_B ω₁ k₂).2
      · cases b₂
        · exact absurd (hsame_symm (hsame_of_idx (hB_fix (B.get k₁) (List.get_mem B k₁)) (hpt_fix ω₂) h)) (hnot_same_B ω₂ k₁).1
        · exact absurd (hsame_symm (hsame_of_idx (hB_fix (B.get k₁) (List.get_mem B k₁)) (hrpt_fix ω₂) h)) (hnot_same_B ω₂ k₁).2
      · by_contra hne'
        have hk : k₁ ≠ k₂ := fun hk => hne' (congrArg Sum.inr hk)
        rcases hsame_of_idx (hB_fix (B.get k₁) (List.get_mem B k₁)) (hB_fix (B.get k₂) (List.get_mem B k₂)) h with ⟨v, hv, hv_eq⟩
        exact hB_disj k₁ k₂ hk v hv hv_eq
    have _ : Finite ((S1Of g₀ × Bool) ⊕ Fin B.length) := Finite.of_injective emb hinj
    have _ : Finite (S1Of g₀ × Bool) := Finite.of_injective (Sum.inl (β := Fin B.length)) Sum.inl_injective
    have hle := Nat.card_le_card_of_injective emb hinj
    rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      Nat.card_eq_fintype_card (α := Fin B.length), Fintype.card_fin,
      Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin, mul_comm] at hle
    exact hle
  · have hemp : S1Of g₀ = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hcard0 : Nat.card (S1Of g₀) = 0 := by rw [hemp]; simp
    rw [hcard0, mul_zero, zero_add]
    by_cases hBne : B.length = 0
    · omega
    · have h0lt : 0 < B.length := Nat.pos_of_ne_zero hBne
      obtain ⟨x₀, hx₀eq⟩ := QuotientAddGroup.mk_surjective (B.get ⟨0, h0lt⟩)
      have hx₀_fix : torusAct Γ g₀ (QuotientAddGroup.mk x₀) = QuotientAddGroup.mk x₀ := by
        rw [hx₀eq]; exact hB_fix (B.get ⟨0, h0lt⟩) (List.get_mem B ⟨0, h0lt⟩)
      let f : Fin B.length → Fin m := fun k =>
        (hcov x₀ hx₀_fix (B.get k) (hB_fix (B.get k) (List.get_mem B k))).choose
      have hinj : Function.Injective f := fun k₁ k₂ h => by
        by_contra hne'
        rcases (hcov x₀ hx₀_fix (B.get k₁) (hB_fix (B.get k₁) (List.get_mem B k₁))).choose_spec with ⟨v₁, hv₁, h1⟩
        rcases (hcov x₀ hx₀_fix (B.get k₂) (hB_fix (B.get k₂) (List.get_mem B k₂))).choose_spec with ⟨v₂, hv₂, h2⟩
        change B.get k₁ = QuotientAddGroup.mk (x₀ + sh (f k₁)) + QuotientAddGroup.mk v₁ at h1
        change B.get k₂ = QuotientAddGroup.mk (x₀ + sh (f k₂)) + QuotientAddGroup.mk v₂ at h2
        rw [h] at h1
        refine hB_disj k₁ k₂ hne' (v₂ - v₁) (V.sub_mem hv₂ hv₁) ?_
        rw [h1, h2, add_assoc, ← QuotientAddGroup.mk_add]
        congr 2; abel_nf
      have hle := Fintype.card_le_of_injective f hinj
      simpa using hle

/-- **`M_1^{3-fold} ≤ 1`**, and **`M_1^{3-fold} = 0`** whenever `-I ∈ G` OR `Fix_T(s)` contains
a 0D point (such as a `D_3`-point). -/
private theorem s1_3fold_bounds {Γ : Subgroup (EucIsom 3)}
    (hL : IsStdCubicLattice (transLattice Γ)) (hs : cubicS ∈ pointGroup Γ) :
    Nat.card (S1Of (Γ := Γ) ⟨cubicS, hs⟩) ≤ 1 ∧
    (negOrth 3 ∈ pointGroup Γ → S1Of (Γ := Γ) ⟨cubicS, hs⟩ = ∅) ∧
    ((∃ p : Torus Γ, torusAct Γ ⟨cubicS, hs⟩ p = p ∧
        Module.finrank ℝ (pointFixSubspace (torusStab Γ p)) = 0) →
      S1Of (Γ := Γ) ⟨cubicS, hs⟩ = ∅) := by
  let gS : pointGroup Γ := ⟨cubicS, hs⟩
  refine ⟨?_, ?_, ?_⟩
  · have hsub : Subsingleton (S1Of gS) := ⟨fun ω₁ ω₂ => by
      apply Subtype.ext
      rcases ω₁.2 with ⟨C₁, hω₁, H₁, t₁, hs₁, hV₁, ht₁, hC₁, _⟩
      rcases ω₂.2 with ⟨C₂, hω₂, H₂, t₂, hs₂, hV₂, ht₂, hC₂, _⟩
      rcases cubic_cS_le_one hL hs (ht₁ gS hs₁) (ht₂ gS hs₂) with ⟨v, hv, ht₂eq⟩
      have hCeq : C₁.1 = C₂.1 := by
        rw [hC₁, hC₂, hV₁, hV₂, ht₂eq]
        ext t; constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨w - v, (pointFixSubspace _).sub_mem hw hv, by rw [add_assoc, ← QuotientAddGroup.mk_add]; congr 2; abel⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨v + w, (pointFixSubspace _).add_mem hv hw, by rw [add_assoc, ← QuotientAddGroup.mk_add]⟩
      rw [hω₁, hω₂]; congr 1; exact Subtype.ext hCeq⟩
    exact card_le_one_of_subsingleton
  · intro hneg
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ω ⟨C, _, H, t₀, hsH, hVeq, ht₀, hCeq, hmin⟩
    have hs_neg : torusAct Γ gS (torusAct Γ ⟨negOrth 3, hneg⟩ t₀) =
        torusAct Γ ⟨negOrth 3, hneg⟩ t₀ := by
      rw [← torusAct_mul, show gS * ⟨negOrth 3, hneg⟩ = ⟨negOrth 3, hneg⟩ * gS from
        Subtype.ext (negOrth_comm_cubic cubicS).symm, torusAct_mul, ht₀ gS hsH]
    rcases cubic_cS_le_one hL hs (ht₀ gS hsH) hs_neg with ⟨v, hv, hrt⟩
    have hu₀ : WithLp.toLp 2 ![(1 : ℝ), 1, 1] ∈ pointFixSubspace H :=
      hVeq.symm ▸ ((fixSubspace_cubicS_finrank hs).1 _).mpr ⟨rfl, rfl⟩
    have hu₀_ne : WithLp.toLp 2 ![(1 : ℝ), 1, 1] ≠ (0 : Euc 3) := fun h => by
      have := congrArg (fun z : Euc 3 => z 0) h; norm_num at this
    have hobs := not_mem_of_torusAct_neg_on_minSubtorus
      (fun t ht => hmin t (hCeq.symm ▸ ht)) hu₀ hu₀_ne ⟨negOrth 3, hneg⟩ (fun _ _ => rfl)
    exact hobs ⟨v, hVeq.symm ▸ hv, hrt⟩
  · rintro ⟨p, hps, hp0⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ω ⟨C, _, H, t₀, hsH, hVeq, ht₀, hCeq, hmin⟩
    rcases cubic_cS_le_one hL hs (ht₀ gS hsH) hps with ⟨v, hv, hp_eq⟩
    have hpC : p ∈ C.1 := hCeq.symm ▸ ⟨v, hVeq.symm ▸ hv, hp_eq⟩
    have hst : torusStab Γ p = H := hmin p hpC
    rw [hst, hVeq, (fixSubspace_cubicS_finrank hs).2] at hp0
    omega

/-- **`M_1^{edge}` bounds:**
1. Always `Nat.card (S1Of r_x) ≤ 2`,
2. If `Fix_T(V_4) ≠ ∅`, then `S1Of r_x = ∅`,
3. If `Fix_T(V_4) = ∅` and `∃ b ∈ Fix_T(r_x)` with 0D stabilizer, then `Nat.card (S1Of r_x) ≤ 1`! -/
private theorem s1_edge_bounds {Γ : Subgroup (EucIsom 3)}
    (hL : IsStdCubicLattice (transLattice Γ))
    (hrx : cubicRx ∈ pointGroup Γ) (hry : cubicRy ∈ pointGroup Γ) :
    Nat.card (S1Of (Γ := Γ) ⟨cubicRx, hrx⟩) ≤ 2 ∧
    ((∃ t₀ : Torus Γ, torusAct Γ ⟨cubicRx, hrx⟩ t₀ = t₀ ∧ torusAct Γ ⟨cubicRy, hry⟩ t₀ = t₀) →
      S1Of (Γ := Γ) ⟨cubicRx, hrx⟩ = ∅) ∧
    ((∀ t : Torus Γ, ¬ (torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t)) →
      (∃ b : Torus Γ, torusAct Γ ⟨cubicRx, hrx⟩ b = b ∧
        Module.finrank ℝ (pointFixSubspace (torusStab Γ b)) = 0) →
      Nat.card (S1Of (Γ := Γ) ⟨cubicRx, hrx⟩) ≤ 1) := by
  let gRx : pointGroup Γ := ⟨cubicRx, hrx⟩
  let gRy : pointGroup Γ := ⟨cubicRy, hry⟩
  have hry_norm : gRy * gRx * gRy⁻¹ = gRx ∨ gRy * gRx * gRy⁻¹ = gRx⁻¹ := Or.inl (Subtype.ext (by
    change cubicRy * cubicRx * cubicRy⁻¹ = cubicRx
    have hry_inv : cubicRy⁻¹ = cubicRy := (inv_eq_of_mul_eq_one_right cubicRy_sq).symm
    rw [hry_inv, cubicRy_mul_cubicRx, ← cubicRx_mul_cubicRy, mul_assoc, cubicRy_sq, mul_one]))
  have hu₀ : WithLp.toLp 2 ![(1 : ℝ), 0, 0] ∈ pointFixSubspace (Subgroup.closure ({gRx} : Set (pointGroup Γ))) :=
    ((fixSubspace_cubicRx_finrank hrx).1 _).mpr ⟨rfl, rfl⟩
  have hu₀_ne : WithLp.toLp 2 ![(1 : ℝ), 0, 0] ≠ (0 : Euc 3) := fun h => by
    have := congrArg (fun z : Euc 3 => z 0) h; norm_num at this
  have hry_neg : ∀ v ∈ pointFixSubspace (Subgroup.closure ({gRx} : Set (pointGroup Γ))), gRy.1 v = -v := by
    intro v hv
    rcases ((fixSubspace_cubicRx_finrank hrx).1 v).mp hv with ⟨h1, h2⟩
    ext i; fin_cases i <;> dsimp
    · exact (cubicRy_apply v).1
    · change cubicRy v 1 = -v 1; rw [(cubicRy_apply v).2.1]; linarith
    · change cubicRy v 2 = -v 2; exact (cubicRy_apply v).2.2
  rcases cubic_rx_shifts hL with ⟨R, hRlen, _, hRcov⟩
  have hcov : ∀ (x₀ : Euc 3), torusAct Γ gRx (QuotientAddGroup.mk x₀) = QuotientAddGroup.mk x₀ →
      ∀ t : Torus Γ, torusAct Γ gRx t = t →
        ∃ i : Fin R.length, ∃ v ∈ pointFixSubspace (Subgroup.closure ({gRx} : Set (pointGroup Γ))),
          t = QuotientAddGroup.mk (x₀ + R.get i) + QuotientAddGroup.mk v := by
    intro x₀ hx₀ t ht
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
    let w : Euc 3 := x - x₀
    have hx : (QuotientAddGroup.mk x : Torus Γ) = QuotientAddGroup.mk x₀ + QuotientAddGroup.mk w := by
      rw [← QuotientAddGroup.mk_add]; congr 1; dsimp only [w]; abel
    rw [hx] at ht
    have hw := (torusAct_add_mk_eq_self_iff Γ gRx hx₀ w).mp ht
    rcases hRcov w hw with ⟨r, hrR, ℓ, hℓ, h1, h2⟩
    rcases List.mem_iff_get.mp hrR with ⟨idx, rfl⟩
    refine ⟨idx, w - R.get idx - ℓ, ((fixSubspace_cubicRx_finrank hrx).1 _).mpr ⟨h1, h2⟩, ?_⟩
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
    have : -x + (x₀ + R.get idx + (w - R.get idx - ℓ)) = -ℓ := by dsimp only [w]; abel
    rw [this]; exact (transLattice Γ).neg_mem hℓ
  refine ⟨?_, ?_, ?_⟩
  · have h := s1_paired_bound_with_blocked gRx gRy hry_norm hu₀ hu₀_ne hry_neg R.get hcov []
      (by simp) (by simp) (fun i => Fin.elim0 i)
    simp only [List.length_nil, add_zero] at h
    dsimp only [gRx] at h
    omega
  · rintro ⟨t₀, ht₀x, ht₀y⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ω ⟨C, _, H, t₁, hrxH, hVeq, ht₁, hCeq, hmin⟩
    rcases cubic_rx_meets_V4_of_V4_nonempty hL hrx hry ht₀x ht₀y (ht₁ gRx hrxH) with ⟨v, hv, hfx, hfy⟩
    have htC : t₁ + QuotientAddGroup.mk v ∈ C.1 := hCeq.symm ▸ ⟨v, hVeq.symm ▸ hv, rfl⟩
    have h0 := finrank_zero_of_V4 hrx hry hfx hfy
    rw [hmin _ htC, hVeq, (fixSubspace_cubicRx_finrank hrx).2] at h0
    omega
  · rintro hV4_empty ⟨b, hbx, hb0⟩
    have hby_fix : torusAct Γ gRx (torusAct Γ gRy b) = torusAct Γ gRy b := by
      have hcomm : gRx * gRy = gRy * gRx := Subtype.ext (cubicRx_mul_cubicRy.trans cubicRy_mul_cubicRx.symm)
      rw [← torusAct_mul, hcomm, torusAct_mul, hbx]
    have hby0 : Module.finrank ℝ (pointFixSubspace (torusStab Γ (torusAct Γ gRy b))) = 0 := by
      rw [torusStab_torusAct, (pointFixSubspace_conj gRy (torusStab Γ b)).2, hb0]
    have hdisj : ∀ v ∈ pointFixSubspace (Subgroup.closure ({gRx} : Set (pointGroup Γ))),
        torusAct Γ gRy b ≠ b + QuotientAddGroup.mk v := by
      intro v hv heq
      let tV4 : Torus Γ := b + QuotientAddGroup.mk (((1 : ℝ) / 2) • v)
      have hv2 : ((1 : ℝ) / 2) • v ∈ pointFixSubspace (Subgroup.closure ({gRx} : Set (pointGroup Γ))) :=
        (pointFixSubspace _).smul_mem ((1 : ℝ) / 2) hv
      have htx : torusAct Γ gRx tV4 = tV4 := by
        rw [torusAct_add_mk, hbx, hv2 gRx (Subgroup.subset_closure rfl)]
      have hty : torusAct Γ gRy tV4 = tV4 := by
        rw [torusAct_add_mk, heq, hry_neg _ hv2, add_assoc, ← QuotientAddGroup.mk_add]
        congr 2; module
      exact hV4_empty tV4 ⟨htx, hty⟩
    have h := s1_paired_bound_with_blocked gRx gRy hry_norm hu₀ hu₀_ne hry_neg R.get hcov
      [b, torusAct Γ gRy b]
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact hbx; exact hby_fix)
      (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact hb0; exact hby0)
      (fun i j hij v hv heq => by
        fin_cases i <;> fin_cases j
        · exact hij rfl
        · exact hdisj v hv heq
        · refine hdisj (-v) ((pointFixSubspace _).neg_mem hv) ?_
          change b = torusAct Γ gRy b + QuotientAddGroup.mk v at heq
          conv_rhs => rw [heq]
          rw [add_assoc, ← QuotientAddGroup.mk_add, add_neg_cancel, QuotientAddGroup.mk_zero, add_zero]
        · exact hij rfl)
    simp only [List.length_cons, List.length_nil] at h
    dsimp only [gRx] at h
    omega

/-- **`M_1^{face}` bounds (`cubicG110 ∈ G`):**
1. Always `Nat.card (S1Of g_{110}) ≤ 1`,
2. If `∃ b ∈ Fix_T(g_{110})` with 0D stabilizer, then `S1Of g_{110} = ∅`! -/
private theorem s1_face_bounds {Γ : Subgroup (EucIsom 3)}
    (hL : IsStdCubicLattice (transLattice Γ))
    (hg : cubicG110 ∈ pointGroup Γ) (hgm : cubicG1m10 ∈ pointGroup Γ) :
    Nat.card (S1Of (Γ := Γ) ⟨cubicG110, hg⟩) ≤ 1 ∧
    ((∃ b : Torus Γ, torusAct Γ ⟨cubicG110, hg⟩ b = b ∧
        Module.finrank ℝ (pointFixSubspace (torusStab Γ b)) = 0) →
      S1Of (Γ := Γ) ⟨cubicG110, hg⟩ = ∅) := by
  let g110 : pointGroup Γ := ⟨cubicG110, hg⟩
  let g1m10 : pointGroup Γ := ⟨cubicG1m10, hgm⟩
  have hnorm : g1m10 * g110 * g1m10⁻¹ = g110 ∨ g1m10 * g110 * g1m10⁻¹ = g110⁻¹ := Or.inl (Subtype.ext (by
    change cubicG1m10 * cubicG110 * cubicG1m10⁻¹ = cubicG110
    rw [cubicG1m10_comm_cubicG110, mul_assoc, mul_inv_cancel, mul_one]))
  have hu₀ : WithLp.toLp 2 ![(1 : ℝ), 1, 0] ∈ pointFixSubspace (Subgroup.closure ({g110} : Set (pointGroup Γ))) :=
    ((fixSubspace_cubicG110_finrank hg).1 _).mpr ⟨rfl, rfl⟩
  have hu₀_ne : WithLp.toLp 2 ![(1 : ℝ), 1, 0] ≠ (0 : Euc 3) := fun h => by
    have := congrArg (fun z : Euc 3 => z 0) h; norm_num at this
  have hneg : ∀ v ∈ pointFixSubspace (Subgroup.closure ({g110} : Set (pointGroup Γ))), g1m10.1 v = -v := by
    intro v hv
    rcases ((fixSubspace_cubicG110_finrank hg).1 v).mp hv with ⟨h01, h2⟩
    ext i; fin_cases i <;> dsimp
    · change cubicG1m10 v 0 = -v 0; rw [(cubicG1m10_apply v).1]; linarith
    · change cubicG1m10 v 1 = -v 1; rw [(cubicG1m10_apply v).2.1]; linarith
    · change cubicG1m10 v 2 = -v 2; exact (cubicG1m10_apply v).2.2
  have hinv_neg : ∀ v ∈ pointFixSubspace (Subgroup.closure ({g110} : Set (pointGroup Γ))), (g1m10⁻¹).1 v = -v := by
    intro v hv
    have h1 := congrArg (g1m10⁻¹).1 (hneg v hv)
    have hlhs : (g1m10⁻¹).1 (g1m10.1 v) = v := by
      change (g1m10⁻¹ * g1m10).1 v = v; rw [inv_mul_cancel]; rfl
    rw [hlhs, map_neg] at h1
    have h2 := congrArg Neg.neg h1
    simpa using h2.symm
  rcases cubic_g110_shifts hL with ⟨R, hRlen, _, hRcov⟩
  have hcov : ∀ (x₀ : Euc 3), torusAct Γ g110 (QuotientAddGroup.mk x₀) = QuotientAddGroup.mk x₀ →
      ∀ t : Torus Γ, torusAct Γ g110 t = t →
        ∃ i : Fin R.length, ∃ v ∈ pointFixSubspace (Subgroup.closure ({g110} : Set (pointGroup Γ))),
          t = QuotientAddGroup.mk (x₀ + R.get i) + QuotientAddGroup.mk v := by
    intro x₀ hx₀ t ht
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
    let w : Euc 3 := x - x₀
    have hx : (QuotientAddGroup.mk x : Torus Γ) = QuotientAddGroup.mk x₀ + QuotientAddGroup.mk w := by
      rw [← QuotientAddGroup.mk_add]; congr 1; dsimp only [w]; abel
    rw [hx] at ht
    have hw := (torusAct_add_mk_eq_self_iff Γ g110 hx₀ w).mp ht
    rcases hRcov w hw with ⟨r, hrR, ℓ, hℓ, h01, h2⟩
    rcases List.mem_iff_get.mp hrR with ⟨idx, rfl⟩
    refine ⟨idx, w - R.get idx - ℓ, ((fixSubspace_cubicG110_finrank hg).1 _).mpr ⟨h01, h2⟩, ?_⟩
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
    have : -x + (x₀ + R.get idx + (w - R.get idx - ℓ)) = -ℓ := by dsimp only [w]; abel
    rw [this]; exact (transLattice Γ).neg_mem hℓ
  refine ⟨?_, ?_⟩
  · have h := s1_paired_bound_with_blocked g110 g1m10 hnorm hu₀ hu₀_ne hneg R.get hcov []
      (by simp) (by simp) (fun i => Fin.elim0 i)
    simp only [List.length_nil, add_zero] at h
    dsimp only [g110] at h
    omega
  · rintro ⟨b, hbg, hb0⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ω ⟨C, _, H, t₀, hgH, hVeq, ht₀, hCeq, hmin⟩
    obtain ⟨x₀, hx₀eq⟩ := QuotientAddGroup.mk_surjective t₀
    have hx₀_fix : torusAct Γ g110 (QuotientAddGroup.mk x₀) = QuotientAddGroup.mk x₀ := by
      rw [hx₀eq]; exact ht₀ g110 hgH
    have hgm_fix : torusAct Γ g110 (torusAct Γ g1m10 t₀) = torusAct Γ g1m10 t₀ := by
      rw [← torusAct_mul, show g110 * g1m10 = g1m10 * g110 from Subtype.ext cubicG1m10_comm_cubicG110.symm,
        torusAct_mul, ht₀ g110 hgH]
    let i0 := (hcov x₀ hx₀_fix t₀ (ht₀ g110 hgH)).choose
    let i1 := (hcov x₀ hx₀_fix (torusAct Γ g1m10 t₀) hgm_fix).choose
    let i2 := (hcov x₀ hx₀_fix b hbg).choose
    have hi01 : i0 ≠ i1 := fun heq => by
      rcases (hcov x₀ hx₀_fix t₀ (ht₀ g110 hgH)).choose_spec with ⟨v0, hv0, h0⟩
      rcases (hcov x₀ hx₀_fix (torusAct Γ g1m10 t₀) hgm_fix).choose_spec with ⟨v1, hv1, h1⟩
      change t₀ = QuotientAddGroup.mk (x₀ + R.get i0) + QuotientAddGroup.mk v0 at h0
      change torusAct Γ g1m10 t₀ = QuotientAddGroup.mk (x₀ + R.get i1) + QuotientAddGroup.mk v1 at h1
      rw [← heq] at h1
      have hobs := not_mem_of_torusAct_neg_on_minSubtorus (fun t ht => hmin t (hCeq.symm ▸ ht))
        (hVeq.symm ▸ hu₀) hu₀_ne g1m10 (fun w hw => hneg w (hVeq ▸ hw))
      refine hobs ⟨v1 - v0, hVeq.symm ▸ ((pointFixSubspace _).sub_mem hv1 hv0), ?_⟩
      rw [h1, h0, add_assoc, ← QuotientAddGroup.mk_add]; congr 2; abel_nf
    have hi02 : i0 ≠ i2 := fun heq => by
      rcases (hcov x₀ hx₀_fix t₀ (ht₀ g110 hgH)).choose_spec with ⟨v0, hv0, h0⟩
      rcases (hcov x₀ hx₀_fix b hbg).choose_spec with ⟨v2, hv2, h2⟩
      change t₀ = QuotientAddGroup.mk (x₀ + R.get i0) + QuotientAddGroup.mk v0 at h0
      change b = QuotientAddGroup.mk (x₀ + R.get i2) + QuotientAddGroup.mk v2 at h2
      rw [← heq] at h2
      have hbC : b ∈ C.1 := hCeq.symm ▸ ⟨v2 - v0, hVeq.symm ▸ ((pointFixSubspace _).sub_mem hv2 hv0), by
        rw [h0, h2, add_assoc, ← QuotientAddGroup.mk_add]; congr 2; abel_nf⟩
      rw [hmin b hbC, hVeq, (fixSubspace_cubicG110_finrank hg).2] at hb0; omega
    have hi12 : i1 ≠ i2 := fun heq => by
      rcases (hcov x₀ hx₀_fix (torusAct Γ g1m10 t₀) hgm_fix).choose_spec with ⟨v1, hv1, h1⟩
      rcases (hcov x₀ hx₀_fix b hbg).choose_spec with ⟨v2, hv2, h2⟩
      change torusAct Γ g1m10 t₀ = QuotientAddGroup.mk (x₀ + R.get i1) + QuotientAddGroup.mk v1 at h1
      change b = QuotientAddGroup.mk (x₀ + R.get i2) + QuotientAddGroup.mk v2 at h2
      rw [← heq] at h2
      have hb' : torusAct Γ g1m10⁻¹ b ∈ C.1 := hCeq.symm ▸
        ⟨-(v2 - v1), hVeq.symm ▸ ((pointFixSubspace _).neg_mem ((pointFixSubspace _).sub_mem hv2 hv1)), by
          have hact : b = torusAct Γ g1m10 t₀ + QuotientAddGroup.mk (v2 - v1) := by
            rw [h1, h2, add_assoc, ← QuotientAddGroup.mk_add]; congr 2; abel_nf
          have h3 := congrArg (torusAct Γ g1m10⁻¹) hact
          rw [torusAct_add_mk, torusAct_inv_apply,
            hinv_neg (v2 - v1) ((pointFixSubspace _).sub_mem hv2 hv1)] at h3
          exact h3⟩
      have hst := hmin _ hb'
      rw [torusStab_torusAct] at hst
      have hdeq := (pointFixSubspace_conj g1m10⁻¹ (torusStab Γ b)).2
      rw [hst, hb0, hVeq, (fixSubspace_cubicG110_finrank hg).2] at hdeq; omega
    have h0 : i0.1 < R.length := i0.2
    have h1 : i1.1 < R.length := i1.2
    have h2 : i2.1 < R.length := i2.2
    have h01' : i0.1 ≠ i1.1 := fun h => hi01 (Fin.ext h)
    have h02' : i0.1 ≠ i2.1 := fun h => hi02 (Fin.ext h)
    have h12' : i1.1 ≠ i2.1 := fun h => hi12 (Fin.ext h)
    omega

/-! ### 3. Core 5-Group Proof on a Standard Cubic Group (`C22`) -/

/-- Helper: any finite subgroup of a torsion-free group is `⊥`, so `M Γ ≤ 1`. -/
private theorem M_le_one_of_torsionFree {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (htf : IsTorsionFree Γ) : M Γ ≤ 1 := by
  have hsub : Subsingleton (MaxFiniteClasses Γ) := ⟨fun c₁ c₂ => by
    induction c₁ using Quotient.inductionOn' with | h F₁ =>
    induction c₂ using Quotient.inductionOn' with | h F₂ =>
    have hbot : ∀ (F : Subgroup Γ), (F : Set Γ).Finite → F = ⊥ := fun F hFfin =>
      eq_bot_iff.mpr fun x hx =>
        htf x (isOfFinOrder_iff_pow_eq_one.mpr (by
          have _ : Finite F := hFfin.to_subtype
          rcases isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨x, hx⟩ : F)) with ⟨k, hk, hpow⟩
          exact ⟨k, hk, congrArg Subtype.val hpow⟩))
    exact Quotient.sound ⟨1, fun x => by simp [hbot F₁.1 F₁.2.1, hbot F₂.1 F₂.2.1]⟩⟩
  exact card_le_one_of_subsingleton

private theorem card_zeroDim_sector_free_triple {Γ : Subgroup (EucIsom 3)}
    (P : Set (Torus Γ)) (hPfin : P.Finite)
    (hP0 : ∀ t ∈ P, Module.finrank ℝ (pointFixSubspace (torusStab Γ t)) = 0)
    (S : Set (Quotient (minSubtorusOrbitSetoid Γ)))
    (hS : ∀ ω ∈ S, ∃ (t : Torus Γ) (ht : t ∈ P), ω = orbOfPoint Γ t (hP0 t ht))
    (g : Torus Γ → Fin 3 → pointGroup Γ)
    (hg_pres : ∀ t ∈ P, ∀ i : Fin 3, torusAct Γ (g t i) t ∈ P)
    (hg_free : ∀ t ∈ P, ∀ i j : Fin 3, i ≠ j → torusAct Γ (g t i) t ≠ torusAct Γ (g t j) t) :
    3 * Nat.card S ≤ Nat.card P := by
  classical
  have _ : Finite P := hPfin.to_subtype
  let proj : P → Quotient (minSubtorusOrbitSetoid Γ) := fun t => orbOfPoint Γ t.1 (hP0 t.1 t.2)
  let rep : S → P := fun ω => ⟨(hS ω.1 ω.2).choose, (hS ω.1 ω.2).choose_spec.choose⟩
  let act : Fin 3 → S → P := fun i ω => ⟨torusAct Γ (g (rep ω).1 i) (rep ω).1, hg_pres _ (rep ω).2 i⟩
  have hproj : ∀ i (ω : S), proj (act i ω) = ω.1 := fun i ω => by
    change orbOfPoint Γ (torusAct Γ (g (rep ω).1 i) (rep ω).1) _ = ω.1
    rw [orbOfPoint_torusAct Γ (g (rep ω).1 i) (rep ω).1 (hP0 _ (rep ω).2)]
    exact (hS ω.1 ω.2).choose_spec.choose_spec.symm
  let emb : S × Fin 3 → P := fun p => act p.2 p.1
  have hinj : Function.Injective emb := by
    rintro ⟨ω₁, i₁⟩ ⟨ω₂, i₂⟩ h
    have hω : ω₁ = ω₂ := by
      apply Subtype.ext
      have hp := congrArg proj h
      simpa [emb, hproj] using hp
    subst hω
    by_contra hne'
    have hi : i₁ ≠ i₂ := fun hi => hne' (congrArg (Prod.mk ω₁) hi)
    exact hg_free (rep ω₁).1 (rep ω₁).2 i₁ i₂ hi (congrArg Subtype.val h)
  have _ : Finite (S × Fin 3) := Finite.of_injective emb hinj
  have hle := Nat.card_le_card_of_injective emb hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin, mul_comm] at hle
  exact hle

private theorem cubic_real_not_half_int {a : ℤ} (h : (a : ℝ) + 1 / 2 = 0) : False := by
  have h2 : (2 * a + 1 : ℤ) = 0 := by exact_mod_cast (by push_cast; linarith : ((2 * a + 1 : ℤ) : ℝ) = 0)
  omega

private theorem cubic_int_even_or_odd (k : ℤ) :
    (∃ m : ℤ, k = 2 * m) ∨ (∃ m : ℤ, k = 2 * m + 1) := by
  rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact Or.inl ⟨m, by omega⟩
  · exact Or.inr ⟨m, by omega⟩

/-- `cubicBar4z * cubicMx = cubicG110` and `cubicG110 * cubicMx = cubicBar4z`. -/
private theorem cubicBar4z_mul_cubicMx : cubicBar4z * cubicMx = cubicG110 := by
  apply LinearIsometryEquiv.ext; intro v; ext i; fin_cases i
  · change cubicBar4z (cubicRx (-v)) 0 = v 1
    rw [(cubicBar4z_apply _).1, (cubicRx_apply _).2.1]; simp
  · change cubicBar4z (cubicRx (-v)) 1 = v 0
    rw [(cubicBar4z_apply _).2.1, (cubicRx_apply _).1]; simp
  · change cubicBar4z (cubicRx (-v)) 2 = -v 2
    rw [(cubicBar4z_apply _).2.2, (cubicRx_apply _).2.2]; simp

private theorem cubicG110_mul_cubicMx : cubicG110 * cubicMx = cubicBar4z := by
  have hmx_sq : cubicMx * cubicMx = 1 := by
    apply LinearIsometryEquiv.ext; intro v; ext i; fin_cases i <;>
    · change cubicRx (-(cubicRx (-v))) _ = v _
      simp [cubicRx_apply]
  calc cubicG110 * cubicMx = (cubicBar4z * cubicMx) * cubicMx := by rw [cubicBar4z_mul_cubicMx]
    _ = cubicBar4z * (cubicMx * cubicMx) := mul_assoc _ _ _
    _ = cubicBar4z := by rw [hmx_sq, mul_one]

/-- On `L_I`, `Fix_T(V_4)` has at most `2` `⟨s⟩`-orbits (since `r1, r2, r3` form one `s`-cycle). -/
private theorem cubic_V4_orbits_LI_le2 {Γ : Subgroup (EucIsom 3)}
    (hLI : transLattice Γ = cubicLI)
    (hrx : cubicRx ∈ pointGroup Γ) (hry : cubicRy ∈ pointGroup Γ) (hs : cubicS ∈ pointGroup Γ)
    {tStar : Torus Γ}
    (htStarX : torusAct Γ ⟨cubicRx, hrx⟩ tStar = tStar)
    (htStarY : torusAct Γ ⟨cubicRy, hry⟩ tStar = tStar)
    (htStarS : torusAct Γ ⟨cubicS, hs⟩ tStar = tStar) :
    ∃ reps : List (Torus Γ), reps.length ≤ 2 ∧
      ∀ t : Torus Γ, torusAct Γ ⟨cubicRx, hrx⟩ t = t → torusAct Γ ⟨cubicRy, hry⟩ t = t →
        ∃ r ∈ reps, ∃ g : pointGroup Γ, t = torusAct Γ g r := by
  obtain ⟨xStar, rfl⟩ := QuotientAddGroup.mk_surjective tStar
  let r0 : Euc 3 := WithLp.toLp 2 ![(0 : ℝ), 0, 0]
  let r1 : Euc 3 := WithLp.toLp 2 ![(1 : ℝ) / 2, 0, 0]
  let reps : List (Torus Γ) :=
    [QuotientAddGroup.mk xStar + QuotientAddGroup.mk r0,
     QuotientAddGroup.mk xStar + QuotientAddGroup.mk r1]
  refine ⟨reps, by simp [reps], ?_⟩
  intro t htx hty
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  let w : Euc 3 := x - xStar
  have hx : (QuotientAddGroup.mk x : Torus Γ) = QuotientAddGroup.mk xStar + QuotientAddGroup.mk w := by
    rw [← QuotientAddGroup.mk_add]; congr 1; dsimp only [w]; abel
  rw [hx] at htx hty ⊢
  have hwx := (torusAct_add_mk_eq_self_iff Γ ⟨cubicRx, hrx⟩ htStarX w).mp htx
  have hwy := (torusAct_add_mk_eq_self_iff Γ ⟨cubicRy, hry⟩ htStarY w).mp hty
  rw [hLI] at hwx hwy
  have hwx' : ∃ b c : ℤ, -2 * w 1 = (b : ℝ) ∧ -2 * w 2 = (c : ℝ) := by
    rcases hwx with ⟨a, b, c, ⟨_, h1, h2⟩ | ⟨h0, _, _⟩⟩
    · exact ⟨b, c, by change -w 1 - w 1 = b at h1; linarith, by change -w 2 - w 2 = c at h2; linarith⟩
    · exfalso; change w 0 - w 0 = a + 1 / 2 at h0; exact cubic_real_not_half_int (a := a) (by linarith)
  have hwy' : ∃ a : ℤ, -2 * w 0 = (a : ℝ) := by
    rcases hwy with ⟨a, b, _, ⟨h0, _, _⟩ | ⟨_, h1, _⟩⟩
    · exact ⟨a, by change cubicRy w 0 - w 0 = a at h0; rw [(cubicRy_apply w).1] at h0; linarith⟩
    · exfalso; change cubicRy w 1 - w 1 = b + 1 / 2 at h1; rw [(cubicRy_apply w).2.1] at h1
      exact cubic_real_not_half_int (a := b) (by linarith)
  rcases hwy' with ⟨a, ha⟩; rcases hwx' with ⟨b, c, hb, hc⟩
  have hred : ∀ u : Euc 3, w - u ∈ cubicLI →
      (QuotientAddGroup.mk xStar : Torus Γ) + QuotientAddGroup.mk w =
      QuotientAddGroup.mk xStar + QuotientAddGroup.mk u := fun u hu => by
    rw [add_right_inj, QuotientAddGroup.eq, hLI]
    have : -w + u = -(w - u) := by abel
    rw [this]; exact cubicLI.neg_mem hu
  have hs1 : ∀ u : Euc 3,
      (QuotientAddGroup.mk xStar : Torus Γ) + QuotientAddGroup.mk (cubicS u) =
      torusAct Γ ⟨cubicS, hs⟩ (QuotientAddGroup.mk xStar + QuotientAddGroup.mk u) := fun u => by
    rw [torusAct_add_mk, htStarS]
  have hs2 : ∀ u : Euc 3,
      (QuotientAddGroup.mk xStar : Torus Γ) + QuotientAddGroup.mk (cubicS (cubicS u)) =
      torusAct Γ (⟨cubicS, hs⟩ * ⟨cubicS, hs⟩) (QuotientAddGroup.mk xStar + QuotientAddGroup.mk u) := fun u => by
    rw [torusAct_mul, torusAct_add_mk, htStarS, torusAct_add_mk, htStarS]
  rcases cubic_int_even_or_odd a with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
  rcases cubic_int_even_or_odd b with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
  rcases cubic_int_even_or_odd c with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r0, by simp [reps], 1, by
      rw [torusAct_one]; exact hred r0 ⟨-p, -q, -r, Or.inl ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [r0]; linarith,
        by rw [hq] at hb; push_cast at hb ⊢; simp [r0]; linarith,
        by rw [hr] at hc; push_cast at hc ⊢; simp [r0]; linarith⟩⟩⟩
  · exact ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r1, by simp [reps], ⟨cubicS, hs⟩, by
      rw [← hs1]; exact hred (cubicS r1) ⟨-p, -q, -r - 1, Or.inl ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [r1, cubicS]; linarith,
        by rw [hq] at hb; push_cast at hb ⊢; simp [r1, cubicS]; linarith,
        by rw [hr] at hc; push_cast at hc ⊢; simp [r1, cubicS]; linarith⟩⟩⟩
  · exact ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r1, by simp [reps], ⟨cubicS, hs⟩ * ⟨cubicS, hs⟩, by
      rw [← hs2]; exact hred (cubicS (cubicS r1)) ⟨-p, -q - 1, -r, Or.inl ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [r1, cubicS]; linarith,
        by rw [hq] at hb; push_cast at hb ⊢; simp [r1, cubicS]; linarith,
        by rw [hr] at hc; push_cast at hc ⊢; simp [r1, cubicS]; linarith⟩⟩⟩
  · exact ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r1, by simp [reps], 1, by
      rw [torusAct_one]; exact hred r1 ⟨-p - 1, -q - 1, -r - 1, Or.inr ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [r1]; linarith,
        by rw [hq] at hb; push_cast at hb ⊢; simp [r1]; linarith,
        by rw [hr] at hc; push_cast at hc ⊢; simp [r1]; linarith⟩⟩⟩
  · exact ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r1, by simp [reps], 1, by
      rw [torusAct_one]; exact hred r1 ⟨-p - 1, -q, -r, Or.inl ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [r1]; linarith,
        by rw [hq] at hb; push_cast at hb ⊢; simp [r1]; linarith,
        by rw [hr] at hc; push_cast at hc ⊢; simp [r1]; linarith⟩⟩⟩
  · exact ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r1, by simp [reps], ⟨cubicS, hs⟩ * ⟨cubicS, hs⟩, by
      rw [← hs2]; exact hred (cubicS (cubicS r1)) ⟨-p - 1, -q - 1, -r - 1, Or.inr ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [r1, cubicS]; linarith,
        by rw [hq] at hb; push_cast at hb ⊢; simp [r1, cubicS]; linarith,
        by rw [hr] at hc; push_cast at hc ⊢; simp [r1, cubicS]; linarith⟩⟩⟩
  · exact ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r1, by simp [reps], ⟨cubicS, hs⟩, by
      rw [← hs1]; exact hred (cubicS r1) ⟨-p - 1, -q - 1, -r - 1, Or.inr ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [r1, cubicS]; linarith,
        by rw [hq] at hb; push_cast at hb ⊢; simp [r1, cubicS]; linarith,
        by rw [hr] at hc; push_cast at hc ⊢; simp [r1, cubicS]; linarith⟩⟩⟩
  · exact ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r0, by simp [reps], 1, by
      rw [torusAct_one]; exact hred r0 ⟨-p - 1, -q - 1, -r - 1, Or.inr ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [r0]; linarith,
        by rw [hq] at hb; push_cast at hb ⊢; simp [r0]; linarith,
        by rw [hr] at hc; push_cast at hc ⊢; simp [r0]; linarith⟩⟩⟩

/-- On `L_F`, `Fix_T(V_4)` has at most 4 points `{tStar + r0, tStar + r1, tStar + r2, tStar + r3}`. -/
private theorem cubic_V4_pts_LF {Γ : Subgroup (EucIsom 3)}
    (hLF : transLattice Γ = cubicLF)
    (hrx : cubicRx ∈ pointGroup Γ) (hry : cubicRy ∈ pointGroup Γ)
    {xStar : Euc 3}
    (htStarX : torusAct Γ ⟨cubicRx, hrx⟩ (QuotientAddGroup.mk xStar) = QuotientAddGroup.mk xStar)
    (htStarY : torusAct Γ ⟨cubicRy, hry⟩ (QuotientAddGroup.mk xStar) = QuotientAddGroup.mk xStar) :
    ∀ t : Torus Γ, torusAct Γ ⟨cubicRx, hrx⟩ t = t → torusAct Γ ⟨cubicRy, hry⟩ t = t →
      t = QuotientAddGroup.mk xStar ∨
      t = QuotientAddGroup.mk xStar + QuotientAddGroup.mk (WithLp.toLp 2 ![(1 : ℝ) / 4, 1 / 4, 1 / 4]) ∨
      t = QuotientAddGroup.mk xStar + QuotientAddGroup.mk (WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 1 / 2]) ∨
      t = QuotientAddGroup.mk xStar + QuotientAddGroup.mk (WithLp.toLp 2 ![(3 : ℝ) / 4, 3 / 4, 3 / 4]) := by
  intro t htx hty
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  let w : Euc 3 := x - xStar
  have hx : (QuotientAddGroup.mk x : Torus Γ) = QuotientAddGroup.mk xStar + QuotientAddGroup.mk w := by
    rw [← QuotientAddGroup.mk_add]; congr 1; dsimp only [w]; abel
  rw [hx] at htx hty ⊢
  have hwx := (torusAct_add_mk_eq_self_iff Γ ⟨cubicRx, hrx⟩ htStarX w).mp htx
  have hwy := (torusAct_add_mk_eq_self_iff Γ ⟨cubicRy, hry⟩ htStarY w).mp hty
  rw [hLF] at hwx hwy
  rcases hwx with ⟨a1, b, c, h10, h11, h12, ⟨tx, htx'⟩⟩
  rcases hwy with ⟨a, b2, c2, h20, h21, h22, ⟨ty, hty'⟩⟩
  change w 0 - w 0 = (a1 : ℝ) / 2 at h10
  change -w 1 - w 1 = (b : ℝ) / 2 at h11
  change -w 2 - w 2 = (c : ℝ) / 2 at h12
  change cubicRy w 0 - w 0 = (a : ℝ) / 2 at h20
  change cubicRy w 1 - w 1 = (b2 : ℝ) / 2 at h21
  change cubicRy w 2 - w 2 = (c2 : ℝ) / 2 at h22
  rw [(cubicRy_apply w).1] at h20; rw [(cubicRy_apply w).2.1] at h21; rw [(cubicRy_apply w).2.2] at h22
  have ha10 : a1 = 0 := by exact_mod_cast (by linarith : (a1 : ℝ) = 0)
  have hb20 : b2 = 0 := by exact_mod_cast (by linarith : (b2 : ℝ) = 0)
  have hcc2 : c = c2 := by exact_mod_cast (by linarith : (c : ℝ) = c2)
  have hred : ∀ u : Euc 3, w - u ∈ cubicLF →
      (QuotientAddGroup.mk xStar : Torus Γ) + QuotientAddGroup.mk w =
      QuotientAddGroup.mk xStar + QuotientAddGroup.mk u := fun u hu => by
    rw [add_right_inj, QuotientAddGroup.eq, hLF]
    have : -w + u = -(w - u) := by abel
    rw [this]; exact cubicLF.neg_mem hu
  rcases cubic_int_even_or_odd c with ⟨r, hr⟩ | ⟨r, hr⟩
  · rcases (⟨ty - r, by omega⟩ : ∃ p : ℤ, a = 2 * p) with ⟨p, hp⟩
    rcases (⟨tx - r, by omega⟩ : ∃ q : ℤ, b = 2 * q) with ⟨q, hq⟩
    rcases cubic_int_even_or_odd (-p + -q + -r) with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      have h0 : (QuotientAddGroup.mk xStar : Torus Γ) + QuotientAddGroup.mk w =
          QuotientAddGroup.mk xStar + QuotientAddGroup.mk (0 : Euc 3) :=
        hred 0 ⟨-p, -q, -r, by rw [hp] at h20; push_cast at h20 ⊢; simp; linarith,
          by rw [hq] at h11; push_cast at h11 ⊢; simp; linarith,
          by rw [hr] at h12; push_cast at h12 ⊢; simp; linarith, ⟨k, by omega⟩⟩
      simpa using h0
    · right; right; left
      exact hred _ ⟨-p - 1, -q - 1, -r - 1, by rw [hp] at h20; push_cast at h20 ⊢; simp; linarith,
        by rw [hq] at h11; push_cast at h11 ⊢; simp; linarith,
        by rw [hr] at h12; push_cast at h12 ⊢; simp; linarith, ⟨k - 1, by omega⟩⟩
  · rcases (⟨ty - r - 1, by omega⟩ : ∃ p : ℤ, a = 2 * p + 1) with ⟨p, hp⟩
    rcases (⟨tx - r - 1, by omega⟩ : ∃ q : ℤ, b = 2 * q + 1) with ⟨q, hq⟩
    rcases cubic_int_even_or_odd ((-p - 1) + (-q - 1) + (-r - 1)) with ⟨k, hk⟩ | ⟨k, hk⟩
    · right; left
      exact hred _ ⟨-p - 1, -q - 1, -r - 1, by rw [hp] at h20; push_cast at h20 ⊢; simp; linarith,
        by rw [hq] at h11; push_cast at h11 ⊢; simp; linarith,
        by rw [hr] at h12; push_cast at h12 ⊢; simp; linarith, ⟨k, by omega⟩⟩
    · right; right; right
      exact hred _ ⟨-p - 2, -q - 2, -r - 2, by rw [hp] at h20; push_cast at h20 ⊢; simp; linarith,
        by rw [hq] at h11; push_cast at h11 ⊢; simp; linarith,
        by rw [hr] at h12; push_cast at h12 ⊢; simp; linarith, ⟨k - 1, by omega⟩⟩

/-- On `L_P`, any `t ∈ Fix_T(V_4)` fixed by `s` with `t ≠ tStar` equals `tStar + (1/2, 1/2, 1/2)`. -/
private theorem cubic_V4_LP_other_s_fix {Γ : Subgroup (EucIsom 3)}
    (hLP : transLattice Γ = cubicLP)
    (hrx : cubicRx ∈ pointGroup Γ) (hry : cubicRy ∈ pointGroup Γ) (hs : cubicS ∈ pointGroup Γ)
    {xStar : Euc 3}
    (htStarX : torusAct Γ ⟨cubicRx, hrx⟩ (QuotientAddGroup.mk xStar) = QuotientAddGroup.mk xStar)
    (htStarY : torusAct Γ ⟨cubicRy, hry⟩ (QuotientAddGroup.mk xStar) = QuotientAddGroup.mk xStar)
    (htStarS : torusAct Γ ⟨cubicS, hs⟩ (QuotientAddGroup.mk xStar) = QuotientAddGroup.mk xStar)
    {t : Torus Γ} (htX : torusAct Γ ⟨cubicRx, hrx⟩ t = t) (htY : torusAct Γ ⟨cubicRy, hry⟩ t = t)
    (htS : torusAct Γ ⟨cubicS, hs⟩ t = t) (hne : t ≠ QuotientAddGroup.mk xStar) :
    t = QuotientAddGroup.mk xStar + QuotientAddGroup.mk (WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 1 / 2]) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  let w : Euc 3 := x - xStar
  have hx : (QuotientAddGroup.mk x : Torus Γ) = QuotientAddGroup.mk xStar + QuotientAddGroup.mk w := by
    rw [← QuotientAddGroup.mk_add]; congr 1; dsimp only [w]; abel
  rw [hx] at htX htY htS hne ⊢
  have hwx := (torusAct_add_mk_eq_self_iff Γ ⟨cubicRx, hrx⟩ htStarX w).mp htX
  have hwy := (torusAct_add_mk_eq_self_iff Γ ⟨cubicRy, hry⟩ htStarY w).mp htY
  have hws := (torusAct_add_mk_eq_self_iff Γ ⟨cubicS, hs⟩ htStarS w).mp htS
  rw [hLP] at hwx hwy hws
  rcases hwy 0 with ⟨a, ha⟩
  rcases hwx 1 with ⟨b, hb⟩
  rcases hwx 2 with ⟨c, hc⟩
  rcases hws 0 with ⟨d0, hd0⟩
  rcases hws 1 with ⟨d1, hd1⟩
  change cubicRy w 0 - w 0 = (a : ℝ) at ha; rw [(cubicRy_apply w).1] at ha
  change -w 1 - w 1 = (b : ℝ) at hb
  change -w 2 - w 2 = (c : ℝ) at hc
  change cubicS w 0 - w 0 = (d0 : ℝ) at hd0; rw [(cubicS_apply w).1] at hd0
  change cubicS w 1 - w 1 = (d1 : ℝ) at hd1; rw [(cubicS_apply w).2.1] at hd1
  have hab : a - b = 2 * d0 := by exact_mod_cast (by push_cast; linarith : ((a - b : ℤ) : ℝ) = ((2 * d0 : ℤ) : ℝ))
  have hbc : b - c = 2 * d1 := by exact_mod_cast (by push_cast; linarith : ((b - c : ℤ) : ℝ) = ((2 * d1 : ℤ) : ℝ))
  rcases cubic_int_even_or_odd a with ⟨p, hp⟩ | ⟨p, hp⟩
  · exfalso; apply hne
    have hq : ∃ q : ℤ, b = 2 * q := ⟨p - d0, by omega⟩
    have hr : ∃ r : ℤ, c = 2 * r := ⟨p - d0 - d1, by omega⟩
    rcases hq with ⟨q, hq⟩; rcases hr with ⟨r, hr⟩
    have hw0 : (QuotientAddGroup.mk w : Torus Γ) = 0 := by
      rw [QuotientAddGroup.eq_zero_iff, hLP]; intro i; fin_cases i
      · exact ⟨-p, by rw [hp] at ha; push_cast at ha ⊢; linarith⟩
      · exact ⟨-q, by rw [hq] at hb; push_cast at hb ⊢; linarith⟩
      · exact ⟨-r, by rw [hr] at hc; push_cast at hc ⊢; linarith⟩
    rw [hw0, add_zero]
  · have hq : ∃ q : ℤ, b = 2 * q + 1 := ⟨p - d0, by omega⟩
    have hr : ∃ r : ℤ, c = 2 * r + 1 := ⟨p - d0 - d1, by omega⟩
    rcases hq with ⟨q, hq⟩; rcases hr with ⟨r, hr⟩
    rw [add_right_inj, QuotientAddGroup.eq, hLP]
    intro i; fin_cases i
    · exact ⟨p + 1, by rw [hp] at ha; push_cast at ha ⊢; change -w 0 + 1 / 2 = _; linarith⟩
    · exact ⟨q + 1, by rw [hq] at hb; push_cast at hb ⊢; change -w 1 + 1 / 2 = _; linarith⟩
    · exact ⟨r + 1, by rw [hr] at hc; push_cast at hc ⊢; change -w 2 + 1 / 2 = _; linarith⟩

/-- If `g ∈ pointGroup Γ` maps the `s`-fixed point `tStar ∈ Fix_T(V_4)` to a distinct
`s`-fixed point in `Fix_T(V_4)`, then `Fix_T(V_4)` has at most `3` `G`-orbits. -/
private theorem cubic_V4_orbits_le3_of_merged_s_fix {Γ : Subgroup (EucIsom 3)}
    (hL : IsStdCubicLattice (transLattice Γ))
    (hrx : cubicRx ∈ pointGroup Γ) (hry : cubicRy ∈ pointGroup Γ) (hs : cubicS ∈ pointGroup Γ)
    {tStar : Torus Γ}
    (htStarX : torusAct Γ ⟨cubicRx, hrx⟩ tStar = tStar)
    (htStarY : torusAct Γ ⟨cubicRy, hry⟩ tStar = tStar)
    (htStarS : torusAct Γ ⟨cubicS, hs⟩ tStar = tStar)
    (g : pointGroup Γ)
    (hgX : torusAct Γ ⟨cubicRx, hrx⟩ (torusAct Γ g tStar) = torusAct Γ g tStar)
    (hgY : torusAct Γ ⟨cubicRy, hry⟩ (torusAct Γ g tStar) = torusAct Γ g tStar)
    (hgS : torusAct Γ ⟨cubicS, hs⟩ (torusAct Γ g tStar) = torusAct Γ g tStar)
    (hne : torusAct Γ g tStar ≠ tStar) :
    ∃ reps : List (Torus Γ), reps.length ≤ 3 ∧
      ∀ t : Torus Γ, torusAct Γ ⟨cubicRx, hrx⟩ t = t → torusAct Γ ⟨cubicRy, hry⟩ t = t →
        ∃ r ∈ reps, ∃ h : pointGroup Γ, t = torusAct Γ h r := by
  rcases hL with hLP | hLI | hLF
  · obtain ⟨xStar, rfl⟩ := QuotientAddGroup.mk_surjective tStar
    have hg111 := cubic_V4_LP_other_s_fix hLP hrx hry hs htStarX htStarY htStarS hgX hgY hgS hne
    let r000 : Euc 3 := WithLp.toLp 2 ![(0 : ℝ), 0, 0]
    let r100 : Euc 3 := WithLp.toLp 2 ![(1 : ℝ) / 2, 0, 0]
    let r110 : Euc 3 := WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 0]
    let reps : List (Torus Γ) :=
      [QuotientAddGroup.mk xStar,
       QuotientAddGroup.mk xStar + QuotientAddGroup.mk r100,
       QuotientAddGroup.mk xStar + QuotientAddGroup.mk r110]
    refine ⟨reps, by simp [reps], ?_⟩
    intro t htx hty
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
    let w : Euc 3 := x - xStar
    have hx : (QuotientAddGroup.mk x : Torus Γ) = QuotientAddGroup.mk xStar + QuotientAddGroup.mk w := by
      rw [← QuotientAddGroup.mk_add]; congr 1; dsimp only [w]; abel
    rw [hx] at htx hty ⊢
    have hwx := (torusAct_add_mk_eq_self_iff Γ ⟨cubicRx, hrx⟩ htStarX w).mp htx
    have hwy := (torusAct_add_mk_eq_self_iff Γ ⟨cubicRy, hry⟩ htStarY w).mp hty
    rw [hLP] at hwx hwy
    rcases hwy 0 with ⟨a, h0⟩; rcases hwx 1 with ⟨b, h1⟩; rcases hwx 2 with ⟨c, h2⟩
    change cubicRy w 0 - w 0 = (a : ℝ) at h0; rw [(cubicRy_apply w).1] at h0
    change -w 1 - w 1 = (b : ℝ) at h1; change -w 2 - w 2 = (c : ℝ) at h2
    have hred : ∀ u : Euc 3, w - u ∈ cubicLP →
        (QuotientAddGroup.mk xStar : Torus Γ) + QuotientAddGroup.mk w =
        QuotientAddGroup.mk xStar + QuotientAddGroup.mk u := fun u hu => by
      rw [add_right_inj, QuotientAddGroup.eq, hLP]
      have : -w + u = -(w - u) := by abel
      rw [this]; exact cubicLP.neg_mem hu
    have hs1 : ∀ u : Euc 3,
        (QuotientAddGroup.mk xStar : Torus Γ) + QuotientAddGroup.mk (cubicS u) =
        torusAct Γ ⟨cubicS, hs⟩ (QuotientAddGroup.mk xStar + QuotientAddGroup.mk u) := fun u => by
      rw [torusAct_add_mk, htStarS]
    have hs2 : ∀ u : Euc 3,
        (QuotientAddGroup.mk xStar : Torus Γ) + QuotientAddGroup.mk (cubicS (cubicS u)) =
        torusAct Γ (⟨cubicS, hs⟩ * ⟨cubicS, hs⟩) (QuotientAddGroup.mk xStar + QuotientAddGroup.mk u) := fun u => by
      rw [torusAct_mul, torusAct_add_mk, htStarS, torusAct_add_mk, htStarS]
    rcases cubic_int_even_or_odd a with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
    rcases cubic_int_even_or_odd b with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
    rcases cubic_int_even_or_odd c with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨QuotientAddGroup.mk xStar, by simp [reps], 1, ?_⟩
      rw [torusAct_one]
      have h0' := hred r000 (fun i => by
        fin_cases i
        · exact ⟨-p, by rw [hp] at h0; push_cast at h0 ⊢; simp [r000]; linarith⟩
        · exact ⟨-q, by rw [hq] at h1; push_cast at h1 ⊢; simp [r000]; linarith⟩
        · exact ⟨-r, by rw [hr] at h2; push_cast at h2 ⊢; simp [r000]; linarith⟩)
      have hr000 : (QuotientAddGroup.mk r000 : Torus Γ) = 0 := by
        rw [QuotientAddGroup.eq_zero_iff, hLP]; intro i; fin_cases i <;> exact ⟨0, by simp [r000]⟩
      rw [h0', hr000, add_zero]
    · refine ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r100, by simp [reps], ⟨cubicS, hs⟩, ?_⟩
      rw [← hs1]; apply hred; intro i; fin_cases i
      · exact ⟨-p, by rw [hp] at h0; push_cast at h0 ⊢; simp [r100, cubicS]; linarith⟩
      · exact ⟨-q, by rw [hq] at h1; push_cast at h1 ⊢; simp [r100, cubicS]; linarith⟩
      · exact ⟨-r - 1, by rw [hr] at h2; push_cast at h2 ⊢; simp [r100, cubicS]; linarith⟩
    · refine ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r100, by simp [reps], ⟨cubicS, hs⟩ * ⟨cubicS, hs⟩, ?_⟩
      rw [← hs2]; apply hred; intro i; fin_cases i
      · exact ⟨-p, by rw [hp] at h0; push_cast at h0 ⊢; simp [r100, cubicS]; linarith⟩
      · exact ⟨-q - 1, by rw [hq] at h1; push_cast at h1 ⊢; simp [r100, cubicS]; linarith⟩
      · exact ⟨-r, by rw [hr] at h2; push_cast at h2 ⊢; simp [r100, cubicS]; linarith⟩
    · refine ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r110, by simp [reps], ⟨cubicS, hs⟩ * ⟨cubicS, hs⟩, ?_⟩
      rw [← hs2]; apply hred; intro i; fin_cases i
      · exact ⟨-p, by rw [hp] at h0; push_cast at h0 ⊢; simp [r110, cubicS]; linarith⟩
      · exact ⟨-q - 1, by rw [hq] at h1; push_cast at h1 ⊢; simp [r110, cubicS]; linarith⟩
      · exact ⟨-r - 1, by rw [hr] at h2; push_cast at h2 ⊢; simp [r110, cubicS]; linarith⟩
    · refine ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r100, by simp [reps], 1, ?_⟩
      rw [torusAct_one]; apply hred; intro i; fin_cases i
      · exact ⟨-p - 1, by rw [hp] at h0; push_cast at h0 ⊢; simp [r100]; linarith⟩
      · exact ⟨-q, by rw [hq] at h1; push_cast at h1 ⊢; simp [r100]; linarith⟩
      · exact ⟨-r, by rw [hr] at h2; push_cast at h2 ⊢; simp [r100]; linarith⟩
    · refine ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r110, by simp [reps], ⟨cubicS, hs⟩, ?_⟩
      rw [← hs1]; apply hred; intro i; fin_cases i
      · exact ⟨-p - 1, by rw [hp] at h0; push_cast at h0 ⊢; simp [r110, cubicS]; linarith⟩
      · exact ⟨-q, by rw [hq] at h1; push_cast at h1 ⊢; simp [r110, cubicS]; linarith⟩
      · exact ⟨-r - 1, by rw [hr] at h2; push_cast at h2 ⊢; simp [r110, cubicS]; linarith⟩
    · refine ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r110, by simp [reps], 1, ?_⟩
      rw [torusAct_one]; apply hred; intro i; fin_cases i
      · exact ⟨-p - 1, by rw [hp] at h0; push_cast at h0 ⊢; simp [r110]; linarith⟩
      · exact ⟨-q - 1, by rw [hq] at h1; push_cast at h1 ⊢; simp [r110]; linarith⟩
      · exact ⟨-r, by rw [hr] at h2; push_cast at h2 ⊢; simp [r110]; linarith⟩
    · refine ⟨QuotientAddGroup.mk xStar, by simp [reps], g, ?_⟩
      rw [hg111]; apply hred; intro i; fin_cases i
      · exact ⟨-p - 1, by rw [hp] at h0; push_cast at h0 ⊢; simp; linarith⟩
      · exact ⟨-q - 1, by rw [hq] at h1; push_cast at h1 ⊢; simp; linarith⟩
      · exact ⟨-r - 1, by rw [hr] at h2; push_cast at h2 ⊢; simp; linarith⟩
  · rcases cubic_V4_orbits_LI_le2 hLI hrx hry hs htStarX htStarY htStarS with ⟨reps, hlen, hcov⟩
    exact ⟨reps, by omega, hcov⟩
  · obtain ⟨xStar, rfl⟩ := QuotientAddGroup.mk_surjective tStar
    let p0 : Torus Γ := QuotientAddGroup.mk xStar
    let p1 : Torus Γ := QuotientAddGroup.mk xStar + QuotientAddGroup.mk (WithLp.toLp 2 ![(1 : ℝ) / 4, 1 / 4, 1 / 4])
    let p2 : Torus Γ := QuotientAddGroup.mk xStar + QuotientAddGroup.mk (WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 1 / 2])
    let p3 : Torus Γ := QuotientAddGroup.mk xStar + QuotientAddGroup.mk (WithLp.toLp 2 ![(3 : ℝ) / 4, 3 / 4, 3 / 4])
    have hpts := cubic_V4_pts_LF hLF hrx hry htStarX htStarY
    rcases hpts (torusAct Γ g p0) hgX hgY with h0 | h1 | h2 | h3
    · exact absurd h0 hne
    · refine ⟨[p0, p2, p3], by simp, fun t htx hty => ?_⟩
      rcases hpts t htx hty with rfl | rfl | rfl | rfl
      · exact ⟨p0, by simp, 1, by rw [torusAct_one]⟩
      · exact ⟨p0, by simp, g, h1.symm⟩
      · exact ⟨p2, by simp, 1, by rw [torusAct_one]⟩
      · exact ⟨p3, by simp, 1, by rw [torusAct_one]⟩
    · refine ⟨[p0, p1, p3], by simp, fun t htx hty => ?_⟩
      rcases hpts t htx hty with rfl | rfl | rfl | rfl
      · exact ⟨p0, by simp, 1, by rw [torusAct_one]⟩
      · exact ⟨p1, by simp, 1, by rw [torusAct_one]⟩
      · exact ⟨p0, by simp, g, h2.symm⟩
      · exact ⟨p3, by simp, 1, by rw [torusAct_one]⟩
    · refine ⟨[p0, p1, p2], by simp, fun t htx hty => ?_⟩
      rcases hpts t htx hty with rfl | rfl | rfl | rfl
      · exact ⟨p0, by simp, 1, by rw [torusAct_one]⟩
      · exact ⟨p1, by simp, 1, by rw [torusAct_one]⟩
      · exact ⟨p2, by simp, 1, by rw [torusAct_one]⟩
      · exact ⟨p0, by simp, g, h3.symm⟩

/-- **Combined `V_4 ∪ (-I)` Orbit Bound:** when `-I ∈ pointGroup Γ` and `A_4 ≤ pointGroup Γ`,
`Nat.card (↥(S0_V4 ∪ S0_neg)) ≤ 4` on all three cubic Bravais lattices `L_P, L_I, L_F`. -/
private theorem cubic_V4_union_neg_orbits_le4 {Γ : Subgroup (EucIsom 3)}
    (hL : IsStdCubicLattice (transLattice Γ))
    (hrx : cubicRx ∈ pointGroup Γ) (hry : cubicRy ∈ pointGroup Γ)
    (hrz : cubicRz ∈ pointGroup Γ) (hs : cubicS ∈ pointGroup Γ)
    (hneg : negOrth 3 ∈ pointGroup Γ) :
    let Ω := Quotient (minSubtorusOrbitSetoid Γ)
    let S0_V4 : Set Ω := {ω | ∃ (t : Torus Γ) (htx : torusAct Γ ⟨cubicRx, hrx⟩ t = t)
      (hty : torusAct Γ ⟨cubicRy, hry⟩ t = t), ω = orbOfPoint Γ t (finrank_zero_of_V4 hrx hry htx hty)}
    let S0_neg : Set Ω := {ω | ∃ (t : Torus Γ) (ht : torusAct Γ ⟨negOrth 3, hneg⟩ t = t),
      ω = orbOfPoint Γ t (finrank_zero_of_neg hneg ht)}
    Finite Ω → Nat.card (↥(S0_V4 ∪ S0_neg)) ≤ 4 := by
  classical
  intro Ω S0_V4 S0_neg hfinΩ
  -- Step A: S0_neg \ Fix(V_4) has at most 2 orbits (A_4 has no index-2 subgroup, so 3 * card ≤ 8).
  let Pneg' : Set (Torus Γ) :=
    {t | torusAct Γ ⟨negOrth 3, hneg⟩ t = t ∧ ¬ (torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t)}
  let S0_neg' : Set Ω :=
    {ω | ∃ (t : Torus Γ) (ht : t ∈ Pneg'), ω = orbOfPoint Γ t (finrank_zero_of_neg hneg ht.1)}
  have hS0_neg'_le2 : Nat.card S0_neg' ≤ 2 := by
    rcases cubic_fixNeg_card_le_eight hL hneg with ⟨hPfin, hPcard⟩
    have hsub : Pneg' ⊆ {t | torusAct Γ ⟨negOrth 3, hneg⟩ t = t} := fun _ ht => ht.1
    have hP'fin : Pneg'.Finite := hPfin.subset hsub
    have hP'card : Nat.card Pneg' ≤ 8 := by
      have _ : Finite {t | torusAct Γ ⟨negOrth 3, hneg⟩ t = t} := hPfin.to_subtype
      exact (Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)).trans hPcard
    have hs_pres : ∀ t ∈ Pneg', torusAct Γ ⟨cubicS, hs⟩ t ∈ Pneg' := fun t ⟨htn, htV4⟩ => by
      refine ⟨by rw [← torusAct_mul, show (⟨negOrth 3, hneg⟩ : pointGroup Γ) * ⟨cubicS, hs⟩ =
        ⟨cubicS, hs⟩ * ⟨negOrth 3, hneg⟩ from Subtype.ext (negOrth_comm_cubic _), torusAct_mul, htn], ?_⟩
      rintro ⟨hx, hy⟩; apply htV4
      have h1 : (⟨cubicRx, hrx⟩ : pointGroup Γ) * ⟨cubicS, hs⟩ = ⟨cubicS, hs⟩ * ⟨cubicRy, hry⟩ :=
        Subtype.ext (by change cubicRx * cubicS = cubicS * (cubicS⁻¹ * cubicRx * cubicS); group)
      have h2 : (⟨cubicRy, hry⟩ : pointGroup Γ) * ⟨cubicS, hs⟩ = ⟨cubicS, hs⟩ * ⟨cubicRz, hrz⟩ :=
        Subtype.ext (by
          change (cubicS⁻¹ * cubicRx * cubicS) * cubicS = cubicS * (cubicS * cubicRx * cubicS⁻¹)
          have hsc : cubicS * cubicS = cubicS⁻¹ := eq_inv_of_mul_eq_one_left cubicS_cube
          calc cubicS⁻¹ * cubicRx * cubicS * cubicS = cubicS⁻¹ * cubicRx * (cubicS * cubicS) := by group
            _ = (cubicS * cubicS) * cubicRx * cubicS⁻¹ := by rw [hsc])
      have hty : torusAct Γ ⟨cubicRy, hry⟩ t = t := by
        have := congrArg (torusAct Γ ⟨cubicS, hs⟩⁻¹) hx
        rw [← torusAct_mul, ← torusAct_mul, mul_assoc, h1, ← mul_assoc, inv_mul_cancel, one_mul,
          torusAct_inv_apply] at this; exact this
      have htz : torusAct Γ ⟨cubicRz, hrz⟩ t = t := by
        have := congrArg (torusAct Γ ⟨cubicS, hs⟩⁻¹) hy
        rw [← torusAct_mul, ← torusAct_mul, mul_assoc, h2, ← mul_assoc, inv_mul_cancel, one_mul,
          torusAct_inv_apply] at this; exact this
      have htx : torusAct Γ ⟨cubicRx, hrx⟩ t = t := by
        have heq : (⟨cubicRx, hrx⟩ : pointGroup Γ) = ⟨cubicRz, hrz⟩ * ⟨cubicRy, hry⟩ :=
          Subtype.ext (by
            apply LinearIsometryEquiv.ext; intro v; ext k; fin_cases k <;>
            · change cubicRx v _ = cubicRz (cubicRy v) _
              simp [cubicRx_apply, cubicRy_apply, cubicRz_apply])
        rw [heq, torusAct_mul, hty, htz]
      exact ⟨htx, hty⟩
    have hV4_pres : ∀ (g : pointGroup Γ), (g = ⟨cubicRx, hrx⟩ ∨ g = ⟨cubicRy, hry⟩) →
        ∀ t ∈ Pneg', torusAct Γ g t ∈ Pneg' := fun g hg t ⟨htn, htV4⟩ => by
      have hcomm_x : g * ⟨cubicRx, hrx⟩ = ⟨cubicRx, hrx⟩ * g := Subtype.ext (by
        rcases hg with rfl | rfl
        · rfl
        · apply LinearIsometryEquiv.ext; intro v; ext k; fin_cases k <;>
          · change cubicRy (cubicRx v) _ = cubicRx (cubicRy v) _
            simp [cubicRx_apply, cubicRy_apply])
      have hcomm_y : g * ⟨cubicRy, hry⟩ = ⟨cubicRy, hry⟩ * g := Subtype.ext (by
        rcases hg with rfl | rfl
        · apply LinearIsometryEquiv.ext; intro v; ext k; fin_cases k <;>
          · change cubicRx (cubicRy v) _ = cubicRy (cubicRx v) _
            simp [cubicRx_apply, cubicRy_apply]
        · rfl)
      have hginv : g * g = 1 := Subtype.ext (by rcases hg with rfl | rfl; exact cubicRx_sq; exact cubicRy_sq)
      refine ⟨by rw [← torusAct_mul, show (⟨negOrth 3, hneg⟩ : pointGroup Γ) * g = g * ⟨negOrth 3, hneg⟩
        from Subtype.ext (negOrth_comm_cubic _), torusAct_mul, htn], ?_⟩
      rintro ⟨hx, hy⟩; apply htV4
      have hgg : torusAct Γ g (torusAct Γ g t) = t := by rw [← torusAct_mul, hginv, torusAct_one]
      refine ⟨?_, ?_⟩
      · have := congrArg (torusAct Γ g) hx
        rw [← torusAct_mul, hcomm_x, torusAct_mul, hgg] at this
        exact this
      · have := congrArg (torusAct Γ g) hy
        rw [← torusAct_mul, hcomm_y, torusAct_mul, hgg] at this
        exact this
    let gTrip : Torus Γ → Fin 3 → pointGroup Γ := fun t i =>
      if torusAct Γ ⟨cubicS, hs⟩ t = t then
        match i with | 0 => 1 | 1 => ⟨cubicRx, hrx⟩ | 2 => ⟨cubicRy, hry⟩
      else
        match i with | 0 => 1 | 1 => ⟨cubicS, hs⟩ | 2 => ⟨cubicS, hs⟩ * ⟨cubicS, hs⟩
    have h3 := card_zeroDim_sector_free_triple Pneg' hP'fin
      (fun t ht => finrank_zero_of_neg hneg ht.1) S0_neg'
      (fun ω ⟨t, ht, hω⟩ => ⟨t, ht, hω⟩) gTrip
      (fun t ht i => by
        dsimp only [gTrip]; split_ifs
        · fin_cases i
          · dsimp only; rw [torusAct_one]; exact ht
          · exact hV4_pres ⟨cubicRx, hrx⟩ (Or.inl rfl) t ht
          · exact hV4_pres ⟨cubicRy, hry⟩ (Or.inr rfl) t ht
        · fin_cases i
          · dsimp only; rw [torusAct_one]; exact ht
          · exact hs_pres t ht
          · dsimp only; rw [torusAct_mul]; exact hs_pres _ (hs_pres t ht))
      (fun t ht i j hij heq => by
        dsimp only [gTrip] at heq; split_ifs at heq with hst
        · have hnotx : torusAct Γ ⟨cubicRx, hrx⟩ t ≠ t := fun htx => ht.2 ⟨htx, by
            have h1 : (⟨cubicRy, hry⟩ : pointGroup Γ) * ⟨cubicS, hs⟩⁻¹ = ⟨cubicS, hs⟩⁻¹ * ⟨cubicRx, hrx⟩ :=
              Subtype.ext (by change (cubicS⁻¹ * cubicRx * cubicS) * cubicS⁻¹ = cubicS⁻¹ * cubicRx; group)
            have hsinv : torusAct Γ ⟨cubicS, hs⟩⁻¹ t = t := by
              conv_lhs => rw [← hst]; exact torusAct_inv_apply Γ ⟨cubicS, hs⟩ t
            calc torusAct Γ ⟨cubicRy, hry⟩ t = torusAct Γ ⟨cubicRy, hry⟩ (torusAct Γ ⟨cubicS, hs⟩⁻¹ t) := by rw [hsinv]
              _ = torusAct Γ ⟨cubicS, hs⟩⁻¹ (torusAct Γ ⟨cubicRx, hrx⟩ t) := by rw [← torusAct_mul, h1, torusAct_mul]
              _ = t := by rw [htx, hsinv]⟩
          have hnoty : torusAct Γ ⟨cubicRy, hry⟩ t ≠ t := fun hty => hnotx (by
            have h1 : (⟨cubicRx, hrx⟩ : pointGroup Γ) * ⟨cubicS, hs⟩ = ⟨cubicS, hs⟩ * ⟨cubicRy, hry⟩ :=
              Subtype.ext (by change cubicRx * cubicS = cubicS * (cubicS⁻¹ * cubicRx * cubicS); group)
            calc torusAct Γ ⟨cubicRx, hrx⟩ t = torusAct Γ ⟨cubicRx, hrx⟩ (torusAct Γ ⟨cubicS, hs⟩ t) := by rw [hst]
              _ = torusAct Γ ⟨cubicS, hs⟩ (torusAct Γ ⟨cubicRy, hry⟩ t) := by rw [← torusAct_mul, h1, torusAct_mul]
              _ = t := by rw [hty, hst])
          have hxy : torusAct Γ ⟨cubicRx, hrx⟩ t ≠ torusAct Γ ⟨cubicRy, hry⟩ t := fun h => hnoty (by
            have htz : torusAct Γ ⟨cubicRz, hrz⟩ t = t := by
              have hrz_eq : (⟨cubicRz, hrz⟩ : pointGroup Γ) = ⟨cubicRy, hry⟩ * ⟨cubicRx, hrx⟩ := Subtype.ext (by
                apply LinearIsometryEquiv.ext; intro v; ext k; fin_cases k <;>
                · change cubicRz v _ = cubicRy (cubicRx v) _
                  simp [cubicRx_apply, cubicRy_apply, cubicRz_apply])
              rw [hrz_eq, torusAct_mul, h, ← torusAct_mul, show (⟨cubicRy, hry⟩ : pointGroup Γ) * ⟨cubicRy, hry⟩ = 1
                from Subtype.ext cubicRy_sq, torusAct_one]
            have h2 : (⟨cubicRy, hry⟩ : pointGroup Γ) * ⟨cubicS, hs⟩ = ⟨cubicS, hs⟩ * ⟨cubicRz, hrz⟩ :=
              Subtype.ext (by
                change (cubicS⁻¹ * cubicRx * cubicS) * cubicS = cubicS * (cubicS * cubicRx * cubicS⁻¹)
                have hsc : cubicS * cubicS = cubicS⁻¹ := eq_inv_of_mul_eq_one_left cubicS_cube
                calc cubicS⁻¹ * cubicRx * cubicS * cubicS = cubicS⁻¹ * cubicRx * (cubicS * cubicS) := by group
                  _ = (cubicS * cubicS) * cubicRx * cubicS⁻¹ := by rw [hsc])
            calc torusAct Γ ⟨cubicRy, hry⟩ t = torusAct Γ ⟨cubicRy, hry⟩ (torusAct Γ ⟨cubicS, hs⟩ t) := by rw [hst]
              _ = torusAct Γ ⟨cubicS, hs⟩ (torusAct Γ ⟨cubicRz, hrz⟩ t) := by rw [← torusAct_mul, h2, torusAct_mul]
              _ = t := by rw [htz, hst])
          fin_cases i <;> fin_cases j <;> try exact hij rfl
          · dsimp only at heq; rw [torusAct_one] at heq; exact hnotx heq.symm
          · dsimp only at heq; rw [torusAct_one] at heq; exact hnoty heq.symm
          · dsimp only at heq; rw [torusAct_one] at heq; exact hnotx heq
          · exact hxy heq
          · dsimp only at heq; rw [torusAct_one] at heq; exact hnoty heq
          · exact hxy heq.symm
        · have hs3 : (⟨cubicS, hs⟩ : pointGroup Γ) * ⟨cubicS, hs⟩ * ⟨cubicS, hs⟩ = 1 := Subtype.ext cubicS_cube
          have hs2_ne : torusAct Γ (⟨cubicS, hs⟩ * ⟨cubicS, hs⟩) t ≠ t := fun h => hst (by
            have := congrArg (torusAct Γ ⟨cubicS, hs⟩) h
            rw [← torusAct_mul, ← mul_assoc, hs3, torusAct_one] at this; exact this.symm)
          have hs12_ne : torusAct Γ ⟨cubicS, hs⟩ t ≠ torusAct Γ (⟨cubicS, hs⟩ * ⟨cubicS, hs⟩) t := fun h => hst (by
            have := congrArg (torusAct Γ ⟨cubicS, hs⟩⁻¹) h
            rw [torusAct_inv_apply, ← torusAct_mul, ← mul_assoc, inv_mul_cancel, one_mul] at this
            exact this.symm)
          fin_cases i <;> fin_cases j <;> try exact hij rfl
          · dsimp only at heq; rw [torusAct_one] at heq; exact hst heq.symm
          · dsimp only at heq; rw [torusAct_one] at heq; exact hs2_ne heq.symm
          · dsimp only at heq; rw [torusAct_one] at heq; exact hst heq
          · exact hs12_ne heq
          · dsimp only at heq; rw [torusAct_one] at heq; exact hs2_ne heq
          · exact hs12_ne heq.symm)
    omega
  -- Helper: list of orbit reps for a subset of Ω
  have card_of_reps : ∀ (S : Set Ω) (reps : List (Torus Γ)),
      (∀ ω ∈ S, ∃ r ∈ reps, ∃ (hr0 : Module.finrank ℝ (pointFixSubspace (torusStab Γ r)) = 0),
        ω = orbOfPoint Γ r hr0) →
      Nat.card S ≤ reps.length := fun S reps hcov => by
    by_cases hS : S.Nonempty
    · rcases hS with ⟨ω₀, _⟩
      let f : Torus Γ → Ω := fun r =>
        if h : Module.finrank ℝ (pointFixSubspace (torusStab Γ r)) = 0 then orbOfPoint Γ r h else ω₀
      exact card_le_of_set_surj_list S reps f (fun ω hω => by
        rcases hcov ω hω with ⟨r, hr, hr0, rfl⟩
        exact ⟨r, hr, by dsimp only [f]; split_ifs; rfl⟩)
    · have hemp : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
      rw [hemp]; simp
  -- Step B: Split on whether Fix_T(V_4) ∩ Fix_T(-I) is nonempty.
  by_cases hboth : ∃ t₀ : Torus Γ,
      (torusAct Γ ⟨cubicRx, hrx⟩ t₀ = t₀ ∧ torusAct Γ ⟨cubicRy, hry⟩ t₀ = t₀) ∧
      torusAct Γ ⟨negOrth 3, hneg⟩ t₀ = t₀
  · rcases hboth with ⟨t₀, ⟨ht₀x, ht₀y⟩, ht₀n⟩
    rcases hL with hLP | hLI | hLF
    · -- L_P: Fix_T(-I) ⊆ Fix_T(V_4), so S0_V4 ∪ S0_neg = S0_V4 (card ≤ 4).
      have hsub : S0_neg ⊆ S0_V4 := by
        rintro ω ⟨t, htn, rfl⟩
        obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective t₀
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
        let w : Euc 3 := x - x₀
        have hx : (QuotientAddGroup.mk x : Torus Γ) = QuotientAddGroup.mk x₀ + QuotientAddGroup.mk w := by
          rw [← QuotientAddGroup.mk_add]; congr 1; dsimp only [w]; abel
        rw [hx] at htn
        have hwn := (torusAct_add_mk_eq_self_iff Γ ⟨negOrth 3, hneg⟩ ht₀n w).mp htn
        rw [hLP] at hwn
        have htx : torusAct Γ ⟨cubicRx, hrx⟩ (QuotientAddGroup.mk x) = QuotientAddGroup.mk x := by
          rw [hx]; apply (torusAct_add_mk_eq_self_iff Γ ⟨cubicRx, hrx⟩ ht₀x w).mpr
          rw [hLP]; intro i; fin_cases i
          · exact ⟨0, by change w 0 - w 0 = _; simp⟩
          · rcases hwn 1 with ⟨k, hk⟩; exact ⟨k, by change -w 1 - w 1 = _; exact hk⟩
          · rcases hwn 2 with ⟨k, hk⟩; exact ⟨k, by change -w 2 - w 2 = _; exact hk⟩
        have hty : torusAct Γ ⟨cubicRy, hry⟩ (QuotientAddGroup.mk x) = QuotientAddGroup.mk x := by
          rw [hx]; apply (torusAct_add_mk_eq_self_iff Γ ⟨cubicRy, hry⟩ ht₀y w).mpr
          rw [hLP]; intro i; fin_cases i
          · rcases hwn 0 with ⟨k, hk⟩; exact ⟨k, by change cubicRy w 0 - w 0 = _; rw [(cubicRy_apply w).1]; exact hk⟩
          · exact ⟨0, by change cubicRy w 1 - w 1 = _; rw [(cubicRy_apply w).2.1]; simp⟩
          · rcases hwn 2 with ⟨k, hk⟩; exact ⟨k, by change cubicRy w 2 - w 2 = _; rw [(cubicRy_apply w).2.2]; exact hk⟩
        exact ⟨QuotientAddGroup.mk x, htx, hty, rfl⟩
      have heq : S0_V4 ∪ S0_neg = S0_V4 := Set.union_eq_left.mpr hsub
      rw [heq]
      rcases (cubic_fixV4_exists_s_fix_and_orbits (Or.inl hLP) hrx hry hs ht₀x ht₀y).2 with ⟨reps, hlen, hcov⟩
      exact (card_of_reps S0_V4 reps (fun ω ⟨t, htx, hty, hω⟩ => by
        rcases hcov t ⟨htx, hty⟩ with ⟨r, hr, g, rfl⟩
        have hr0 : Module.finrank ℝ (pointFixSubspace (torusStab Γ r)) = 0 := by
          have ht0 := finrank_zero_of_V4 hrx hry htx hty
          rw [torusStab_torusAct, (pointFixSubspace_conj g _).2] at ht0; exact ht0
        exact ⟨r, hr, hr0, by rw [hω, orbOfPoint_torusAct Γ g r hr0]⟩)).trans hlen
    · -- L_I: S0_V4 ≤ 2 and S0_neg' ≤ 2, total ≤ 4!
      rcases (cubic_fixV4_exists_s_fix_and_orbits (Or.inr (Or.inl hLI)) hrx hry hs ht₀x ht₀y).1 with
        ⟨tStar, ⟨htStarX, htStarY⟩, htStarS⟩
      rcases cubic_V4_orbits_LI_le2 hLI hrx hry hs htStarX htStarY htStarS with ⟨reps, hlen, hcov⟩
      have hV4_le2 : Nat.card S0_V4 ≤ 2 :=
        (card_of_reps S0_V4 reps (fun ω ⟨t, htx, hty, hω⟩ => by
          rcases hcov t htx hty with ⟨r, hr, g, rfl⟩
          have hr0 : Module.finrank ℝ (pointFixSubspace (torusStab Γ r)) = 0 := by
            have ht0 := finrank_zero_of_V4 hrx hry htx hty
            rw [torusStab_torusAct, (pointFixSubspace_conj g _).2] at ht0; exact ht0
          exact ⟨r, hr, hr0, by rw [hω, orbOfPoint_torusAct Γ g r hr0]⟩)).trans hlen
      have hsub : S0_V4 ∪ S0_neg ⊆ S0_V4 ∪ S0_neg' := by
        rintro ω (hV4 | ⟨t, htn, rfl⟩)
        · exact Or.inl hV4
        · by_cases htv : torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t
          · exact Or.inl ⟨t, htv.1, htv.2, rfl⟩
          · exact Or.inr ⟨t, ⟨htn, htv⟩, rfl⟩
      have hle_sub : Nat.card (↥(S0_V4 ∪ S0_neg)) ≤ Nat.card (↥(S0_V4 ∪ S0_neg')) :=
        Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
      have hU := card_set_union_le S0_V4 S0_neg'
      omega
    · -- L_F: t₀ ∈ Fix(V_4) ∩ Fix(-I) is automatically fixed by s, and 4 reps cover V4Fix ∪ NegFix!
      obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective t₀
      have ht₀S : torusAct Γ ⟨cubicS, hs⟩ (QuotientAddGroup.mk x₀) = QuotientAddGroup.mk x₀ := by
        have hpts := cubic_V4_pts_LF hLF hrx hry ht₀x ht₀y
        have h1_not_neg : torusAct Γ ⟨negOrth 3, hneg⟩
            (QuotientAddGroup.mk x₀ + QuotientAddGroup.mk (WithLp.toLp 2 ![(1 : ℝ) / 4, 1 / 4, 1 / 4])) ≠
            QuotientAddGroup.mk x₀ + QuotientAddGroup.mk (WithLp.toLp 2 ![(1 : ℝ) / 4, 1 / 4, 1 / 4]) := by
          intro h
          have hmem := (torusAct_add_mk_eq_self_iff Γ ⟨negOrth 3, hneg⟩ ht₀n _).mp h
          rw [hLF] at hmem; rcases hmem with ⟨a, b, c, ha, hb, hc, ⟨k, hk⟩⟩
          change -(1 / 4 : ℝ) - 1 / 4 = a / 2 at ha
          change -(1 / 4 : ℝ) - 1 / 4 = b / 2 at hb
          change -(1 / 4 : ℝ) - 1 / 4 = c / 2 at hc
          have ha' : a = -1 := by exact_mod_cast (by linarith : (a : ℝ) = -1)
          have hb' : b = -1 := by exact_mod_cast (by linarith : (b : ℝ) = -1)
          have hc' : c = -1 := by exact_mod_cast (by linarith : (c : ℝ) = -1)
          omega
        have h3_not_neg : torusAct Γ ⟨negOrth 3, hneg⟩
            (QuotientAddGroup.mk x₀ + QuotientAddGroup.mk (WithLp.toLp 2 ![(3 : ℝ) / 4, 3 / 4, 3 / 4])) ≠
            QuotientAddGroup.mk x₀ + QuotientAddGroup.mk (WithLp.toLp 2 ![(3 : ℝ) / 4, 3 / 4, 3 / 4]) := by
          intro h
          have hmem := (torusAct_add_mk_eq_self_iff Γ ⟨negOrth 3, hneg⟩ ht₀n _).mp h
          rw [hLF] at hmem; rcases hmem with ⟨a, b, c, ha, hb, hc, ⟨k, hk⟩⟩
          change -(3 / 4 : ℝ) - 3 / 4 = a / 2 at ha
          change -(3 / 4 : ℝ) - 3 / 4 = b / 2 at hb
          change -(3 / 4 : ℝ) - 3 / 4 = c / 2 at hc
          have ha' : a = -3 := by exact_mod_cast (by linarith : (a : ℝ) = -3)
          have hb' : b = -3 := by exact_mod_cast (by linarith : (b : ℝ) = -3)
          have hc' : c = -3 := by exact_mod_cast (by linarith : (c : ℝ) = -3)
          omega
        have hs_mem : ∀ t : Torus Γ,
            (torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t ∧
              torusAct Γ ⟨negOrth 3, hneg⟩ t = t) →
            (torusAct Γ ⟨cubicRx, hrx⟩ (torusAct Γ ⟨cubicS, hs⟩ t) = torusAct Γ ⟨cubicS, hs⟩ t ∧
             torusAct Γ ⟨cubicRy, hry⟩ (torusAct Γ ⟨cubicS, hs⟩ t) = torusAct Γ ⟨cubicS, hs⟩ t ∧
             torusAct Γ ⟨negOrth 3, hneg⟩ (torusAct Γ ⟨cubicS, hs⟩ t) = torusAct Γ ⟨cubicS, hs⟩ t) := by
          rintro t ⟨hx, hy, hn⟩
          have hrz_fix : torusAct Γ ⟨cubicRz, hrz⟩ t = t := by
            have heq : (⟨cubicRz, hrz⟩ : pointGroup Γ) = ⟨cubicRx, hrx⟩ * ⟨cubicRy, hry⟩ := Subtype.ext (by
              apply LinearIsometryEquiv.ext; intro v; ext k; fin_cases k <;>
              · change cubicRz v _ = cubicRx (cubicRy v) _
                simp [cubicRx_apply, cubicRy_apply, cubicRz_apply])
            rw [heq, torusAct_mul, hy, hx]
          refine ⟨?_, ?_, ?_⟩
          · have h1 : (⟨cubicRx, hrx⟩ : pointGroup Γ) * ⟨cubicS, hs⟩ = ⟨cubicS, hs⟩ * ⟨cubicRy, hry⟩ :=
              Subtype.ext (by change cubicRx * cubicS = cubicS * (cubicS⁻¹ * cubicRx * cubicS); group)
            rw [← torusAct_mul, h1, torusAct_mul, hy]
          · have h2 : (⟨cubicRy, hry⟩ : pointGroup Γ) * ⟨cubicS, hs⟩ = ⟨cubicS, hs⟩ * ⟨cubicRz, hrz⟩ :=
              Subtype.ext (by
                change (cubicS⁻¹ * cubicRx * cubicS) * cubicS = cubicS * (cubicS * cubicRx * cubicS⁻¹)
                have hsc : cubicS * cubicS = cubicS⁻¹ := eq_inv_of_mul_eq_one_left cubicS_cube
                calc cubicS⁻¹ * cubicRx * cubicS * cubicS = cubicS⁻¹ * cubicRx * (cubicS * cubicS) := by group
                  _ = (cubicS * cubicS) * cubicRx * cubicS⁻¹ := by rw [hsc])
            rw [← torusAct_mul, h2, torusAct_mul, hrz_fix]
          · rw [← torusAct_mul, show (⟨negOrth 3, hneg⟩ : pointGroup Γ) * ⟨cubicS, hs⟩ =
              ⟨cubicS, hs⟩ * ⟨negOrth 3, hneg⟩ from Subtype.ext (negOrth_comm_cubic _), torusAct_mul, hn]
        have hs1 := hs_mem (QuotientAddGroup.mk x₀) ⟨ht₀x, ht₀y, ht₀n⟩
        have hs2 := hs_mem _ hs1
        have honly2 : ∀ t : Torus Γ,
            (torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t ∧
              torusAct Γ ⟨negOrth 3, hneg⟩ t = t) →
            t = QuotientAddGroup.mk x₀ ∨
            t = QuotientAddGroup.mk x₀ + QuotientAddGroup.mk (WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 1 / 2]) := by
          rintro t ⟨hx, hy, hn⟩
          rcases hpts t hx hy with h0 | h1 | h2 | h3
          · exact Or.inl h0
          · rw [h1] at hn; exact absurd hn h1_not_neg
          · exact Or.inr h2
          · rw [h3] at hn; exact absurd hn h3_not_neg
        rcases honly2 _ hs1 with h10 | h12
        · exact h10
        · rcases honly2 _ hs2 with h20 | h22
          · have := congrArg (torusAct Γ ⟨cubicS, hs⟩) h20
            rw [← torusAct_mul, ← torusAct_mul, show (⟨cubicS, hs⟩ : pointGroup Γ) * ⟨cubicS, hs⟩ * ⟨cubicS, hs⟩ = 1
              from Subtype.ext cubicS_cube, torusAct_one] at this
            exact this.symm
          · rw [← h12] at h22
            have := congrArg (torusAct Γ ⟨cubicS, hs⟩⁻¹) h22
            rw [torusAct_inv_apply, torusAct_inv_apply] at this; exact this
      let r1 : Euc 3 := WithLp.toLp 2 ![(1 : ℝ) / 4, 1 / 4, 1 / 4]
      let r2 : Euc 3 := WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 1 / 2]
      let r4 : Euc 3 := WithLp.toLp 2 ![(1 : ℝ) / 4, 1 / 4, 0]
      let reps : List (Torus Γ) :=
        [QuotientAddGroup.mk x₀,
         QuotientAddGroup.mk x₀ + QuotientAddGroup.mk r1,
         QuotientAddGroup.mk x₀ + QuotientAddGroup.mk r2,
         QuotientAddGroup.mk x₀ + QuotientAddGroup.mk r4]
      have hcov_all : ∀ t : Torus Γ,
          ((torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t) ∨
            torusAct Γ ⟨negOrth 3, hneg⟩ t = t) →
          ∃ r ∈ reps, ∃ g : pointGroup Γ, t = torusAct Γ g r := by
        intro t ht
        rcases ht with ⟨htx, hty⟩ | htn
        · rcases cubic_V4_pts_LF hLF hrx hry ht₀x ht₀y t htx hty with rfl | rfl | rfl | rfl
          · exact ⟨QuotientAddGroup.mk x₀, by simp [reps], 1, by rw [torusAct_one]⟩
          · exact ⟨QuotientAddGroup.mk x₀ + QuotientAddGroup.mk r1, by simp [reps], 1, by rw [torusAct_one]⟩
          · exact ⟨QuotientAddGroup.mk x₀ + QuotientAddGroup.mk r2, by simp [reps], 1, by rw [torusAct_one]⟩
          · refine ⟨QuotientAddGroup.mk x₀ + QuotientAddGroup.mk r1, by simp [reps], ⟨negOrth 3, hneg⟩, ?_⟩
            rw [torusAct_add_mk, ht₀n, add_right_inj, QuotientAddGroup.eq, hLF]
            exact ⟨-2, -2, -2, by change -(3 / 4 : ℝ) + -(1 / 4) = _; norm_num,
              by change -(3 / 4 : ℝ) + -(1 / 4) = _; norm_num,
              by change -(3 / 4 : ℝ) + -(1 / 4) = _; norm_num, ⟨-3, by omega⟩⟩
        · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
          let w : Euc 3 := x - x₀
          have hx : (QuotientAddGroup.mk x : Torus Γ) = QuotientAddGroup.mk x₀ + QuotientAddGroup.mk w := by
            rw [← QuotientAddGroup.mk_add]; congr 1; dsimp only [w]; abel
          rw [hx] at htn ⊢
          have hwn := (torusAct_add_mk_eq_self_iff Γ ⟨negOrth 3, hneg⟩ ht₀n w).mp htn
          rw [hLF] at hwn
          rcases hwn with ⟨a0, b0, c0, ha0, hb0, hc0, ⟨k0, hk0⟩⟩
          change -w 0 - w 0 = (a0 : ℝ) / 2 at ha0
          change -w 1 - w 1 = (b0 : ℝ) / 2 at hb0
          change -w 2 - w 2 = (c0 : ℝ) / 2 at hc0
          let a : ℤ := -a0; let b : ℤ := -b0; let c : ℤ := -c0
          have ha : 4 * w 0 = (a : ℝ) := by dsimp only [a]; push_cast; linarith
          have hb : 4 * w 1 = (b : ℝ) := by dsimp only [b]; push_cast; linarith
          have hc : 4 * w 2 = (c : ℝ) := by dsimp only [c]; push_cast; linarith
          have habc_even : a + b + c = 2 * (-k0) := by dsimp only [a, b, c]; omega
          have hred : ∀ u : Euc 3, w - u ∈ cubicLF →
              (QuotientAddGroup.mk x₀ : Torus Γ) + QuotientAddGroup.mk w =
              QuotientAddGroup.mk x₀ + QuotientAddGroup.mk u := fun u hu => by
            rw [add_right_inj, QuotientAddGroup.eq, hLF]
            have : -w + u = -(w - u) := by abel
            rw [this]; exact cubicLF.neg_mem hu
          have hact : ∀ (g : pointGroup Γ), torusAct Γ g (QuotientAddGroup.mk x₀) = QuotientAddGroup.mk x₀ →
              ∀ u : Euc 3, (QuotientAddGroup.mk x₀ : Torus Γ) + QuotientAddGroup.mk (g.1 u) =
              torusAct Γ g (QuotientAddGroup.mk x₀ + QuotientAddGroup.mk u) := fun g hg u => by
            rw [torusAct_add_mk, hg]
          have hs2_fix : torusAct Γ (⟨cubicS, hs⟩ * ⟨cubicS, hs⟩) (QuotientAddGroup.mk x₀) = QuotientAddGroup.mk x₀ := by
            rw [torusAct_mul, ht₀S, ht₀S]
          have hsrx_fix : torusAct Γ (⟨cubicS, hs⟩ * ⟨cubicRx, hrx⟩) (QuotientAddGroup.mk x₀) = QuotientAddGroup.mk x₀ := by
            rw [torusAct_mul, ht₀x, ht₀S]
          have hs2rx_fix : torusAct Γ (⟨cubicS, hs⟩ * ⟨cubicS, hs⟩ * ⟨cubicRx, hrx⟩) (QuotientAddGroup.mk x₀) =
              QuotientAddGroup.mk x₀ := by
            rw [torusAct_mul, ht₀x, hs2_fix]
          rcases cubic_int_even_or_odd a with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
          rcases cubic_int_even_or_odd b with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
          rcases cubic_int_even_or_odd c with ⟨r, hr⟩ | ⟨r, hr⟩
          · -- (even, even, even)
            rcases cubic_int_even_or_odd (p + q + r) with ⟨m, hm⟩ | ⟨m, hm⟩
            · refine ⟨QuotientAddGroup.mk x₀, by simp [reps], 1, ?_⟩
              rw [torusAct_one]
              have h0 := hred 0 ⟨p, q, r, by rw [hp] at ha; push_cast at ha ⊢; simp; linarith,
                by rw [hq] at hb; push_cast at hb ⊢; simp; linarith,
                by rw [hr] at hc; push_cast at hc ⊢; simp; linarith, ⟨m, by omega⟩⟩
              simpa using h0
            · refine ⟨QuotientAddGroup.mk x₀ + QuotientAddGroup.mk r2, by simp [reps], 1, ?_⟩
              rw [torusAct_one]; exact hred r2 ⟨p - 1, q - 1, r - 1,
                by rw [hp] at ha; push_cast at ha ⊢; simp [r2]; linarith,
                by rw [hq] at hb; push_cast at hb ⊢; simp [r2]; linarith,
                by rw [hr] at hc; push_cast at hc ⊢; simp [r2]; linarith, ⟨m - 1, by omega⟩⟩
          · omega
          · omega
          · -- (even, odd, odd) -> s^2(r4) = (0, 1/4, 1/4), s^2(rx(r4)) = (0, 1/4, -1/4)
            rcases cubic_int_even_or_odd (p + q + r) with ⟨m, hm⟩ | ⟨m, hm⟩
            · refine ⟨QuotientAddGroup.mk x₀ + QuotientAddGroup.mk r4, by simp [reps],
                ⟨cubicS, hs⟩ * ⟨cubicS, hs⟩, ?_⟩
              rw [← hact _ hs2_fix r4]; exact hred _ ⟨p, q, r,
                by rw [hp] at ha; push_cast at ha ⊢; change w 0 - cubicS (cubicS r4) 0 = _; simp [r4, cubicS_apply]; linarith,
                by rw [hq] at hb; push_cast at hb ⊢; change w 1 - cubicS (cubicS r4) 1 = _; simp [r4, cubicS_apply]; linarith,
                by rw [hr] at hc; push_cast at hc ⊢; change w 2 - cubicS (cubicS r4) 2 = _; simp [r4, cubicS_apply]; linarith,
                ⟨m, by omega⟩⟩
            · refine ⟨QuotientAddGroup.mk x₀ + QuotientAddGroup.mk r4, by simp [reps],
                ⟨cubicS, hs⟩ * ⟨cubicS, hs⟩ * ⟨cubicRx, hrx⟩, ?_⟩
              rw [← hact _ hs2rx_fix r4]; exact hred _ ⟨p, q, r + 1,
                by rw [hp] at ha; push_cast at ha ⊢; change w 0 - cubicS (cubicS (cubicRx r4)) 0 = _; simp [r4, cubicS_apply, cubicRx_apply]; linarith,
                by rw [hq] at hb; push_cast at hb ⊢; change w 1 - cubicS (cubicS (cubicRx r4)) 1 = _; simp [r4, cubicS_apply, cubicRx_apply]; linarith,
                by rw [hr] at hc; push_cast at hc ⊢; change w 2 - cubicS (cubicS (cubicRx r4)) 2 = _; simp [r4, cubicS_apply, cubicRx_apply]; linarith,
                ⟨m + 1, by omega⟩⟩
          · omega
          · -- (odd, even, odd) -> s(r4) = (1/4, 0, 1/4), s(rx(r4)) = (-1/4, 0, 1/4)
            rcases cubic_int_even_or_odd (p + q + r) with ⟨m, hm⟩ | ⟨m, hm⟩
            · refine ⟨QuotientAddGroup.mk x₀ + QuotientAddGroup.mk r4, by simp [reps], ⟨cubicS, hs⟩, ?_⟩
              rw [← hact _ ht₀S r4]; exact hred _ ⟨p, q, r,
                by rw [hp] at ha; push_cast at ha ⊢; change w 0 - cubicS r4 0 = _; simp [r4, cubicS_apply]; linarith,
                by rw [hq] at hb; push_cast at hb ⊢; change w 1 - cubicS r4 1 = _; simp [r4, cubicS_apply]; linarith,
                by rw [hr] at hc; push_cast at hc ⊢; change w 2 - cubicS r4 2 = _; simp [r4, cubicS_apply]; linarith,
                ⟨m, by omega⟩⟩
            · refine ⟨QuotientAddGroup.mk x₀ + QuotientAddGroup.mk r4, by simp [reps],
                ⟨cubicS, hs⟩ * ⟨cubicRx, hrx⟩, ?_⟩
              rw [← hact _ hsrx_fix r4]; exact hred _ ⟨p + 1, q, r,
                by rw [hp] at ha; push_cast at ha ⊢; change w 0 - cubicS (cubicRx r4) 0 = _; simp [r4, cubicS_apply, cubicRx_apply]; linarith,
                by rw [hq] at hb; push_cast at hb ⊢; change w 1 - cubicS (cubicRx r4) 1 = _; simp [r4, cubicS_apply, cubicRx_apply]; linarith,
                by rw [hr] at hc; push_cast at hc ⊢; change w 2 - cubicS (cubicRx r4) 2 = _; simp [r4, cubicS_apply, cubicRx_apply]; linarith,
                ⟨m + 1, by omega⟩⟩
          · -- (odd, odd, even) -> r4 = (1/4, 1/4, 0), rx(r4) = (1/4, -1/4, 0)
            rcases cubic_int_even_or_odd (p + q + r) with ⟨m, hm⟩ | ⟨m, hm⟩
            · refine ⟨QuotientAddGroup.mk x₀ + QuotientAddGroup.mk r4, by simp [reps], 1, ?_⟩
              rw [torusAct_one]; exact hred r4 ⟨p, q, r,
                by rw [hp] at ha; push_cast at ha ⊢; simp [r4]; linarith,
                by rw [hq] at hb; push_cast at hb ⊢; simp [r4]; linarith,
                by rw [hr] at hc; push_cast at hc ⊢; simp [r4]; linarith, ⟨m, by omega⟩⟩
            · refine ⟨QuotientAddGroup.mk x₀ + QuotientAddGroup.mk r4, by simp [reps], ⟨cubicRx, hrx⟩, ?_⟩
              rw [← hact _ ht₀x r4]; exact hred _ ⟨p, q + 1, r,
                by rw [hp] at ha; push_cast at ha ⊢; change w 0 - cubicRx r4 0 = _; simp [r4, cubicRx_apply]; linarith,
                by rw [hq] at hb; push_cast at hb ⊢; change w 1 - cubicRx r4 1 = _; simp [r4, cubicRx_apply]; linarith,
                by rw [hr] at hc; push_cast at hc ⊢; change w 2 - cubicRx r4 2 = _; simp [r4, cubicRx_apply]; linarith,
                ⟨m + 1, by omega⟩⟩
          · omega
      exact (card_of_reps (S0_V4 ∪ S0_neg) reps (fun ω hω => by
        rcases hω with ⟨t, htx, hty, rfl⟩ | ⟨t, htn, rfl⟩
        · rcases hcov_all t (Or.inl ⟨htx, hty⟩) with ⟨r, hr, g, rfl⟩
          have hr0 : Module.finrank ℝ (pointFixSubspace (torusStab Γ r)) = 0 := by
            have ht0 := finrank_zero_of_V4 hrx hry htx hty
            rw [torusStab_torusAct, (pointFixSubspace_conj g _).2] at ht0; exact ht0
          exact ⟨r, hr, hr0, orbOfPoint_torusAct Γ g r hr0 _⟩
        · rcases hcov_all t (Or.inr htn) with ⟨r, hr, g, rfl⟩
          have hr0 : Module.finrank ℝ (pointFixSubspace (torusStab Γ r)) = 0 := by
            have ht0 := finrank_zero_of_neg hneg htn
            rw [torusStab_torusAct, (pointFixSubspace_conj g _).2] at ht0; exact ht0
          exact ⟨r, hr, hr0, orbOfPoint_torusAct Γ g r hr0 _⟩)).trans (by simp [reps])
  · -- Fix_T(V_4) ∩ Fix_T(-I) = ∅: S0_neg = S0_neg' ≤ 2, and S0_V4 ≤ 2!
    push Not at hboth
    have hneg_le2 : Nat.card S0_neg ≤ 2 := by
      have hsub : S0_neg ⊆ S0_neg' := by
        rintro ω ⟨t, htn, rfl⟩
        exact ⟨t, ⟨htn, fun htv => hboth t htv htn⟩, rfl⟩
      exact (Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)).trans hS0_neg'_le2
    have hV4_le2 : Nat.card S0_V4 ≤ 2 := by
      by_cases hV4 : ∃ t₀ : Torus Γ, torusAct Γ ⟨cubicRx, hrx⟩ t₀ = t₀ ∧ torusAct Γ ⟨cubicRy, hry⟩ t₀ = t₀
      · rcases hV4 with ⟨t₀, ht₀x, ht₀y⟩
        rcases (cubic_fixV4_exists_s_fix_and_orbits hL hrx hry hs ht₀x ht₀y).1 with
          ⟨tStar, ⟨htStarX, htStarY⟩, htStarS⟩
        rcases hL with hLP | hLI | hLF
        · -- L_P: (-I)(tStar) = tStar + (1/2,1/2,1/2), merging 4 s-orbits into 2!
          obtain ⟨xStar, rfl⟩ := QuotientAddGroup.mk_surjective tStar
          have hneg_pres_X : torusAct Γ ⟨cubicRx, hrx⟩ (torusAct Γ ⟨negOrth 3, hneg⟩ (QuotientAddGroup.mk xStar)) =
              torusAct Γ ⟨negOrth 3, hneg⟩ (QuotientAddGroup.mk xStar) := by
            rw [← torusAct_mul, show (⟨cubicRx, hrx⟩ : pointGroup Γ) * ⟨negOrth 3, hneg⟩ =
              ⟨negOrth 3, hneg⟩ * ⟨cubicRx, hrx⟩ from Subtype.ext (negOrth_comm_cubic _).symm, torusAct_mul, htStarX]
          have hneg_pres_Y : torusAct Γ ⟨cubicRy, hry⟩ (torusAct Γ ⟨negOrth 3, hneg⟩ (QuotientAddGroup.mk xStar)) =
              torusAct Γ ⟨negOrth 3, hneg⟩ (QuotientAddGroup.mk xStar) := by
            rw [← torusAct_mul, show (⟨cubicRy, hry⟩ : pointGroup Γ) * ⟨negOrth 3, hneg⟩ =
              ⟨negOrth 3, hneg⟩ * ⟨cubicRy, hry⟩ from Subtype.ext (negOrth_comm_cubic _).symm, torusAct_mul, htStarY]
          have hneg_pres_S : torusAct Γ ⟨cubicS, hs⟩ (torusAct Γ ⟨negOrth 3, hneg⟩ (QuotientAddGroup.mk xStar)) =
              torusAct Γ ⟨negOrth 3, hneg⟩ (QuotientAddGroup.mk xStar) := by
            rw [← torusAct_mul, show (⟨cubicS, hs⟩ : pointGroup Γ) * ⟨negOrth 3, hneg⟩ =
              ⟨negOrth 3, hneg⟩ * ⟨cubicS, hs⟩ from Subtype.ext (negOrth_comm_cubic _).symm, torusAct_mul, htStarS]
          have hneg111 := cubic_V4_LP_other_s_fix hLP hrx hry hs htStarX htStarY htStarS
            hneg_pres_X hneg_pres_Y hneg_pres_S (hboth _ ⟨htStarX, htStarY⟩)
          let r100 : Euc 3 := WithLp.toLp 2 ![(1 : ℝ) / 2, 0, 0]
          let r110 : Euc 3 := WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 0]
          let reps : List (Torus Γ) :=
            [QuotientAddGroup.mk xStar, QuotientAddGroup.mk xStar + QuotientAddGroup.mk r100]
          have hr110_orb : QuotientAddGroup.mk xStar + QuotientAddGroup.mk r110 =
              torusAct Γ (⟨cubicS, hs⟩ * ⟨negOrth 3, hneg⟩)
                (QuotientAddGroup.mk xStar + QuotientAddGroup.mk r100) := by
            rw [torusAct_mul, torusAct_add_mk, hneg111, torusAct_add_mk, torusAct_add_mk,
              htStarS, add_assoc, add_right_inj, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq, hLP]
            intro i; fin_cases i <;> dsimp only
            · exact ⟨0, by change -(r110 0) + (cubicS (WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 1 / 2]) 0 + cubicS (-r100) 0) = _; simp [r110, r100, cubicS_apply]⟩
            · exact ⟨0, by change -(r110 1) + (cubicS (WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 1 / 2]) 1 + cubicS (-r100) 1) = _; simp [r110, r100, cubicS_apply]⟩
            · exact ⟨0, by change -(r110 2) + (cubicS (WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 1 / 2]) 2 + cubicS (-r100) 2) = _; simp [r110, r100, cubicS_apply]⟩
          have hcov_LP : ∀ t : Torus Γ,
              torusAct Γ ⟨cubicRx, hrx⟩ t = t → torusAct Γ ⟨cubicRy, hry⟩ t = t →
              ∃ r ∈ reps, ∃ g : pointGroup Γ, t = torusAct Γ g r := by
            intro t htx hty
            obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
            let w : Euc 3 := x - xStar
            have hx : (QuotientAddGroup.mk x : Torus Γ) = QuotientAddGroup.mk xStar + QuotientAddGroup.mk w := by
              rw [← QuotientAddGroup.mk_add]; congr 1; dsimp only [w]; abel
            rw [hx] at htx hty ⊢
            have hwx := (torusAct_add_mk_eq_self_iff Γ ⟨cubicRx, hrx⟩ htStarX w).mp htx
            have hwy := (torusAct_add_mk_eq_self_iff Γ ⟨cubicRy, hry⟩ htStarY w).mp hty
            rw [hLP] at hwx hwy
            rcases hwy 0 with ⟨a, h0⟩; rcases hwx 1 with ⟨b, h1⟩; rcases hwx 2 with ⟨c, h2⟩
            change cubicRy w 0 - w 0 = (a : ℝ) at h0; rw [(cubicRy_apply w).1] at h0
            change -w 1 - w 1 = (b : ℝ) at h1; change -w 2 - w 2 = (c : ℝ) at h2
            have hred : ∀ u : Euc 3, w - u ∈ cubicLP →
                (QuotientAddGroup.mk xStar : Torus Γ) + QuotientAddGroup.mk w =
                QuotientAddGroup.mk xStar + QuotientAddGroup.mk u := fun u hu => by
              rw [add_right_inj, QuotientAddGroup.eq, hLP]
              have : -w + u = -(w - u) := by abel
              rw [this]; exact cubicLP.neg_mem hu
            have hs1 : ∀ u : Euc 3,
                (QuotientAddGroup.mk xStar : Torus Γ) + QuotientAddGroup.mk (cubicS u) =
                torusAct Γ ⟨cubicS, hs⟩ (QuotientAddGroup.mk xStar + QuotientAddGroup.mk u) := fun u => by
              rw [torusAct_add_mk, htStarS]
            have hs2 : ∀ u : Euc 3,
                (QuotientAddGroup.mk xStar : Torus Γ) + QuotientAddGroup.mk (cubicS (cubicS u)) =
                torusAct Γ (⟨cubicS, hs⟩ * ⟨cubicS, hs⟩) (QuotientAddGroup.mk xStar + QuotientAddGroup.mk u) := fun u => by
              rw [torusAct_mul, torusAct_add_mk, htStarS, torusAct_add_mk, htStarS]
            rcases cubic_int_even_or_odd a with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
            rcases cubic_int_even_or_odd b with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
            rcases cubic_int_even_or_odd c with ⟨r, hr⟩ | ⟨r, hr⟩
            · refine ⟨QuotientAddGroup.mk xStar, by simp [reps], 1, ?_⟩
              rw [torusAct_one]
              have h0' := hred 0 (fun i => by
                fin_cases i
                · exact ⟨-p, by rw [hp] at h0; push_cast at h0 ⊢; simp; linarith⟩
                · exact ⟨-q, by rw [hq] at h1; push_cast at h1 ⊢; simp; linarith⟩
                · exact ⟨-r, by rw [hr] at h2; push_cast at h2 ⊢; simp; linarith⟩)
              simpa using h0'
            · refine ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r100, by simp [reps], ⟨cubicS, hs⟩, ?_⟩
              rw [← hs1]; apply hred; intro i; fin_cases i
              · exact ⟨-p, by rw [hp] at h0; push_cast at h0 ⊢; simp [r100, cubicS]; linarith⟩
              · exact ⟨-q, by rw [hq] at h1; push_cast at h1 ⊢; simp [r100, cubicS]; linarith⟩
              · exact ⟨-r - 1, by rw [hr] at h2; push_cast at h2 ⊢; simp [r100, cubicS]; linarith⟩
            · refine ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r100, by simp [reps], ⟨cubicS, hs⟩ * ⟨cubicS, hs⟩, ?_⟩
              rw [← hs2]; apply hred; intro i; fin_cases i
              · exact ⟨-p, by rw [hp] at h0; push_cast at h0 ⊢; simp [r100, cubicS]; linarith⟩
              · exact ⟨-q - 1, by rw [hq] at h1; push_cast at h1 ⊢; simp [r100, cubicS]; linarith⟩
              · exact ⟨-r, by rw [hr] at h2; push_cast at h2 ⊢; simp [r100, cubicS]; linarith⟩
            · refine ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r100, by simp [reps],
                (⟨cubicS, hs⟩ * ⟨cubicS, hs⟩) * (⟨cubicS, hs⟩ * ⟨negOrth 3, hneg⟩), ?_⟩
              rw [torusAct_mul, ← hr110_orb, ← hs2]; apply hred; intro i; fin_cases i
              · exact ⟨-p, by rw [hp] at h0; push_cast at h0 ⊢; simp [r110, cubicS]; linarith⟩
              · exact ⟨-q - 1, by rw [hq] at h1; push_cast at h1 ⊢; simp [r110, cubicS]; linarith⟩
              · exact ⟨-r - 1, by rw [hr] at h2; push_cast at h2 ⊢; simp [r110, cubicS]; linarith⟩
            · refine ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r100, by simp [reps], 1, ?_⟩
              rw [torusAct_one]; apply hred; intro i; fin_cases i
              · exact ⟨-p - 1, by rw [hp] at h0; push_cast at h0 ⊢; simp [r100]; linarith⟩
              · exact ⟨-q, by rw [hq] at h1; push_cast at h1 ⊢; simp [r100]; linarith⟩
              · exact ⟨-r, by rw [hr] at h2; push_cast at h2 ⊢; simp [r100]; linarith⟩
            · refine ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r100, by simp [reps],
                ⟨cubicS, hs⟩ * (⟨cubicS, hs⟩ * ⟨negOrth 3, hneg⟩), ?_⟩
              rw [torusAct_mul, ← hr110_orb, ← hs1]; apply hred; intro i; fin_cases i
              · exact ⟨-p - 1, by rw [hp] at h0; push_cast at h0 ⊢; simp [r110, cubicS]; linarith⟩
              · exact ⟨-q, by rw [hq] at h1; push_cast at h1 ⊢; simp [r110, cubicS]; linarith⟩
              · exact ⟨-r - 1, by rw [hr] at h2; push_cast at h2 ⊢; simp [r110, cubicS]; linarith⟩
            · refine ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r100, by simp [reps],
                ⟨cubicS, hs⟩ * ⟨negOrth 3, hneg⟩, ?_⟩
              rw [← hr110_orb]; apply hred; intro i; fin_cases i
              · exact ⟨-p - 1, by rw [hp] at h0; push_cast at h0 ⊢; simp [r110]; linarith⟩
              · exact ⟨-q - 1, by rw [hq] at h1; push_cast at h1 ⊢; simp [r110]; linarith⟩
              · exact ⟨-r, by rw [hr] at h2; push_cast at h2 ⊢; simp [r110]; linarith⟩
            · refine ⟨QuotientAddGroup.mk xStar, by simp [reps], ⟨negOrth 3, hneg⟩, ?_⟩
              rw [hneg111]; apply hred; intro i; fin_cases i
              · exact ⟨-p - 1, by rw [hp] at h0; push_cast at h0 ⊢; simp; linarith⟩
              · exact ⟨-q - 1, by rw [hq] at h1; push_cast at h1 ⊢; simp; linarith⟩
              · exact ⟨-r - 1, by rw [hr] at h2; push_cast at h2 ⊢; simp; linarith⟩
          exact (card_of_reps S0_V4 reps (fun ω ⟨t, htx, hty, hω⟩ => by
            rcases hcov_LP t htx hty with ⟨r, hr, g, rfl⟩
            have hr0 : Module.finrank ℝ (pointFixSubspace (torusStab Γ r)) = 0 := by
              have ht0 := finrank_zero_of_V4 hrx hry htx hty
              rw [torusStab_torusAct, (pointFixSubspace_conj g _).2] at ht0; exact ht0
            exact ⟨r, hr, hr0, by rw [hω, orbOfPoint_torusAct Γ g r hr0]⟩)).trans (by simp [reps])
        · -- L_I: V4Fix already has ≤ 2 s-orbits!
          rcases cubic_V4_orbits_LI_le2 hLI hrx hry hs htStarX htStarY htStarS with ⟨reps, hlen, hcov⟩
          exact (card_of_reps S0_V4 reps (fun ω ⟨t, htx, hty, hω⟩ => by
            rcases hcov t htx hty with ⟨r, hr, g, rfl⟩
            have hr0 : Module.finrank ℝ (pointFixSubspace (torusStab Γ r)) = 0 := by
              have ht0 := finrank_zero_of_V4 hrx hry htx hty
              rw [torusStab_torusAct, (pointFixSubspace_conj g _).2] at ht0; exact ht0
            exact ⟨r, hr, hr0, by rw [hω, orbOfPoint_torusAct Γ g r hr0]⟩)).trans hlen
        · -- L_F: V4Fix has ≤ 4 points and -I acts freely on it ⇒ 2 * |S0_V4| ≤ 4!
          obtain ⟨xStar, rfl⟩ := QuotientAddGroup.mk_surjective tStar
          let PV4 : Set (Torus Γ) :=
            {t | torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t}
          let L4 : List (Torus Γ) :=
            [QuotientAddGroup.mk xStar,
             QuotientAddGroup.mk xStar + QuotientAddGroup.mk (WithLp.toLp 2 ![(1 : ℝ) / 4, 1 / 4, 1 / 4]),
             QuotientAddGroup.mk xStar + QuotientAddGroup.mk (WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 1 / 2]),
             QuotientAddGroup.mk xStar + QuotientAddGroup.mk (WithLp.toLp 2 ![(3 : ℝ) / 4, 3 / 4, 3 / 4])]
          have hfin4 : PV4.Finite ∧ Nat.card PV4 ≤ 4 := by
            have := finite_and_card_le_of_subset_list PV4 L4 (fun t ⟨htx, hty⟩ => by
              rcases cubic_V4_pts_LF hLF hrx hry htStarX htStarY t htx hty with h | h | h | h <;>
              simp [L4, h])
            exact ⟨this.1, this.2.trans (by simp [L4])⟩
          have h2 := card_zeroDim_sector_free_pair PV4 hfin4.1
            (fun t ht => finrank_zero_of_V4 hrx hry ht.1 ht.2) S0_V4
            (fun ω ⟨t, htx, hty, hω⟩ => ⟨t, ⟨htx, hty⟩, hω⟩) ⟨negOrth 3, hneg⟩
            (fun t ⟨htx, hty⟩ => ⟨
              by rw [← torusAct_mul, show (⟨cubicRx, hrx⟩ : pointGroup Γ) * ⟨negOrth 3, hneg⟩ =
                ⟨negOrth 3, hneg⟩ * ⟨cubicRx, hrx⟩ from Subtype.ext (negOrth_comm_cubic _).symm, torusAct_mul, htx],
              by rw [← torusAct_mul, show (⟨cubicRy, hry⟩ : pointGroup Γ) * ⟨negOrth 3, hneg⟩ =
                ⟨negOrth 3, hneg⟩ * ⟨cubicRy, hry⟩ from Subtype.ext (negOrth_comm_cubic _).symm, torusAct_mul, hty]⟩)
            (fun t ht => hboth t ht)
          omega
      · push Not at hV4
        have hemp : S0_V4 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨t, htx, hty, _⟩ => hV4 t htx hty
        rw [hemp]; simp
    have hU := card_set_union_le S0_V4 S0_neg
    omega

/-- **Standard-Frame 3D Cubic Bound (`C22` Core, Unconditional):**
for a `ℚ`-irreducible cocompact crystallographic group `Γ` in `E^3` with
`cubicA4 ≤ pointGroup Γ ≤ cubicOh` and `transLattice Γ ∈ {L_P, L_I, L_F}`,
we have `M Γ ≤ 7` (with zero external hypotheses!). -/
private theorem thm_2_11_dim3_cubic_std (Γ : Subgroup (EucIsom 3))
    (hΓ : IsCocompactCryst Γ) (hirr : IsQIrreducible Γ)
    (hA4 : cubicA4 ≤ pointGroup Γ) (hOh : pointGroup Γ ≤ cubicOh)
    (hL : IsStdCubicLattice (transLattice Γ)) :
    M Γ ≤ 7 := by
  classical
  have hfin_MFC : Finite (MaxFiniteClasses Γ) := finite_maxFiniteClasses_of_cocompact hΓ
  have hrx : cubicRx ∈ pointGroup Γ := hA4 (Subgroup.subset_closure (Or.inl rfl))
  have hs : cubicS ∈ pointGroup Γ := hA4 (Subgroup.subset_closure (Or.inr rfl))
  have hry : cubicRy ∈ pointGroup Γ :=
    (pointGroup Γ).mul_mem ((pointGroup Γ).mul_mem ((pointGroup Γ).inv_mem hs) hrx) hs
  have hrz : cubicRz ∈ pointGroup Γ :=
    (pointGroup Γ).mul_mem ((pointGroup Γ).mul_mem hs hrx) ((pointGroup Γ).inv_mem hs)
  -- Step 1: Torsion-free case ⇒ M Γ ≤ 1 ≤ 7!
  by_cases htf : IsTorsionFree Γ
  · have hle1 := M_le_one_of_torsionFree htf
    omega
  -- Step 2: Non-torsion-free case ⇒ torus bijection Ω, every class has dim ∈ {0, 1}!
  rcases lem_2_8_torus_bijection_proved Γ hΓ with ⟨eT, heT⟩
  let Ω := Quotient (minSubtorusOrbitSetoid Γ)
  have _ : Finite Ω := Finite.of_equiv _ eT
  have hM_eq : M Γ = Nat.card Ω := Nat.card_congr eT
  -- Step 4: Every ω ∈ Ω has dim ∈ {0, 1} via lem_2_9_dim_obs_proved!
  have hω_dim01 : ∀ ω : Ω,
      (∃ C : {S : Set (Torus Γ) // IsMinimalFixedSubtorus Γ S},
        ω = Quotient.mk (minSubtorusOrbitSetoid Γ) C ∧ minSubtorusDim Γ C = 0) ∨
      (∃ C : {S : Set (Torus Γ) // IsMinimalFixedSubtorus Γ S},
        ω = Quotient.mk (minSubtorusOrbitSetoid Γ) C ∧ minSubtorusDim Γ C = 1) := by
    intro ω
    obtain ⟨F, hF⟩ := Quotient.exists_rep (eT.symm ω)
    have hF' : eT (Quotient.mk (conjSetoid Γ) F) = ω := by rw [hF, eT.apply_symm_apply]
    rcases heT F.1 F.2 with ⟨C, hCe, _, hdimF⟩
    have hωC : ω = Quotient.mk (minSubtorusOrbitSetoid Γ) C := hF'.symm.trans hCe
    by_cases h0 : fixDim F.1 = 0
    · left; exact ⟨C, hωC, by rw [← hdimF, h0]⟩
    · right
      have h1le : 1 ≤ fixDim F.1 := Nat.pos_of_ne_zero h0
      have hle1 : fixDim F.1 + 2 ≤ 3 := (lem_2_9_dim_obs_proved Γ hΓ F.1 F.2 h1le).2.1 hirr htf
      exact ⟨C, hωC, by rw [← hdimF]; omega⟩
  -- Step 5: Every 1D orbit ω ∈ Ω lies in S1Of s ∪ S1Of r_x ∪ (if g_{110} ∈ G then S1Of g_{110} else ∅)!
  have hdim1_cover : ∀ ω : Ω,
      (∃ C : {S : Set (Torus Γ) // IsMinimalFixedSubtorus Γ S},
        ω = Quotient.mk (minSubtorusOrbitSetoid Γ) C ∧ minSubtorusDim Γ C = 1) →
      ω ∈ (S1Of ⟨cubicS, hs⟩ : Set Ω) ∨ ω ∈ (S1Of ⟨cubicRx, hrx⟩ : Set Ω) ∨
        ∃ hg : cubicG110 ∈ pointGroup Γ, ω ∈ (S1Of ⟨cubicG110, hg⟩ : Set Ω) := by
    rintro ω ⟨C, rfl, hdim1⟩
    let H := C.2.choose
    rcases C.2.choose_spec with ⟨t₀, ht₀, hCeq, hmin⟩
    have hHdim : Module.finrank ℝ (pointFixSubspace H) = 1 := hdim1
    rcases cubicOh_dim1_axis_of_sub hA4 hOh H hHdim with ⟨a, _, hcases⟩
    let C' : {S : Set (Torus Γ) // IsMinimalFixedSubtorus Γ S} :=
      ⟨torusAct Γ a '' C.1, isMinimalFixedSubtorus_image Γ a C.2⟩
    have hωeq : Quotient.mk (minSubtorusOrbitSetoid Γ) C = Quotient.mk (minSubtorusOrbitSetoid Γ) C' :=
      Quotient.sound ⟨a, rfl⟩
    let H' : Subgroup (pointGroup Γ) := H.map (MulAut.conj a).toMonoidHom
    have hC'eq : C'.1 = {t : Torus Γ | ∃ v ∈ pointFixSubspace H', t = torusAct Γ a t₀ + QuotientAddGroup.mk v} := by
      ext t; constructor
      · rintro ⟨_, htC, rfl⟩
        rw [hCeq] at htC; rcases htC with ⟨v, hv, rfl⟩
        exact ⟨a.1 v, (pointFixSubspace_conj a H).1 (a.1 v) |>.mpr (by simpa using hv), torusAct_add_mk Γ a t₀ v⟩
      · rintro ⟨w, hw, rfl⟩
        have hw' : a.1⁻¹ w ∈ pointFixSubspace H := (pointFixSubspace_conj a H).1 w |>.mp hw
        refine ⟨t₀ + QuotientAddGroup.mk (a.1⁻¹ w), hCeq.symm ▸ ⟨a.1⁻¹ w, hw', rfl⟩, ?_⟩
        rw [torusAct_add_mk]
        have haw : a.1 (a.1⁻¹ w) = w := a.1.apply_symm_apply w
        rw [haw]
    have ht₀' : torusAct Γ a t₀ ∈ torusFix Γ H' := by
      rintro _ ⟨h, hh, rfl⟩
      show torusAct Γ (a * h * a⁻¹) (torusAct Γ a t₀) = torusAct Γ a t₀
      rw [torusAct_mul, torusAct_mul, torusAct_inv_apply, ht₀ h hh]
    have hmin' : ∀ t ∈ C'.1, torusStab Γ t = H' := by
      rintro _ ⟨t, htC, rfl⟩
      rw [torusStab_torusAct, hmin t htC]
    rcases hcases with ⟨hs', hsH', hV⟩ | ⟨hrx', hrxH', hV⟩ | ⟨hg', hgH', hV⟩
    · left; exact ⟨C', hωeq, H', torusAct Γ a t₀, hsH', hV, ht₀', hC'eq, hmin'⟩
    · right; left; exact ⟨C', hωeq, H', torusAct Γ a t₀, hrxH', hV, ht₀', hC'eq, hmin'⟩
    · right; right; exact ⟨hg', C', hωeq, H', torusAct Γ a t₀, hgH', hV, ht₀', hC'eq, hmin'⟩
  -- Step 6: Every 0D orbit ω ∈ Ω is orbOfPoint t for a point t fixed by one of the 5 minimal 0D subgroups!
  have hdim0_cover : ∀ ω : Ω,
      (∃ C : {S : Set (Torus Γ) // IsMinimalFixedSubtorus Γ S},
        ω = Quotient.mk (minSubtorusOrbitSetoid Γ) C ∧ minSubtorusDim Γ C = 0) →
      (∃ (hneg : negOrth 3 ∈ pointGroup Γ) (t : Torus Γ) (ht : torusAct Γ ⟨negOrth 3, hneg⟩ t = t),
        ω = orbOfPoint Γ t (finrank_zero_of_neg hneg ht)) ∨
      (∃ (t : Torus Γ) (htx : torusAct Γ ⟨cubicRx, hrx⟩ t = t) (hty : torusAct Γ ⟨cubicRy, hry⟩ t = t),
        ω = orbOfPoint Γ t (finrank_zero_of_V4 hrx hry htx hty)) ∨
      (∃ (hb : cubicBar4z ∈ pointGroup Γ) (t : Torus Γ) (ht : torusAct Γ ⟨cubicBar4z, hb⟩ t = t),
        ω = orbOfPoint Γ t (finrank_zero_of_bar4z hb ht)) ∨
      (∃ (hg : cubicG110 ∈ pointGroup Γ) (hgm : cubicG1m10 ∈ pointGroup Γ)
        (t : Torus Γ) (htg : torusAct Γ ⟨cubicG110, hg⟩ t = t) (htgm : torusAct Γ ⟨cubicG1m10, hgm⟩ t = t),
        ω = orbOfPoint Γ t (finrank_zero_of_D2p hg hgm htg htgm)) ∨
      (∃ (hg : cubicG110 ∈ pointGroup Γ) (hgm : cubicG1m10 ∈ pointGroup Γ)
        (t : Torus Γ) (hts : torusAct Γ ⟨cubicS, hs⟩ t = t) (htgm : torusAct Γ ⟨cubicG1m10, hgm⟩ t = t),
        ω = orbOfPoint Γ t (finrank_zero_of_D3 hs hgm hts htgm)) := by
    rintro ω ⟨C, rfl, hdim0⟩
    let H := C.2.choose
    rcases C.2.choose_spec with ⟨t₀, _, hCeq, hmin⟩
    have hHdim : Module.finrank ℝ (pointFixSubspace H) = 0 := hdim0
    have hC_sing : C.1 = {t₀} := by
      have hbot : pointFixSubspace H = ⊥ := Submodule.finrank_eq_zero.mp hHdim
      have hCeq' : C.1 = {t : Torus Γ | ∃ v ∈ pointFixSubspace H, t = t₀ + QuotientAddGroup.mk v} := hCeq
      rw [hCeq', hbot]; ext t; simp
    rcases cubicOh_dim0_minimal_of_sub hA4 hOh H hHdim with ⟨a, _, hcases⟩
    let t₁ : Torus Γ := torusAct Γ a t₀
    have hstab1 : torusStab Γ t₁ = H.map (MulAut.conj a).toMonoidHom := by
      have ht₀C : t₀ ∈ C.1 := hC_sing.symm ▸ Set.mem_singleton t₀
      rw [torusStab_torusAct, hmin t₀ ht₀C]
    have hω_eq : ∀ (hd : Module.finrank ℝ (pointFixSubspace (torusStab Γ t₁)) = 0),
        Quotient.mk (minSubtorusOrbitSetoid Γ) C = orbOfPoint Γ t₁ hd := fun hd => by
      apply Quotient.sound
      refine ⟨a, ?_⟩
      change ({t₁} : Set (Torus Γ)) = torusAct Γ a '' C.1
      rw [hC_sing, Set.image_singleton]
    have hmem_fix : ∀ g : Orth 3, g ∈ (H.map (MulAut.conj a).toMonoidHom).map (pointGroup Γ).subtype →
        ∃ hg : g ∈ pointGroup Γ, torusAct Γ ⟨g, hg⟩ t₁ = t₁ := by
      rintro g ⟨g', hg', rfl⟩
      refine ⟨g'.2, ?_⟩
      rw [← hstab1] at hg'
      exact hg'
    rcases hcases with hnegH | hV4H | hbH | hD2H | hD3H
    · rcases hmem_fix (negOrth 3) hnegH with ⟨hneg, htneg⟩
      left; exact ⟨hneg, t₁, htneg, hω_eq _⟩
    · rcases hmem_fix cubicRx (hV4H (Subgroup.subset_closure (Or.inl rfl))) with ⟨_, htx⟩
      rcases hmem_fix cubicRy (hV4H (Subgroup.subset_closure (Or.inr rfl))) with ⟨_, hty⟩
      right; left; exact ⟨t₁, htx, hty, hω_eq _⟩
    · rcases hmem_fix cubicBar4z hbH with ⟨hb, htb⟩
      right; right; left; exact ⟨hb, t₁, htb, hω_eq _⟩
    · rcases hmem_fix cubicRz (hD2H (Subgroup.subset_closure (Or.inl rfl))) with ⟨_, htz⟩
      rcases hmem_fix cubicG110 (hD2H (Subgroup.subset_closure (Or.inr rfl))) with ⟨hg, htg⟩
      have hgm : cubicG1m10 ∈ pointGroup Γ := (pointGroup Γ).mul_mem hrz hg
      have htgm : torusAct Γ ⟨cubicG1m10, hgm⟩ t₁ = t₁ := by
        have heq : (⟨cubicG1m10, hgm⟩ : pointGroup Γ) = ⟨cubicRz, hrz⟩ * ⟨cubicG110, hg⟩ := Subtype.ext rfl
        rw [heq, torusAct_mul, htg, htz]
      right; right; right; left; exact ⟨hg, hgm, t₁, htg, htgm, hω_eq _⟩
    · rcases hmem_fix cubicS (hD3H (Subgroup.subset_closure (Or.inl rfl))) with ⟨_, hts⟩
      rcases hmem_fix cubicG1m10 (hD3H (Subgroup.subset_closure (Or.inr rfl))) with ⟨hgm, htgm⟩
      have hg : cubicG110 ∈ pointGroup Γ := by
        have heq : cubicRz * cubicG1m10 = cubicG110 := by
          simp only [cubicG1m10, ← mul_assoc, cubicRz_sq, one_mul]
        rw [← heq]; exact (pointGroup Γ).mul_mem hrz hgm
      right; right; right; right; exact ⟨hg, hgm, t₁, hts, htgm, hω_eq _⟩
  -- Shared bounds on S1_3fold and S1_edge:
  have hS1_3 := s1_3fold_bounds hL hs
  have hS1_e := s1_edge_bounds hL hrx hry
  -- Shared helper for S0_V4 ≤ 4:
  let S0_V4 : Set Ω := {ω | ∃ (t : Torus Γ) (htx : torusAct Γ ⟨cubicRx, hrx⟩ t = t)
    (hty : torusAct Γ ⟨cubicRy, hry⟩ t = t), ω = orbOfPoint Γ t (finrank_zero_of_V4 hrx hry htx hty)}
  have hS0_V4_le4 : Nat.card S0_V4 ≤ 4 := by
    by_cases hV4 : ∃ t₀ : Torus Γ, torusAct Γ ⟨cubicRx, hrx⟩ t₀ = t₀ ∧ torusAct Γ ⟨cubicRy, hry⟩ t₀ = t₀
    · rcases hV4 with ⟨t₀, ht₀x, ht₀y⟩
      rcases (cubic_fixV4_exists_s_fix_and_orbits hL hrx hry hs ht₀x ht₀y).2 with ⟨reps, hlen, hcov⟩
      let f : Torus Γ → Ω := fun r =>
        if h : Module.finrank ℝ (pointFixSubspace (torusStab Γ r)) = 0 then orbOfPoint Γ r h
        else orbOfPoint Γ t₀ (finrank_zero_of_V4 hrx hry ht₀x ht₀y)
      have hcard := card_le_of_set_surj_list S0_V4 reps f (fun ω hω => by
        rcases hω with ⟨t, htx, hty, rfl⟩
        rcases hcov t ⟨htx, hty⟩ with ⟨r, hr, g, rfl⟩
        have hr0 : Module.finrank ℝ (pointFixSubspace (torusStab Γ r)) = 0 := by
          have ht0 := finrank_zero_of_V4 hrx hry htx hty
          rw [torusStab_torusAct, (pointFixSubspace_conj g _).2] at ht0
          exact ht0
        refine ⟨r, hr, ?_⟩
        have hf : f r = orbOfPoint Γ r hr0 := by dsimp only [f]; split_ifs; rfl
        rw [hf, orbOfPoint_torusAct Γ g r hr0])
      exact hcard.trans hlen
    · push Not at hV4
      have hemp : S0_V4 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨t, htx, hty, _⟩ => hV4 t htx hty
      rw [hemp]; simp
  -- Shared helper for O / O_h when Fix_T(V_4) ≠ ∅: forces M_1 = 0 ⇒ M ≤ 7!
  have hO_V4_nonempty_le7 : cubicG110 ∈ pointGroup Γ →
      (∃ t₀ : Torus Γ, torusAct Γ ⟨cubicRx, hrx⟩ t₀ = t₀ ∧ torusAct Γ ⟨cubicRy, hry⟩ t₀ = t₀) →
      M Γ ≤ 7 := by
    intro hg ⟨t₀, ht₀x, ht₀y⟩
    have hgm : cubicG1m10 ∈ pointGroup Γ := (pointGroup Γ).mul_mem hrz hg
    rcases (cubic_fixV4_exists_s_fix_and_orbits hL hrx hry hs ht₀x ht₀y).1 with ⟨tStar, _, htStarS⟩
    have hgm_s : torusAct Γ ⟨cubicS, hs⟩ (torusAct Γ ⟨cubicG1m10, hgm⟩ tStar) =
        torusAct Γ ⟨cubicG1m10, hgm⟩ tStar := by
      have hcomm : (⟨cubicS, hs⟩ : pointGroup Γ) * ⟨cubicG1m10, hgm⟩ =
          ⟨cubicG1m10, hgm⟩ * ⟨cubicS, hs⟩⁻¹ := Subtype.ext (by
        change cubicS * cubicG1m10 = cubicG1m10 * cubicS⁻¹
        have h1 := cubicG1m10_conj_cubicS
        have hinv : cubicG1m10⁻¹ = cubicG1m10 := (inv_eq_of_mul_eq_one_right cubicG1m10_sq).symm
        rw [hinv] at h1
        calc cubicS * cubicG1m10 = cubicG1m10 * (cubicG1m10 * cubicS * cubicG1m10) := by
              rw [← mul_assoc, ← mul_assoc, cubicG1m10_sq, one_mul]
          _ = cubicG1m10 * cubicS⁻¹ := by rw [h1])
      rw [← torusAct_mul, hcomm, torusAct_mul]
      have hsinv : torusAct Γ ⟨cubicS, hs⟩⁻¹ tStar = tStar := by
        conv_lhs => rw [← htStarS]; exact torusAct_inv_apply Γ ⟨cubicS, hs⟩ tStar
      rw [hsinv]
    rcases cubic_cS_le_one hL hs htStarS hgm_s with ⟨v, hv, hgm_tStar⟩
    let p : Torus Γ := tStar + QuotientAddGroup.mk (((1 : ℝ) / 2) • v)
    have hv2 : ((1 : ℝ) / 2) • v ∈ pointFixSubspace (Subgroup.closure ({⟨cubicS, hs⟩} : Set (pointGroup Γ))) :=
      (pointFixSubspace _).smul_mem ((1 : ℝ) / 2) hv
    have hps : torusAct Γ ⟨cubicS, hs⟩ p = p := by
      rw [torusAct_add_mk, htStarS, hv2 ⟨cubicS, hs⟩ (Subgroup.subset_closure rfl)]
    have hpgm : torusAct Γ ⟨cubicG1m10, hgm⟩ p = p := by
      rw [torusAct_add_mk, hgm_tStar]
      have hnegv : cubicG1m10 (((1 : ℝ) / 2) • v) = -(((1 : ℝ) / 2) • v) := by
        rcases ((fixSubspace_cubicS_finrank hs).1 _).mp hv2 with ⟨h01, h12⟩
        let w : Euc 3 := ((1 : ℝ) / 2) • v
        ext i; fin_cases i <;> dsimp
        · change cubicG1m10 w 0 = -w 0; rw [(cubicG1m10_apply w).1]; linarith
        · change cubicG1m10 w 1 = -w 1; rw [(cubicG1m10_apply w).2.1]; linarith
        · change cubicG1m10 w 2 = -w 2; exact (cubicG1m10_apply w).2.2
      rw [show (⟨cubicG1m10, hgm⟩ : pointGroup Γ).1 (((1 : ℝ) / 2) • v) = -(((1 : ℝ) / 2) • v) from hnegv,
        add_assoc, ← QuotientAddGroup.mk_add]
      congr 2; module
    have hp0 : Module.finrank ℝ (pointFixSubspace (torusStab Γ p)) = 0 :=
      finrank_zero_of_D3 hs hgm hps hpgm
    let q : Torus Γ := torusAct Γ ⟨cubicRx, hrx⟩ p
    have hqg : torusAct Γ ⟨cubicG110, hg⟩ q = q := by
      have hconj : (⟨cubicG110, hg⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ =
          ⟨cubicRx, hrx⟩ * ⟨cubicG1m10, hgm⟩ := Subtype.ext (by
        change cubicG110 * cubicRx = cubicRx * cubicG1m10
        have h1 := cubicRx_conj_cubicG1m10
        have hinv : cubicRx⁻¹ = cubicRx := (inv_eq_of_mul_eq_one_right cubicRx_sq).symm
        rw [hinv] at h1
        rw [← h1, mul_assoc, cubicRx_sq, mul_one])
      rw [← torusAct_mul, hconj, torusAct_mul, hpgm]
    have hq0 : Module.finrank ℝ (pointFixSubspace (torusStab Γ q)) = 0 := by
      rw [torusStab_torusAct, (pointFixSubspace_conj ⟨cubicRx, hrx⟩ _).2, hp0]
    have h3_emp : S1Of (Γ := Γ) ⟨cubicS, hs⟩ = ∅ := hS1_3.2.2 ⟨p, hps, hp0⟩
    have he_emp : S1Of (Γ := Γ) ⟨cubicRx, hrx⟩ = ∅ := hS1_e.2.1 ⟨t₀, ht₀x, ht₀y⟩
    have hf_emp : S1Of (Γ := Γ) ⟨cubicG110, hg⟩ = ∅ := (s1_face_bounds hL hg hgm).2 ⟨q, hqg, hq0⟩
    have hall0 : ∀ ω : Ω, ∃ C : {S : Set (Torus Γ) // IsMinimalFixedSubtorus Γ S},
        ω = Quotient.mk (minSubtorusOrbitSetoid Γ) C ∧ minSubtorusDim Γ C = 0 := by
      intro ω
      rcases hω_dim01 ω with h0 | h1
      · exact h0
      · exfalso
        rcases hdim1_cover ω h1 with hS | hE | ⟨_, hF⟩
        · rw [h3_emp] at hS; exact hS
        · rw [he_emp] at hE; exact hE
        · rw [hf_emp] at hF; exact hF
    rw [hM_eq]
    by_cases hneg : negOrth 3 ∈ pointGroup Γ
    · -- O_h with Fix_T(V_4) ≠ ∅ and M_1 = 0: (S0_V4 ∪ S0_neg) (≤ 4) + (Sbar4' ∪ SD2') (≤ 2) + SD3' (≤ 1) = 7!
      have hmx : cubicMx ∈ pointGroup Γ := (pointGroup Γ).mul_mem hrx hneg
      have hb : cubicBar4z ∈ pointGroup Γ := by
        rw [← cubicG110_mul_cubicMx]; exact (pointGroup Γ).mul_mem hg hmx
      let S0_neg : Set Ω := {ω | ∃ (t : Torus Γ) (ht : torusAct Γ ⟨negOrth 3, hneg⟩ t = t),
        ω = orbOfPoint Γ t (finrank_zero_of_neg hneg ht)}
      have hV4_neg_le4 : Nat.card (↥(S0_V4 ∪ S0_neg)) ≤ 4 :=
        cubic_V4_union_neg_orbits_le4 hL hrx hry hrz hs hneg inferInstance
      let Pboth : Set (Torus Γ) :=
        {t | torusAct Γ ⟨cubicBar4z, hb⟩ t = t ∧
          torusAct Γ ⟨cubicG110, hg⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t ∧
          torusAct Γ ⟨cubicMx, hmx⟩ t = t ∧
          torusAct Γ ⟨negOrth 3, hneg⟩ t ≠ t ∧
          ¬ (torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t)}
      let Pbar4_only : Set (Torus Γ) :=
        {t | torusAct Γ ⟨cubicBar4z, hb⟩ t = t ∧
          torusAct Γ ⟨cubicMx, hmx⟩ t ≠ t ∧
          torusAct Γ ⟨negOrth 3, hneg⟩ t ≠ t ∧
          ¬ (torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t)}
      let PD2_only : Set (Torus Γ) :=
        {t | (torusAct Γ ⟨cubicG110, hg⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t) ∧
          torusAct Γ ⟨cubicMx, hmx⟩ t ≠ t ∧
          torusAct Γ ⟨negOrth 3, hneg⟩ t ≠ t ∧
          ¬ (torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t)}
      let Sboth : Set Ω := {ω | ∃ (t : Torus Γ) (ht : t ∈ Pboth),
        ω = orbOfPoint Γ t (finrank_zero_of_bar4z hb ht.1)}
      let Sbar4_only : Set Ω := {ω | ∃ (t : Torus Γ) (ht : t ∈ Pbar4_only),
        ω = orbOfPoint Γ t (finrank_zero_of_bar4z hb ht.1)}
      let SD2_only : Set Ω := {ω | ∃ (t : Torus Γ) (ht : t ∈ PD2_only),
        ω = orbOfPoint Γ t (finrank_zero_of_D2p hg hgm ht.1.1 ht.1.2)}
      let gK4 : Fin 4 → pointGroup Γ := fun i => match i with
        | 0 => 1 | 1 => ⟨cubicRx, hrx⟩ | 2 => ⟨negOrth 3, hneg⟩ | 3 => ⟨cubicMx, hmx⟩
      have hneg_sq : (⟨negOrth 3, hneg⟩ : pointGroup Γ) * ⟨negOrth 3, hneg⟩ = 1 :=
        Subtype.ext (by apply LinearIsometryEquiv.ext; intro v; change -(-v) = v; simp)
      have hrx_sq' : (⟨cubicRx, hrx⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ = 1 := Subtype.ext cubicRx_sq
      have hmx_sq' : (⟨cubicMx, hmx⟩ : pointGroup Γ) * ⟨cubicMx, hmx⟩ = 1 := Subtype.ext (by
        apply LinearIsometryEquiv.ext; intro v; ext i; fin_cases i <;>
        · change cubicRx (-(cubicRx (-v))) _ = v _; simp [cubicRx_apply])
      have hK4_comm_V4 : ∀ i (t : Torus Γ),
          ¬ (torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t) →
          ¬ (torusAct Γ ⟨cubicRx, hrx⟩ (torusAct Γ (gK4 i) t) = torusAct Γ (gK4 i) t ∧
            torusAct Γ ⟨cubicRy, hry⟩ (torusAct Γ (gK4 i) t) = torusAct Γ (gK4 i) t) := by
        intro i t hnot ⟨hx, hy⟩; apply hnot
        have hcommX : gK4 i * ⟨cubicRx, hrx⟩ = ⟨cubicRx, hrx⟩ * gK4 i := Subtype.ext (by
          fin_cases i
          · simp [gK4]
          · rfl
          · exact negOrth_comm_cubic cubicRx
          · change (cubicRx * negOrth 3) * cubicRx = cubicRx * (cubicRx * negOrth 3)
            rw [mul_assoc, negOrth_comm_cubic, ← mul_assoc])
        have hcommY : gK4 i * ⟨cubicRy, hry⟩ = ⟨cubicRy, hry⟩ * gK4 i := Subtype.ext (by
          have hxy : cubicRx * cubicRy = cubicRy * cubicRx := by
            apply LinearIsometryEquiv.ext; intro v; ext k; fin_cases k <;> simp [cubicRx_apply, cubicRy_apply]
          fin_cases i
          · simp [gK4]
          · exact hxy
          · exact negOrth_comm_cubic cubicRy
          · change (cubicRx * negOrth 3) * cubicRy = cubicRy * (cubicRx * negOrth 3)
            rw [mul_assoc, negOrth_comm_cubic, ← mul_assoc, hxy, mul_assoc])
        have hinv : gK4 i * gK4 i = 1 := by
          fin_cases i
          · simp [gK4]
          · exact hrx_sq'
          · exact hneg_sq
          · exact hmx_sq'
        have hgg : torusAct Γ (gK4 i) (torusAct Γ (gK4 i) t) = t := by rw [← torusAct_mul, hinv, torusAct_one]
        refine ⟨?_, ?_⟩
        · have := congrArg (torusAct Γ (gK4 i)) hx
          rw [← torusAct_mul, hcommX, torusAct_mul, hgg] at this
          exact this
        · have := congrArg (torusAct Γ (gK4 i)) hy
          rw [← torusAct_mul, hcommY, torusAct_mul, hgg] at this
          exact this
      have hK4_comm_neg : ∀ i (t : Torus Γ),
          torusAct Γ ⟨negOrth 3, hneg⟩ t ≠ t →
          torusAct Γ ⟨negOrth 3, hneg⟩ (torusAct Γ (gK4 i) t) ≠ torusAct Γ (gK4 i) t := by
        intro i t htn heq; apply htn
        have := congrArg (torusAct Γ (gK4 i)⁻¹) heq
        rw [← torusAct_mul, show (gK4 i)⁻¹ * ⟨negOrth 3, hneg⟩ = ⟨negOrth 3, hneg⟩ * (gK4 i)⁻¹
          from Subtype.ext (negOrth_comm_cubic _).symm, torusAct_mul, torusAct_inv_apply] at this
        exact this
      have hK4_comm_mx : ∀ i (t : Torus Γ),
          torusAct Γ ⟨cubicMx, hmx⟩ t ≠ t →
          torusAct Γ ⟨cubicMx, hmx⟩ (torusAct Γ (gK4 i) t) ≠ torusAct Γ (gK4 i) t := by
        intro i t htmx heq; apply htmx
        have hcomm : gK4 i * ⟨cubicMx, hmx⟩ = ⟨cubicMx, hmx⟩ * gK4 i := Subtype.ext (by
          fin_cases i
          · simp [gK4]
          · change cubicRx * (cubicRx * negOrth 3) = (cubicRx * negOrth 3) * cubicRx
            rw [mul_assoc, negOrth_comm_cubic, ← mul_assoc]
          · exact negOrth_comm_cubic cubicMx
          · rfl)
        have hinv : gK4 i * gK4 i = 1 := by
          fin_cases i
          · simp [gK4]
          · exact hrx_sq'
          · exact hneg_sq
          · exact hmx_sq'
        have hgg : torusAct Γ (gK4 i) (torusAct Γ (gK4 i) t) = t := by rw [← torusAct_mul, hinv, torusAct_one]
        have := congrArg (torusAct Γ (gK4 i)) heq
        rw [← torusAct_mul, hcomm, torusAct_mul, hgg] at this
        exact this
      have hK4_free : ∀ (t : Torus Γ), torusAct Γ ⟨cubicRz, hrz⟩ t = t →
          torusAct Γ ⟨cubicMx, hmx⟩ t ≠ t → torusAct Γ ⟨negOrth 3, hneg⟩ t ≠ t →
          ¬ (torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t) →
          ∀ i j : Fin 4, i ≠ j → torusAct Γ (gK4 i) t ≠ torusAct Γ (gK4 j) t := by
        intro t htz htmx htn htV4 i j hij heq
        have hrx_ne : torusAct Γ ⟨cubicRx, hrx⟩ t ≠ t := fun htx => htV4 ⟨htx, by
          have heq' : (⟨cubicRy, hry⟩ : pointGroup Γ) = ⟨cubicRz, hrz⟩ * ⟨cubicRx, hrx⟩ := Subtype.ext (by
            apply LinearIsometryEquiv.ext; intro v; ext k; fin_cases k <;>
            · change cubicRy v _ = cubicRz (cubicRx v) _
              simp [cubicRx_apply, cubicRy_apply, cubicRz_apply])
          rw [heq', torusAct_mul, htx, htz]⟩
        have hstep : ∀ (a b : pointGroup Γ), torusAct Γ a t = torusAct Γ b t →
            torusAct Γ (b⁻¹ * a) t = t := fun a b h => by rw [torusAct_mul, h, torusAct_inv_apply]
        have hinv_rx : (⟨cubicRx, hrx⟩ : pointGroup Γ)⁻¹ = ⟨cubicRx, hrx⟩ :=
          inv_eq_of_mul_eq_one_right hrx_sq'
        have hinv_neg : (⟨negOrth 3, hneg⟩ : pointGroup Γ)⁻¹ = ⟨negOrth 3, hneg⟩ :=
          inv_eq_of_mul_eq_one_right hneg_sq
        have hinv_mx : (⟨cubicMx, hmx⟩ : pointGroup Γ)⁻¹ = ⟨cubicMx, hmx⟩ :=
          inv_eq_of_mul_eq_one_right hmx_sq'
        have hm1 : (⟨cubicRx, hrx⟩ : pointGroup Γ) * ⟨negOrth 3, hneg⟩ = ⟨cubicMx, hmx⟩ := Subtype.ext rfl
        have hm2 : (⟨negOrth 3, hneg⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ = ⟨cubicMx, hmx⟩ :=
          Subtype.ext (negOrth_comm_cubic cubicRx)
        have hm3 : (⟨cubicRx, hrx⟩ : pointGroup Γ) * ⟨cubicMx, hmx⟩ = ⟨negOrth 3, hneg⟩ :=
          Subtype.ext (by change cubicRx * (cubicRx * negOrth 3) = negOrth 3; rw [← mul_assoc, cubicRx_sq, one_mul])
        have hm4 : (⟨cubicMx, hmx⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ = ⟨negOrth 3, hneg⟩ :=
          Subtype.ext (by
            change (cubicRx * negOrth 3) * cubicRx = negOrth 3
            rw [mul_assoc, negOrth_comm_cubic, ← mul_assoc, cubicRx_sq, one_mul])
        have hm5 : (⟨negOrth 3, hneg⟩ : pointGroup Γ) * ⟨cubicMx, hmx⟩ = ⟨cubicRx, hrx⟩ := by
          rw [← hm2, ← mul_assoc, hneg_sq, one_mul]
        have hm6 : (⟨cubicMx, hmx⟩ : pointGroup Γ) * ⟨negOrth 3, hneg⟩ = ⟨cubicRx, hrx⟩ := by
          rw [← hm1, mul_assoc, hneg_sq, mul_one]
        have hfix := hstep (gK4 i) (gK4 j) heq
        fin_cases i <;> fin_cases j <;> try exact hij rfl
        all_goals
          dsimp only [gK4] at hfix
          simp only [inv_one, one_mul, mul_one, hinv_rx, hinv_neg, hinv_mx,
            hm1, hm2, hm3, hm4, hm5, hm6] at hfix
          first | exact hrx_ne hfix | exact htn hfix | exact htmx hfix
      -- Bound 4*|Sbar4_only| + |Pboth| ≤ 4, 4*|SD2_only| + |Pboth| ≤ 4, 2*|Sboth| ≤ |Pboth|!
      rcases cubic_fixBar4z_card_le_four hL hb with ⟨hfinB4, hcardB4⟩
      rcases cubic_fixD2p_card_le_four hL hg hgm with ⟨hfinD2, hcardD2⟩
      have hB4_sub : Pbar4_only ∪ Pboth ⊆ {t | torusAct Γ ⟨cubicBar4z, hb⟩ t = t} := by
        rintro t (ht | ht); exact ht.1; exact ht.1
      have hD2_sub : PD2_only ∪ Pboth ⊆ {t | torusAct Γ ⟨cubicG110, hg⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t} := by
        rintro t (ht | ht); exact ht.1; exact ⟨ht.2.1, ht.2.2.1⟩
      have hPboth_fin : Pboth.Finite := hfinB4.subset (fun _ ht => ht.1)
      have hPbar4_fin : Pbar4_only.Finite := hfinB4.subset (fun _ ht => ht.1)
      have hPD2_fin : PD2_only.Finite := hfinD2.subset (fun _ ht => ht.1)
      have hsum_B4 : Nat.card Pbar4_only + Nat.card Pboth ≤ 4 := by
        have hdisj : Disjoint Pbar4_only Pboth := Set.disjoint_left.mpr fun _ h1 h2 => h1.2.1 h2.2.2.2.1
        have _ : Finite {t | torusAct Γ ⟨cubicBar4z, hb⟩ t = t} := hfinB4.to_subtype
        have _ : Finite Pbar4_only := hPbar4_fin.to_subtype
        have _ : Finite Pboth := hPboth_fin.to_subtype
        let emb : Pbar4_only ⊕ Pboth → {t | torusAct Γ ⟨cubicBar4z, hb⟩ t = t} :=
          Sum.elim (fun x => ⟨x.1, x.2.1⟩) (fun x => ⟨x.1, x.2.1⟩)
        have hinj : Function.Injective emb := by
          rintro (x | x) (y | y) h
          · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z => z.1) h))
          · exfalso; exact Set.disjoint_left.mp hdisj x.2 ((congrArg (fun z => z.1) h) ▸ y.2)
          · exfalso; exact Set.disjoint_left.mp hdisj y.2 ((congrArg (fun z => z.1) h).symm ▸ x.2)
          · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z => z.1) h))
        have hle := (Nat.card_le_card_of_injective emb hinj).trans hcardB4
        rwa [Nat.card_sum] at hle
      have hsum_D2 : Nat.card PD2_only + Nat.card Pboth ≤ 4 := by
        have hdisj : Disjoint PD2_only Pboth := Set.disjoint_left.mpr fun _ h1 h2 => h1.2.1 h2.2.2.2.1
        have _ : Finite {t | torusAct Γ ⟨cubicG110, hg⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t} :=
          hfinD2.to_subtype
        have _ : Finite PD2_only := hPD2_fin.to_subtype
        have _ : Finite Pboth := hPboth_fin.to_subtype
        let emb : PD2_only ⊕ Pboth → {t | torusAct Γ ⟨cubicG110, hg⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t} :=
          Sum.elim (fun x => ⟨x.1, x.2.1⟩) (fun x => ⟨x.1, ⟨x.2.2.1, x.2.2.2.1⟩⟩)
        have hinj : Function.Injective emb := by
          rintro (x | x) (y | y) h
          · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z => z.1) h))
          · exfalso; exact Set.disjoint_left.mp hdisj x.2 ((congrArg (fun z => z.1) h) ▸ y.2)
          · exfalso; exact Set.disjoint_left.mp hdisj y.2 ((congrArg (fun z => z.1) h).symm ▸ x.2)
          · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z => z.1) h))
        have hle := (Nat.card_le_card_of_injective emb hinj).trans hcardD2
        rwa [Nat.card_sum] at hle
      have h4_bar4 : 4 * Nat.card Sbar4_only ≤ Nat.card Pbar4_only :=
        card_zeroDim_sector_free_four Pbar4_only hPbar4_fin
          (fun t ht => finrank_zero_of_bar4z hb ht.1) Sbar4_only
          (fun ω ⟨t, ht, hω⟩ => ⟨t, ht, hω⟩) gK4
          (fun i t ⟨htb, htmx, htn, htV4⟩ => by
            have hrx_pres : ∀ s : Torus Γ, torusAct Γ ⟨cubicBar4z, hb⟩ s = s →
                torusAct Γ ⟨cubicBar4z, hb⟩ (torusAct Γ ⟨cubicRx, hrx⟩ s) =
                  torusAct Γ ⟨cubicRx, hrx⟩ s := fun s hs' => by
              have hconj : (⟨cubicBar4z, hb⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ =
                  ⟨cubicRx, hrx⟩ * ⟨cubicBar4z, hb⟩⁻¹ := Subtype.ext (by
                change cubicBar4z * cubicRx = cubicRx * cubicBar4z⁻¹
                rw [← cubicRx_conj_cubicBar4z, ← mul_assoc, ← mul_assoc, cubicRx_sq, one_mul]
                have hinv : cubicRx⁻¹ = cubicRx := (inv_eq_of_mul_eq_one_right cubicRx_sq).symm
                rw [hinv])
              rw [← torusAct_mul, hconj, torusAct_mul]
              have hbi : torusAct Γ ⟨cubicBar4z, hb⟩⁻¹ s = s := by
                conv_lhs => rw [← hs']; exact torusAct_inv_apply Γ ⟨cubicBar4z, hb⟩ s
              rw [hbi]
            have hneg_pres : ∀ s : Torus Γ, torusAct Γ ⟨cubicBar4z, hb⟩ s = s →
                torusAct Γ ⟨cubicBar4z, hb⟩ (torusAct Γ ⟨negOrth 3, hneg⟩ s) =
                  torusAct Γ ⟨negOrth 3, hneg⟩ s := fun s hs' => by
              rw [← torusAct_mul, show (⟨cubicBar4z, hb⟩ : pointGroup Γ) * ⟨negOrth 3, hneg⟩ =
                ⟨negOrth 3, hneg⟩ * ⟨cubicBar4z, hb⟩ from Subtype.ext (negOrth_comm_cubic _).symm,
                torusAct_mul, hs']
            refine ⟨?_, hK4_comm_mx i t htmx, hK4_comm_neg i t htn, hK4_comm_V4 i t htV4⟩
            fin_cases i
            · dsimp only [gK4]; rw [torusAct_one]; exact htb
            · exact hrx_pres t htb
            · exact hneg_pres t htb
            · have hmx_eq : gK4 3 = ⟨cubicRx, hrx⟩ * ⟨negOrth 3, hneg⟩ := Subtype.ext rfl
              rw [hmx_eq, torusAct_mul]; exact hrx_pres _ (hneg_pres t htb))
          (fun t ⟨htb, htmx, htn, htV4⟩ i j hij => hK4_free t (by
            have heq : (⟨cubicRz, hrz⟩ : pointGroup Γ) = ⟨cubicBar4z, hb⟩ * ⟨cubicBar4z, hb⟩ :=
              Subtype.ext cubicBar4z_sq.symm
            rw [heq, torusAct_mul, htb, htb]) htmx htn htV4 i j hij)
      have h4_D2 : 4 * Nat.card SD2_only ≤ Nat.card PD2_only :=
        card_zeroDim_sector_free_four PD2_only hPD2_fin
          (fun t ht => finrank_zero_of_D2p hg hgm ht.1.1 ht.1.2) SD2_only
          (fun ω ⟨t, ht, hω⟩ => ⟨t, ht, hω⟩) gK4
          (fun i t ⟨⟨htg, htgm⟩, htmx, htn, htV4⟩ => by
            have hrx_D2 : ∀ s : Torus Γ,
                (torusAct Γ ⟨cubicG110, hg⟩ s = s ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ s = s) →
                (torusAct Γ ⟨cubicG110, hg⟩ (torusAct Γ ⟨cubicRx, hrx⟩ s) = torusAct Γ ⟨cubicRx, hrx⟩ s ∧
                 torusAct Γ ⟨cubicG1m10, hgm⟩ (torusAct Γ ⟨cubicRx, hrx⟩ s) = torusAct Γ ⟨cubicRx, hrx⟩ s) := by
              rintro s ⟨hsg, hsgm⟩
              have hinv : cubicRx⁻¹ = cubicRx := (inv_eq_of_mul_eq_one_right cubicRx_sq).symm
              have hc1 : (⟨cubicG110, hg⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ =
                  ⟨cubicRx, hrx⟩ * ⟨cubicG1m10, hgm⟩ := Subtype.ext (by
                change cubicG110 * cubicRx = cubicRx * cubicG1m10
                have h1 := cubicRx_conj_cubicG1m10; rw [hinv] at h1
                rw [← h1, mul_assoc, cubicRx_sq, mul_one])
              have hc2 : (⟨cubicG1m10, hgm⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ =
                  ⟨cubicRx, hrx⟩ * ⟨cubicG110, hg⟩ := Subtype.ext (by
                change cubicG1m10 * cubicRx = cubicRx * cubicG110
                have h1 := cubicRx_conj_cubicG1m10; rw [hinv] at h1
                rw [← h1, ← mul_assoc, ← mul_assoc, cubicRx_sq, one_mul])
              exact ⟨by rw [← torusAct_mul, hc1, torusAct_mul, hsgm],
                     by rw [← torusAct_mul, hc2, torusAct_mul, hsg]⟩
            have hneg_D2 : ∀ s : Torus Γ,
                (torusAct Γ ⟨cubicG110, hg⟩ s = s ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ s = s) →
                (torusAct Γ ⟨cubicG110, hg⟩ (torusAct Γ ⟨negOrth 3, hneg⟩ s) = torusAct Γ ⟨negOrth 3, hneg⟩ s ∧
                 torusAct Γ ⟨cubicG1m10, hgm⟩ (torusAct Γ ⟨negOrth 3, hneg⟩ s) = torusAct Γ ⟨negOrth 3, hneg⟩ s) := by
              rintro s ⟨hsg, hsgm⟩
              exact ⟨by rw [← torusAct_mul, show (⟨cubicG110, hg⟩ : pointGroup Γ) * ⟨negOrth 3, hneg⟩ =
                ⟨negOrth 3, hneg⟩ * ⟨cubicG110, hg⟩ from Subtype.ext (negOrth_comm_cubic _).symm, torusAct_mul, hsg],
                by rw [← torusAct_mul, show (⟨cubicG1m10, hgm⟩ : pointGroup Γ) * ⟨negOrth 3, hneg⟩ =
                ⟨negOrth 3, hneg⟩ * ⟨cubicG1m10, hgm⟩ from Subtype.ext (negOrth_comm_cubic _).symm, torusAct_mul, hsgm]⟩
            refine ⟨?_, hK4_comm_mx i t htmx, hK4_comm_neg i t htn, hK4_comm_V4 i t htV4⟩
            fin_cases i
            · dsimp only [gK4]; rw [torusAct_one]; exact ⟨htg, htgm⟩
            · exact hrx_D2 t ⟨htg, htgm⟩
            · exact hneg_D2 t ⟨htg, htgm⟩
            · have hmx_eq : gK4 3 = ⟨cubicRx, hrx⟩ * ⟨negOrth 3, hneg⟩ := Subtype.ext rfl
              rw [hmx_eq, torusAct_mul]; exact hrx_D2 _ (hneg_D2 t ⟨htg, htgm⟩))
          (fun t ⟨⟨htg, htgm⟩, htmx, htn, htV4⟩ i j hij => hK4_free t (by
            have heq : (⟨cubicRz, hrz⟩ : pointGroup Γ) = ⟨cubicG1m10, hgm⟩ * ⟨cubicG110, hg⟩ :=
              Subtype.ext (by change cubicRz = cubicG1m10 * cubicG110; simp only [cubicG1m10, mul_assoc, cubicG110_sq, mul_one])
            rw [heq, torusAct_mul, htg, htgm]) htmx htn htV4 i j hij)
      have h2_both : 2 * Nat.card Sboth ≤ Nat.card Pboth :=
        card_zeroDim_sector_free_pair Pboth hPboth_fin
          (fun t ht => finrank_zero_of_bar4z hb ht.1) Sboth
          (fun ω ⟨t, ht, hω⟩ => ⟨t, ht, hω⟩) ⟨negOrth 3, hneg⟩
          (fun t ⟨htb, htg, htgm, htmx, htn, htV4⟩ =>
            ⟨by rw [← torusAct_mul, show (⟨cubicBar4z, hb⟩ : pointGroup Γ) * ⟨negOrth 3, hneg⟩ =
              ⟨negOrth 3, hneg⟩ * ⟨cubicBar4z, hb⟩ from Subtype.ext (negOrth_comm_cubic _).symm, torusAct_mul, htb],
             by rw [← torusAct_mul, show (⟨cubicG110, hg⟩ : pointGroup Γ) * ⟨negOrth 3, hneg⟩ =
              ⟨negOrth 3, hneg⟩ * ⟨cubicG110, hg⟩ from Subtype.ext (negOrth_comm_cubic _).symm, torusAct_mul, htg],
             by rw [← torusAct_mul, show (⟨cubicG1m10, hgm⟩ : pointGroup Γ) * ⟨negOrth 3, hneg⟩ =
              ⟨negOrth 3, hneg⟩ * ⟨cubicG1m10, hgm⟩ from Subtype.ext (negOrth_comm_cubic _).symm, torusAct_mul, htgm],
             by rw [← torusAct_mul, show (⟨cubicMx, hmx⟩ : pointGroup Γ) * ⟨negOrth 3, hneg⟩ =
              ⟨negOrth 3, hneg⟩ * ⟨cubicMx, hmx⟩ from Subtype.ext (negOrth_comm_cubic _).symm, torusAct_mul, htmx],
             hK4_comm_neg 2 t htn, hK4_comm_V4 2 t htV4⟩)
          (fun t ht => ht.2.2.2.2.1)
      -- SD3' (Fix(D_3) \ Fix(-I)) has ≤ 1 orbit via free -I on ≤ 2 points!
      let PD3' : Set (Torus Γ) :=
        {t | (torusAct Γ ⟨cubicS, hs⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t) ∧
          torusAct Γ ⟨negOrth 3, hneg⟩ t ≠ t}
      let SD3' : Set Ω := {ω | ∃ (t : Torus Γ) (ht : t ∈ PD3'),
        ω = orbOfPoint Γ t (finrank_zero_of_D3 hs hgm ht.1.1 ht.1.2)}
      have hD3'_le1 : Nat.card SD3' ≤ 1 := by
        rcases cubic_fixD3_card_le_two hL hs hgm with ⟨hfin2, hcard2⟩
        have hPsub : PD3' ⊆ {t | torusAct Γ ⟨cubicS, hs⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t} := fun _ ht => ht.1
        have hPfin : PD3'.Finite := hfin2.subset hPsub
        have hPcard : Nat.card PD3' ≤ 2 := by
          have _ : Finite {t | torusAct Γ ⟨cubicS, hs⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t} := hfin2.to_subtype
          exact (Nat.card_le_card_of_injective (Set.inclusion hPsub) (Set.inclusion_injective hPsub)).trans hcard2
        have h2 := card_zeroDim_sector_free_pair PD3' hPfin
          (fun t ht => finrank_zero_of_D3 hs hgm ht.1.1 ht.1.2) SD3'
          (fun ω ⟨t, ht, hω⟩ => ⟨t, ht, hω⟩) ⟨negOrth 3, hneg⟩
          (fun t ⟨⟨hts, htgm⟩, htn⟩ =>
            ⟨⟨by rw [← torusAct_mul, show (⟨cubicS, hs⟩ : pointGroup Γ) * ⟨negOrth 3, hneg⟩ =
                ⟨negOrth 3, hneg⟩ * ⟨cubicS, hs⟩ from Subtype.ext (negOrth_comm_cubic _).symm, torusAct_mul, hts],
              by rw [← torusAct_mul, show (⟨cubicG1m10, hgm⟩ : pointGroup Γ) * ⟨negOrth 3, hneg⟩ =
                ⟨negOrth 3, hneg⟩ * ⟨cubicG1m10, hgm⟩ from Subtype.ext (negOrth_comm_cubic _).symm, torusAct_mul, htgm]⟩,
             hK4_comm_neg 2 t htn⟩)
          (fun t ht => ht.2)
        omega
      -- Cover all of Ω by (S0_V4 ∪ S0_neg) ∪ ((Sbar4_only ∪ SD2_only) ∪ Sboth) ∪ SD3': 4 + 2 + 1 = 7!
      have hcov : ∀ ω : Ω,
          ω ∈ (S0_V4 ∪ S0_neg) ∨ ω ∈ ((Sbar4_only ∪ SD2_only) ∪ Sboth) ∪ SD3' := fun ω => by
        rcases hdim0_cover ω (hall0 ω) with ⟨_, t, htn, hω⟩ | ⟨t, htx, hty, hω⟩ |
          ⟨_, t, htb, hω⟩ | ⟨_, _, t, htg, htgm, hω⟩ | ⟨_, _, t, hts, htgm, hω⟩
        · exact Or.inl (Or.inr ⟨t, htn, hω⟩)
        · exact Or.inl (Or.inl ⟨t, htx, hty, hω⟩)
        · by_cases htn : torusAct Γ ⟨negOrth 3, hneg⟩ t = t
          · exact Or.inl (Or.inr ⟨t, htn, hω⟩)
          · by_cases htV4 : torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t
            · exact Or.inl (Or.inl ⟨t, htV4.1, htV4.2, hω⟩)
            · by_cases htmx : torusAct Γ ⟨cubicMx, hmx⟩ t = t
              · have htg : torusAct Γ ⟨cubicG110, hg⟩ t = t := by
                  have heq : (⟨cubicG110, hg⟩ : pointGroup Γ) = ⟨cubicBar4z, hb⟩ * ⟨cubicMx, hmx⟩ :=
                    Subtype.ext cubicBar4z_mul_cubicMx.symm
                  rw [heq, torusAct_mul, htmx, htb]
                have htgm : torusAct Γ ⟨cubicG1m10, hgm⟩ t = t := by
                  have hrz_t : torusAct Γ ⟨cubicRz, hrz⟩ t = t := by
                    have heq : (⟨cubicRz, hrz⟩ : pointGroup Γ) = ⟨cubicBar4z, hb⟩ * ⟨cubicBar4z, hb⟩ :=
                      Subtype.ext cubicBar4z_sq.symm
                    rw [heq, torusAct_mul, htb, htb]
                  have heq : (⟨cubicG1m10, hgm⟩ : pointGroup Γ) = ⟨cubicRz, hrz⟩ * ⟨cubicG110, hg⟩ := Subtype.ext rfl
                  rw [heq, torusAct_mul, htg, hrz_t]
                exact Or.inr (Or.inl (Or.inr ⟨t, ⟨htb, htg, htgm, htmx, htn, htV4⟩, hω⟩))
              · exact Or.inr (Or.inl (Or.inl (Or.inl ⟨t, ⟨htb, htmx, htn, htV4⟩, hω⟩)))
        · by_cases htn : torusAct Γ ⟨negOrth 3, hneg⟩ t = t
          · exact Or.inl (Or.inr ⟨t, htn, hω⟩)
          · by_cases htV4 : torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t
            · exact Or.inl (Or.inl ⟨t, htV4.1, htV4.2, hω⟩)
            · by_cases htmx : torusAct Γ ⟨cubicMx, hmx⟩ t = t
              · have htb : torusAct Γ ⟨cubicBar4z, hb⟩ t = t := by
                  have heq : (⟨cubicBar4z, hb⟩ : pointGroup Γ) = ⟨cubicG110, hg⟩ * ⟨cubicMx, hmx⟩ :=
                    Subtype.ext cubicG110_mul_cubicMx.symm
                  rw [heq, torusAct_mul, htmx, htg]
                exact Or.inr (Or.inl (Or.inr ⟨t, ⟨htb, htg, htgm, htmx, htn, htV4⟩, hω⟩))
              · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨t, ⟨⟨htg, htgm⟩, htmx, htn, htV4⟩, hω⟩)))
        · by_cases htn : torusAct Γ ⟨negOrth 3, hneg⟩ t = t
          · exact Or.inl (Or.inr ⟨t, htn, hω⟩)
          · exact Or.inr (Or.inr ⟨t, ⟨⟨hts, htgm⟩, htn⟩, hω⟩)
      have h1 := card_le_add_of_union (S0_V4 ∪ S0_neg) (((Sbar4_only ∪ SD2_only) ∪ Sboth) ∪ SD3') hcov
      have h2 := card_set_union_le ((Sbar4_only ∪ SD2_only) ∪ Sboth) SD3'
      have h3 := card_set_union_le (Sbar4_only ∪ SD2_only) Sboth
      have h4 := card_set_union_le Sbar4_only SD2_only
      omega
    · -- O (no -I, hence no bar4z) with Fix_T(V_4) ≠ ∅ and M_1 = 0:
      have hb_n : cubicBar4z ∉ pointGroup Γ := fun hb => hneg (by
        have hmx : cubicMx ∈ pointGroup Γ := by
          have heq : cubicG110 * cubicBar4z = cubicMx := by
            have hinv : cubicG110 * cubicG110 = 1 := cubicG110_sq
            calc cubicG110 * cubicBar4z = cubicG110 * (cubicG110 * cubicMx) := by rw [cubicG110_mul_cubicMx]
              _ = (cubicG110 * cubicG110) * cubicMx := (mul_assoc _ _ _).symm
              _ = cubicMx := by rw [hinv, one_mul]
          rw [← heq]; exact (pointGroup Γ).mul_mem hg hb
        have heq : cubicRx * cubicMx = negOrth 3 := by
          change cubicRx * (cubicRx * negOrth 3) = negOrth 3; rw [← mul_assoc, cubicRx_sq, one_mul]
        rw [← heq]; exact (pointGroup Γ).mul_mem hrx hmx)
      -- SD2' (Fix(D_2') \ Fix(V_4)) ≤ 2 via free r_x on ≤ 4 points:
      let PD2' : Set (Torus Γ) :=
        {t | (torusAct Γ ⟨cubicG110, hg⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t) ∧
          ¬ (torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t)}
      let SD2' : Set Ω := {ω | ∃ (t : Torus Γ) (ht : t ∈ PD2'),
        ω = orbOfPoint Γ t (finrank_zero_of_D2p hg hgm ht.1.1 ht.1.2)}
      have hD2'_le2 : Nat.card SD2' ≤ 2 := by
        rcases cubic_fixD2p_card_le_four hL hg hgm with ⟨hfin4, hcard4⟩
        have hPsub : PD2' ⊆ {t | torusAct Γ ⟨cubicG110, hg⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t} := fun _ ht => ht.1
        have hPfin : PD2'.Finite := hfin4.subset hPsub
        have hPcard : Nat.card PD2' ≤ 4 := by
          have _ : Finite {t | torusAct Γ ⟨cubicG110, hg⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t} := hfin4.to_subtype
          exact (Nat.card_le_card_of_injective (Set.inclusion hPsub) (Set.inclusion_injective hPsub)).trans hcard4
        have h2 := card_zeroDim_sector_free_pair PD2' hPfin
          (fun t ht => finrank_zero_of_D2p hg hgm ht.1.1 ht.1.2) SD2'
          (fun ω ⟨t, ht, hω⟩ => ⟨t, ht, hω⟩) ⟨cubicRx, hrx⟩
          (fun t ⟨⟨htg, htgm⟩, htV4⟩ => by
            have hinv : cubicRx⁻¹ = cubicRx := (inv_eq_of_mul_eq_one_right cubicRx_sq).symm
            have hc1 : (⟨cubicG110, hg⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ = ⟨cubicRx, hrx⟩ * ⟨cubicG1m10, hgm⟩ :=
              Subtype.ext (by
                change cubicG110 * cubicRx = cubicRx * cubicG1m10
                have h1 := cubicRx_conj_cubicG1m10; rw [hinv] at h1; rw [← h1, mul_assoc, cubicRx_sq, mul_one])
            have hc2 : (⟨cubicG1m10, hgm⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ = ⟨cubicRx, hrx⟩ * ⟨cubicG110, hg⟩ :=
              Subtype.ext (by
                change cubicG1m10 * cubicRx = cubicRx * cubicG110
                have h1 := cubicRx_conj_cubicG1m10; rw [hinv] at h1; rw [← h1, ← mul_assoc, ← mul_assoc, cubicRx_sq, one_mul])
            refine ⟨⟨by rw [← torusAct_mul, hc1, torusAct_mul, htgm],
                     by rw [← torusAct_mul, hc2, torusAct_mul, htg]⟩, ?_⟩
            rintro ⟨hx, hy⟩; apply htV4
            have hxy : (⟨cubicRx, hrx⟩ : pointGroup Γ) * ⟨cubicRy, hry⟩ = ⟨cubicRy, hry⟩ * ⟨cubicRx, hrx⟩ :=
              Subtype.ext (by apply LinearIsometryEquiv.ext; intro v; ext k; fin_cases k <;> simp [cubicRx_apply, cubicRy_apply])
            have hrx_sq' : (⟨cubicRx, hrx⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ = 1 := Subtype.ext cubicRx_sq
            have hrx_inv : torusAct Γ ⟨cubicRx, hrx⟩ (torusAct Γ ⟨cubicRx, hrx⟩ t) = t := by
              rw [← torusAct_mul, hrx_sq', torusAct_one]
            refine ⟨by have := congrArg (torusAct Γ ⟨cubicRx, hrx⟩) hx; rw [hrx_inv] at this; exact this,
                    by have := congrArg (torusAct Γ ⟨cubicRx, hrx⟩) hy; rw [← torusAct_mul, hxy, torusAct_mul, hrx_inv] at this; exact this⟩)
          (fun t ⟨⟨htg, htgm⟩, htV4⟩ htx => htV4 ⟨htx, by
            have htz : torusAct Γ ⟨cubicRz, hrz⟩ t = t := by
              have heq : (⟨cubicRz, hrz⟩ : pointGroup Γ) = ⟨cubicG1m10, hgm⟩ * ⟨cubicG110, hg⟩ :=
                Subtype.ext (by change cubicRz = cubicG1m10 * cubicG110; simp only [cubicG1m10, mul_assoc, cubicG110_sq, mul_one])
              rw [heq, torusAct_mul, htg, htgm]
            have heq : (⟨cubicRy, hry⟩ : pointGroup Γ) = ⟨cubicRz, hrz⟩ * ⟨cubicRx, hrx⟩ := Subtype.ext (by
              apply LinearIsometryEquiv.ext; intro v; ext k; fin_cases k <;>
              · change cubicRy v _ = cubicRz (cubicRx v) _
                simp [cubicRx_apply, cubicRy_apply, cubicRz_apply])
            rw [heq, torusAct_mul, htx, htz]⟩)
        omega
      -- Split on whether g_{1,-1,0} fixes tStar:
      let PD3' : Set (Torus Γ) :=
        {t | (torusAct Γ ⟨cubicS, hs⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t) ∧
          ¬ (torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t)}
      let SD3' : Set Ω := {ω | ∃ (t : Torus Γ) (ht : t ∈ PD3'),
        ω = orbOfPoint Γ t (finrank_zero_of_D3 hs hgm ht.1.1 ht.1.2)}
      have hcov : ∀ ω : Ω, ω ∈ S0_V4 ∨ ω ∈ SD2' ∪ SD3' := fun ω => by
        rcases hdim0_cover ω (hall0 ω) with ⟨hn, _⟩ | ⟨t, htx, hty, hω⟩ |
          ⟨hb, _⟩ | ⟨_, _, t, htg, htgm, hω⟩ | ⟨_, _, t, hts, htgm, hω⟩
        · exact absurd hn hneg
        · exact Or.inl ⟨t, htx, hty, hω⟩
        · exact absurd hb hb_n
        · by_cases htV4 : torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t
          · exact Or.inl ⟨t, htV4.1, htV4.2, hω⟩
          · exact Or.inr (Or.inl ⟨t, ⟨⟨htg, htgm⟩, htV4⟩, hω⟩)
        · by_cases htV4 : torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t
          · exact Or.inl ⟨t, htV4.1, htV4.2, hω⟩
          · exact Or.inr (Or.inr ⟨t, ⟨⟨hts, htgm⟩, htV4⟩, hω⟩)
      have h1 := card_le_add_of_union S0_V4 (SD2' ∪ SD3') hcov
      have h2 := card_set_union_le SD2' SD3'
      rcases (cubic_fixV4_exists_s_fix_and_orbits hL hrx hry hs ht₀x ht₀y).1 with
        ⟨tStar', ⟨htStarX', htStarY'⟩, htStarS'⟩
      by_cases hgm_fix : torusAct Γ ⟨cubicG1m10, hgm⟩ tStar' = tStar'
      · -- tStar' ∈ Fix(D_3) ∩ Fix(V_4), so |PD3'| ≤ 2 - 1 = 1 ⇒ 4 + 2 + 1 = 7!
        rcases cubic_fixD3_card_le_two hL hs hgm with ⟨hfin2, hcard2⟩
        let PD3all : Set (Torus Γ) := {t | torusAct Γ ⟨cubicS, hs⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t}
        have hPsub : PD3' ⊆ PD3all := fun _ ht => ht.1
        have hPfin : PD3'.Finite := hfin2.subset hPsub
        have hSD3_le1 : Nat.card SD3' ≤ 1 := by
          have _ : Finite PD3all := hfin2.to_subtype
          have _ : Finite PD3' := hPfin.to_subtype
          have _ : Fintype PD3' := Fintype.ofFinite _
          let emb : Option PD3' → PD3all := fun o => match o with
            | none => ⟨tStar', htStarS', hgm_fix⟩
            | some x => ⟨x.1, x.2.1⟩
          have hinj : Function.Injective emb := by
            rintro (none | x) (none | y) h
            · rfl
            · exfalso; exact y.2.2 ((congrArg (fun z => z.1) h) ▸ ⟨htStarX', htStarY'⟩)
            · exfalso; exact x.2.2 ((congrArg (fun z => z.1) h).symm ▸ ⟨htStarX', htStarY'⟩)
            · exact congrArg some (Subtype.ext (congrArg (fun z => z.1) h))
          have hle := (Nat.card_le_card_of_injective emb hinj).trans hcard2
          rw [Nat.card_eq_fintype_card (α := Option PD3'), Fintype.card_option, ← Nat.card_eq_fintype_card] at hle
          have hsec := card_zeroDim_sector_le PD3' hPfin
            (fun t ht => finrank_zero_of_D3 hs hgm ht.1.1 ht.1.2) SD3'
            (fun ω ⟨t, ht, hω⟩ => ⟨t, ht, hω⟩)
          omega
        omega
      · -- g_{1,-1,0}(tStar') ≠ tStar' is another s-fixed point in Fix(V_4) ⇒ |S0_V4| ≤ 3 ⇒ 3 + 2 + 2 = 7!
        have hgm_V4X : torusAct Γ ⟨cubicRx, hrx⟩ (torusAct Γ ⟨cubicG1m10, hgm⟩ tStar') =
            torusAct Γ ⟨cubicG1m10, hgm⟩ tStar' := by
          have hc : (⟨cubicRx, hrx⟩ : pointGroup Γ) * ⟨cubicG1m10, hgm⟩ = ⟨cubicG1m10, hgm⟩ * ⟨cubicRy, hry⟩ :=
            Subtype.ext (by
              apply LinearIsometryEquiv.ext; intro v; ext k; fin_cases k <;>
              (change cubicRx (cubicG1m10 v) _ = cubicG1m10 (cubicRy v) _
               simp [cubicRx_apply, cubicRy_apply, cubicG1m10_apply]))
          rw [← torusAct_mul, hc, torusAct_mul, htStarY']
        have hgm_V4Y : torusAct Γ ⟨cubicRy, hry⟩ (torusAct Γ ⟨cubicG1m10, hgm⟩ tStar') =
            torusAct Γ ⟨cubicG1m10, hgm⟩ tStar' := by
          have hc : (⟨cubicRy, hry⟩ : pointGroup Γ) * ⟨cubicG1m10, hgm⟩ = ⟨cubicG1m10, hgm⟩ * ⟨cubicRx, hrx⟩ :=
            Subtype.ext (by
              apply LinearIsometryEquiv.ext; intro v; ext k; fin_cases k <;>
              (change cubicRy (cubicG1m10 v) _ = cubicG1m10 (cubicRx v) _
               simp [cubicRx_apply, cubicRy_apply, cubicG1m10_apply]))
          rw [← torusAct_mul, hc, torusAct_mul, htStarX']
        have hgm_S : torusAct Γ ⟨cubicS, hs⟩ (torusAct Γ ⟨cubicG1m10, hgm⟩ tStar') =
            torusAct Γ ⟨cubicG1m10, hgm⟩ tStar' := by
          have hc : (⟨cubicS, hs⟩ : pointGroup Γ) * ⟨cubicG1m10, hgm⟩ = ⟨cubicG1m10, hgm⟩ * ⟨cubicS, hs⟩⁻¹ :=
            Subtype.ext (by
              change cubicS * cubicG1m10 = cubicG1m10 * cubicS⁻¹
              have h1 := cubicG1m10_conj_cubicS
              have hinv : cubicG1m10⁻¹ = cubicG1m10 := (inv_eq_of_mul_eq_one_right cubicG1m10_sq).symm
              rw [hinv] at h1
              calc cubicS * cubicG1m10 = cubicG1m10 * (cubicG1m10 * cubicS * cubicG1m10) := by
                    rw [← mul_assoc, ← mul_assoc, cubicG1m10_sq, one_mul]
                _ = cubicG1m10 * cubicS⁻¹ := by rw [h1])
          rw [← torusAct_mul, hc, torusAct_mul]
          have hsinv : torusAct Γ ⟨cubicS, hs⟩⁻¹ tStar' = tStar' := by
            conv_lhs => rw [← htStarS']; exact torusAct_inv_apply Γ ⟨cubicS, hs⟩ tStar'
          rw [hsinv]
        rcases cubic_V4_orbits_le3_of_merged_s_fix hL hrx hry hs htStarX' htStarY' htStarS'
          ⟨cubicG1m10, hgm⟩ hgm_V4X hgm_V4Y hgm_S hgm_fix with ⟨reps3, hlen3, hcov3⟩
        have hV4_le3 : Nat.card S0_V4 ≤ 3 := by
          let f : Torus Γ → Ω := fun r =>
            if h : Module.finrank ℝ (pointFixSubspace (torusStab Γ r)) = 0 then orbOfPoint Γ r h
            else orbOfPoint Γ tStar' (finrank_zero_of_V4 hrx hry htStarX' htStarY')
          exact (card_le_of_set_surj_list S0_V4 reps3 f (fun ω ⟨t, htx, hty, hω⟩ => by
            rcases hcov3 t htx hty with ⟨r, hr, g', rfl⟩
            have hr0 : Module.finrank ℝ (pointFixSubspace (torusStab Γ r)) = 0 := by
              have ht0 := finrank_zero_of_V4 hrx hry htx hty
              rw [torusStab_torusAct, (pointFixSubspace_conj g' _).2] at ht0; exact ht0
            refine ⟨r, hr, ?_⟩
            have hf : f r = orbOfPoint Γ r hr0 := by dsimp only [f]; split_ifs; rfl
            rw [hf, hω, orbOfPoint_torusAct Γ g' r hr0])).trans hlen3
        rcases cubic_fixD3_card_le_two hL hs hgm with ⟨hfin2, hcard2⟩
        have hPsub : PD3' ⊆ {t | torusAct Γ ⟨cubicS, hs⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t} := fun _ ht => ht.1
        have hPfin : PD3'.Finite := hfin2.subset hPsub
        have hSD3_le2 : Nat.card SD3' ≤ 2 := by
          have _ : Finite {t | torusAct Γ ⟨cubicS, hs⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t} := hfin2.to_subtype
          have hPcard : Nat.card PD3' ≤ 2 :=
            (Nat.card_le_card_of_injective (Set.inclusion hPsub) (Set.inclusion_injective hPsub)).trans hcard2
          exact (card_zeroDim_sector_le PD3' hPfin
            (fun t ht => finrank_zero_of_D3 hs hgm ht.1.1 ht.1.2) SD3'
            (fun ω ⟨t, ht, hω⟩ => ⟨t, ht, hω⟩)).trans hPcard
        omega
  -- Shared helper for n_{-I} ≤ 2 when -I ∈ G and Fix_T(V_4) = ∅:
  have hS0_neg_le2 : ∀ (hneg : negOrth 3 ∈ pointGroup Γ),
      (∀ t : Torus Γ, ¬ (torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t)) →
      let S0_neg : Set Ω := {ω | ∃ (t : Torus Γ) (ht : torusAct Γ ⟨negOrth 3, hneg⟩ t = t),
        ω = orbOfPoint Γ t (finrank_zero_of_neg hneg ht)}
      Nat.card S0_neg ≤ 2 := by
    intro hneg hV4_empty S0_neg
    let Pneg : Set (Torus Γ) := {t | torusAct Γ ⟨negOrth 3, hneg⟩ t = t}
    rcases cubic_fixNeg_card_le_eight hL hneg with ⟨hPfin, hPcard⟩
    let gV4 : Fin 4 → pointGroup Γ := fun i => match i with
      | 0 => 1 | 1 => ⟨cubicRx, hrx⟩ | 2 => ⟨cubicRy, hry⟩ | 3 => ⟨cubicRz, hrz⟩
    have h4 := card_zeroDim_sector_free_four Pneg hPfin
      (fun t ht => finrank_zero_of_neg hneg ht) S0_neg
      (fun ω ⟨t, ht, hω⟩ => ⟨t, ht, hω⟩) gV4
      (fun i t ht => by
        show torusAct Γ ⟨negOrth 3, hneg⟩ (torusAct Γ (gV4 i) t) = torusAct Γ (gV4 i) t
        rw [← torusAct_mul, show (⟨negOrth 3, hneg⟩ : pointGroup Γ) * gV4 i = gV4 i * ⟨negOrth 3, hneg⟩
          from Subtype.ext (negOrth_comm_cubic _), torusAct_mul, ht])
      (fun t ht i j hij heq => by
        have hfree := cubic_V4_free_on_fixNeg_of_V4_empty hL hrx hry hrz hs hneg hV4_empty ht
        have hstep : ∀ (a b : pointGroup Γ), torusAct Γ a t = torusAct Γ b t →
            torusAct Γ (b⁻¹ * a) t = t := fun a b h => by
          rw [torusAct_mul, h, torusAct_inv_apply]
        have hinv_rx : (⟨cubicRx, hrx⟩ : pointGroup Γ)⁻¹ = ⟨cubicRx, hrx⟩ :=
          Subtype.ext (inv_eq_of_mul_eq_one_right cubicRx_sq)
        have hinv_ry : (⟨cubicRy, hry⟩ : pointGroup Γ)⁻¹ = ⟨cubicRy, hry⟩ :=
          Subtype.ext (inv_eq_of_mul_eq_one_right cubicRy_sq)
        have hinv_rz : (⟨cubicRz, hrz⟩ : pointGroup Γ)⁻¹ = ⟨cubicRz, hrz⟩ :=
          Subtype.ext (inv_eq_of_mul_eq_one_right cubicRz_sq)
        have hmul_xy : (⟨cubicRx, hrx⟩ : pointGroup Γ) * ⟨cubicRy, hry⟩ = ⟨cubicRz, hrz⟩ :=
          Subtype.ext cubicRx_mul_cubicRy
        have hmul_yx : (⟨cubicRy, hry⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ = ⟨cubicRz, hrz⟩ :=
          Subtype.ext cubicRy_mul_cubicRx
        have hmul_xz : (⟨cubicRx, hrx⟩ : pointGroup Γ) * ⟨cubicRz, hrz⟩ = ⟨cubicRy, hry⟩ :=
          Subtype.ext cubicRx_mul_cubicRz
        have hmul_zx : (⟨cubicRz, hrz⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ = ⟨cubicRy, hry⟩ :=
          Subtype.ext (by change cubicRz * cubicRx = cubicRy; rw [← cubicRy_mul_cubicRx, mul_assoc, cubicRx_sq, mul_one])
        have hmul_yz : (⟨cubicRy, hry⟩ : pointGroup Γ) * ⟨cubicRz, hrz⟩ = ⟨cubicRx, hrx⟩ :=
          Subtype.ext (by change cubicRy * cubicRz = cubicRx; rw [← cubicRy_mul_cubicRx, ← mul_assoc, cubicRy_sq, one_mul])
        have hmul_zy : (⟨cubicRz, hrz⟩ : pointGroup Γ) * ⟨cubicRy, hry⟩ = ⟨cubicRx, hrx⟩ :=
          Subtype.ext (by change cubicRz * cubicRy = cubicRx; rw [← cubicRx_mul_cubicRy, mul_assoc, cubicRy_sq, mul_one])
        have hfix := hstep (gV4 i) (gV4 j) heq
        fin_cases i <;> fin_cases j <;> try (exact hij rfl)
        all_goals
          dsimp only [gV4] at hfix
          simp only [inv_one, one_mul, mul_one, hinv_rx, hinv_ry, hinv_rz,
            hmul_xy, hmul_yx, hmul_xz, hmul_zx, hmul_yz, hmul_zy] at hfix
          first | exact hfree.1 hfix | exact hfree.2.1 hfix | exact hfree.2.2 hfix)
    dsimp only [Pneg] at h4
    omega
  rcases cubicOh_five_groups (pointGroup Γ) hA4 with
    ⟨hneg_n, hg_n, hb_n⟩ |
    ⟨hneg_y, hg_n, hb_n⟩ |
    ⟨hneg_n, hg_n, hb_y⟩ |
    ⟨hneg_n, hg_y, hb_n⟩ |
    ⟨hneg_y, hg_y, hb_y⟩
  · -- CASE 1: G = A_4
    rw [hM_eq]
    by_cases hV4 : ∃ t₀ : Torus Γ, torusAct Γ ⟨cubicRx, hrx⟩ t₀ = t₀ ∧ torusAct Γ ⟨cubicRy, hry⟩ t₀ = t₀
    · have he_emp : S1Of (Γ := Γ) ⟨cubicRx, hrx⟩ = ∅ := hS1_e.2.1 hV4
      have hcov : ∀ ω : Ω, ω ∈ S0_V4 ∨ ω ∈ (S1Of (Γ := Γ) ⟨cubicS, hs⟩ : Set Ω) := fun ω => by
        rcases hω_dim01 ω with h0 | h1
        · left
          rcases hdim0_cover ω h0 with ⟨hn, _⟩ | ⟨t, htx, hty, hω⟩ | ⟨hb, _⟩ | ⟨hg, _⟩ | ⟨hg, _⟩
          · exact absurd hn hneg_n
          · exact ⟨t, htx, hty, hω⟩
          · exact absurd hb hb_n
          · exact absurd hg hg_n
          · exact absurd hg hg_n
        · right
          rcases hdim1_cover ω h1 with hS | hE | ⟨hg, _⟩
          · exact hS
          · rw [he_emp] at hE; exact False.elim hE
          · exact absurd hg hg_n
      have hle := card_le_add_of_union S0_V4 (S1Of ⟨cubicS, hs⟩ : Set Ω) hcov
      have h3le : Nat.card (S1Of (Γ := Γ) ⟨cubicS, hs⟩ : Set Ω) ≤ 1 := hS1_3.1
      omega
    · push Not at hV4
      have hcov : ∀ ω : Ω, ω ∈ (S1Of (Γ := Γ) ⟨cubicRx, hrx⟩ : Set Ω) ∨ ω ∈ (S1Of (Γ := Γ) ⟨cubicS, hs⟩ : Set Ω) := fun ω => by
        rcases hω_dim01 ω with h0 | h1
        · exfalso
          rcases hdim0_cover ω h0 with ⟨hn, _⟩ | ⟨t, htx, hty, _⟩ | ⟨hb, _⟩ | ⟨hg, _⟩ | ⟨hg, _⟩
          · exact hneg_n hn
          · exact hV4 t htx hty
          · exact hb_n hb
          · exact hg_n hg
          · exact hg_n hg
        · rcases hdim1_cover ω h1 with hS | hE | ⟨hg, _⟩
          · exact Or.inr hS
          · exact Or.inl hE
          · exact absurd hg hg_n
      have hle := card_le_add_of_union (S1Of ⟨cubicRx, hrx⟩ : Set Ω) (S1Of ⟨cubicS, hs⟩ : Set Ω) hcov
      change Nat.card Ω ≤ _ at hle
      have h3le : Nat.card (S1Of (Γ := Γ) ⟨cubicS, hs⟩ : Set Ω) ≤ 1 := hS1_3.1
      have hele : Nat.card (S1Of (Γ := Γ) ⟨cubicRx, hrx⟩ : Set Ω) ≤ 2 := hS1_e.1
      omega
  · -- CASE 2: G = T_h
    have h3_emp : S1Of (Γ := Γ) ⟨cubicS, hs⟩ = ∅ := hS1_3.2.1 hneg_y
    by_cases hV4 : ∃ t₀ : Torus Γ, torusAct Γ ⟨cubicRx, hrx⟩ t₀ = t₀ ∧ torusAct Γ ⟨cubicRy, hry⟩ t₀ = t₀
    · have he_emp : S1Of (Γ := Γ) ⟨cubicRx, hrx⟩ = ∅ := hS1_e.2.1 hV4
      rw [hM_eq]
      let S0_neg : Set Ω := {ω | ∃ (t : Torus Γ) (ht : torusAct Γ ⟨negOrth 3, hneg_y⟩ t = t),
        ω = orbOfPoint Γ t (finrank_zero_of_neg hneg_y ht)}
      have hV4_neg_le4 : Nat.card (↥(S0_V4 ∪ S0_neg)) ≤ 4 :=
        cubic_V4_union_neg_orbits_le4 hL hrx hry hrz hs hneg_y inferInstance
      have hcov : ∀ ω : Ω, ω ∈ S0_V4 ∪ S0_neg := fun ω => by
        rcases hω_dim01 ω with h0 | h1
        · rcases hdim0_cover ω h0 with ⟨_, t, htn, hω⟩ | ⟨t, htx, hty, hω⟩ | ⟨hb, _⟩ | ⟨hg, _⟩ | ⟨hg, _⟩
          · exact Or.inr ⟨t, htn, hω⟩
          · exact Or.inl ⟨t, htx, hty, hω⟩
          · exact absurd hb hb_n
          · exact absurd hg hg_n
          · exact absurd hg hg_n
        · exfalso
          rcases hdim1_cover ω h1 with hS | hE | ⟨hg, _⟩
          · rw [h3_emp] at hS; exact hS
          · rw [he_emp] at hE; exact hE
          · exact hg_n hg
      have hle := Nat.card_le_card_of_injective (fun ω : Ω => (⟨ω, hcov ω⟩ : ↥(S0_V4 ∪ S0_neg)))
        (fun _ _ h => congrArg Subtype.val h)
      exact hle.trans (hV4_neg_le4.trans (by norm_num))
    · push Not at hV4
      rw [hM_eq]
      let S0_neg : Set Ω := {ω | ∃ (t : Torus Γ) (ht : torusAct Γ ⟨negOrth 3, hneg_y⟩ t = t),
        ω = orbOfPoint Γ t (finrank_zero_of_neg hneg_y ht)}
      have hneg_le2 : Nat.card S0_neg ≤ 2 := hS0_neg_le2 hneg_y (fun t ⟨hx, hy⟩ => hV4 t hx hy)
      have hcov : ∀ ω : Ω, ω ∈ S0_neg ∨ ω ∈ (S1Of (Γ := Γ) ⟨cubicRx, hrx⟩ : Set Ω) := fun ω => by
        rcases hω_dim01 ω with h0 | h1
        · left
          rcases hdim0_cover ω h0 with ⟨_, t, ht, hω⟩ | ⟨t, htx, hty, _⟩ | ⟨hb, _⟩ | ⟨hg, _⟩ | ⟨hg, _⟩
          · exact ⟨t, ht, hω⟩
          · exact absurd hty (hV4 t htx)
          · exact absurd hb hb_n
          · exact absurd hg hg_n
          · exact absurd hg hg_n
        · right
          rcases hdim1_cover ω h1 with hS | hE | ⟨hg, _⟩
          · rw [h3_emp] at hS; exact False.elim hS
          · exact hE
          · exact absurd hg hg_n
      have hle := card_le_add_of_union S0_neg (S1Of ⟨cubicRx, hrx⟩ : Set Ω) hcov
      have hele : Nat.card (S1Of (Γ := Γ) ⟨cubicRx, hrx⟩ : Set Ω) ≤ 2 := hS1_e.1
      omega
  · -- CASE 3: G = T_d
    rw [hM_eq]
    let Pbar4 : Set (Torus Γ) :=
      {t | torusAct Γ ⟨cubicBar4z, hb_y⟩ t = t ∧ ¬ (torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t)}
    let S0_bar4 : Set Ω := {ω | ∃ (t : Torus Γ) (ht : t ∈ Pbar4),
      ω = orbOfPoint Γ t (finrank_zero_of_bar4z hb_y ht.1)}
    have hS0_bar4_le2 : Nat.card S0_bar4 ≤ 2 := by
      rcases cubic_fixBar4z_card_le_four hL hb_y with ⟨hfin4, hcard4⟩
      have hPsub : Pbar4 ⊆ {t | torusAct Γ ⟨cubicBar4z, hb_y⟩ t = t} := fun _ ht => ht.1
      have hPfin : Pbar4.Finite := hfin4.subset hPsub
      have hPcard : Nat.card Pbar4 ≤ 4 := by
        have _ : Finite {t | torusAct Γ ⟨cubicBar4z, hb_y⟩ t = t} := hfin4.to_subtype
        exact (Nat.card_le_card_of_injective (Set.inclusion hPsub) (Set.inclusion_injective hPsub)).trans hcard4
      have h2 := card_zeroDim_sector_free_pair Pbar4 hPfin
        (fun t ht => finrank_zero_of_bar4z hb_y ht.1) S0_bar4
        (fun ω ⟨t, ht, hω⟩ => ⟨t, ht, hω⟩) ⟨cubicRx, hrx⟩
        (fun t ⟨htb, htV4⟩ => by
          refine ⟨?_, ?_⟩
          · have hconj : (⟨cubicBar4z, hb_y⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ =
                ⟨cubicRx, hrx⟩ * ⟨cubicBar4z, hb_y⟩⁻¹ := Subtype.ext (by
              change cubicBar4z * cubicRx = cubicRx * cubicBar4z⁻¹
              rw [← cubicRx_conj_cubicBar4z, ← mul_assoc, ← mul_assoc, cubicRx_sq, one_mul]
              have hinv : cubicRx⁻¹ = cubicRx := (inv_eq_of_mul_eq_one_right cubicRx_sq).symm
              rw [hinv])
            rw [← torusAct_mul, hconj, torusAct_mul]
            have hbi : torusAct Γ ⟨cubicBar4z, hb_y⟩⁻¹ t = t := by
              conv_lhs => rw [← htb]; exact torusAct_inv_apply Γ ⟨cubicBar4z, hb_y⟩ t
            rw [hbi]
          · rintro ⟨hx', hy'⟩
            apply htV4
            have hrx_sq : (⟨cubicRx, hrx⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ = 1 := Subtype.ext cubicRx_sq
            have hcomm : (⟨cubicRy, hry⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ = ⟨cubicRx, hrx⟩ * ⟨cubicRy, hry⟩ :=
              Subtype.ext (cubicRy_mul_cubicRx.trans cubicRx_mul_cubicRy.symm)
            refine ⟨?_, ?_⟩
            · rw [← torusAct_mul, hrx_sq, torusAct_one] at hx'
              exact hx'.symm
            · have h1 := congrArg (torusAct Γ ⟨cubicRx, hrx⟩) hy'
              rw [← torusAct_mul, ← torusAct_mul, mul_assoc (⟨cubicRx, hrx⟩ : pointGroup Γ),
                hcomm, ← mul_assoc, hrx_sq, one_mul, ← torusAct_mul, hrx_sq, torusAct_one] at h1
              exact h1)
        (fun t ⟨htb, htV4⟩ htx => by
          apply htV4
          have htz : torusAct Γ ⟨cubicRz, hrz⟩ t = t := by
            have heq : (⟨cubicRz, hrz⟩ : pointGroup Γ) = ⟨cubicBar4z, hb_y⟩ * ⟨cubicBar4z, hb_y⟩ :=
              Subtype.ext cubicBar4z_sq.symm
            rw [heq, torusAct_mul, htb, htb]
          have hty : torusAct Γ ⟨cubicRy, hry⟩ t = t := by
            have heq : (⟨cubicRy, hry⟩ : pointGroup Γ) = ⟨cubicRx, hrx⟩ * ⟨cubicRz, hrz⟩ :=
              Subtype.ext cubicRx_mul_cubicRz.symm
            rw [heq, torusAct_mul, htz, htx]
          exact ⟨htx, hty⟩)
      omega
    have h3le : Nat.card (S1Of (Γ := Γ) ⟨cubicS, hs⟩ : Set Ω) ≤ 1 := hS1_3.1
    have hele : Nat.card (S1Of (Γ := Γ) ⟨cubicRx, hrx⟩ : Set Ω) ≤ 2 := hS1_e.1
    by_cases hV4 : ∃ t₀ : Torus Γ, torusAct Γ ⟨cubicRx, hrx⟩ t₀ = t₀ ∧ torusAct Γ ⟨cubicRy, hry⟩ t₀ = t₀
    · have he_emp : S1Of (Γ := Γ) ⟨cubicRx, hrx⟩ = ∅ := hS1_e.2.1 hV4
      have hcov : ∀ ω : Ω, ω ∈ S0_V4 ∪ S0_bar4 ∨ ω ∈ (S1Of (Γ := Γ) ⟨cubicS, hs⟩ : Set Ω) := fun ω => by
        rcases hω_dim01 ω with h0 | h1
        · left
          rcases hdim0_cover ω h0 with ⟨hn, _⟩ | ⟨t, htx, hty, hω⟩ | ⟨_, t, htb, hω⟩ | ⟨hg, _⟩ | ⟨hg, _⟩
          · exact absurd hn hneg_n
          · exact Or.inl ⟨t, htx, hty, hω⟩
          · by_cases htV : torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t
            · exact Or.inl ⟨t, htV.1, htV.2, hω⟩
            · exact Or.inr ⟨t, ⟨htb, htV⟩, hω⟩
          · exact absurd hg hg_n
          · exact absurd hg hg_n
        · right
          rcases hdim1_cover ω h1 with hS | hE | ⟨hg, _⟩
          · exact hS
          · rw [he_emp] at hE; exact False.elim hE
          · exact absurd hg hg_n
      have h1 := card_le_add_of_union (S0_V4 ∪ S0_bar4) (S1Of ⟨cubicS, hs⟩ : Set Ω) hcov
      have h2 := card_set_union_le S0_V4 S0_bar4
      omega
    · push Not at hV4
      have hcov : ∀ ω : Ω, ω ∈ S0_bar4 ∪ (S1Of (Γ := Γ) ⟨cubicRx, hrx⟩ : Set Ω) ∨
          ω ∈ (S1Of (Γ := Γ) ⟨cubicS, hs⟩ : Set Ω) := fun ω => by
        rcases hω_dim01 ω with h0 | h1
        · left; left
          rcases hdim0_cover ω h0 with ⟨hn, _⟩ | ⟨t, htx, hty, _⟩ | ⟨_, t, htb, hω⟩ | ⟨hg, _⟩ | ⟨hg, _⟩
          · exact absurd hn hneg_n
          · exact absurd hty (hV4 t htx)
          · exact ⟨t, ⟨htb, fun ⟨hx, hy⟩ => hV4 t hx hy⟩, hω⟩
          · exact absurd hg hg_n
          · exact absurd hg hg_n
        · rcases hdim1_cover ω h1 with hS | hE | ⟨hg, _⟩
          · exact Or.inr hS
          · exact Or.inl (Or.inr hE)
          · exact absurd hg hg_n
      have h1 := card_le_add_of_union (S0_bar4 ∪ (S1Of ⟨cubicRx, hrx⟩ : Set Ω)) (S1Of ⟨cubicS, hs⟩ : Set Ω) hcov
      have h2 := card_set_union_le S0_bar4 (S1Of ⟨cubicRx, hrx⟩ : Set Ω)
      omega
  · -- CASE 4: G = O
    by_cases hV4 : ∃ t₀ : Torus Γ, torusAct Γ ⟨cubicRx, hrx⟩ t₀ = t₀ ∧ torusAct Γ ⟨cubicRy, hry⟩ t₀ = t₀
    · exact hO_V4_nonempty_le7 hg_y hV4
    · push Not at hV4
      rw [hM_eq]
      have hgm : cubicG1m10 ∈ pointGroup Γ := (pointGroup Γ).mul_mem hrz hg_y
      let PD2 : Set (Torus Γ) := {t | torusAct Γ ⟨cubicG110, hg_y⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t}
      let SD2 : Set Ω := {ω | ∃ (t : Torus Γ) (ht : t ∈ PD2),
        ω = orbOfPoint Γ t (finrank_zero_of_D2p hg_y hgm ht.1 ht.2)}
      let PD3 : Set (Torus Γ) := {t | torusAct Γ ⟨cubicS, hs⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t}
      let SD3 : Set Ω := {ω | ∃ (t : Torus Γ) (ht : t ∈ PD3),
        ω = orbOfPoint Γ t (finrank_zero_of_D3 hs hgm ht.1 ht.2)}
      let SFace : Set Ω := S1Of ⟨cubicG110, hg_y⟩
      let S3F : Set Ω := S1Of ⟨cubicS, hs⟩
      let SEdge : Set Ω := S1Of ⟨cubicRx, hrx⟩
      have hface_sum : Nat.card (↥(SD2 ∪ SFace)) ≤ 2 := by
        have hU := card_set_union_le SD2 SFace
        by_cases hD2ne : PD2.Nonempty
        · rcases hD2ne with ⟨b, hbg, hbgm⟩
          have hf_emp : SFace = ∅ :=
            (s1_face_bounds hL hg_y hgm).2 ⟨b, hbg, finrank_zero_of_D2p hg_y hgm hbg hbgm⟩
          have hf0 : Nat.card SFace = 0 := by rw [hf_emp]; simp
          rcases cubic_fixD2p_card_le_four hL hg_y hgm with ⟨hfin4, hcard4⟩
          have h2 := card_zeroDim_sector_free_pair PD2 hfin4
            (fun t ht => finrank_zero_of_D2p hg_y hgm ht.1 ht.2) SD2
            (fun ω ⟨t, ht, hω⟩ => ⟨t, ht, hω⟩) ⟨cubicRx, hrx⟩
            (fun t ⟨htg, htgm⟩ => by
              have hc1 : (⟨cubicG110, hg_y⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ =
                  ⟨cubicRx, hrx⟩ * ⟨cubicG1m10, hgm⟩ := Subtype.ext (by
                change cubicG110 * cubicRx = cubicRx * cubicG1m10
                have h := cubicRx_conj_cubicG1m10
                have hinv : cubicRx⁻¹ = cubicRx := (inv_eq_of_mul_eq_one_right cubicRx_sq).symm
                rw [hinv] at h; rw [← h, mul_assoc, cubicRx_sq, mul_one])
              have hc2 : (⟨cubicG1m10, hgm⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ =
                  ⟨cubicRx, hrx⟩ * ⟨cubicG110, hg_y⟩ := Subtype.ext (by
                change cubicG1m10 * cubicRx = cubicRx * cubicG110
                have h := cubicRx_conj_cubicG110
                have hinv : cubicRx⁻¹ = cubicRx := (inv_eq_of_mul_eq_one_right cubicRx_sq).symm
                rw [hinv] at h; rw [← h, mul_assoc, cubicRx_sq, mul_one])
              exact ⟨by rw [← torusAct_mul, hc1, torusAct_mul, htgm],
                by rw [← torusAct_mul, hc2, torusAct_mul, htg]⟩)
            (fun t ⟨htg, htgm⟩ htx => by
              have htz : torusAct Γ ⟨cubicRz, hrz⟩ t = t := by
                have heq : (⟨cubicRz, hrz⟩ : pointGroup Γ) = ⟨cubicG1m10, hgm⟩ * ⟨cubicG110, hg_y⟩ :=
                  Subtype.ext (by change cubicRz = cubicG1m10 * cubicG110; simp only [cubicG1m10, mul_assoc, cubicG110_sq, mul_one])
                rw [heq, torusAct_mul, htg, htgm]
              have hty : torusAct Γ ⟨cubicRy, hry⟩ t = t := by
                have heq : (⟨cubicRy, hry⟩ : pointGroup Γ) = ⟨cubicRx, hrx⟩ * ⟨cubicRz, hrz⟩ :=
                  Subtype.ext cubicRx_mul_cubicRz.symm
                rw [heq, torusAct_mul, htz, htx]
              exact hV4 t htx hty)
          dsimp only [PD2] at h2
          omega
        · have hemp : SD2 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨t, ht, _⟩ => hD2ne ⟨t, ht⟩
          have hd0 : Nat.card SD2 = 0 := by rw [hemp]; simp
          have hf1 : Nat.card SFace ≤ 1 := (s1_face_bounds hL hg_y hgm).1
          omega
      have h3_sum : Nat.card (↥(SD3 ∪ S3F)) ≤ 2 := by
        have hU := card_set_union_le SD3 S3F
        by_cases hD3ne : PD3.Nonempty
        · rcases hD3ne with ⟨b, hbs, hbgm⟩
          have h3_emp : S3F = ∅ :=
            hS1_3.2.2 ⟨b, hbs, finrank_zero_of_D3 hs hgm hbs hbgm⟩
          have h30 : Nat.card S3F = 0 := by rw [h3_emp]; simp
          rcases cubic_fixD3_card_le_two hL hs hgm with ⟨hfin2, hcard2⟩
          have hle := card_zeroDim_sector_le PD3 hfin2
            (fun t ht => finrank_zero_of_D3 hs hgm ht.1 ht.2) SD3
            (fun ω ⟨t, ht, hω⟩ => ⟨t, ht, hω⟩)
          dsimp only [PD3] at hle
          omega
        · have hemp : SD3 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨t, ht, _⟩ => hD3ne ⟨t, ht⟩
          have hd0 : Nat.card SD3 = 0 := by rw [hemp]; simp
          have h31 : Nat.card S3F ≤ 1 := hS1_3.1
          omega
      have hcov : ∀ ω : Ω, ω ∈ SEdge ∨ ω ∈ (SD2 ∪ SFace) ∪ (SD3 ∪ S3F) := fun ω => by
        rcases hω_dim01 ω with h0 | h1
        · right
          rcases hdim0_cover ω h0 with ⟨hn, _⟩ | ⟨t, htx, hty, _⟩ | ⟨hb, _⟩ |
            ⟨_, _, t, htg, htgm, hω⟩ | ⟨_, _, t, hts, htgm, hω⟩
          · exact absurd hn hneg_n
          · exact absurd hty (hV4 t htx)
          · exact absurd hb hb_n
          · exact Or.inl (Or.inl ⟨t, ⟨htg, htgm⟩, hω⟩)
          · exact Or.inr (Or.inl ⟨t, ⟨hts, htgm⟩, hω⟩)
        · rcases hdim1_cover ω h1 with hS | hE | ⟨_, hF⟩
          · exact Or.inr (Or.inr (Or.inr hS))
          · exact Or.inl hE
          · exact Or.inr (Or.inl (Or.inr hF))
      have h1 := card_le_add_of_union SEdge ((SD2 ∪ SFace) ∪ (SD3 ∪ S3F)) hcov
      have h2 := card_set_union_le (SD2 ∪ SFace) (SD3 ∪ S3F)
      have hele : Nat.card SEdge ≤ 2 := hS1_e.1
      omega
  · -- CASE 5: G = O_h
    by_cases hV4 : ∃ t₀ : Torus Γ, torusAct Γ ⟨cubicRx, hrx⟩ t₀ = t₀ ∧ torusAct Γ ⟨cubicRy, hry⟩ t₀ = t₀
    · exact hO_V4_nonempty_le7 hg_y hV4
    · push Not at hV4
      rw [hM_eq]
      have h3_emp : S1Of (Γ := Γ) ⟨cubicS, hs⟩ = ∅ := hS1_3.2.1 hneg_y
      have hgm : cubicG1m10 ∈ pointGroup Γ := (pointGroup Γ).mul_mem hrz hg_y
      have hmx : cubicMx ∈ pointGroup Γ := (pointGroup Γ).mul_mem hrx hneg_y
      have hmx_free : ∀ t : Torus Γ, torusAct Γ ⟨cubicMx, hmx⟩ t ≠ t :=
        cubic_mx_free_of_V4_empty hrx hry hs hneg_y (fun t ⟨hx, hy⟩ => hV4 t hx hy)
      let gK4 : Fin 4 → pointGroup Γ := fun i => match i with
        | 0 => 1 | 1 => ⟨cubicRx, hrx⟩ | 2 => ⟨negOrth 3, hneg_y⟩ | 3 => ⟨cubicMx, hmx⟩
      have hK4_free : ∀ t : Torus Γ,
          torusAct Γ ⟨cubicRz, hrz⟩ t = t → torusAct Γ ⟨negOrth 3, hneg_y⟩ t ≠ t →
          ∀ i j : Fin 4, i ≠ j → torusAct Γ (gK4 i) t ≠ torusAct Γ (gK4 j) t := by
        intro t htz htn i j hij heq
        have hstep : ∀ (a b : pointGroup Γ), torusAct Γ a t = torusAct Γ b t →
            torusAct Γ (b⁻¹ * a) t = t := fun a b h => by rw [torusAct_mul, h, torusAct_inv_apply]
        have hrx_ne : torusAct Γ ⟨cubicRx, hrx⟩ t ≠ t := fun htx => by
          have hty : torusAct Γ ⟨cubicRy, hry⟩ t = t := by
            have heq' : (⟨cubicRy, hry⟩ : pointGroup Γ) = ⟨cubicRx, hrx⟩ * ⟨cubicRz, hrz⟩ :=
              Subtype.ext cubicRx_mul_cubicRz.symm
            rw [heq', torusAct_mul, htz, htx]
          exact hV4 t htx hty
        have hneg_sq : (⟨negOrth 3, hneg_y⟩ : pointGroup Γ) * ⟨negOrth 3, hneg_y⟩ = 1 :=
          Subtype.ext (by apply LinearIsometryEquiv.ext; intro v; change -(-v) = v; simp)
        have hmx_sq : (⟨cubicMx, hmx⟩ : pointGroup Γ) * ⟨cubicMx, hmx⟩ = 1 :=
          Subtype.ext (by
            change (cubicRx * negOrth 3) * (cubicRx * negOrth 3) = 1
            rw [mul_assoc, ← mul_assoc (negOrth 3), negOrth_comm_cubic, ← mul_assoc, ← mul_assoc,
              cubicRx_sq, one_mul]
            apply LinearIsometryEquiv.ext; intro v; change -(-v) = v; simp)
        have hinv_rx : (⟨cubicRx, hrx⟩ : pointGroup Γ)⁻¹ = ⟨cubicRx, hrx⟩ :=
          Subtype.ext (inv_eq_of_mul_eq_one_right cubicRx_sq)
        have hinv_neg : (⟨negOrth 3, hneg_y⟩ : pointGroup Γ)⁻¹ = ⟨negOrth 3, hneg_y⟩ :=
          inv_eq_of_mul_eq_one_right hneg_sq
        have hinv_mx : (⟨cubicMx, hmx⟩ : pointGroup Γ)⁻¹ = ⟨cubicMx, hmx⟩ :=
          inv_eq_of_mul_eq_one_right hmx_sq
        have hm1 : (⟨cubicRx, hrx⟩ : pointGroup Γ) * ⟨negOrth 3, hneg_y⟩ = ⟨cubicMx, hmx⟩ := Subtype.ext rfl
        have hm2 : (⟨negOrth 3, hneg_y⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ = ⟨cubicMx, hmx⟩ :=
          Subtype.ext (negOrth_comm_cubic cubicRx)
        have hm3 : (⟨cubicRx, hrx⟩ : pointGroup Γ) * ⟨cubicMx, hmx⟩ = ⟨negOrth 3, hneg_y⟩ :=
          Subtype.ext (by change cubicRx * (cubicRx * negOrth 3) = negOrth 3; rw [← mul_assoc, cubicRx_sq, one_mul])
        have hm4 : (⟨cubicMx, hmx⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ = ⟨negOrth 3, hneg_y⟩ :=
          Subtype.ext (by
            change (cubicRx * negOrth 3) * cubicRx = negOrth 3
            rw [mul_assoc, negOrth_comm_cubic, ← mul_assoc, cubicRx_sq, one_mul])
        have hm5 : (⟨negOrth 3, hneg_y⟩ : pointGroup Γ) * ⟨cubicMx, hmx⟩ = ⟨cubicRx, hrx⟩ := by
          rw [← hm2, ← mul_assoc, hneg_sq, one_mul]
        have hm6 : (⟨cubicMx, hmx⟩ : pointGroup Γ) * ⟨negOrth 3, hneg_y⟩ = ⟨cubicRx, hrx⟩ := by
          rw [← hm1, mul_assoc, hneg_sq, mul_one]
        have hfix := hstep (gK4 i) (gK4 j) heq
        fin_cases i <;> fin_cases j <;> try (exact hij rfl)
        all_goals
          dsimp only [gK4] at hfix
          simp only [inv_one, one_mul, mul_one, hinv_rx, hinv_neg, hinv_mx,
            hm1, hm2, hm3, hm4, hm5, hm6] at hfix
          first | exact hrx_ne hfix | exact htn hfix | exact hmx_free t hfix
      -- Sector (i): S0_neg ≤ 2
      let S0_neg : Set Ω := {ω | ∃ (t : Torus Γ) (ht : torusAct Γ ⟨negOrth 3, hneg_y⟩ t = t),
        ω = orbOfPoint Γ t (finrank_zero_of_neg hneg_y ht)}
      have hneg_le2 : Nat.card S0_neg ≤ 2 := hS0_neg_le2 hneg_y (fun t ⟨hx, hy⟩ => hV4 t hx hy)
      let SEdge : Set Ω := S1Of ⟨cubicRx, hrx⟩
      let SFace : Set Ω := S1Of ⟨cubicG110, hg_y⟩
      -- Sector (ii): Sbar4 ∪ SEdge ≤ 2
      let Pbar4 : Set (Torus Γ) :=
        {t | torusAct Γ ⟨cubicBar4z, hb_y⟩ t = t ∧ torusAct Γ ⟨negOrth 3, hneg_y⟩ t ≠ t}
      let Sbar4 : Set Ω := {ω | ∃ (t : Torus Γ) (ht : t ∈ Pbar4),
        ω = orbOfPoint Γ t (finrank_zero_of_bar4z hb_y ht.1)}
      have hbar4_edge_le2 : Nat.card (↥(Sbar4 ∪ SEdge)) ≤ 2 := by
        have hU := card_set_union_le Sbar4 SEdge
        by_cases hne : Pbar4.Nonempty
        · rcases hne with ⟨b, hbb, hbn⟩
          have hbz : torusAct Γ ⟨cubicRz, hrz⟩ b = b := by
            have heq : (⟨cubicRz, hrz⟩ : pointGroup Γ) = ⟨cubicBar4z, hb_y⟩ * ⟨cubicBar4z, hb_y⟩ :=
              Subtype.ext cubicBar4z_sq.symm
            rw [heq, torusAct_mul, hbb, hbb]
          let b' : Torus Γ := torusAct Γ ⟨cubicS, hs⟩⁻¹ b
          have hb'x : torusAct Γ ⟨cubicRx, hrx⟩ b' = b' := by
            have h1 : (⟨cubicRx, hrx⟩ : pointGroup Γ) * ⟨cubicS, hs⟩⁻¹ =
                ⟨cubicS, hs⟩⁻¹ * ⟨cubicRz, hrz⟩ := Subtype.ext (by
              change cubicRx * cubicS⁻¹ = cubicS⁻¹ * (cubicS * cubicRx * cubicS⁻¹); group)
            rw [← torusAct_mul, h1, torusAct_mul, hbz]
          have hb'0 : Module.finrank ℝ (pointFixSubspace (torusStab Γ b')) = 0 := by
            rw [torusStab_torusAct, (pointFixSubspace_conj _ _).2, finrank_zero_of_bar4z hb_y hbb]
          have he1 : Nat.card SEdge ≤ 1 :=
            hS1_e.2.2 (fun t ⟨hx, hy⟩ => hV4 t hx hy) ⟨b', hb'x, hb'0⟩
          rcases cubic_fixBar4z_card_le_four hL hb_y with ⟨hfin4, hcard4⟩
          have hPsub : Pbar4 ⊆ {t | torusAct Γ ⟨cubicBar4z, hb_y⟩ t = t} := fun _ ht => ht.1
          have hPfin : Pbar4.Finite := hfin4.subset hPsub
          have hPcard : Nat.card Pbar4 ≤ 4 := by
            have _ : Finite {t | torusAct Γ ⟨cubicBar4z, hb_y⟩ t = t} := hfin4.to_subtype
            exact (Nat.card_le_card_of_injective (Set.inclusion hPsub) (Set.inclusion_injective hPsub)).trans hcard4
          have h4 := card_zeroDim_sector_free_four Pbar4 hPfin
            (fun t ht => finrank_zero_of_bar4z hb_y ht.1) Sbar4
            (fun ω ⟨t, ht, hω⟩ => ⟨t, ht, hω⟩) gK4
            (fun i t ⟨htb, htn⟩ => by
              have hpres_neg : ∀ g : pointGroup Γ, torusAct Γ ⟨negOrth 3, hneg_y⟩ (torusAct Γ g t) ≠ torusAct Γ g t := by
                intro g heq; apply htn
                have h1 := congrArg (torusAct Γ g⁻¹) heq
                rw [← torusAct_mul, show g⁻¹ * ⟨negOrth 3, hneg_y⟩ = ⟨negOrth 3, hneg_y⟩ * g⁻¹
                  from Subtype.ext (negOrth_comm_cubic g.1⁻¹).symm, torusAct_mul, torusAct_inv_apply] at h1
                exact h1
              refine ⟨?_, hpres_neg (gK4 i)⟩
              have hrx_pres : ∀ s : Torus Γ, torusAct Γ ⟨cubicBar4z, hb_y⟩ s = s →
                  torusAct Γ ⟨cubicBar4z, hb_y⟩ (torusAct Γ ⟨cubicRx, hrx⟩ s) =
                    torusAct Γ ⟨cubicRx, hrx⟩ s := fun s hs' => by
                have hconj : (⟨cubicBar4z, hb_y⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ =
                    ⟨cubicRx, hrx⟩ * ⟨cubicBar4z, hb_y⟩⁻¹ := Subtype.ext (by
                  change cubicBar4z * cubicRx = cubicRx * cubicBar4z⁻¹
                  rw [← cubicRx_conj_cubicBar4z, ← mul_assoc, ← mul_assoc, cubicRx_sq, one_mul]
                  have hinv : cubicRx⁻¹ = cubicRx := (inv_eq_of_mul_eq_one_right cubicRx_sq).symm
                  rw [hinv])
                rw [← torusAct_mul, hconj, torusAct_mul]
                have hbi : torusAct Γ ⟨cubicBar4z, hb_y⟩⁻¹ s = s := by
                  conv_lhs => rw [← hs']; exact torusAct_inv_apply Γ ⟨cubicBar4z, hb_y⟩ s
                rw [hbi]
              have hneg_pres : ∀ s : Torus Γ, torusAct Γ ⟨cubicBar4z, hb_y⟩ s = s →
                  torusAct Γ ⟨cubicBar4z, hb_y⟩ (torusAct Γ ⟨negOrth 3, hneg_y⟩ s) =
                    torusAct Γ ⟨negOrth 3, hneg_y⟩ s := fun s hs' => by
                rw [← torusAct_mul, show (⟨cubicBar4z, hb_y⟩ : pointGroup Γ) * ⟨negOrth 3, hneg_y⟩ =
                  ⟨negOrth 3, hneg_y⟩ * ⟨cubicBar4z, hb_y⟩ from Subtype.ext (negOrth_comm_cubic _).symm,
                  torusAct_mul, hs']
              fin_cases i
              · dsimp only [gK4]; rw [torusAct_one]; exact htb
              · exact hrx_pres t htb
              · exact hneg_pres t htb
              · have hmx_eq : gK4 3 = ⟨cubicRx, hrx⟩ * ⟨negOrth 3, hneg_y⟩ := Subtype.ext rfl
                rw [hmx_eq, torusAct_mul]
                exact hrx_pres _ (hneg_pres t htb))
            (fun t ⟨htb, htn⟩ i j hij => hK4_free t (by
              have heq : (⟨cubicRz, hrz⟩ : pointGroup Γ) = ⟨cubicBar4z, hb_y⟩ * ⟨cubicBar4z, hb_y⟩ :=
                Subtype.ext cubicBar4z_sq.symm
              rw [heq, torusAct_mul, htb, htb]) htn i j hij)
          omega
        · have hemp : Sbar4 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨t, ht, _⟩ => hne ⟨t, ht⟩
          have hb0 : Nat.card Sbar4 = 0 := by rw [hemp]; simp
          have hele : Nat.card SEdge ≤ 2 := hS1_e.1
          omega
      -- Sector (iii): SD2 ∪ SFace ≤ 1
      let PD2 : Set (Torus Γ) :=
        {t | (torusAct Γ ⟨cubicG110, hg_y⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t) ∧
          torusAct Γ ⟨negOrth 3, hneg_y⟩ t ≠ t}
      let SD2 : Set Ω := {ω | ∃ (t : Torus Γ) (ht : t ∈ PD2),
        ω = orbOfPoint Γ t (finrank_zero_of_D2p hg_y hgm ht.1.1 ht.1.2)}
      have hD2_face_le1 : Nat.card (↥(SD2 ∪ SFace)) ≤ 1 := by
        have hU := card_set_union_le SD2 SFace
        by_cases hne : PD2.Nonempty
        · rcases hne with ⟨b, ⟨hbg, hbgm⟩, _⟩
          have hf_emp : SFace = ∅ :=
            (s1_face_bounds hL hg_y hgm).2 ⟨b, hbg, finrank_zero_of_D2p hg_y hgm hbg hbgm⟩
          have hf0 : Nat.card SFace = 0 := by rw [hf_emp]; simp
          rcases cubic_fixD2p_card_le_four hL hg_y hgm with ⟨hfin4, hcard4⟩
          have hPsub : PD2 ⊆ {t | torusAct Γ ⟨cubicG110, hg_y⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t} :=
            fun _ ht => ht.1
          have hPfin : PD2.Finite := hfin4.subset hPsub
          have hPcard : Nat.card PD2 ≤ 4 := by
            have _ : Finite {t | torusAct Γ ⟨cubicG110, hg_y⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t} :=
              hfin4.to_subtype
            exact (Nat.card_le_card_of_injective (Set.inclusion hPsub) (Set.inclusion_injective hPsub)).trans hcard4
          have h4 := card_zeroDim_sector_free_four PD2 hPfin
            (fun t ht => finrank_zero_of_D2p hg_y hgm ht.1.1 ht.1.2) SD2
            (fun ω ⟨t, ht, hω⟩ => ⟨t, ht, hω⟩) gK4
            (fun i t ⟨⟨htg, htgm⟩, htn⟩ => by
              have hpres_neg : ∀ g : pointGroup Γ, torusAct Γ ⟨negOrth 3, hneg_y⟩ (torusAct Γ g t) ≠ torusAct Γ g t := by
                intro g heq; apply htn
                have h1 := congrArg (torusAct Γ g⁻¹) heq
                rw [← torusAct_mul, show g⁻¹ * ⟨negOrth 3, hneg_y⟩ = ⟨negOrth 3, hneg_y⟩ * g⁻¹
                  from Subtype.ext (negOrth_comm_cubic g.1⁻¹).symm, torusAct_mul, torusAct_inv_apply] at h1
                exact h1
              have hrx_D2 : ∀ s : Torus Γ,
                  torusAct Γ ⟨cubicG110, hg_y⟩ s = s ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ s = s →
                  torusAct Γ ⟨cubicG110, hg_y⟩ (torusAct Γ ⟨cubicRx, hrx⟩ s) = torusAct Γ ⟨cubicRx, hrx⟩ s ∧
                  torusAct Γ ⟨cubicG1m10, hgm⟩ (torusAct Γ ⟨cubicRx, hrx⟩ s) = torusAct Γ ⟨cubicRx, hrx⟩ s := by
                rintro s ⟨hsg, hsgm⟩
                have hc1 : (⟨cubicG110, hg_y⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ =
                    ⟨cubicRx, hrx⟩ * ⟨cubicG1m10, hgm⟩ := Subtype.ext (by
                  change cubicG110 * cubicRx = cubicRx * cubicG1m10
                  have h := cubicRx_conj_cubicG1m10
                  have hinv : cubicRx⁻¹ = cubicRx := (inv_eq_of_mul_eq_one_right cubicRx_sq).symm
                  rw [hinv] at h; rw [← h, mul_assoc, cubicRx_sq, mul_one])
                have hc2 : (⟨cubicG1m10, hgm⟩ : pointGroup Γ) * ⟨cubicRx, hrx⟩ =
                    ⟨cubicRx, hrx⟩ * ⟨cubicG110, hg_y⟩ := Subtype.ext (by
                  change cubicG1m10 * cubicRx = cubicRx * cubicG110
                  have h := cubicRx_conj_cubicG110
                  have hinv : cubicRx⁻¹ = cubicRx := (inv_eq_of_mul_eq_one_right cubicRx_sq).symm
                  rw [hinv] at h; rw [← h, mul_assoc, cubicRx_sq, mul_one])
                exact ⟨by rw [← torusAct_mul, hc1, torusAct_mul, hsgm],
                  by rw [← torusAct_mul, hc2, torusAct_mul, hsg]⟩
              have hneg_D2 : ∀ s : Torus Γ,
                  torusAct Γ ⟨cubicG110, hg_y⟩ s = s ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ s = s →
                  torusAct Γ ⟨cubicG110, hg_y⟩ (torusAct Γ ⟨negOrth 3, hneg_y⟩ s) = torusAct Γ ⟨negOrth 3, hneg_y⟩ s ∧
                  torusAct Γ ⟨cubicG1m10, hgm⟩ (torusAct Γ ⟨negOrth 3, hneg_y⟩ s) = torusAct Γ ⟨negOrth 3, hneg_y⟩ s := by
                rintro s ⟨hsg, hsgm⟩
                exact ⟨by rw [← torusAct_mul, show (⟨cubicG110, hg_y⟩ : pointGroup Γ) * ⟨negOrth 3, hneg_y⟩ =
                    ⟨negOrth 3, hneg_y⟩ * ⟨cubicG110, hg_y⟩ from Subtype.ext (negOrth_comm_cubic _).symm,
                    torusAct_mul, hsg],
                  by rw [← torusAct_mul, show (⟨cubicG1m10, hgm⟩ : pointGroup Γ) * ⟨negOrth 3, hneg_y⟩ =
                    ⟨negOrth 3, hneg_y⟩ * ⟨cubicG1m10, hgm⟩ from Subtype.ext (negOrth_comm_cubic _).symm,
                    torusAct_mul, hsgm]⟩
              refine ⟨?_, hpres_neg (gK4 i)⟩
              fin_cases i
              · dsimp only [gK4]; rw [torusAct_one]; exact ⟨htg, htgm⟩
              · exact hrx_D2 t ⟨htg, htgm⟩
              · exact hneg_D2 t ⟨htg, htgm⟩
              · have hmx_eq : gK4 3 = ⟨cubicRx, hrx⟩ * ⟨negOrth 3, hneg_y⟩ := Subtype.ext rfl
                rw [hmx_eq, torusAct_mul]
                exact hrx_D2 _ (hneg_D2 t ⟨htg, htgm⟩))
            (fun t ⟨⟨htg, htgm⟩, htn⟩ i j hij => hK4_free t (by
              have heq : (⟨cubicRz, hrz⟩ : pointGroup Γ) = ⟨cubicG1m10, hgm⟩ * ⟨cubicG110, hg_y⟩ :=
                Subtype.ext (by change cubicRz = cubicG1m10 * cubicG110; simp only [cubicG1m10, mul_assoc, cubicG110_sq, mul_one])
              rw [heq, torusAct_mul, htg, htgm]) htn i j hij)
          omega
        · have hemp : SD2 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨t, ht, _⟩ => hne ⟨t, ht⟩
          have hd0 : Nat.card SD2 = 0 := by rw [hemp]; simp
          have hf1 : Nat.card SFace ≤ 1 := (s1_face_bounds hL hg_y hgm).1
          omega
      -- Sector (iv): SD3 ≤ 1 (free -I on size ≤ 2)
      let PD3 : Set (Torus Γ) :=
        {t | (torusAct Γ ⟨cubicS, hs⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t) ∧
          torusAct Γ ⟨negOrth 3, hneg_y⟩ t ≠ t}
      let SD3 : Set Ω := {ω | ∃ (t : Torus Γ) (ht : t ∈ PD3),
        ω = orbOfPoint Γ t (finrank_zero_of_D3 hs hgm ht.1.1 ht.1.2)}
      have hD3_le1 : Nat.card SD3 ≤ 1 := by
        rcases cubic_fixD3_card_le_two hL hs hgm with ⟨hfin2, hcard2⟩
        have hPsub : PD3 ⊆ {t | torusAct Γ ⟨cubicS, hs⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t} :=
          fun _ ht => ht.1
        have hPfin : PD3.Finite := hfin2.subset hPsub
        have hPcard : Nat.card PD3 ≤ 2 := by
          have _ : Finite {t | torusAct Γ ⟨cubicS, hs⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t} :=
            hfin2.to_subtype
          exact (Nat.card_le_card_of_injective (Set.inclusion hPsub) (Set.inclusion_injective hPsub)).trans hcard2
        have h2 := card_zeroDim_sector_free_pair PD3 hPfin
          (fun t ht => finrank_zero_of_D3 hs hgm ht.1.1 ht.1.2) SD3
          (fun ω ⟨t, ht, hω⟩ => ⟨t, ht, hω⟩) ⟨negOrth 3, hneg_y⟩
          (fun t ⟨⟨hts, htgm⟩, htn⟩ =>
            ⟨⟨by rw [← torusAct_mul, show (⟨cubicS, hs⟩ : pointGroup Γ) * ⟨negOrth 3, hneg_y⟩ =
                ⟨negOrth 3, hneg_y⟩ * ⟨cubicS, hs⟩ from Subtype.ext (negOrth_comm_cubic _).symm,
                torusAct_mul, hts],
              by rw [← torusAct_mul, show (⟨cubicG1m10, hgm⟩ : pointGroup Γ) * ⟨negOrth 3, hneg_y⟩ =
                ⟨negOrth 3, hneg_y⟩ * ⟨cubicG1m10, hgm⟩ from Subtype.ext (negOrth_comm_cubic _).symm,
                torusAct_mul, htgm]⟩,
             fun heq => htn (by
               have hneg_sq : (⟨negOrth 3, hneg_y⟩ : pointGroup Γ) * ⟨negOrth 3, hneg_y⟩ = 1 :=
                 Subtype.ext (by apply LinearIsometryEquiv.ext; intro v; change -(-v) = v; simp)
               rw [← torusAct_mul, hneg_sq, torusAct_one] at heq; exact heq.symm)⟩)
          (fun t ⟨_, htn⟩ => htn)
        omega
      -- Cover all of Ω by the 4 sectors: 2 + 2 + 1 + 1 = 6 ≤ 7!
      have hcov : ∀ ω : Ω,
          ω ∈ S0_neg ∪ (Sbar4 ∪ SEdge) ∨ ω ∈ (SD2 ∪ SFace) ∪ SD3 := fun ω => by
        rcases hω_dim01 ω with h0 | h1
        · rcases hdim0_cover ω h0 with ⟨_, t, htn, hω⟩ | ⟨t, htx, hty, _⟩ |
            ⟨_, t, htb, hω⟩ | ⟨_, _, t, htg, htgm, hω⟩ | ⟨_, _, t, hts, htgm, hω⟩
          · exact Or.inl (Or.inl ⟨t, htn, hω⟩)
          · exact absurd hty (hV4 t htx)
          · by_cases htn : torusAct Γ ⟨negOrth 3, hneg_y⟩ t = t
            · exact Or.inl (Or.inl ⟨t, htn, hω⟩)
            · exact Or.inl (Or.inr (Or.inl ⟨t, ⟨htb, htn⟩, hω⟩))
          · by_cases htn : torusAct Γ ⟨negOrth 3, hneg_y⟩ t = t
            · exact Or.inl (Or.inl ⟨t, htn, hω⟩)
            · exact Or.inr (Or.inl (Or.inl ⟨t, ⟨⟨htg, htgm⟩, htn⟩, hω⟩))
          · by_cases htn : torusAct Γ ⟨negOrth 3, hneg_y⟩ t = t
            · exact Or.inl (Or.inl ⟨t, htn, hω⟩)
            · exact Or.inr (Or.inr ⟨t, ⟨⟨hts, htgm⟩, htn⟩, hω⟩)
        · rcases hdim1_cover ω h1 with hS | hE | ⟨_, hF⟩
          · rw [h3_emp] at hS; exact False.elim hS
          · exact Or.inl (Or.inr (Or.inr hE))
          · exact Or.inr (Or.inl (Or.inr hF))
      have h1 := card_le_add_of_union (S0_neg ∪ (Sbar4 ∪ SEdge)) ((SD2 ∪ SFace) ∪ SD3) hcov
      have h2 := card_set_union_le S0_neg (Sbar4 ∪ SEdge)
      have h3 := card_set_union_le (SD2 ∪ SFace) SD3
      omega

/-! ### 4. Main Exported Theorems `C22` and `C23` -/

/-- **Theorem 2.11 (`C22`, Computer-Free 3D Cubic Bound, Free of `LebedevaBoxRigidityProp`):**
every `ℚ`-irreducible 3-dimensional cocompact crystallographic group satisfies
`Finite (MaxFiniteClasses Γ) ∧ M Γ ≤ 7`, given only `CubicPointGroupClassProp Γ`. -/
theorem thm_2_11_dim3_cubic_of (Γ : Subgroup (EucIsom 3))
    (hΓ : IsCocompactCryst Γ) (hirr : IsQIrreducible Γ)
    (hCubic : CubicPointGroupClassProp Γ) :
    Finite (MaxFiniteClasses Γ) ∧ M Γ ≤ 7 := by
  refine ⟨finite_maxFiniteClasses_of_cocompact hΓ, ?_⟩
  rcases hCubic hΓ hirr with ⟨U, hU⟩
  let Γ₁ := orthConjSubgroup U Γ
  have h1 := orthConjSubgroup_preserves U Γ hΓ
  have hA4_1 : cubicA4 ≤ pointGroup Γ₁ := fun g hg => (h1.2.2.2.2.2.1 g).mpr (hU g |>.1 hg)
  have hOh_1 : pointGroup Γ₁ ≤ cubicOh := fun g hg => by
    have h0 : U⁻¹ * g * U ∈ pointGroup Γ := (h1.2.2.2.2.2.1 g).mp hg
    have h2 := (hU (U⁻¹ * g * U)).2 h0
    simpa [mul_assoc] using h2
  rcases cubic_bravais_classification Γ₁ h1.1 hA4_1 with ⟨c, hc, hL⟩
  let Γ₂ := scaleSubgroup hc Γ₁
  have h2 := scaleSubgroup_preserves hc Γ₁ h1.1
  have hM_eq : M Γ₂ = M Γ := h2.2.2.2.1.trans h1.2.2.2.1
  rw [← hM_eq]
  exact thm_2_11_dim3_cubic_std Γ₂ h2.1 (h2.2.1 (h1.2.1 hirr))
    (by rw [h2.2.2.2.2.2.1]; exact hA4_1)
    (by rw [h2.2.2.2.2.2.1]; exact hOh_1)
    hL

/-- Helper: strict subspace of `rationalSpace Δ` has strictly smaller `ℚ`-finrank (`1 ≤ dim < m`). -/
private theorem finrank_lt_of_proper_le_rationalSpace {m : ℕ} {Δ : Subgroup (EucIsom m)}
    (hΔ : IsCocompactCryst Δ) {U₁ : Submodule ℚ (Euc m)}
    (hle : U₁ ≤ rationalSpace Δ) (hUbot : U₁ ≠ ⊥) (hUtop : U₁ ≠ rationalSpace Δ) :
    0 < Module.finrank ℚ U₁ ∧ Module.finrank ℚ U₁ < m := by
  have ⟨hfinR, hrankR⟩ := rationalSpace_finite_and_finrank hΔ
  have _ : Module.Finite ℚ (rationalSpace Δ) := hfinR
  let U₁' : Submodule ℚ (rationalSpace Δ) := U₁.comap (rationalSpace Δ).subtype
  let eU : U₁' ≃ₗ[ℚ] U₁ :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hrankU : Module.finrank ℚ U₁' = Module.finrank ℚ U₁ := eU.finrank_eq
  have hltTop : U₁' < ⊤ := lt_of_le_of_ne le_top (fun heq => hUtop (le_antisymm hle fun v hv => by
    have : (⟨v, hv⟩ : rationalSpace Δ) ∈ U₁' := heq.symm ▸ Submodule.mem_top
    exact this))
  have hneBot' : U₁' ≠ ⊥ := fun hbot => hUbot (eq_bot_iff.mpr fun v hv => by
    have : (⟨v, hle hv⟩ : rationalSpace Δ) ∈ U₁' := hv
    rw [hbot, Submodule.mem_bot] at this
    exact (Submodule.mem_bot ℚ).mpr (congrArg Subtype.val this))
  have hpos : 0 < Module.finrank ℚ U₁' := by
    by_contra h0
    have h0' : Module.finrank ℚ U₁' = 0 := by omega
    exact hneBot' (Submodule.finrank_eq_zero.mp h0')
  have hlt : Module.finrank ℚ U₁' < Module.finrank ℚ (rationalSpace Δ) :=
    Submodule.finrank_lt hltTop.ne
  omega

/-- Cocompact case of `C23` for dimension `k ≤ 3` (free of `LebedevaBoxRigidityProp`). -/
private theorem dim_le_3_cocompact {k : ℕ} (hk : k ≤ 3) (Δ : Subgroup (EucIsom k))
    (hΔ : IsCocompactCryst Δ)
    (hCubic : ∀ Δ' : Subgroup (EucIsom 3), CubicPointGroupClassProp Δ')
    (hNle : ∀ (m : ℕ), m ≤ 3 → ∀ Δ' : Subgroup (EucIsom m), IsCocompactCryst Δ' → N Δ' ≤ 2 ^ m)
    (hDim1 : ∀ Δ' : Subgroup (EucIsom 1), IsCocompactCryst Δ' →
      Finite (MaxFiniteClasses Δ') ∧ M Δ' ≤ 2)
    (hFibration : ∀ (m : ℕ), m ≤ 3 → ∀ (Δ' : Subgroup (EucIsom m)),
      IsCocompactCryst Δ' →
      ∀ (U₁ : Submodule ℚ (Euc m)),
        IsGInvariantQSubspace Δ' U₁ → U₁ ≠ ⊥ → U₁ ≠ rationalSpace Δ' →
        let n₁ := Module.finrank ℚ U₁
        let n₂ := m - n₁
        ∃ (ΓB : Subgroup (EucIsom n₂))
          (Γf : MaxFiniteClasses ΓB → Subgroup (EucIsom n₁)),
          IsCocompactCryst ΓB ∧
          (∀ α : MaxFiniteClasses ΓB, IsCocompactCryst (Γf α)) ∧
          (∀ B : ℕ, (∀ α : MaxFiniteClasses ΓB, M (Γf α) ≤ B) → M Δ' ≤ M ΓB * B)) :
    Finite (MaxFiniteClasses Δ) ∧ M Δ ≤ 2 ^ k := by
  have hDim2 : ∀ Δ₂ : Subgroup (EucIsom 2), IsCocompactCryst Δ₂ →
      Finite (MaxFiniteClasses Δ₂) ∧ M Δ₂ ≤ 4 := by
    intro Δ₂ hΔ₂
    have hfin₂ := finite_maxFiniteClasses_of_cocompact hΔ₂
    refine ⟨hfin₂, ?_⟩
    by_cases hirr₂ : IsQIrreducible Δ₂
    · by_cases htf : IsTorsionFree Δ₂
      · have hle1 := M_le_one_of_torsionFree htf
        omega
      · have hall0 : ∀ c : MaxFiniteClasses Δ₂, classDim c = 0 := fun c => by
          induction c using Quotient.inductionOn' with | h F =>
          change fixDim F.1 = 0
          by_contra hne0
          have hle := (lem_2_9_dim_obs_proved Δ₂ hΔ₂ F.1 F.2 (Nat.pos_of_ne_zero hne0)).2.1 hirr₂ htf
          omega
        have hMN : M Δ₂ = N Δ₂ := Nat.card_congr
          { toFun := fun c => ⟨c, hall0 c⟩, invFun := fun c => c.1,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [hMN]
        exact hNle 2 (by omega) Δ₂ hΔ₂
    · have ⟨_, hrankR⟩ := rationalSpace_finite_and_finrank hΔ₂
      have hneBot : rationalSpace Δ₂ ≠ ⊥ := fun hbot => by
        rw [hbot, finrank_bot] at hrankR; omega
      have hexU : ∃ U₁ : Submodule ℚ (Euc 2),
          IsGInvariantQSubspace Δ₂ U₁ ∧ U₁ ≠ ⊥ ∧ U₁ ≠ rationalSpace Δ₂ := by
        by_contra hno; push Not at hno
        exact hirr₂ ⟨hneBot, fun W hW => by
          by_cases h0 : W = ⊥
          · exact Or.inl h0
          · exact Or.inr (hno W hW h0)⟩
      rcases hexU with ⟨U₁, hUinv, hUbot, hUtop⟩
      have ⟨hpos, hlt⟩ := finrank_lt_of_proper_le_rationalSpace hΔ₂ hUinv.1 hUbot hUtop
      rcases hFibration 2 (by omega) Δ₂ hΔ₂ U₁ hUinv hUbot hUtop with ⟨ΓB, Γf, hΓB, hΓf, hbound⟩
      generalize hn₁ : Module.finrank ℚ U₁ = n₁ at hpos hlt ΓB Γf hΓB hΓf hbound
      have h1 : n₁ = 1 := by omega
      subst h1
      have hB2 : M ΓB ≤ 2 := (hDim1 ΓB hΓB).2
      have hf2 : ∀ α : MaxFiniteClasses ΓB, M (Γf α) ≤ 2 := fun α => (hDim1 (Γf α) (hΓf α)).2
      calc M Δ₂ ≤ M ΓB * 2 := hbound 2 hf2
        _ ≤ 2 * 2 := Nat.mul_le_mul_right 2 hB2
        _ = 4 := by norm_num
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · have hsub_isom : Subsingleton (EucIsom 0) := ⟨fun f g => by
      apply IsometryEquiv.ext; intro x; ext i; exact Fin.elim0 i⟩
    have hsub_MFC : Subsingleton (MaxFiniteClasses Δ) := ⟨fun c₁ c₂ => by
      induction c₁ using Quotient.inductionOn' with | h F₁ =>
      induction c₂ using Quotient.inductionOn' with | h F₂ =>
      have htop : ∀ F : Subgroup Δ, IsMaximalFinite Δ F → F = ⊤ := fun F hF =>
        (hF.2 ⊤ (Set.toFinite _) le_top).symm
      exact Quotient.sound ⟨1, fun x => by simp [htop F₁.1 F₁.2, htop F₂.1 F₂.2]⟩⟩
    exact ⟨Finite.of_subsingleton, card_le_one_of_subsingleton⟩
  · exact hDim1 Δ hΔ
  · exact hDim2 Δ hΔ
  · by_cases hirr₃ : IsQIrreducible Δ
    · have ⟨hfin, hle7⟩ := thm_2_11_dim3_cubic_of Δ hΔ hirr₃ (hCubic Δ)
      exact ⟨hfin, by omega⟩
    · refine ⟨finite_maxFiniteClasses_of_cocompact hΔ, ?_⟩
      have ⟨_, hrankR⟩ := rationalSpace_finite_and_finrank hΔ
      have hneBot : rationalSpace Δ ≠ ⊥ := fun hbot => by
        rw [hbot, finrank_bot] at hrankR; omega
      have hexU : ∃ U₁ : Submodule ℚ (Euc 3),
          IsGInvariantQSubspace Δ U₁ ∧ U₁ ≠ ⊥ ∧ U₁ ≠ rationalSpace Δ := by
        by_contra hno; push Not at hno
        exact hirr₃ ⟨hneBot, fun W hW => by
          by_cases h0 : W = ⊥
          · exact Or.inl h0
          · exact Or.inr (hno W hW h0)⟩
      rcases hexU with ⟨U₁, hUinv, hUbot, hUtop⟩
      have ⟨hpos, hlt⟩ := finrank_lt_of_proper_le_rationalSpace hΔ hUinv.1 hUbot hUtop
      rcases hFibration 3 le_rfl Δ hΔ U₁ hUinv hUbot hUtop with ⟨ΓB, Γf, hΓB, hΓf, hbound⟩
      generalize hn₁ : Module.finrank ℚ U₁ = n₁ at hpos hlt ΓB Γf hΓB hΓf hbound
      have h12 : n₁ = 1 ∨ n₁ = 2 := by omega
      rcases h12 with rfl | rfl
      · have hB4 : M ΓB ≤ 4 := (hDim2 ΓB hΓB).2
        have hf2 : ∀ α : MaxFiniteClasses ΓB, M (Γf α) ≤ 2 := fun α => (hDim1 (Γf α) (hΓf α)).2
        calc M Δ ≤ M ΓB * 2 := hbound 2 hf2
          _ ≤ 4 * 2 := Nat.mul_le_mul_right 2 hB4
          _ = 2 ^ 3 := by norm_num
      · have hB2 : M ΓB ≤ 2 := (hDim1 ΓB hΓB).2
        have hf4 : ∀ α : MaxFiniteClasses ΓB, M (Γf α) ≤ 4 := fun α => (hDim2 (Γf α) (hΓf α)).2
        calc M Δ ≤ M ΓB * 4 := hbound 4 hf4
          _ ≤ 2 * 4 := Nat.mul_le_mul_right 4 hB2
          _ = 2 ^ 3 := by norm_num

/-- **Theorem 2.11 (`C23`, Computer-Free Proof for `n ≤ 3`):**
every discrete isometric subgroup `Γ ≤ Isom(E^n)` with `n ≤ 3` satisfies
`Finite (MaxFiniteClasses Γ) ∧ M Γ ≤ 2 ^ n`, parametrized on cocompact reduction,
`N ≤ 2^m`, 1D exact bound, and `ℚ`-reducible fibration. -/
theorem thm_2_11_dim_le_3_of {n : ℕ} (hn : n ≤ 3) (Γ : Subgroup (EucIsom n))
    (hdisc : IsDiscreteIsomGroup Γ)
    (hBZ : BieberbachZassenhausProp n Γ)
    (hCubic : ∀ Δ : Subgroup (EucIsom 3), CubicPointGroupClassProp Δ)
    (hCocompact :
      ∃ (k : ℕ) (_ : k ≤ n) (Γbar : Subgroup (EucIsom k)),
        IsCocompactCryst Γbar ∧
        (Finite (MaxFiniteClasses Γ) ↔ Finite (MaxFiniteClasses Γbar)) ∧
        M Γ = M Γbar)
    (hNle : ∀ (m : ℕ), m ≤ 3 → ∀ Δ : Subgroup (EucIsom m), IsCocompactCryst Δ → N Δ ≤ 2 ^ m)
    (hDim1 : ∀ Δ : Subgroup (EucIsom 1), IsCocompactCryst Δ →
      Finite (MaxFiniteClasses Δ) ∧ M Δ ≤ 2)
    (hFibration : ∀ (m : ℕ), m ≤ 3 → ∀ (Δ : Subgroup (EucIsom m)),
      IsCocompactCryst Δ →
      ∀ (U₁ : Submodule ℚ (Euc m)),
        IsGInvariantQSubspace Δ U₁ → U₁ ≠ ⊥ → U₁ ≠ rationalSpace Δ →
        let n₁ := Module.finrank ℚ U₁
        let n₂ := m - n₁
        ∃ (ΓB : Subgroup (EucIsom n₂))
          (Γf : MaxFiniteClasses ΓB → Subgroup (EucIsom n₁)),
          IsCocompactCryst ΓB ∧
          (∀ α : MaxFiniteClasses ΓB, IsCocompactCryst (Γf α)) ∧
          (∀ B : ℕ, (∀ α : MaxFiniteClasses ΓB, M (Γf α) ≤ B) → M Δ ≤ M ΓB * B)) :
    Finite (MaxFiniteClasses Γ) ∧ M Γ ≤ 2 ^ n := by
  have _ := hdisc; have _ := hBZ
  rcases hCocompact with ⟨k, hkn, Γbar, hΓbar, hfin_iff, hM_eq⟩
  have ⟨hfinB, hMB⟩ := dim_le_3_cocompact (hkn.trans hn) Γbar hΓbar hCubic hNle hDim1 hFibration
  refine ⟨hfin_iff.mpr hfinB, ?_⟩
  rw [hM_eq]
  exact hMB.trans (Nat.pow_le_pow_right (by norm_num) hkn)

end LebedevaOrbifolds.Proofs
