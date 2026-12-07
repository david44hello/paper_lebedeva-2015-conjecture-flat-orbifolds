module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Basic
public import LebedevaOrbifolds.Defs.ExternalHyps
public import LebedevaOrbifolds.Defs.TorusAndDescent
public import LebedevaOrbifolds.Proofs.TorusAndCliff
public import LebedevaOrbifolds.Proofs.CubicLattice
public import LebedevaOrbifolds.Proofs.CubicSubgroups

@[expose] public section

/-!
# Torus Component, Orbit, and Fixed-Point Bounds on Cubic Bravais Lattices

This module provides all torus-action and Bravais-lattice (`cubicLP, cubicLI, cubicLF`)
bounds needed by `Dim3Cubic.lean` (`C22`):
1. General torus lemmas: `not_mem_of_torusAct_neg_on_minSubtorus`,
   `exists_fixed_of_order_three_not_dvd`, `finite_and_card_le_of_subset_list`,
   `two_mul_card_le_of_free_pair`, `four_mul_card_le_of_free_four`.
2. Component counts & shifts on `L ∈ {cubicLP, cubicLI, cubicLF}`:
   - `cubic_cS_le_one` (`c(s) ≤ 1`)
   - `cubic_rx_shifts` (`c(r_x) ≤ 4`)
   - `cubic_rx_meets_V4_of_V4_nonempty` (`Fix_T(V_4) ≠ ∅ ⇒ every r_x-component meets Fix_T(V_4)`)
   - `cubic_g110_shifts` (`c(g_{110}) ≤ 2`)
3. 0D fixed-point counts and free-action lemmas on `L ∈ {cubicLP, cubicLI, cubicLF}`:
   - `cubic_fixBar4z_card_le_four` (`|Fix_T(\bar 4_z)| ≤ 4`)
   - `cubic_fixV4_exists_s_fix_and_orbits` (`Fix_T(V_4) ≠ ∅ ⇒ Fix_T(V_4) ∩ Fix_T(s) ≠ ∅` and `≤ 4` `A_4`-orbits)
   - `cubic_fixNeg_card_le_eight` (`|Fix_T(-I)| ≤ 8`)
   - `cubic_V4_free_on_fixNeg_of_V4_empty` (`-I ∈ G ∧ Fix_T(V_4) = ∅ ⇒ V_4` acts freely on `Fix_T(-I)`)
   - `cubic_fixD2p_card_le_four` (`|Fix_T(D_2')| ≤ 4`)
   - `cubic_fixD3_card_le_two` (`|Fix_T(D_3)| ≤ 2`)
   - `cubic_mx_free_of_V4_empty` (`-I ∈ G ∧ Fix_T(V_4) = ∅ ⇒ m_x` acts freely on `T`).
-/

namespace LebedevaOrbifolds.Proofs

open LebedevaOrbifolds
open LebedevaOrbifolds.Proofs.LaneB

/-! ### 1. General Torus & Combinatorial Orbit Helpers -/

/-- Shorthand for a standard cubic lattice `L ∈ {L_P, L_I, L_F}`. -/
def IsStdCubicLattice (L : AddSubgroup (Euc 3)) : Prop :=
  L = cubicLP ∨ L = cubicLI ∨ L = cubicLF

/-- Affine shift formula for `torusAct`: `g(t + [v]) = g(t) + [g v]`. -/
theorem torusAct_add_mk {n : ℕ} (Γ : Subgroup (EucIsom n)) (g : pointGroup Γ)
    (t : Torus Γ) (v : Euc n) :
    torusAct Γ g (t + QuotientAddGroup.mk v) = torusAct Γ g t + QuotientAddGroup.mk (g.1 v) := by
  induction t using Quotient.inductionOn' with
  | h x =>
    exact torusAct_mk_add Γ g x v

/-- Criterion for `t₀ + [w]` to be fixed by `g` when `t₀` is already fixed by `g`:
`g(t₀ + [w]) = t₀ + [w] ↔ g w - w ∈ transLattice Γ`. -/
theorem torusAct_add_mk_eq_self_iff {n : ℕ} (Γ : Subgroup (EucIsom n)) (g : pointGroup Γ)
    {t₀ : Torus Γ} (ht₀ : torusAct Γ g t₀ = t₀) (w : Euc n) :
    torusAct Γ g (t₀ + QuotientAddGroup.mk w) = t₀ + QuotientAddGroup.mk w ↔
      g.1 w - w ∈ transLattice Γ := by
  rw [torusAct_add_mk, ht₀, add_right_inj, QuotientAddGroup.eq]
  have heq : -(g.1 w) + w = -(g.1 w - w) := by abel
  rw [heq]
  exact (transLattice Γ).neg_mem_iff

/-- **Reversing-Element Obstruction on a Minimal Fixed Subtorus:**
if `C = {t₀ + [w] | w ∈ pointFixSubspace H}` is a minimal fixed subtorus (`∀ t ∈ C, torusStab t = H`),
`u₀ ∈ pointFixSubspace H` is nonzero, and `r ∈ pointGroup Γ` acts as `-1` on `pointFixSubspace H`,
then `r` moves `C` off itself (`torusAct Γ r t₀ ∉ C`). -/
theorem not_mem_of_torusAct_neg_on_minSubtorus {n : ℕ} {Γ : Subgroup (EucIsom n)}
    {H : Subgroup (pointGroup Γ)} {t₀ : Torus Γ}
    (hmin : ∀ t ∈ {t : Torus Γ | ∃ v ∈ pointFixSubspace H, t = t₀ + QuotientAddGroup.mk v},
      torusStab Γ t = H)
    {u₀ : Euc n} (hu₀ : u₀ ∈ pointFixSubspace H) (hu₀_ne : u₀ ≠ 0)
    (r : pointGroup Γ) (hr_neg : ∀ v ∈ pointFixSubspace H, r.1 v = -v) :
    torusAct Γ r t₀ ∉ {t : Torus Γ | ∃ v ∈ pointFixSubspace H, t = t₀ + QuotientAddGroup.mk v} := by
  rintro ⟨v, hv, hrt₀⟩
  let w : Euc n := ((1 : ℝ) / 2) • v
  have hw : w ∈ pointFixSubspace H := (pointFixSubspace H).smul_mem ((1 : ℝ) / 2) hv
  let t₁ : Torus Γ := t₀ + QuotientAddGroup.mk w
  have ht₁C : t₁ ∈ {t : Torus Γ | ∃ v ∈ pointFixSubspace H, t = t₀ + QuotientAddGroup.mk v} :=
    ⟨w, hw, rfl⟩
  have hrt₁ : torusAct Γ r t₁ = t₁ := by
    show torusAct Γ r (t₀ + QuotientAddGroup.mk w) = t₀ + QuotientAddGroup.mk w
    rw [torusAct_add_mk, hrt₀, hr_neg w hw, add_assoc, ← QuotientAddGroup.mk_add]
    congr 2
    have : v + -w = w := by dsimp only [w]; module
    rw [this]
  have hrH : r ∈ H := by
    rw [← hmin t₁ ht₁C]; exact hrt₁
  have hfix : r.1 u₀ = u₀ := hu₀ r hrH
  have hneg : r.1 u₀ = -u₀ := hr_neg u₀ hu₀
  rw [hneg] at hfix
  have h2 : (2 : ℝ) • u₀ = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hfix.symm
  exact hu₀_ne ((smul_eq_zero.mp h2).resolve_left (by norm_num))

/-- If `f : α → α` on a finite type satisfies `f (f (f x)) = x` and `¬ 3 ∣ Nat.card α`,
then `f` has a fixed point `∃ x, f x = x`. -/
theorem exists_fixed_of_order_three_not_dvd {α : Type*} [Finite α]
    (f : α → α) (hf3 : ∀ x, f (f (f x)) = x) (hndvd : ¬ 3 ∣ Nat.card α) :
    ∃ x : α, f x = x := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  by_contra hno
  push Not at hno
  let orbSetoid : Setoid α :=
    { r := fun x y => y = x ∨ y = f x ∨ y = f (f x)
      iseqv :=
        ⟨fun _ => Or.inl rfl,
         fun {x y} h => by
           rcases h with rfl | rfl | rfl
           · exact Or.inl rfl
           · exact Or.inr (Or.inr (hf3 x).symm)
           · exact Or.inr (Or.inl (hf3 x).symm),
         fun {x y z} h1 h2 => by
           rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
           · exact Or.inl rfl
           · exact Or.inr (Or.inl rfl)
           · exact Or.inr (Or.inr rfl)
           · exact Or.inr (Or.inl rfl)
           · exact Or.inr (Or.inr rfl)
           · exact Or.inl (hf3 x)
           · exact Or.inr (Or.inr rfl)
           · exact Or.inl (hf3 x)
           · exact Or.inr (Or.inl (by rw [hf3]))⟩ }
  let rep : Quotient orbSetoid → α := fun q => Quotient.out q
  let g : Quotient orbSetoid × Fin 3 → α :=
    fun p => match p.2 with | 0 => rep p.1 | 1 => f (rep p.1) | 2 => f (f (rep p.1))
  have hgq : ∀ p : Quotient orbSetoid × Fin 3, Quotient.mk orbSetoid (g p) = p.1 := by
    rintro ⟨q, i⟩
    have hrel : orbSetoid.r (rep q) (g (q, i)) := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rw [← Quotient.sound hrel, Quotient.out_eq]
  let e : Quotient orbSetoid × Fin 3 ≃ α :=
    Equiv.ofBijective g
      ⟨fun ⟨q₁, i₁⟩ ⟨q₂, i₂⟩ h => by
        have hq : q₁ = q₂ :=
          (hgq (q₁, i₁)).symm.trans ((congrArg (Quotient.mk orbSetoid) h).trans (hgq (q₂, i₂)))
        subst hq
        have hne1 : f (rep q₁) ≠ rep q₁ := hno (rep q₁)
        have hne2 : f (f (rep q₁)) ≠ rep q₁ := fun heq => hne1 (by
          have := congrArg f heq; rw [hf3] at this; exact this.symm)
        have hne12 : f (f (rep q₁)) ≠ f (rep q₁) := fun heq => hne1 (by
          have := congrArg (fun z => f (f z)) heq; rw [hf3, hf3] at this; exact this)
        fin_cases i₁ <;> fin_cases i₂ <;> simp_all [g, Ne.symm],
       fun y => by
        let q := Quotient.mk orbSetoid y
        have hrel : orbSetoid.r (rep q) y := Quotient.exact (Quotient.out_eq q)
        rcases hrel with h | h | h
        · exact ⟨(q, 0), h.symm⟩
        · exact ⟨(q, 1), h.symm⟩
        · exact ⟨(q, 2), h.symm⟩⟩
  have hcard : Nat.card α = Nat.card (Quotient orbSetoid) * 3 := by
    rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin]
  exact hndvd ⟨Nat.card (Quotient orbSetoid), by linarith⟩

/-- If every element of `S : Set α` lies in a list `L : List α`, then `S.Finite` and
`Nat.card S ≤ L.length`. -/
theorem finite_and_card_le_of_subset_list {α : Type*} (S : Set α) (L : List α)
    (hsub : ∀ x ∈ S, x ∈ L) :
    S.Finite ∧ Nat.card S ≤ L.length := by
  classical
  have hfin : S.Finite := L.finite_toSet.subset hsub
  have _ : Finite S := hfin.to_subtype
  let f : S → Fin L.length := fun x =>
    ⟨L.idxOf x.1, List.idxOf_lt_length_iff.mpr (hsub x.1 x.2)⟩
  have hinj : Function.Injective f := fun x y h => by
    apply Subtype.ext
    have hidx : L.idxOf x.1 = L.idxOf y.1 := congrArg Fin.val h
    have hx : L[L.idxOf x.1]'(List.idxOf_lt_length_iff.mpr (hsub x.1 x.2)) = x.1 :=
      List.getElem_idxOf _
    have hy : L[L.idxOf y.1]'(List.idxOf_lt_length_iff.mpr (hsub y.1 y.2)) = y.1 :=
      List.getElem_idxOf _
    rw [← hx, ← hy]
    simp [hidx]
  have hle := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card (α := Fin L.length), Fintype.card_fin] at hle
  exact ⟨hfin, hle⟩

/-- **Free-Pair Orbit Bound:** given a finite type `B` and a finite type `A`, if each `b ∈ B`
chooses `rep b, part b ∈ A` with `proj (rep b) = b`, `proj (part b) = b`, and `part b ≠ rep b`,
then `2 * Nat.card B ≤ Nat.card A`. -/
theorem two_mul_card_le_of_free_pair {A B : Type*} [Finite A]
    (proj : A → B) (rep part : B → A)
    (hproj_rep : ∀ b, proj (rep b) = b)
    (hproj_part : ∀ b, proj (part b) = b)
    (hne : ∀ b, part b ≠ rep b) :
    2 * Nat.card B ≤ Nat.card A := by
  let emb : B × Bool → A := fun p => if p.2 then part p.1 else rep p.1
  have hinj : Function.Injective emb := by
    rintro ⟨b₁, s₁⟩ ⟨b₂, s₂⟩ h
    have hb : b₁ = b₂ := by
      have hp := congrArg proj h
      cases s₁ <;> cases s₂ <;> simpa [emb, hproj_rep, hproj_part] using hp
    subst hb
    cases s₁ <;> cases s₂
    · rfl
    · exact absurd h.symm (hne b₁)
    · exact absurd h (hne b₁)
    · rfl
  have hle := Nat.card_le_card_of_injective emb hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm] at hle
  exact hle

/-- **Free-Four Orbit Bound:** given `A` finite and `4` distinct orbit-preserving maps
`act : Fin 4 → B → A` with `proj (act i b) = b` and `i ≠ j → act i b ≠ act j b`,
we have `4 * Nat.card B ≤ Nat.card A`. -/
theorem four_mul_card_le_of_free_four {A B : Type*} [Finite A]
    (proj : A → B) (act : Fin 4 → B → A)
    (hproj : ∀ i b, proj (act i b) = b)
    (hne : ∀ b (i j : Fin 4), i ≠ j → act i b ≠ act j b) :
    4 * Nat.card B ≤ Nat.card A := by
  let emb : B × Fin 4 → A := fun p => act p.2 p.1
  have hinj : Function.Injective emb := by
    rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ h
    have hb : b₁ = b₂ := by
      have hp := congrArg proj h
      simpa [emb, hproj] using hp
    subst hb
    by_contra hne'
    have hi : i₁ ≠ i₂ := fun hi => hne' (congrArg (Prod.mk b₁) hi)
    exact hne b₁ i₁ i₂ hi h
  have hle := Nat.card_le_card_of_injective emb hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 4), Fintype.card_fin, mul_comm] at hle
  exact hle

/-! ### 2. Concrete Coordinate Helpers for `cubicLP, cubicLI, cubicLF` -/

private theorem mem_cubicLP_iff (v : Euc 3) :
    v ∈ cubicLP ↔ ∃ a b c : ℤ, v 0 = (a : ℝ) ∧ v 1 = (b : ℝ) ∧ v 2 = (c : ℝ) := by
  constructor
  · intro hv
    rcases hv 0 with ⟨a, ha⟩; rcases hv 1 with ⟨b, hb⟩; rcases hv 2 with ⟨c, hc⟩
    exact ⟨a, b, c, ha, hb, hc⟩
  · rintro ⟨a, b, c, ha, hb, hc⟩ i
    fin_cases i; exact ⟨a, ha⟩; exact ⟨b, hb⟩; exact ⟨c, hc⟩

private theorem mem_cubicLP_of_int (a b c : ℤ) :
    WithLp.toLp 2 ![(a : ℝ), (b : ℝ), (c : ℝ)] ∈ cubicLP :=
  (mem_cubicLP_iff _).mpr ⟨a, b, c, rfl, rfl, rfl⟩

private theorem cubicLP_le_cubicLI : cubicLP ≤ cubicLI := by
  intro v hv
  rcases (mem_cubicLP_iff v).mp hv with ⟨a, b, c, h0, h1, h2⟩
  exact ⟨a, b, c, Or.inl ⟨h0, h1, h2⟩⟩

/-- Helper: integer parity split `n = 2 * q ∨ n = 2 * q + 1`. -/
private theorem int_even_or_odd (n : ℤ) :
    (∃ q : ℤ, n = 2 * q) ∨ (∃ q : ℤ, n = 2 * q + 1) := by
  by_cases h : n % 2 = 0
  · exact Or.inl ⟨n / 2, by omega⟩
  · exact Or.inr ⟨n / 2, by omega⟩

private theorem real_not_half_int {a : ℤ} (h : (a : ℝ) + 1 / 2 = 0) : False := by
  have h1 : ((2 * a + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
  have h2 : (2 * a + 1 : ℤ) = 0 := by exact_mod_cast h1
  omega

private theorem real_not_half_eq_int {a : ℤ} (h : (a : ℝ) = 1 / 2) : False := by
  have h1 : ((2 * a - 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
  have h2 : (2 * a - 1 : ℤ) = 0 := by exact_mod_cast h1
  omega

private theorem real_not_neg_half_eq_int {a : ℤ} (h : (a : ℝ) = -(1 / 2)) : False := by
  have h1 : ((2 * a + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
  have h2 : (2 * a + 1 : ℤ) = 0 := by exact_mod_cast h1
  omega

/-! ### 3. Component Count & Shift Lemmas (`s`, `r_x`, `g_{110}`) -/

/-- **`c(cubicS) ≤ 1` on `L ∈ {L_P, L_I, L_F}`:**
for any `w : Euc 3` with `cubicS w - w ∈ L`, there exists `ℓ ∈ L` with `cubicS (w - ℓ) = w - ℓ`. -/
theorem cubic_s_shift_zero {L : AddSubgroup (Euc 3)} (hL : IsStdCubicLattice L)
    (w : Euc 3) (hw : cubicS w - w ∈ L) :
    ∃ ℓ ∈ L, cubicS (w - ℓ) = w - ℓ := by
  have hsum : (cubicS w - w) 0 + (cubicS w - w) 1 + (cubicS w - w) 2 = 0 := by
    change (w 1 - w 0) + (w 2 - w 1) + (w 0 - w 2) = 0; ring
  have hsol : ∀ t : ℝ,
      let ℓ : Euc 3 := WithLp.toLp 2 ![t, t + (cubicS w - w) 0, t - (cubicS w - w) 2]
      cubicS (w - ℓ) = w - ℓ := by
    intro t ℓ
    ext i; fin_cases i
    · change (w 1 - (t + (w 1 - w 0))) = w 0 - t; ring
    · change (w 2 - (t - (w 0 - w 2))) = w 1 - (t + (w 1 - w 0)); ring
    · change (w 0 - t) = w 2 - (t - (w 0 - w 2)); ring
  rcases hL with rfl | rfl | rfl
  · rcases (mem_cubicLP_iff _).mp hw with ⟨a, b, c, h0, _, h2⟩
    refine ⟨WithLp.toLp 2 ![(0 : ℝ), (cubicS w - w) 0, -(cubicS w - w) 2], ?_, ?_⟩
    · rw [mem_cubicLP_iff]; exact ⟨0, a, -c, by simp, by simp [h0], by simp [h2]⟩
    · simpa using hsol 0
  · rcases hw with ⟨a, b, c, ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩⟩
    · refine ⟨WithLp.toLp 2 ![(0 : ℝ), (cubicS w - w) 0, -(cubicS w - w) 2], ?_, ?_⟩
      · exact ⟨0, a, -c, Or.inl ⟨by simp, by simp [h0], by simp [h2]⟩⟩
      · simpa using hsol 0
    · exfalso
      rw [h0, h1, h2] at hsum
      exact real_not_half_int (a := a + b + c + 1) (by push_cast; linarith)
  · rcases hw with ⟨a, b, c, h0, h1, h2, ⟨_, _⟩⟩
    have hsum_int : a + b + c = 0 := by
      rw [h0, h1, h2] at hsum
      have h' : ((a + b + c : ℤ) : ℝ) = 0 := by push_cast; linarith
      exact_mod_cast h'
    by_cases hpar : Even (a - c)
    · rcases hpar with ⟨k, hk⟩
      refine ⟨WithLp.toLp 2 ![(0 : ℝ), (cubicS w - w) 0, -(cubicS w - w) 2], ?_, ?_⟩
      · refine ⟨0, a, -c, by simp, by simp [h0], by simp [h2]; ring, ⟨k, by omega⟩⟩
      · simpa using hsol 0
    · rcases int_even_or_odd (a - c) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact absurd ⟨k, by omega⟩ hpar
      · refine ⟨WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2 + (cubicS w - w) 0, 1 / 2 - (cubicS w - w) 2], ?_, hsol (1 / 2)⟩
        refine ⟨1, a + 1, 1 - c, by simp, by push_cast; simp [h0]; ring,
          by push_cast; simp [h2]; ring, ⟨k + 2, by omega⟩⟩

/-- **`c(cubicS) ≤ 1` (Torus form):** any two points of `Fix_T(s)` lie in the same
`Fix(s)`-coset. -/
theorem cubic_cS_le_one {Γ : Subgroup (EucIsom 3)}
    (hL : IsStdCubicLattice (transLattice Γ)) (hs : cubicS ∈ pointGroup Γ)
    {t₁ t₂ : Torus Γ}
    (ht₁ : torusAct Γ ⟨cubicS, hs⟩ t₁ = t₁)
    (ht₂ : torusAct Γ ⟨cubicS, hs⟩ t₂ = t₂) :
    ∃ v ∈ pointFixSubspace (Subgroup.closure ({⟨cubicS, hs⟩} : Set (pointGroup Γ))),
      t₂ = t₁ + QuotientAddGroup.mk v := by
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective t₁
  obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective t₂
  let w : Euc 3 := x₂ - x₁
  have hx₂ : (QuotientAddGroup.mk x₂ : Torus Γ) = QuotientAddGroup.mk x₁ + QuotientAddGroup.mk w := by
    rw [← QuotientAddGroup.mk_add]; congr 1; dsimp only [w]; abel
  rw [hx₂] at ht₂
  have hw : cubicS w - w ∈ transLattice Γ :=
    (torusAct_add_mk_eq_self_iff Γ ⟨cubicS, hs⟩ ht₁ w).mp ht₂
  rcases cubic_s_shift_zero hL w hw with ⟨ℓ, hℓ, hfix⟩
  refine ⟨w - ℓ, ?_, ?_⟩
  · rw [(fixSubspace_cubicS_finrank hs).1]
    have h0 := congrArg (fun z : Euc 3 => z 0) hfix
    have h1 := congrArg (fun z : Euc 3 => z 1) hfix
    exact ⟨h0.symm, h1.symm⟩
  · rw [hx₂, add_right_inj, QuotientAddGroup.eq]
    have : -w + (w - ℓ) = -ℓ := by abel
    rw [this]; exact (transLattice Γ).neg_mem hℓ

/-- **`c(cubicRx) ≤ 4` on `L ∈ {L_P, L_I, L_F}` (with explicit shifts):**
there exists a 4-element list `R` of vectors such that any `w` with `cubicRx w - w ∈ L`
satisfies `w - r - ℓ ∈ Fix(cubicRx)` for some `r ∈ R` and `ℓ ∈ L`. -/
theorem cubic_rx_shifts {L : AddSubgroup (Euc 3)} (hL : IsStdCubicLattice L) :
    ∃ R : List (Euc 3), R.length ≤ 4 ∧
      (∀ r ∈ R, cubicRx r - r ∈ L) ∧
      (∀ w : Euc 3, cubicRx w - w ∈ L →
        ∃ r ∈ R, ∃ ℓ ∈ L, (w - r - ℓ) 1 = 0 ∧ (w - r - ℓ) 2 = 0) := by
  rcases hL with rfl | rfl | rfl
  · let R : List (Euc 3) :=
      [WithLp.toLp 2 ![(0 : ℝ), 0, 0],
       WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 0],
       WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 2],
       WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 1 / 2]]
    refine ⟨R, by simp [R], ?_, ?_⟩
    · intro r hr
      simp only [R, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [mem_cubicLP_iff]; exact ⟨0, 0, 0, by simp [cubicRx], by simp [cubicRx], by simp [cubicRx]⟩
      · rw [mem_cubicLP_iff]; exact ⟨0, -1, 0, by simp [cubicRx], by simp [cubicRx]; ring, by simp [cubicRx]⟩
      · rw [mem_cubicLP_iff]; exact ⟨0, 0, -1, by simp [cubicRx], by simp [cubicRx], by simp [cubicRx]; ring⟩
      · rw [mem_cubicLP_iff]; exact ⟨0, -1, -1, by simp [cubicRx], by simp [cubicRx]; ring, by simp [cubicRx]; ring⟩
    · intro w hw
      rcases (mem_cubicLP_iff _).mp hw with ⟨_, a, b, _, h1, h2⟩
      change -w 1 - w 1 = (a : ℝ) at h1
      change -w 2 - w 2 = (b : ℝ) at h2
      rcases int_even_or_odd a with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
      rcases int_even_or_odd b with ⟨q, hq⟩ | ⟨q, hq⟩
      · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 0], by simp [R],
          WithLp.toLp 2 ![((0 : ℤ) : ℝ), (-p : ℤ), (-q : ℤ)], mem_cubicLP_of_int 0 (-p) (-q), ?_, ?_⟩
        · change w 1 - 0 - ((-p : ℤ) : ℝ) = 0; rw [hp] at h1; push_cast at h1 ⊢; linarith
        · change w 2 - 0 - ((-q : ℤ) : ℝ) = 0; rw [hq] at h2; push_cast at h2 ⊢; linarith
      · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 2], by simp [R],
          WithLp.toLp 2 ![((0 : ℤ) : ℝ), (-p : ℤ), (-q - 1 : ℤ)], mem_cubicLP_of_int 0 (-p) (-q - 1), ?_, ?_⟩
        · change w 1 - 0 - ((-p : ℤ) : ℝ) = 0; rw [hp] at h1; push_cast at h1 ⊢; linarith
        · change w 2 - 1 / 2 - ((-q - 1 : ℤ) : ℝ) = 0; rw [hq] at h2; push_cast at h2 ⊢; linarith
      · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 0], by simp [R],
          WithLp.toLp 2 ![((0 : ℤ) : ℝ), (-p - 1 : ℤ), (-q : ℤ)], mem_cubicLP_of_int 0 (-p - 1) (-q), ?_, ?_⟩
        · change w 1 - 1 / 2 - ((-p - 1 : ℤ) : ℝ) = 0; rw [hp] at h1; push_cast at h1 ⊢; linarith
        · change w 2 - 0 - ((-q : ℤ) : ℝ) = 0; rw [hq] at h2; push_cast at h2 ⊢; linarith
      · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 1 / 2], by simp [R],
          WithLp.toLp 2 ![((0 : ℤ) : ℝ), (-p - 1 : ℤ), (-q - 1 : ℤ)], mem_cubicLP_of_int 0 (-p - 1) (-q - 1), ?_, ?_⟩
        · change w 1 - 1 / 2 - ((-p - 1 : ℤ) : ℝ) = 0; rw [hp] at h1; push_cast at h1 ⊢; linarith
        · change w 2 - 1 / 2 - ((-q - 1 : ℤ) : ℝ) = 0; rw [hq] at h2; push_cast at h2 ⊢; linarith
  · let R : List (Euc 3) :=
      [WithLp.toLp 2 ![(0 : ℝ), 0, 0],
       WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 0]]
    refine ⟨R, by simp [R], ?_, ?_⟩
    · intro r hr
      simp only [R, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨0, 0, 0, Or.inl ⟨by simp [cubicRx], by simp [cubicRx], by simp [cubicRx]⟩⟩
      · exact ⟨0, -1, 0, Or.inl ⟨by simp [cubicRx], by simp [cubicRx]; ring, by simp [cubicRx]⟩⟩
    · intro w hw
      rcases hw with ⟨a, b, c, ⟨_, h1, h2⟩ | ⟨h0, _, _⟩⟩
      · change -w 1 - w 1 = (b : ℝ) at h1
        change -w 2 - w 2 = (c : ℝ) at h2
        rcases int_even_or_odd b with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
        rcases int_even_or_odd c with ⟨q, hq⟩ | ⟨q, hq⟩
        · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 0], by simp [R],
            WithLp.toLp 2 ![((0 : ℤ) : ℝ), (-p : ℤ), (-q : ℤ)],
            cubicLP_le_cubicLI (mem_cubicLP_of_int 0 (-p) (-q)), ?_, ?_⟩
          · change w 1 - 0 - ((-p : ℤ) : ℝ) = 0; rw [hp] at h1; push_cast at h1 ⊢; linarith
          · change w 2 - 0 - ((-q : ℤ) : ℝ) = 0; rw [hq] at h2; push_cast at h2 ⊢; linarith
        · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 0], by simp [R],
            WithLp.toLp 2 ![(1 : ℝ) / 2, (-p - 1 : ℤ) + 1 / 2, (-q - 1 : ℤ) + 1 / 2],
            ⟨0, -p - 1, -q - 1, Or.inr ⟨by simp, rfl, rfl⟩⟩, ?_, ?_⟩
          · change w 1 - 1 / 2 - (((-p - 1 : ℤ) : ℝ) + 1 / 2) = 0; rw [hp] at h1; push_cast at h1 ⊢; linarith
          · change w 2 - 0 - (((-q - 1 : ℤ) : ℝ) + 1 / 2) = 0; rw [hq] at h2; push_cast at h2 ⊢; linarith
        · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 0], by simp [R],
            WithLp.toLp 2 ![((0 : ℤ) : ℝ), (-p - 1 : ℤ), (-q : ℤ)],
            cubicLP_le_cubicLI (mem_cubicLP_of_int 0 (-p - 1) (-q)), ?_, ?_⟩
          · change w 1 - 1 / 2 - ((-p - 1 : ℤ) : ℝ) = 0; rw [hp] at h1; push_cast at h1 ⊢; linarith
          · change w 2 - 0 - ((-q : ℤ) : ℝ) = 0; rw [hq] at h2; push_cast at h2 ⊢; linarith
        · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 0], by simp [R],
            WithLp.toLp 2 ![(1 : ℝ) / 2, (-p - 1 : ℤ) + 1 / 2, (-q - 1 : ℤ) + 1 / 2],
            ⟨0, -p - 1, -q - 1, Or.inr ⟨by simp, rfl, rfl⟩⟩, ?_, ?_⟩
          · change w 1 - 0 - (((-p - 1 : ℤ) : ℝ) + 1 / 2) = 0; rw [hp] at h1; push_cast at h1 ⊢; linarith
          · change w 2 - 0 - (((-q - 1 : ℤ) : ℝ) + 1 / 2) = 0; rw [hq] at h2; push_cast at h2 ⊢; linarith
      · exfalso; change w 0 - w 0 = (a : ℝ) + 1 / 2 at h0
        exact real_not_half_int (a := a) (by linarith)
  · let R : List (Euc 3) :=
      [WithLp.toLp 2 ![(0 : ℝ), 0, 0],
       WithLp.toLp 2 ![(0 : ℝ), 1 / 4, 1 / 4]]
    refine ⟨R, by simp [R], ?_, ?_⟩
    · intro r hr
      simp only [R, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨0, 0, 0, by simp [cubicRx], by simp [cubicRx], by simp [cubicRx], ⟨0, by ring⟩⟩
      · exact ⟨0, -1, -1, by simp [cubicRx], by simp [cubicRx]; ring,
          by simp [cubicRx]; ring, ⟨-1, by ring⟩⟩
    · intro w hw
      rcases hw with ⟨a, b, c, h0, h1, h2, ⟨t, ht⟩⟩
      change w 0 - w 0 = (a : ℝ) / 2 at h0
      change -w 1 - w 1 = (b : ℝ) / 2 at h1
      change -w 2 - w 2 = (c : ℝ) / 2 at h2
      have ha0 : a = 0 := by exact_mod_cast (by linarith : (a : ℝ) = 0)
      rcases int_even_or_odd b with ⟨p, hp⟩ | ⟨p, hp⟩
      · rcases (⟨t - p, by omega⟩ : ∃ q : ℤ, c = 2 * q) with ⟨q, hq⟩
        let n : ℤ := if Even (-p + -q) then 0 else 1
        have hpar : Even (n + (-p) + (-q)) := by
          dsimp only [n]; split_ifs with h
          · rcases h with ⟨k, hk⟩; exact ⟨k, by omega⟩
          · rcases int_even_or_odd (-p + -q) with ⟨k, hk⟩ | ⟨k, hk⟩
            · exact absurd ⟨k, by omega⟩ h
            · exact ⟨k + 1, by omega⟩
        refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 0], by simp [R],
          WithLp.toLp 2 ![(n : ℝ) / 2, ((-p : ℤ) : ℝ) / 2, ((-q : ℤ) : ℝ) / 2],
          ⟨n, -p, -q, rfl, rfl, rfl, hpar⟩, ?_, ?_⟩
        · change w 1 - 0 - ((-p : ℤ) : ℝ) / 2 = 0; rw [hp] at h1; push_cast at h1 ⊢; linarith
        · change w 2 - 0 - ((-q : ℤ) : ℝ) / 2 = 0; rw [hq] at h2; push_cast at h2 ⊢; linarith
      · rcases (⟨t - p - 1, by omega⟩ : ∃ q : ℤ, c = 2 * q + 1) with ⟨q, hq⟩
        let n : ℤ := if Even ((-p - 1) + (-q - 1)) then 0 else 1
        have hpar : Even (n + (-p - 1) + (-q - 1)) := by
          dsimp only [n]; split_ifs with h
          · rcases h with ⟨k, hk⟩; exact ⟨k, by omega⟩
          · rcases int_even_or_odd ((-p - 1) + (-q - 1)) with ⟨k, hk⟩ | ⟨k, hk⟩
            · exact absurd ⟨k, by omega⟩ h
            · exact ⟨k + 1, by omega⟩
        refine ⟨WithLp.toLp 2 ![(0 : ℝ), 1 / 4, 1 / 4], by simp [R],
          WithLp.toLp 2 ![(n : ℝ) / 2, ((-p - 1 : ℤ) : ℝ) / 2, ((-q - 1 : ℤ) : ℝ) / 2],
          ⟨n, -p - 1, -q - 1, rfl, rfl, rfl, hpar⟩, ?_, ?_⟩
        · change w 1 - 1 / 4 - ((-p - 1 : ℤ) : ℝ) / 2 = 0; rw [hp] at h1; push_cast at h1 ⊢; linarith
        · change w 2 - 1 / 4 - ((-q - 1 : ℤ) : ℝ) / 2 = 0; rw [hq] at h2; push_cast at h2 ⊢; linarith

/-- **Every `r_x`-component meets `Fix_T(V_4)` whenever `Fix_T(V_4) ≠ ∅`!** -/
theorem cubic_rx_meets_V4_of_V4_nonempty {Γ : Subgroup (EucIsom 3)}
    (hL : IsStdCubicLattice (transLattice Γ))
    (hrx : cubicRx ∈ pointGroup Γ) (hry : cubicRy ∈ pointGroup Γ)
    {t₀ : Torus Γ}
    (ht₀x : torusAct Γ ⟨cubicRx, hrx⟩ t₀ = t₀)
    (ht₀y : torusAct Γ ⟨cubicRy, hry⟩ t₀ = t₀)
    {t : Torus Γ} (htx : torusAct Γ ⟨cubicRx, hrx⟩ t = t) :
    ∃ v ∈ pointFixSubspace (Subgroup.closure ({⟨cubicRx, hrx⟩} : Set (pointGroup Γ))),
      torusAct Γ ⟨cubicRx, hrx⟩ (t + QuotientAddGroup.mk v) = t + QuotientAddGroup.mk v ∧
      torusAct Γ ⟨cubicRy, hry⟩ (t + QuotientAddGroup.mk v) = t + QuotientAddGroup.mk v := by
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective t₀
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  let w : Euc 3 := x - x₀
  have hx : (QuotientAddGroup.mk x : Torus Γ) = QuotientAddGroup.mk x₀ + QuotientAddGroup.mk w := by
    rw [← QuotientAddGroup.mk_add]; congr 1; dsimp only [w]; abel
  rw [hx] at htx ⊢
  have hwx : cubicRx w - w ∈ transLattice Γ :=
    (torusAct_add_mk_eq_self_iff Γ ⟨cubicRx, hrx⟩ ht₀x w).mp htx
  have hbuild : ∀ s : ℝ, cubicRy (w + WithLp.toLp 2 ![s, 0, 0]) - (w + WithLp.toLp 2 ![s, 0, 0]) ∈ transLattice Γ →
      ∃ v ∈ pointFixSubspace (Subgroup.closure ({⟨cubicRx, hrx⟩} : Set (pointGroup Γ))),
        torusAct Γ ⟨cubicRx, hrx⟩ (QuotientAddGroup.mk x₀ + QuotientAddGroup.mk w + QuotientAddGroup.mk v) =
          QuotientAddGroup.mk x₀ + QuotientAddGroup.mk w + QuotientAddGroup.mk v ∧
        torusAct Γ ⟨cubicRy, hry⟩ (QuotientAddGroup.mk x₀ + QuotientAddGroup.mk w + QuotientAddGroup.mk v) =
          QuotientAddGroup.mk x₀ + QuotientAddGroup.mk w + QuotientAddGroup.mk v := by
    intro s hsL
    let v : Euc 3 := WithLp.toLp 2 ![s, 0, 0]
    have hv : v ∈ pointFixSubspace (Subgroup.closure ({⟨cubicRx, hrx⟩} : Set (pointGroup Γ))) :=
      (fixSubspace_cubicRx_finrank hrx).1 v |>.mpr ⟨rfl, rfl⟩
    refine ⟨v, hv, ?_, ?_⟩
    · rw [torusAct_add_mk, htx, hv ⟨cubicRx, hrx⟩ (Subgroup.subset_closure rfl)]
    · rw [add_assoc, ← QuotientAddGroup.mk_add]
      exact (torusAct_add_mk_eq_self_iff Γ ⟨cubicRy, hry⟩ ht₀y (w + v)).mpr hsL
  have hry_coord : ∀ (s : ℝ),
      (cubicRy (w + WithLp.toLp 2 ![s, 0, 0]) - (w + WithLp.toLp 2 ![s, 0, 0])) 0 = -2 * (w 0 + s) ∧
      (cubicRy (w + WithLp.toLp 2 ![s, 0, 0]) - (w + WithLp.toLp 2 ![s, 0, 0])) 1 = 0 ∧
      (cubicRy (w + WithLp.toLp 2 ![s, 0, 0]) - (w + WithLp.toLp 2 ![s, 0, 0])) 2 = -2 * w 2 := by
    intro s; refine ⟨?_, ?_, ?_⟩
    · change cubicRy (w + WithLp.toLp 2 ![s, 0, 0]) 0 - (w 0 + s) = -2 * (w 0 + s)
      rw [(cubicRy_apply _).1]; change -(w 0 + s) - (w 0 + s) = -2 * (w 0 + s); ring
    · change cubicRy (w + WithLp.toLp 2 ![s, 0, 0]) 1 - (w 1 + 0) = 0
      rw [(cubicRy_apply _).2.1]; change (w 1 + 0) - (w 1 + 0) = 0; ring
    · change cubicRy (w + WithLp.toLp 2 ![s, 0, 0]) 2 - (w 2 + 0) = -2 * w 2
      rw [(cubicRy_apply _).2.2]; change -(w 2 + 0) - (w 2 + 0) = -2 * w 2; ring
  rcases hL with hLP | hLI | hLF
  · rw [hLP] at hwx
    rcases (mem_cubicLP_iff _).mp hwx with ⟨_, _, c, _, _, h2⟩
    change -w 2 - w 2 = (c : ℝ) at h2
    apply hbuild (-w 0)
    rw [hLP, mem_cubicLP_iff]
    have hc := hry_coord (-w 0)
    exact ⟨0, 0, c, by rw [hc.1]; simp, by rw [hc.2.1]; simp, by rw [hc.2.2]; linarith⟩
  · rw [hLI] at hwx
    rcases hwx with ⟨a, _, c, ⟨_, _, h2⟩ | ⟨h0, _, _⟩⟩
    · change -w 2 - w 2 = (c : ℝ) at h2
      apply hbuild (-w 0)
      rw [hLI]
      have hc := hry_coord (-w 0)
      exact ⟨0, 0, c, Or.inl ⟨by rw [hc.1]; simp, by rw [hc.2.1]; simp, by rw [hc.2.2]; linarith⟩⟩
    · exfalso; change w 0 - w 0 = (a : ℝ) + 1 / 2 at h0
      exact real_not_half_int (a := a) (by linarith)
  · rw [hLF] at hwx
    rcases hwx with ⟨_, _, c, _, _, h2, _⟩
    change -w 2 - w 2 = (c : ℝ) / 2 at h2
    apply hbuild (-w 0 - (c : ℝ) / 4)
    rw [hLF]
    have hc := hry_coord (-w 0 - (c : ℝ) / 4)
    exact ⟨c, 0, c, by rw [hc.1]; ring, by rw [hc.2.1]; simp, by rw [hc.2.2]; linarith, ⟨c, by ring⟩⟩

/-- **`c(cubicG110) ≤ 2` on `L ∈ {L_P, L_I, L_F}` (with explicit 2-element shift list):**
any `w` with `cubicG110 w - w ∈ L` satisfies `w - r - ℓ ∈ Fix(cubicG110)` for some `r ∈ R`
(`R.length = 2`) and `ℓ ∈ L`. -/
theorem cubic_g110_shifts {L : AddSubgroup (Euc 3)} (hL : IsStdCubicLattice L) :
    ∃ R : List (Euc 3), R.length ≤ 2 ∧
      (∀ r ∈ R, cubicG110 r - r ∈ L) ∧
      (∀ w : Euc 3, cubicG110 w - w ∈ L →
        ∃ r ∈ R, ∃ ℓ ∈ L, (w - r - ℓ) 0 = (w - r - ℓ) 1 ∧ (w - r - ℓ) 2 = 0) := by
  rcases hL with rfl | rfl | rfl
  · let R : List (Euc 3) :=
      [WithLp.toLp 2 ![(0 : ℝ), 0, 0],
       WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 2]]
    refine ⟨R, by simp [R], ?_, ?_⟩
    · intro r hr
      simp only [R, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [mem_cubicLP_iff]; exact ⟨0, 0, 0, by simp [cubicG110], by simp [cubicG110], by simp [cubicG110]⟩
      · rw [mem_cubicLP_iff]; exact ⟨0, 0, -1, by simp [cubicG110], by simp [cubicG110], by simp [cubicG110]; ring⟩
    · intro w hw
      rcases (mem_cubicLP_iff _).mp hw with ⟨a, _, c, h0, _, h2⟩
      change w 1 - w 0 = (a : ℝ) at h0
      change -w 2 - w 2 = (c : ℝ) at h2
      rcases int_even_or_odd c with ⟨q, hq⟩ | ⟨q, hq⟩
      · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 0], by simp [R],
          WithLp.toLp 2 ![((-a : ℤ) : ℝ), ((0 : ℤ) : ℝ), (-q : ℤ)], mem_cubicLP_of_int (-a) 0 (-q), ?_, ?_⟩
        · change w 0 - 0 - ((-a : ℤ) : ℝ) = w 1 - 0 - ((0 : ℤ) : ℝ); push_cast; linarith
        · change w 2 - 0 - ((-q : ℤ) : ℝ) = 0; rw [hq] at h2; push_cast at h2 ⊢; linarith
      · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 2], by simp [R],
          WithLp.toLp 2 ![((-a : ℤ) : ℝ), ((0 : ℤ) : ℝ), (-q - 1 : ℤ)], mem_cubicLP_of_int (-a) 0 (-q - 1), ?_, ?_⟩
        · change w 0 - 0 - ((-a : ℤ) : ℝ) = w 1 - 0 - ((0 : ℤ) : ℝ); push_cast; linarith
        · change w 2 - 1 / 2 - ((-q - 1 : ℤ) : ℝ) = 0; rw [hq] at h2; push_cast at h2 ⊢; linarith
  · let R : List (Euc 3) :=
      [WithLp.toLp 2 ![(0 : ℝ), 0, 0],
       WithLp.toLp 2 ![(1 : ℝ) / 2, 0, 1 / 4]]
    refine ⟨R, by simp [R], ?_, ?_⟩
    · intro r hr
      simp only [R, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨0, 0, 0, Or.inl ⟨by simp [cubicG110], by simp [cubicG110], by simp [cubicG110]⟩⟩
      · exact ⟨-1, 0, -1, Or.inr ⟨by simp [cubicG110]; ring, by simp [cubicG110],
          by simp [cubicG110]; ring⟩⟩
    · intro w hw
      rcases hw with ⟨a, _, c, ⟨h0, _, h2⟩ | ⟨h0, _, h2⟩⟩
      · change w 1 - w 0 = (a : ℝ) at h0
        change -w 2 - w 2 = (c : ℝ) at h2
        rcases int_even_or_odd c with ⟨q, hq⟩ | ⟨q, hq⟩
        · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 0], by simp [R],
            WithLp.toLp 2 ![((-a : ℤ) : ℝ), ((0 : ℤ) : ℝ), (-q : ℤ)],
            cubicLP_le_cubicLI (mem_cubicLP_of_int (-a) 0 (-q)), ?_, ?_⟩
          · change w 0 - 0 - ((-a : ℤ) : ℝ) = w 1 - 0 - ((0 : ℤ) : ℝ); push_cast; linarith
          · change w 2 - 0 - ((-q : ℤ) : ℝ) = 0; rw [hq] at h2; push_cast at h2 ⊢; linarith
        · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 0], by simp [R],
            WithLp.toLp 2 ![((-a : ℤ) : ℝ) + 1 / 2, (0 : ℤ) + 1 / 2, ((-q - 1 : ℤ) : ℝ) + 1 / 2],
            ⟨-a, 0, -q - 1, Or.inr ⟨rfl, rfl, rfl⟩⟩, ?_, ?_⟩
          · change w 0 - 0 - (((-a : ℤ) : ℝ) + 1 / 2) = w 1 - 0 - ((0 : ℤ) + 1 / 2); push_cast; linarith
          · change w 2 - 0 - (((-q - 1 : ℤ) : ℝ) + 1 / 2) = 0; rw [hq] at h2; push_cast at h2 ⊢; linarith
      · change w 1 - w 0 = (a : ℝ) + 1 / 2 at h0
        change -w 2 - w 2 = (c : ℝ) + 1 / 2 at h2
        rcases int_even_or_odd (c + 1) with ⟨q, hq⟩ | ⟨q, hq⟩
        · refine ⟨WithLp.toLp 2 ![(1 : ℝ) / 2, 0, 1 / 4], by simp [R],
            WithLp.toLp 2 ![((-a - 1 : ℤ) : ℝ), ((0 : ℤ) : ℝ), (-q : ℤ)],
            cubicLP_le_cubicLI (mem_cubicLP_of_int (-a - 1) 0 (-q)), ?_, ?_⟩
          · change w 0 - 1 / 2 - ((-a - 1 : ℤ) : ℝ) = w 1 - 0 - ((0 : ℤ) : ℝ); push_cast; linarith
          · change w 2 - 1 / 4 - ((-q : ℤ) : ℝ) = 0
            have hqR : (c : ℝ) + 1 = 2 * (q : ℝ) := by exact_mod_cast hq
            push_cast; linarith
        · refine ⟨WithLp.toLp 2 ![(1 : ℝ) / 2, 0, 1 / 4], by simp [R],
            WithLp.toLp 2 ![((-a - 1 : ℤ) : ℝ) + 1 / 2, (0 : ℤ) + 1 / 2, ((-q - 1 : ℤ) : ℝ) + 1 / 2],
            ⟨-a - 1, 0, -q - 1, Or.inr ⟨rfl, rfl, rfl⟩⟩, ?_, ?_⟩
          · change w 0 - 1 / 2 - (((-a - 1 : ℤ) : ℝ) + 1 / 2) = w 1 - 0 - ((0 : ℤ) + 1 / 2); push_cast; linarith
          · change w 2 - 1 / 4 - (((-q - 1 : ℤ) : ℝ) + 1 / 2) = 0
            have hqR : (c : ℝ) + 1 = 2 * (q : ℝ) + 1 := by exact_mod_cast hq
            push_cast; linarith
  · let R : List (Euc 3) :=
      [WithLp.toLp 2 ![(0 : ℝ), 0, 0],
       WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 2]]
    refine ⟨R, by simp [R], ?_, ?_⟩
    · intro r hr
      simp only [R, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨0, 0, 0, by simp [cubicG110], by simp [cubicG110], by simp [cubicG110], ⟨0, by ring⟩⟩
      · exact ⟨0, 0, -2, by simp [cubicG110], by simp [cubicG110], by simp [cubicG110]; ring, ⟨-1, by ring⟩⟩
    · intro w hw
      rcases hw with ⟨a, b, c, h0, h1, h2, ⟨t, ht⟩⟩
      change w 1 - w 0 = (a : ℝ) / 2 at h0
      change w 0 - w 1 = (b : ℝ) / 2 at h1
      change -w 2 - w 2 = (c : ℝ) / 2 at h2
      have hab : a + b = 0 := by
        have : ((a + b : ℤ) : ℝ) = 0 := by push_cast; linarith
        exact_mod_cast this
      have hceven : c = 2 * t := by omega
      by_cases hpar : Even (-a + -t)
      · rcases hpar with ⟨k, hk⟩
        refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 0], by simp [R],
          WithLp.toLp 2 ![((-a : ℤ) : ℝ) / 2, 0, ((-t : ℤ) : ℝ) / 2],
          ⟨-a, 0, -t, rfl, by simp, rfl, ⟨k, by omega⟩⟩, ?_, ?_⟩
        · change w 0 - 0 - ((-a : ℤ) : ℝ) / 2 = w 1 - 0 - 0; push_cast; linarith
        · change w 2 - 0 - ((-t : ℤ) : ℝ) / 2 = 0
          have hcR : (c : ℝ) = 2 * (t : ℝ) := by exact_mod_cast hceven
          push_cast; linarith
      · rcases int_even_or_odd (-a + -t) with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact absurd ⟨k, by omega⟩ hpar
        · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 2], by simp [R],
            WithLp.toLp 2 ![((-a : ℤ) : ℝ) / 2, 0, ((-t - 1 : ℤ) : ℝ) / 2],
            ⟨-a, 0, -t - 1, rfl, by simp, rfl, ⟨k, by omega⟩⟩, ?_, ?_⟩
          · change w 0 - 0 - ((-a : ℤ) : ℝ) / 2 = w 1 - 0 - 0; push_cast; linarith
          · change w 2 - 1 / 2 - ((-t - 1 : ℤ) : ℝ) / 2 = 0
            have hcR : (c : ℝ) = 2 * (t : ℝ) := by exact_mod_cast hceven
            push_cast; linarith

/-! ### 4. 0D Fixed-Point Counts and Free Actions on `L ∈ {L_P, L_I, L_F}` -/

/-- **`|Fix_T(\bar 4_z)| ≤ 4`** on `L ∈ {L_P, L_I, L_F}`. -/
theorem cubic_fixBar4z_card_le_four {Γ : Subgroup (EucIsom 3)}
    (hL : IsStdCubicLattice (transLattice Γ)) (hb : cubicBar4z ∈ pointGroup Γ) :
    let S : Set (Torus Γ) := {t | torusAct Γ ⟨cubicBar4z, hb⟩ t = t}
    S.Finite ∧ Nat.card S ≤ 4 := by
  intro S
  by_cases hne : S.Nonempty
  · rcases hne with ⟨t₀, ht₀⟩
    obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective t₀
    have hshifts : ∃ R : List (Euc 3), R.length ≤ 4 ∧
        ∀ w : Euc 3, cubicBar4z w - w ∈ transLattice Γ → ∃ r ∈ R, w - r ∈ transLattice Γ := by
      rcases hL with hLP | hLI | hLF
      · let R : List (Euc 3) :=
          [WithLp.toLp 2 ![(0 : ℝ), 0, 0],
           WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 0],
           WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 2],
           WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 1 / 2]]
        refine ⟨R, by simp [R], fun w hw => ?_⟩
        rw [hLP] at hw ⊢
        rcases (mem_cubicLP_iff _).mp hw with ⟨a, b, c, h0, h1, h2⟩
        change w 1 - w 0 = (a : ℝ) at h0
        change -w 0 - w 1 = (b : ℝ) at h1
        change -w 2 - w 2 = (c : ℝ) at h2
        rcases int_even_or_odd (a + b) with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
        rcases int_even_or_odd c with ⟨q, hq⟩ | ⟨q, hq⟩
        · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 0], by simp [R], (mem_cubicLP_iff _).mpr ⟨-p, a - p, -q, ?_, ?_, ?_⟩⟩
          · have hpR : (a : ℝ) + b = 2 * p := by exact_mod_cast hp
            simp; linarith
          · have hpR : (a : ℝ) + b = 2 * p := by exact_mod_cast hp
            simp; linarith
          · have hqR : (c : ℝ) = 2 * q := by exact_mod_cast hq
            simp; linarith
        · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 2], by simp [R], (mem_cubicLP_iff _).mpr ⟨-p, a - p, -q - 1, ?_, ?_, ?_⟩⟩
          · have hpR : (a : ℝ) + b = 2 * p := by exact_mod_cast hp
            simp; linarith
          · have hpR : (a : ℝ) + b = 2 * p := by exact_mod_cast hp
            simp; linarith
          · have hqR : (c : ℝ) = 2 * q + 1 := by exact_mod_cast hq
            simp; linarith
        · refine ⟨WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 0], by simp [R], (mem_cubicLP_iff _).mpr ⟨-p - 1, a - p - 1, -q, ?_, ?_, ?_⟩⟩
          · have hpR : (a : ℝ) + b = 2 * p + 1 := by exact_mod_cast hp
            simp; linarith
          · have hpR : (a : ℝ) + b = 2 * p + 1 := by exact_mod_cast hp
            simp; linarith
          · have hqR : (c : ℝ) = 2 * q := by exact_mod_cast hq
            simp; linarith
        · refine ⟨WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 1 / 2], by simp [R], (mem_cubicLP_iff _).mpr ⟨-p - 1, a - p - 1, -q - 1, ?_, ?_, ?_⟩⟩
          · have hpR : (a : ℝ) + b = 2 * p + 1 := by exact_mod_cast hp
            simp; linarith
          · have hpR : (a : ℝ) + b = 2 * p + 1 := by exact_mod_cast hp
            simp; linarith
          · have hqR : (c : ℝ) = 2 * q + 1 := by exact_mod_cast hq
            simp; linarith
      · let R : List (Euc 3) :=
          [WithLp.toLp 2 ![(0 : ℝ), 0, 0],
           WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 2],
           WithLp.toLp 2 ![(1 : ℝ) / 2, 0, 1 / 4],
           WithLp.toLp 2 ![(1 : ℝ) / 2, 0, -(1 : ℝ) / 4]]
        refine ⟨R, by simp [R], fun w hw => ?_⟩
        rw [hLI] at hw ⊢
        rcases hw with ⟨a, b, c, ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩⟩
        · change w 1 - w 0 = (a : ℝ) at h0
          change -w 0 - w 1 = (b : ℝ) at h1
          change -w 2 - w 2 = (c : ℝ) at h2
          rcases int_even_or_odd (a + b) with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
          rcases int_even_or_odd c with ⟨q, hq⟩ | ⟨q, hq⟩
          · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 0], by simp [R], ⟨-p, a - p, -q, Or.inl ⟨?_, ?_, ?_⟩⟩⟩
            · have hpR : (a : ℝ) + b = 2 * p := by exact_mod_cast hp
              simp; linarith
            · have hpR : (a : ℝ) + b = 2 * p := by exact_mod_cast hp
              simp; linarith
            · have hqR : (c : ℝ) = 2 * q := by exact_mod_cast hq
              simp; linarith
          · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 2], by simp [R], ⟨-p, a - p, -q - 1, Or.inl ⟨?_, ?_, ?_⟩⟩⟩
            · have hpR : (a : ℝ) + b = 2 * p := by exact_mod_cast hp
              simp; linarith
            · have hpR : (a : ℝ) + b = 2 * p := by exact_mod_cast hp
              simp; linarith
            · have hqR : (c : ℝ) = 2 * q + 1 := by exact_mod_cast hq
              simp; linarith
          · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 2], by simp [R], ⟨-p - 1, a - p - 1, -q - 1, Or.inr ⟨?_, ?_, ?_⟩⟩⟩
            · have hpR : (a : ℝ) + b = 2 * p + 1 := by exact_mod_cast hp
              simp; linarith
            · have hpR : (a : ℝ) + b = 2 * p + 1 := by exact_mod_cast hp
              simp; linarith
            · have hqR : (c : ℝ) = 2 * q := by exact_mod_cast hq
              simp; linarith
          · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 0], by simp [R], ⟨-p - 1, a - p - 1, -q - 1, Or.inr ⟨?_, ?_, ?_⟩⟩⟩
            · have hpR : (a : ℝ) + b = 2 * p + 1 := by exact_mod_cast hp
              simp; linarith
            · have hpR : (a : ℝ) + b = 2 * p + 1 := by exact_mod_cast hp
              simp; linarith
            · have hqR : (c : ℝ) = 2 * q + 1 := by exact_mod_cast hq
              simp; linarith
        · change w 1 - w 0 = (a : ℝ) + 1 / 2 at h0
          change -w 0 - w 1 = (b : ℝ) + 1 / 2 at h1
          change -w 2 - w 2 = (c : ℝ) + 1 / 2 at h2
          rcases int_even_or_odd (a + b) with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
          rcases int_even_or_odd c with ⟨q, hq⟩ | ⟨q, hq⟩
          · refine ⟨WithLp.toLp 2 ![(1 : ℝ) / 2, 0, -(1 : ℝ) / 4], by simp [R], ⟨-p - 1, a - p, -q, Or.inl ⟨?_, ?_, ?_⟩⟩⟩
            · have hpR : (a : ℝ) + b = 2 * p := by exact_mod_cast hp
              simp; linarith
            · have hpR : (a : ℝ) + b = 2 * p := by exact_mod_cast hp
              simp; linarith
            · have hqR : (c : ℝ) = 2 * q := by exact_mod_cast hq
              simp; linarith
          · refine ⟨WithLp.toLp 2 ![(1 : ℝ) / 2, 0, 1 / 4], by simp [R], ⟨-p - 1, a - p, -q - 1, Or.inl ⟨?_, ?_, ?_⟩⟩⟩
            · have hpR : (a : ℝ) + b = 2 * p := by exact_mod_cast hp
              simp; linarith
            · have hpR : (a : ℝ) + b = 2 * p := by exact_mod_cast hp
              simp; linarith
            · have hqR : (c : ℝ) = 2 * q + 1 := by exact_mod_cast hq
              simp; linarith
          · refine ⟨WithLp.toLp 2 ![(1 : ℝ) / 2, 0, 1 / 4], by simp [R], ⟨-p - 2, a - p - 1, -q - 1, Or.inr ⟨?_, ?_, ?_⟩⟩⟩
            · have hpR : (a : ℝ) + b = 2 * p + 1 := by exact_mod_cast hp
              simp; linarith
            · have hpR : (a : ℝ) + b = 2 * p + 1 := by exact_mod_cast hp
              simp; linarith
            · have hqR : (c : ℝ) = 2 * q := by exact_mod_cast hq
              simp; linarith
          · refine ⟨WithLp.toLp 2 ![(1 : ℝ) / 2, 0, -(1 : ℝ) / 4], by simp [R], ⟨-p - 2, a - p - 1, -q - 1, Or.inr ⟨?_, ?_, ?_⟩⟩⟩
            · have hpR : (a : ℝ) + b = 2 * p + 1 := by exact_mod_cast hp
              simp; linarith
            · have hpR : (a : ℝ) + b = 2 * p + 1 := by exact_mod_cast hp
              simp; linarith
            · have hqR : (c : ℝ) = 2 * q + 1 := by exact_mod_cast hq
              simp; linarith
      · let R : List (Euc 3) :=
          [WithLp.toLp 2 ![(0 : ℝ), 0, 0],
           WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 2],
           WithLp.toLp 2 ![(1 : ℝ) / 4, 1 / 4, 1 / 4],
           WithLp.toLp 2 ![(1 : ℝ) / 4, 1 / 4, -(1 : ℝ) / 4]]
        refine ⟨R, by simp [R], fun w hw => ?_⟩
        rw [hLF] at hw ⊢
        rcases hw with ⟨a, b, c, h0, h1, h2, ⟨t, ht⟩⟩
        change w 1 - w 0 = (a : ℝ) / 2 at h0
        change -w 0 - w 1 = (b : ℝ) / 2 at h1
        change -w 2 - w 2 = (c : ℝ) / 2 at h2
        rcases int_even_or_odd c with ⟨q, hq⟩ | ⟨q, hq⟩
        · rcases (⟨t - q, by omega⟩ : ∃ p : ℤ, a + b = 2 * p) with ⟨p, hp⟩
          by_cases hpar : Even (-p + (a - p) + -q)
          · rcases hpar with ⟨k, hk⟩
            refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 0], by simp [R], ⟨-p, a - p, -q, ?_, ?_, ?_, ⟨k, by omega⟩⟩⟩
            · have hpR : (a : ℝ) + b = 2 * p := by exact_mod_cast hp
              simp; linarith
            · have hpR : (a : ℝ) + b = 2 * p := by exact_mod_cast hp
              simp; linarith
            · have hqR : (c : ℝ) = 2 * q := by exact_mod_cast hq
              simp; linarith
          · rcases int_even_or_odd (-p + (a - p) + -q) with ⟨k, hk⟩ | ⟨k, hk⟩
            · exact absurd ⟨k, by omega⟩ hpar
            · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 2], by simp [R], ⟨-p, a - p, -q - 1, ?_, ?_, ?_, ⟨k, by omega⟩⟩⟩
              · have hpR : (a : ℝ) + b = 2 * p := by exact_mod_cast hp
                simp; linarith
              · have hpR : (a : ℝ) + b = 2 * p := by exact_mod_cast hp
                simp; linarith
              · have hqR : (c : ℝ) = 2 * q := by exact_mod_cast hq
                simp; linarith
        · rcases (⟨t - q - 1, by omega⟩ : ∃ p : ℤ, a + b = 2 * p + 1) with ⟨p, hp⟩
          by_cases hpar : Even ((-p - 1) + (a - p - 1) + (-q - 1))
          · rcases hpar with ⟨k, hk⟩
            refine ⟨WithLp.toLp 2 ![(1 : ℝ) / 4, 1 / 4, 1 / 4], by simp [R],
              ⟨-p - 1, a - p - 1, -q - 1, ?_, ?_, ?_, ⟨k, by omega⟩⟩⟩
            · have hpR : (a : ℝ) + b = 2 * p + 1 := by exact_mod_cast hp
              simp; linarith
            · have hpR : (a : ℝ) + b = 2 * p + 1 := by exact_mod_cast hp
              simp; linarith
            · have hqR : (c : ℝ) = 2 * q + 1 := by exact_mod_cast hq
              simp; linarith
          · rcases int_even_or_odd ((-p - 1) + (a - p - 1) + (-q - 1)) with ⟨k, hk⟩ | ⟨k, hk⟩
            · exact absurd ⟨k, by omega⟩ hpar
            · refine ⟨WithLp.toLp 2 ![(1 : ℝ) / 4, 1 / 4, -(1 : ℝ) / 4], by simp [R],
                ⟨-p - 1, a - p - 1, -q, ?_, ?_, ?_, ⟨k + 1, by omega⟩⟩⟩
              · have hpR : (a : ℝ) + b = 2 * p + 1 := by exact_mod_cast hp
                simp; linarith
              · have hpR : (a : ℝ) + b = 2 * p + 1 := by exact_mod_cast hp
                simp; linarith
              · have hqR : (c : ℝ) = 2 * q + 1 := by exact_mod_cast hq
                simp; linarith
    rcases hshifts with ⟨R, hRlen, hRcov⟩
    let Lpts : List (Torus Γ) := R.map (fun r => QuotientAddGroup.mk (x₀ + r))
    have hsub : ∀ t ∈ S, t ∈ Lpts := by
      intro t ht
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
      let w : Euc 3 := x - x₀
      have hx : (QuotientAddGroup.mk x : Torus Γ) = QuotientAddGroup.mk x₀ + QuotientAddGroup.mk w := by
        rw [← QuotientAddGroup.mk_add]; congr 1; dsimp only [w]; abel
      rw [hx] at ht
      have hw : cubicBar4z w - w ∈ transLattice Γ :=
        (torusAct_add_mk_eq_self_iff Γ ⟨cubicBar4z, hb⟩ ht₀ w).mp ht
      rcases hRcov w hw with ⟨r, hrR, hwr⟩
      rw [List.mem_map]
      refine ⟨r, hrR, ?_⟩
      rw [QuotientAddGroup.eq]
      have : -(x₀ + r) + x = w - r := by dsimp only [w]; abel
      rw [this]; exact hwr
    have ⟨hfin, hcard⟩ := finite_and_card_le_of_subset_list S Lpts hsub
    exact ⟨hfin, hcard.trans (by simp [Lpts, hRlen])⟩
  · have hemp : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hemp]; exact ⟨Set.finite_empty, by simp⟩

/-! #### Private exact cardinality helpers for `Fix_T(V_4)` on `L_P, L_I, L_F` -/

private theorem fixV4_card_LP {Γ : Subgroup (EucIsom 3)}
    (hLP : transLattice Γ = cubicLP)
    (hrx : cubicRx ∈ pointGroup Γ) (hry : cubicRy ∈ pointGroup Γ)
    {x₀ : Euc 3}
    (ht₀x : torusAct Γ ⟨cubicRx, hrx⟩ (QuotientAddGroup.mk x₀) = QuotientAddGroup.mk x₀)
    (ht₀y : torusAct Γ ⟨cubicRy, hry⟩ (QuotientAddGroup.mk x₀) = QuotientAddGroup.mk x₀) :
    let V4Fix : Set (Torus Γ) :=
      {t | torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t}
    V4Fix.Finite ∧ ¬ 3 ∣ Nat.card V4Fix := by
  intro V4Fix
  let e : Fin 2 × Fin 2 × Fin 2 ≃ V4Fix :=
    Equiv.ofBijective
      (fun p =>
        let r : Euc 3 := WithLp.toLp 2
          ![(p.1.1 : ℝ) / 2, (p.2.1.1 : ℝ) / 2, (p.2.2.1 : ℝ) / 2]
        ⟨QuotientAddGroup.mk x₀ + QuotientAddGroup.mk r,
         (torusAct_add_mk_eq_self_iff Γ ⟨cubicRx, hrx⟩ ht₀x r).mpr (by
           rw [hLP, mem_cubicLP_iff]
           exact ⟨0, -(p.2.1.1 : ℤ), -(p.2.2.1 : ℤ), by simp [r, cubicRx],
             by simp [r, cubicRx]; ring, by simp [r, cubicRx]; ring⟩),
         (torusAct_add_mk_eq_self_iff Γ ⟨cubicRy, hry⟩ ht₀y r).mpr (by
           rw [hLP, mem_cubicLP_iff]
           exact ⟨-(p.1.1 : ℤ), 0, -(p.2.2.1 : ℤ),
             by change cubicRy r 0 - r 0 = _; rw [(cubicRy_apply r).1]; simp [r]; ring,
             by change cubicRy r 1 - r 1 = _; rw [(cubicRy_apply r).2.1]; simp [r],
             by change cubicRy r 2 - r 2 = _; rw [(cubicRy_apply r).2.2]; simp [r]; ring⟩)⟩)
      ⟨fun p₁ p₂ h => by
        have heq := congrArg Subtype.val h
        dsimp only at heq
        rw [add_right_inj, QuotientAddGroup.eq, hLP, mem_cubicLP_iff] at heq
        rcases heq with ⟨a, b, c, h0, h1, h2⟩
        have hfin2 : ∀ (i j : Fin 2) (k : ℤ), -(i.1 : ℝ) / 2 + (j.1 : ℝ) / 2 = (k : ℝ) → i = j := by
          intro i j k hk
          fin_cases i <;> fin_cases j
          · rfl
          · exfalso; simp at hk; exact real_not_half_eq_int (a := k) (by linarith)
          · exfalso; simp at hk; exact real_not_neg_half_eq_int (a := k) (by linarith)
          · rfl
        exact Prod.ext (hfin2 p₁.1 p₂.1 a (by simpa [neg_div] using h0))
          (Prod.ext (hfin2 p₁.2.1 p₂.2.1 b (by simpa [neg_div] using h1))
            (hfin2 p₁.2.2 p₂.2.2 c (by simpa [neg_div] using h2))),
       fun ⟨t, htx, hty⟩ => by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
        let w : Euc 3 := x - x₀
        have hx : (QuotientAddGroup.mk x : Torus Γ) = QuotientAddGroup.mk x₀ + QuotientAddGroup.mk w := by
          rw [← QuotientAddGroup.mk_add]; congr 1; dsimp only [w]; abel
        rw [hx] at htx hty
        have hwx := (torusAct_add_mk_eq_self_iff Γ ⟨cubicRx, hrx⟩ ht₀x w).mp htx
        have hwy := (torusAct_add_mk_eq_self_iff Γ ⟨cubicRy, hry⟩ ht₀y w).mp hty
        rw [hLP, mem_cubicLP_iff] at hwx hwy
        rcases hwx with ⟨_, b, c, _, h1, h2⟩
        rcases hwy with ⟨a, _, _, h0, _, _⟩
        change cubicRy w 0 - w 0 = (a : ℝ) at h0; rw [(cubicRy_apply w).1] at h0
        change -w 1 - w 1 = (b : ℝ) at h1
        change -w 2 - w 2 = (c : ℝ) at h2
        let i0 : Fin 2 := ⟨((-a) % 2).toNat, by omega⟩
        let i1 : Fin 2 := ⟨((-b) % 2).toNat, by omega⟩
        let i2 : Fin 2 := ⟨((-c) % 2).toNat, by omega⟩
        refine ⟨(i0, i1, i2), Subtype.ext ?_⟩
        dsimp only
        rw [hx, add_right_inj, QuotientAddGroup.eq, hLP, mem_cubicLP_iff]
        have hmod : ∀ n : ℤ, (((n % 2).toNat : ℕ) : ℝ) = (n : ℝ) - 2 * ((n / 2 : ℤ) : ℝ) := by
          intro n
          have h1' : (n % 2).toNat = (n % 2) := Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))
          have h3' : (((n % 2).toNat : ℕ) : ℤ) = n - 2 * (n / 2) := by omega
          exact_mod_cast h3'
        refine ⟨(-a) / 2, (-b) / 2, (-c) / 2, ?_, ?_, ?_⟩
        · have := hmod (-a); simp only [i0, PiLp.add_apply, PiLp.neg_apply, Matrix.cons_val_zero] at *; push_cast at this ⊢; linarith
        · have := hmod (-b); simp only [i1, PiLp.add_apply, PiLp.neg_apply, Matrix.cons_val_one] at *; push_cast at this ⊢; linarith
        · have := hmod (-c); simp only [i2, PiLp.add_apply, PiLp.neg_apply, Matrix.cons_val] at *; push_cast at this ⊢; linarith⟩
  have _ : Finite V4Fix := Finite.of_equiv _ e
  have hcard : Nat.card V4Fix = 8 := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide
  exact ⟨Set.toFinite V4Fix, by rw [hcard]; omega⟩

private theorem fixV4_card_LI {Γ : Subgroup (EucIsom 3)}
    (hLI : transLattice Γ = cubicLI)
    (hrx : cubicRx ∈ pointGroup Γ) (hry : cubicRy ∈ pointGroup Γ)
    {x₀ : Euc 3}
    (ht₀x : torusAct Γ ⟨cubicRx, hrx⟩ (QuotientAddGroup.mk x₀) = QuotientAddGroup.mk x₀)
    (ht₀y : torusAct Γ ⟨cubicRy, hry⟩ (QuotientAddGroup.mk x₀) = QuotientAddGroup.mk x₀) :
    let V4Fix : Set (Torus Γ) :=
      {t | torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t}
    V4Fix.Finite ∧ ¬ 3 ∣ Nat.card V4Fix := by
  intro V4Fix
  let sh : Fin 4 → Euc 3 := fun i => match i with
    | 0 => WithLp.toLp 2 ![(0 : ℝ), 0, 0]
    | 1 => WithLp.toLp 2 ![(1 : ℝ) / 2, 0, 0]
    | 2 => WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 0]
    | 3 => WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 2]
  have hsh_fix : ∀ i : Fin 4,
      cubicRx (sh i) - sh i ∈ cubicLI ∧ cubicRy (sh i) - sh i ∈ cubicLI := by
    intro i; fin_cases i <;> dsimp
    · refine ⟨cubicLP_le_cubicLI ((mem_cubicLP_iff _).mpr ⟨0, 0, 0, by simp [sh, cubicRx], by simp [sh, cubicRx], by simp [sh, cubicRx]⟩),
        cubicLP_le_cubicLI ((mem_cubicLP_iff _).mpr ⟨0, 0, 0,
          by simp [sh, (cubicRy_apply _).1],
          by simp [sh, (cubicRy_apply _).2.1],
          by simp [sh, (cubicRy_apply _).2.2]⟩)⟩
    · refine ⟨cubicLP_le_cubicLI ((mem_cubicLP_iff _).mpr ⟨0, 0, 0, by simp [sh, cubicRx], by simp [sh, cubicRx], by simp [sh, cubicRx]⟩),
        cubicLP_le_cubicLI ((mem_cubicLP_iff _).mpr ⟨-1, 0, 0,
          by simp [sh, (cubicRy_apply _).1]; ring,
          by simp [sh, (cubicRy_apply _).2.1],
          by simp [sh, (cubicRy_apply _).2.2]⟩)⟩
    · refine ⟨cubicLP_le_cubicLI ((mem_cubicLP_iff _).mpr ⟨0, -1, 0, by simp [sh, cubicRx], by simp [sh, cubicRx]; ring, by simp [sh, cubicRx]⟩),
        cubicLP_le_cubicLI ((mem_cubicLP_iff _).mpr ⟨0, 0, 0,
          by simp [sh, (cubicRy_apply _).1],
          by simp [sh, (cubicRy_apply _).2.1],
          by simp [sh, (cubicRy_apply _).2.2]⟩)⟩
    · refine ⟨cubicLP_le_cubicLI ((mem_cubicLP_iff _).mpr ⟨0, 0, -1, by simp [sh, cubicRx], by simp [sh, cubicRx], by simp [sh, cubicRx]; ring⟩),
        cubicLP_le_cubicLI ((mem_cubicLP_iff _).mpr ⟨0, 0, -1,
          by simp [sh, (cubicRy_apply _).1],
          by simp [sh, (cubicRy_apply _).2.1],
          by simp [sh, (cubicRy_apply _).2.2]; ring⟩)⟩
  let e : Fin 4 ≃ V4Fix :=
    Equiv.ofBijective
      (fun i => ⟨QuotientAddGroup.mk x₀ + QuotientAddGroup.mk (sh i),
        (torusAct_add_mk_eq_self_iff Γ ⟨cubicRx, hrx⟩ ht₀x (sh i)).mpr (hLI.symm ▸ (hsh_fix i).1),
        (torusAct_add_mk_eq_self_iff Γ ⟨cubicRy, hry⟩ ht₀y (sh i)).mpr (hLI.symm ▸ (hsh_fix i).2)⟩)
      ⟨fun i j h => by
        have heq := congrArg Subtype.val h
        dsimp only at heq
        rw [add_right_inj, QuotientAddGroup.eq, hLI] at heq
        rcases heq with ⟨a, b, c, ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩⟩
        · fin_cases i <;> fin_cases j <;> try rfl
          all_goals
            simp only [sh, PiLp.add_apply, PiLp.neg_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
            first
            | exact False.elim (real_not_half_eq_int (a := a) (by linarith))
            | exact False.elim (real_not_neg_half_eq_int (a := a) (by linarith))
            | exact False.elim (real_not_half_eq_int (a := b) (by linarith))
            | exact False.elim (real_not_neg_half_eq_int (a := b) (by linarith))
            | exact False.elim (real_not_half_eq_int (a := c) (by linarith))
            | exact False.elim (real_not_neg_half_eq_int (a := c) (by linarith))
        · fin_cases i <;> fin_cases j <;> try rfl
          all_goals
            simp only [sh, PiLp.add_apply, PiLp.neg_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
            first
            | exact False.elim (real_not_half_int (a := a) (by linarith))
            | exact False.elim (real_not_half_int (a := b) (by linarith))
            | exact False.elim (real_not_half_int (a := c) (by linarith)),
       fun ⟨t, htx, hty⟩ => by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
        let w : Euc 3 := x - x₀
        have hx : (QuotientAddGroup.mk x : Torus Γ) = QuotientAddGroup.mk x₀ + QuotientAddGroup.mk w := by
          rw [← QuotientAddGroup.mk_add]; congr 1; dsimp only [w]; abel
        rw [hx] at htx hty
        have hwx := (torusAct_add_mk_eq_self_iff Γ ⟨cubicRx, hrx⟩ ht₀x w).mp htx
        have hwy := (torusAct_add_mk_eq_self_iff Γ ⟨cubicRy, hry⟩ ht₀y w).mp hty
        rw [hLI] at hwx hwy
        have hwx' : ∃ b c : ℤ, -2 * w 1 = (b : ℝ) ∧ -2 * w 2 = (c : ℝ) := by
          rcases hwx with ⟨a, b, c, ⟨_, h1, h2⟩ | ⟨h0, _, _⟩⟩
          · exact ⟨b, c, by change -w 1 - w 1 = b at h1; linarith, by change -w 2 - w 2 = c at h2; linarith⟩
          · exfalso; change w 0 - w 0 = a + 1 / 2 at h0; exact real_not_half_int (a := a) (by linarith)
        have hwy' : ∃ a : ℤ, -2 * w 0 = (a : ℝ) := by
          rcases hwy with ⟨a, b, _, ⟨h0, _, _⟩ | ⟨_, h1, _⟩⟩
          · exact ⟨a, by change cubicRy w 0 - w 0 = a at h0; rw [(cubicRy_apply w).1] at h0; linarith⟩
          · exfalso; change cubicRy w 1 - w 1 = b + 1 / 2 at h1; rw [(cubicRy_apply w).2.1] at h1
            exact real_not_half_int (a := b) (by linarith)
        rcases hwy' with ⟨a, ha⟩; rcases hwx' with ⟨b, c, hb, hc⟩
        rcases int_even_or_odd a with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
        rcases int_even_or_odd b with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
        rcases int_even_or_odd c with ⟨r, hr⟩ | ⟨r, hr⟩
        · refine ⟨0, Subtype.ext ?_⟩; dsimp only; rw [hx, add_right_inj, QuotientAddGroup.eq, hLI]
          exact ⟨-p, -q, -r, Or.inl ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [sh]; linarith,
            by rw [hq] at hb; push_cast at hb ⊢; simp [sh]; linarith,
            by rw [hr] at hc; push_cast at hc ⊢; simp [sh]; linarith⟩⟩
        · refine ⟨3, Subtype.ext ?_⟩; dsimp only; rw [hx, add_right_inj, QuotientAddGroup.eq, hLI]
          exact ⟨-p, -q, -r - 1, Or.inl ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [sh]; linarith,
            by rw [hq] at hb; push_cast at hb ⊢; simp [sh]; linarith,
            by rw [hr] at hc; push_cast at hc ⊢; simp [sh]; linarith⟩⟩
        · refine ⟨2, Subtype.ext ?_⟩; dsimp only; rw [hx, add_right_inj, QuotientAddGroup.eq, hLI]
          exact ⟨-p, -q - 1, -r, Or.inl ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [sh]; linarith,
            by rw [hq] at hb; push_cast at hb ⊢; simp [sh]; linarith,
            by rw [hr] at hc; push_cast at hc ⊢; simp [sh]; linarith⟩⟩
        · refine ⟨1, Subtype.ext ?_⟩; dsimp only; rw [hx, add_right_inj, QuotientAddGroup.eq, hLI]
          exact ⟨-p - 1, -q - 1, -r - 1, Or.inr ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [sh]; linarith,
            by rw [hq] at hb; push_cast at hb ⊢; simp [sh]; linarith,
            by rw [hr] at hc; push_cast at hc ⊢; simp [sh]; linarith⟩⟩
        · refine ⟨1, Subtype.ext ?_⟩; dsimp only; rw [hx, add_right_inj, QuotientAddGroup.eq, hLI]
          exact ⟨-p - 1, -q, -r, Or.inl ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [sh]; linarith,
            by rw [hq] at hb; push_cast at hb ⊢; simp [sh]; linarith,
            by rw [hr] at hc; push_cast at hc ⊢; simp [sh]; linarith⟩⟩
        · refine ⟨2, Subtype.ext ?_⟩; dsimp only; rw [hx, add_right_inj, QuotientAddGroup.eq, hLI]
          exact ⟨-p - 1, -q - 1, -r - 1, Or.inr ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [sh]; linarith,
            by rw [hq] at hb; push_cast at hb ⊢; simp [sh]; linarith,
            by rw [hr] at hc; push_cast at hc ⊢; simp [sh]; linarith⟩⟩
        · refine ⟨3, Subtype.ext ?_⟩; dsimp only; rw [hx, add_right_inj, QuotientAddGroup.eq, hLI]
          exact ⟨-p - 1, -q - 1, -r - 1, Or.inr ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [sh]; linarith,
            by rw [hq] at hb; push_cast at hb ⊢; simp [sh]; linarith,
            by rw [hr] at hc; push_cast at hc ⊢; simp [sh]; linarith⟩⟩
        · refine ⟨0, Subtype.ext ?_⟩; dsimp only; rw [hx, add_right_inj, QuotientAddGroup.eq, hLI]
          exact ⟨-p - 1, -q - 1, -r - 1, Or.inr ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [sh]; linarith,
            by rw [hq] at hb; push_cast at hb ⊢; simp [sh]; linarith,
            by rw [hr] at hc; push_cast at hc ⊢; simp [sh]; linarith⟩⟩⟩
  have _ : Finite V4Fix := Finite.of_equiv _ e
  have hcard : Nat.card V4Fix = 4 := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide
  exact ⟨Set.toFinite V4Fix, by rw [hcard]; omega⟩

private theorem fixV4_card_LF {Γ : Subgroup (EucIsom 3)}
    (hLF : transLattice Γ = cubicLF)
    (hrx : cubicRx ∈ pointGroup Γ) (hry : cubicRy ∈ pointGroup Γ)
    {x₀ : Euc 3}
    (ht₀x : torusAct Γ ⟨cubicRx, hrx⟩ (QuotientAddGroup.mk x₀) = QuotientAddGroup.mk x₀)
    (ht₀y : torusAct Γ ⟨cubicRy, hry⟩ (QuotientAddGroup.mk x₀) = QuotientAddGroup.mk x₀) :
    let V4Fix : Set (Torus Γ) :=
      {t | torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t}
    V4Fix.Finite ∧ ¬ 3 ∣ Nat.card V4Fix := by
  intro V4Fix
  let sh : Fin 4 → Euc 3 := fun i =>
    WithLp.toLp 2 ![(i.1 : ℝ) / 4, (i.1 : ℝ) / 4, (i.1 : ℝ) / 4]
  let e : Fin 4 ≃ V4Fix :=
    Equiv.ofBijective
      (fun i => ⟨QuotientAddGroup.mk x₀ + QuotientAddGroup.mk (sh i),
        (torusAct_add_mk_eq_self_iff Γ ⟨cubicRx, hrx⟩ ht₀x (sh i)).mpr (by
          rw [hLF]
          exact ⟨0, -(i.1 : ℤ), -(i.1 : ℤ), by simp [sh, cubicRx],
            by simp [sh, cubicRx]; ring, by simp [sh, cubicRx]; ring,
            ⟨-(i.1 : ℤ), by ring⟩⟩),
        (torusAct_add_mk_eq_self_iff Γ ⟨cubicRy, hry⟩ ht₀y (sh i)).mpr (by
          rw [hLF]
          exact ⟨-(i.1 : ℤ), 0, -(i.1 : ℤ),
            by change cubicRy (sh i) 0 - sh i 0 = _; rw [(cubicRy_apply _).1]; simp [sh]; ring,
            by change cubicRy (sh i) 1 - sh i 1 = _; rw [(cubicRy_apply _).2.1]; simp [sh],
            by change cubicRy (sh i) 2 - sh i 2 = _; rw [(cubicRy_apply _).2.2]; simp [sh]; ring,
            ⟨-(i.1 : ℤ), by ring⟩⟩)⟩)
      ⟨fun i j h => by
        have heq := congrArg Subtype.val h
        dsimp only at heq
        rw [add_right_inj, QuotientAddGroup.eq, hLF] at heq
        rcases heq with ⟨a, b, c, h0, h1, h2, ⟨t, ht⟩⟩
        have hab : a = b ∧ b = c := by
          have h01 : (a : ℝ) = b := by simp only [sh, PiLp.add_apply, PiLp.neg_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1; linarith
          have h12 : (b : ℝ) = c := by simp only [sh, PiLp.add_apply, PiLp.neg_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2; linarith
          exact ⟨by exact_mod_cast h01, by exact_mod_cast h12⟩
        rcases (⟨t - a, by omega⟩ : ∃ k : ℤ, a = 2 * k) with ⟨k, hk⟩
        have hdiff : (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℝ) = ((4 * k : ℤ) : ℝ) := by
          simp only [sh, PiLp.add_apply, PiLp.neg_apply, Matrix.cons_val_zero] at h0
          have hkR : (a : ℝ) = 2 * k := by exact_mod_cast hk
          push_cast; linarith
        have hdiffZ : (j.1 : ℤ) - (i.1 : ℤ) = 4 * k := by exact_mod_cast hdiff
        have hi := i.2; have hj := j.2
        exact Fin.ext (by omega),
       fun ⟨t, htx, hty⟩ => by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
        let w : Euc 3 := x - x₀
        have hx : (QuotientAddGroup.mk x : Torus Γ) = QuotientAddGroup.mk x₀ + QuotientAddGroup.mk w := by
          rw [← QuotientAddGroup.mk_add]; congr 1; dsimp only [w]; abel
        rw [hx] at htx hty
        have hwx := (torusAct_add_mk_eq_self_iff Γ ⟨cubicRx, hrx⟩ ht₀x w).mp htx
        have hwy := (torusAct_add_mk_eq_self_iff Γ ⟨cubicRy, hry⟩ ht₀y w).mp hty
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
        rcases int_even_or_odd c with ⟨r, hr⟩ | ⟨r, hr⟩
        · rcases (⟨ty - r, by omega⟩ : ∃ p : ℤ, a = 2 * p) with ⟨p, hp⟩
          rcases (⟨tx - r, by omega⟩ : ∃ q : ℤ, b = 2 * q) with ⟨q, hq⟩
          rcases int_even_or_odd (-p + -q + -r) with ⟨k, hk⟩ | ⟨k, hk⟩
          · refine ⟨0, Subtype.ext ?_⟩; dsimp only; rw [hx, add_right_inj, QuotientAddGroup.eq, hLF]
            refine ⟨-p, -q, -r, ?_, ?_, ?_, ⟨k, by omega⟩⟩
            · rw [hp] at h20; push_cast at h20 ⊢; simp [sh]; linarith
            · rw [hq] at h11; push_cast at h11 ⊢; simp [sh]; linarith
            · rw [hr] at h12; push_cast at h12 ⊢; simp [sh]; linarith
          · refine ⟨2, Subtype.ext ?_⟩; dsimp only; rw [hx, add_right_inj, QuotientAddGroup.eq, hLF]
            refine ⟨-p - 1, -q - 1, -r - 1, ?_, ?_, ?_, ⟨k - 1, by omega⟩⟩
            · rw [hp] at h20; push_cast at h20 ⊢; simp [sh]; linarith
            · rw [hq] at h11; push_cast at h11 ⊢; simp [sh]; linarith
            · rw [hr] at h12; push_cast at h12 ⊢; simp [sh]; linarith
        · rcases (⟨ty - r - 1, by omega⟩ : ∃ p : ℤ, a = 2 * p + 1) with ⟨p, hp⟩
          rcases (⟨tx - r - 1, by omega⟩ : ∃ q : ℤ, b = 2 * q + 1) with ⟨q, hq⟩
          rcases int_even_or_odd ((-p - 1) + (-q - 1) + (-r - 1)) with ⟨k, hk⟩ | ⟨k, hk⟩
          · refine ⟨1, Subtype.ext ?_⟩; dsimp only; rw [hx, add_right_inj, QuotientAddGroup.eq, hLF]
            refine ⟨-p - 1, -q - 1, -r - 1, ?_, ?_, ?_, ⟨k, by omega⟩⟩
            · rw [hp] at h20; push_cast at h20 ⊢; simp [sh]; linarith
            · rw [hq] at h11; push_cast at h11 ⊢; simp [sh]; linarith
            · rw [hr] at h12; push_cast at h12 ⊢; simp [sh]; linarith
          · refine ⟨3, Subtype.ext ?_⟩; dsimp only; rw [hx, add_right_inj, QuotientAddGroup.eq, hLF]
            refine ⟨-p - 2, -q - 2, -r - 2, ?_, ?_, ?_, ⟨k - 1, by omega⟩⟩
            · rw [hp] at h20; push_cast at h20 ⊢; simp [sh]; linarith
            · rw [hq] at h11; push_cast at h11 ⊢; simp [sh]; linarith
            · rw [hr] at h12; push_cast at h12 ⊢; simp [sh]; linarith⟩
  have _ : Finite V4Fix := Finite.of_equiv _ e
  have hcard : Nat.card V4Fix = 4 := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide
  exact ⟨Set.toFinite V4Fix, by rw [hcard]; omega⟩

private theorem fixV4_orbits_LP {Γ : Subgroup (EucIsom 3)}
    (hLP : transLattice Γ = cubicLP)
    (hrx : cubicRx ∈ pointGroup Γ) (hry : cubicRy ∈ pointGroup Γ) (hs : cubicS ∈ pointGroup Γ)
    {xStar : Euc 3}
    (htStarX : torusAct Γ ⟨cubicRx, hrx⟩ (QuotientAddGroup.mk xStar) = QuotientAddGroup.mk xStar)
    (htStarY : torusAct Γ ⟨cubicRy, hry⟩ (QuotientAddGroup.mk xStar) = QuotientAddGroup.mk xStar)
    (htStarS : torusAct Γ ⟨cubicS, hs⟩ (QuotientAddGroup.mk xStar) = QuotientAddGroup.mk xStar) :
    ∃ reps : List (Torus Γ), reps.length ≤ 4 ∧
      ∀ t : Torus Γ,
        torusAct Γ ⟨cubicRx, hrx⟩ t = t → torusAct Γ ⟨cubicRy, hry⟩ t = t →
        ∃ r ∈ reps, ∃ g : pointGroup Γ, t = torusAct Γ g r := by
  let r000 : Euc 3 := WithLp.toLp 2 ![(0 : ℝ), 0, 0]
  let r111 : Euc 3 := WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 1 / 2]
  let r100 : Euc 3 := WithLp.toLp 2 ![(1 : ℝ) / 2, 0, 0]
  let r110 : Euc 3 := WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 0]
  let reps : List (Torus Γ) :=
    [QuotientAddGroup.mk xStar + QuotientAddGroup.mk r000,
     QuotientAddGroup.mk xStar + QuotientAddGroup.mk r111,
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
  rw [hLP, mem_cubicLP_iff] at hwx hwy
  rcases hwx with ⟨_, b, c, _, h1, h2⟩
  rcases hwy with ⟨a, _, _, h0, _, _⟩
  change cubicRy w 0 - w 0 = (a : ℝ) at h0; rw [(cubicRy_apply w).1] at h0
  change -w 1 - w 1 = (b : ℝ) at h1
  change -w 2 - w 2 = (c : ℝ) at h2
  have hred : ∀ (u : Euc 3), w - u ∈ cubicLP →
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
  rcases int_even_or_odd a with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
  rcases int_even_or_odd b with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
  rcases int_even_or_odd c with ⟨r, hr⟩ | ⟨r, hr⟩
  · refine ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r000, by simp [reps], 1, ?_⟩
    rw [torusAct_one]; apply hred; rw [mem_cubicLP_iff]
    exact ⟨-p, -q, -r, by rw [hp] at h0; push_cast at h0 ⊢; simp [r000]; linarith,
      by rw [hq] at h1; push_cast at h1 ⊢; simp [r000]; linarith,
      by rw [hr] at h2; push_cast at h2 ⊢; simp [r000]; linarith⟩
  · refine ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r100, by simp [reps], ⟨cubicS, hs⟩, ?_⟩
    rw [← hs1]; apply hred; rw [mem_cubicLP_iff]
    exact ⟨-p, -q, -r - 1, by rw [hp] at h0; push_cast at h0 ⊢; simp [r100, cubicS]; linarith,
      by rw [hq] at h1; push_cast at h1 ⊢; simp [r100, cubicS]; linarith,
      by rw [hr] at h2; push_cast at h2 ⊢; simp [r100, cubicS]; linarith⟩
  · refine ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r100, by simp [reps], ⟨cubicS, hs⟩ * ⟨cubicS, hs⟩, ?_⟩
    rw [← hs2]; apply hred; rw [mem_cubicLP_iff]
    exact ⟨-p, -q - 1, -r, by rw [hp] at h0; push_cast at h0 ⊢; simp [r100, cubicS]; linarith,
      by rw [hq] at h1; push_cast at h1 ⊢; simp [r100, cubicS]; linarith,
      by rw [hr] at h2; push_cast at h2 ⊢; simp [r100, cubicS]; linarith⟩
  · refine ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r110, by simp [reps], ⟨cubicS, hs⟩ * ⟨cubicS, hs⟩, ?_⟩
    rw [← hs2]; apply hred; rw [mem_cubicLP_iff]
    exact ⟨-p, -q - 1, -r - 1, by rw [hp] at h0; push_cast at h0 ⊢; simp [r110, cubicS]; linarith,
      by rw [hq] at h1; push_cast at h1 ⊢; simp [r110, cubicS]; linarith,
      by rw [hr] at h2; push_cast at h2 ⊢; simp [r110, cubicS]; linarith⟩
  · refine ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r100, by simp [reps], 1, ?_⟩
    rw [torusAct_one]; apply hred; rw [mem_cubicLP_iff]
    exact ⟨-p - 1, -q, -r, by rw [hp] at h0; push_cast at h0 ⊢; simp [r100]; linarith,
      by rw [hq] at h1; push_cast at h1 ⊢; simp [r100]; linarith,
      by rw [hr] at h2; push_cast at h2 ⊢; simp [r100]; linarith⟩
  · refine ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r110, by simp [reps], ⟨cubicS, hs⟩, ?_⟩
    rw [← hs1]; apply hred; rw [mem_cubicLP_iff]
    exact ⟨-p - 1, -q, -r - 1, by rw [hp] at h0; push_cast at h0 ⊢; simp [r110, cubicS]; linarith,
      by rw [hq] at h1; push_cast at h1 ⊢; simp [r110, cubicS]; linarith,
      by rw [hr] at h2; push_cast at h2 ⊢; simp [r110, cubicS]; linarith⟩
  · refine ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r110, by simp [reps], 1, ?_⟩
    rw [torusAct_one]; apply hred; rw [mem_cubicLP_iff]
    exact ⟨-p - 1, -q - 1, -r, by rw [hp] at h0; push_cast at h0 ⊢; simp [r110]; linarith,
      by rw [hq] at h1; push_cast at h1 ⊢; simp [r110]; linarith,
      by rw [hr] at h2; push_cast at h2 ⊢; simp [r110]; linarith⟩
  · refine ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r111, by simp [reps], 1, ?_⟩
    rw [torusAct_one]; apply hred; rw [mem_cubicLP_iff]
    exact ⟨-p - 1, -q - 1, -r - 1, by rw [hp] at h0; push_cast at h0 ⊢; simp [r111]; linarith,
      by rw [hq] at h1; push_cast at h1 ⊢; simp [r111]; linarith,
      by rw [hr] at h2; push_cast at h2 ⊢; simp [r111]; linarith⟩

private theorem fixV4_orbits_LI {Γ : Subgroup (EucIsom 3)}
    (hLI : transLattice Γ = cubicLI)
    (hrx : cubicRx ∈ pointGroup Γ) (hry : cubicRy ∈ pointGroup Γ)
    {xStar : Euc 3}
    (htStarX : torusAct Γ ⟨cubicRx, hrx⟩ (QuotientAddGroup.mk xStar) = QuotientAddGroup.mk xStar)
    (htStarY : torusAct Γ ⟨cubicRy, hry⟩ (QuotientAddGroup.mk xStar) = QuotientAddGroup.mk xStar) :
    ∃ reps : List (Torus Γ), reps.length ≤ 4 ∧
      ∀ t : Torus Γ,
        torusAct Γ ⟨cubicRx, hrx⟩ t = t → torusAct Γ ⟨cubicRy, hry⟩ t = t →
        ∃ r ∈ reps, ∃ g : pointGroup Γ, t = torusAct Γ g r := by
  let r0 : Euc 3 := WithLp.toLp 2 ![(0 : ℝ), 0, 0]
  let r1 : Euc 3 := WithLp.toLp 2 ![(1 : ℝ) / 2, 0, 0]
  let r2 : Euc 3 := WithLp.toLp 2 ![(0 : ℝ), 1 / 2, 0]
  let r3 : Euc 3 := WithLp.toLp 2 ![(0 : ℝ), 0, 1 / 2]
  let reps : List (Torus Γ) :=
    [QuotientAddGroup.mk xStar + QuotientAddGroup.mk r0,
     QuotientAddGroup.mk xStar + QuotientAddGroup.mk r1,
     QuotientAddGroup.mk xStar + QuotientAddGroup.mk r2,
     QuotientAddGroup.mk xStar + QuotientAddGroup.mk r3]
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
    · exfalso; change w 0 - w 0 = a + 1 / 2 at h0; exact real_not_half_int (a := a) (by linarith)
  have hwy' : ∃ a : ℤ, -2 * w 0 = (a : ℝ) := by
    rcases hwy with ⟨a, b, _, ⟨h0, _, _⟩ | ⟨_, h1, _⟩⟩
    · exact ⟨a, by change cubicRy w 0 - w 0 = a at h0; rw [(cubicRy_apply w).1] at h0; linarith⟩
    · exfalso; change cubicRy w 1 - w 1 = b + 1 / 2 at h1; rw [(cubicRy_apply w).2.1] at h1
      exact real_not_half_int (a := b) (by linarith)
  rcases hwy' with ⟨a, ha⟩; rcases hwx' with ⟨b, c, hb, hc⟩
  have hred : ∀ u : Euc 3, w - u ∈ cubicLI →
      (QuotientAddGroup.mk xStar : Torus Γ) + QuotientAddGroup.mk w =
      torusAct Γ 1 (QuotientAddGroup.mk xStar + QuotientAddGroup.mk u) := fun u hu => by
    rw [torusAct_one, add_right_inj, QuotientAddGroup.eq, hLI]
    have : -w + u = -(w - u) := by abel
    rw [this]; exact cubicLI.neg_mem hu
  rcases int_even_or_odd a with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
  rcases int_even_or_odd b with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
  rcases int_even_or_odd c with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r0, by simp [reps], 1,
      hred r0 ⟨-p, -q, -r, Or.inl ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [r0]; linarith,
        by rw [hq] at hb; push_cast at hb ⊢; simp [r0]; linarith,
        by rw [hr] at hc; push_cast at hc ⊢; simp [r0]; linarith⟩⟩⟩
  · exact ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r3, by simp [reps], 1,
      hred r3 ⟨-p, -q, -r - 1, Or.inl ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [r3]; linarith,
        by rw [hq] at hb; push_cast at hb ⊢; simp [r3]; linarith,
        by rw [hr] at hc; push_cast at hc ⊢; simp [r3]; linarith⟩⟩⟩
  · exact ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r2, by simp [reps], 1,
      hred r2 ⟨-p, -q - 1, -r, Or.inl ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [r2]; linarith,
        by rw [hq] at hb; push_cast at hb ⊢; simp [r2]; linarith,
        by rw [hr] at hc; push_cast at hc ⊢; simp [r2]; linarith⟩⟩⟩
  · exact ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r1, by simp [reps], 1,
      hred r1 ⟨-p - 1, -q - 1, -r - 1, Or.inr ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [r1]; linarith,
        by rw [hq] at hb; push_cast at hb ⊢; simp [r1]; linarith,
        by rw [hr] at hc; push_cast at hc ⊢; simp [r1]; linarith⟩⟩⟩
  · exact ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r1, by simp [reps], 1,
      hred r1 ⟨-p - 1, -q, -r, Or.inl ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [r1]; linarith,
        by rw [hq] at hb; push_cast at hb ⊢; simp [r1]; linarith,
        by rw [hr] at hc; push_cast at hc ⊢; simp [r1]; linarith⟩⟩⟩
  · exact ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r2, by simp [reps], 1,
      hred r2 ⟨-p - 1, -q - 1, -r - 1, Or.inr ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [r2]; linarith,
        by rw [hq] at hb; push_cast at hb ⊢; simp [r2]; linarith,
        by rw [hr] at hc; push_cast at hc ⊢; simp [r2]; linarith⟩⟩⟩
  · exact ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r3, by simp [reps], 1,
      hred r3 ⟨-p - 1, -q - 1, -r - 1, Or.inr ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [r3]; linarith,
        by rw [hq] at hb; push_cast at hb ⊢; simp [r3]; linarith,
        by rw [hr] at hc; push_cast at hc ⊢; simp [r3]; linarith⟩⟩⟩
  · exact ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r0, by simp [reps], 1,
      hred r0 ⟨-p - 1, -q - 1, -r - 1, Or.inr ⟨by rw [hp] at ha; push_cast at ha ⊢; simp [r0]; linarith,
        by rw [hq] at hb; push_cast at hb ⊢; simp [r0]; linarith,
        by rw [hr] at hc; push_cast at hc ⊢; simp [r0]; linarith⟩⟩⟩

private theorem fixV4_orbits_LF {Γ : Subgroup (EucIsom 3)}
    (hLF : transLattice Γ = cubicLF)
    (hrx : cubicRx ∈ pointGroup Γ) (hry : cubicRy ∈ pointGroup Γ)
    {xStar : Euc 3}
    (htStarX : torusAct Γ ⟨cubicRx, hrx⟩ (QuotientAddGroup.mk xStar) = QuotientAddGroup.mk xStar)
    (htStarY : torusAct Γ ⟨cubicRy, hry⟩ (QuotientAddGroup.mk xStar) = QuotientAddGroup.mk xStar) :
    ∃ reps : List (Torus Γ), reps.length ≤ 4 ∧
      ∀ t : Torus Γ,
        torusAct Γ ⟨cubicRx, hrx⟩ t = t → torusAct Γ ⟨cubicRy, hry⟩ t = t →
        ∃ r ∈ reps, ∃ g : pointGroup Γ, t = torusAct Γ g r := by
  let r0 : Euc 3 := WithLp.toLp 2 ![(0 : ℝ), 0, 0]
  let r1 : Euc 3 := WithLp.toLp 2 ![(1 : ℝ) / 4, 1 / 4, 1 / 4]
  let r2 : Euc 3 := WithLp.toLp 2 ![(2 : ℝ) / 4, 2 / 4, 2 / 4]
  let r3 : Euc 3 := WithLp.toLp 2 ![(3 : ℝ) / 4, 3 / 4, 3 / 4]
  let reps : List (Torus Γ) :=
    [QuotientAddGroup.mk xStar + QuotientAddGroup.mk r0,
     QuotientAddGroup.mk xStar + QuotientAddGroup.mk r1,
     QuotientAddGroup.mk xStar + QuotientAddGroup.mk r2,
     QuotientAddGroup.mk xStar + QuotientAddGroup.mk r3]
  refine ⟨reps, by simp [reps], ?_⟩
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
      torusAct Γ 1 (QuotientAddGroup.mk xStar + QuotientAddGroup.mk u) := fun u hu => by
    rw [torusAct_one, add_right_inj, QuotientAddGroup.eq, hLF]
    have : -w + u = -(w - u) := by abel
    rw [this]; exact cubicLF.neg_mem hu
  rcases int_even_or_odd c with ⟨r, hr⟩ | ⟨r, hr⟩
  · rcases (⟨ty - r, by omega⟩ : ∃ p : ℤ, a = 2 * p) with ⟨p, hp⟩
    rcases (⟨tx - r, by omega⟩ : ∃ q : ℤ, b = 2 * q) with ⟨q, hq⟩
    rcases int_even_or_odd (-p + -q + -r) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r0, by simp [reps], 1,
        hred r0 ⟨-p, -q, -r, by rw [hp] at h20; push_cast at h20 ⊢; simp [r0]; linarith,
          by rw [hq] at h11; push_cast at h11 ⊢; simp [r0]; linarith,
          by rw [hr] at h12; push_cast at h12 ⊢; simp [r0]; linarith, ⟨k, by omega⟩⟩⟩
    · exact ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r2, by simp [reps], 1,
        hred r2 ⟨-p - 1, -q - 1, -r - 1, by rw [hp] at h20; push_cast at h20 ⊢; simp [r2]; linarith,
          by rw [hq] at h11; push_cast at h11 ⊢; simp [r2]; linarith,
          by rw [hr] at h12; push_cast at h12 ⊢; simp [r2]; linarith, ⟨k - 1, by omega⟩⟩⟩
  · rcases (⟨ty - r - 1, by omega⟩ : ∃ p : ℤ, a = 2 * p + 1) with ⟨p, hp⟩
    rcases (⟨tx - r - 1, by omega⟩ : ∃ q : ℤ, b = 2 * q + 1) with ⟨q, hq⟩
    rcases int_even_or_odd ((-p - 1) + (-q - 1) + (-r - 1)) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r1, by simp [reps], 1,
        hred r1 ⟨-p - 1, -q - 1, -r - 1, by rw [hp] at h20; push_cast at h20 ⊢; simp [r1]; linarith,
          by rw [hq] at h11; push_cast at h11 ⊢; simp [r1]; linarith,
          by rw [hr] at h12; push_cast at h12 ⊢; simp [r1]; linarith, ⟨k, by omega⟩⟩⟩
    · exact ⟨QuotientAddGroup.mk xStar + QuotientAddGroup.mk r3, by simp [reps], 1,
        hred r3 ⟨-p - 2, -q - 2, -r - 2, by rw [hp] at h20; push_cast at h20 ⊢; simp [r3]; linarith,
          by rw [hq] at h11; push_cast at h11 ⊢; simp [r3]; linarith,
          by rw [hr] at h12; push_cast at h12 ⊢; simp [r3]; linarith, ⟨k - 1, by omega⟩⟩⟩

/-- **`Fix_T(V_4)` Exact Structure on `L ∈ {L_P, L_I, L_F}`:**
whenever `Fix_T(V_4) ≠ ∅`, we have:
1. `∃ t* ∈ Fix_T(V_4), torusAct Γ s t* = t*` (because `|Fix_T(V_4)| ∈ {4, 8}` is not divisible by 3),
2. `∃ reps : List (Torus Γ), reps.length ≤ 4` such that every `t ∈ Fix_T(V_4)` lies in the
   `⟨s⟩`-orbit of some `r ∈ reps` (hence `|Fix_T(V_4) / A_4| ≤ 4`). -/
theorem cubic_fixV4_exists_s_fix_and_orbits {Γ : Subgroup (EucIsom 3)}
    (hL : IsStdCubicLattice (transLattice Γ))
    (hrx : cubicRx ∈ pointGroup Γ) (hry : cubicRy ∈ pointGroup Γ) (hs : cubicS ∈ pointGroup Γ)
    {t₀ : Torus Γ}
    (ht₀x : torusAct Γ ⟨cubicRx, hrx⟩ t₀ = t₀)
    (ht₀y : torusAct Γ ⟨cubicRy, hry⟩ t₀ = t₀) :
    let V4Fix : Set (Torus Γ) :=
      {t | torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t}
    (∃ tStar ∈ V4Fix, torusAct Γ ⟨cubicS, hs⟩ tStar = tStar) ∧
    (∃ reps : List (Torus Γ), reps.length ≤ 4 ∧
      ∀ t ∈ V4Fix, ∃ r ∈ reps, ∃ g : pointGroup Γ, t = torusAct Γ g r) := by
  intro V4Fix
  have hs_pres : ∀ t ∈ V4Fix, torusAct Γ ⟨cubicS, hs⟩ t ∈ V4Fix := by
    rintro t ⟨hx, hy⟩
    have hrz_fix : torusAct Γ ⟨cubicRz, by rw [← cubicRx_mul_cubicRy]; exact (pointGroup Γ).mul_mem hrx hry⟩ t = t := by
      have heq : (⟨cubicRz, by rw [← cubicRx_mul_cubicRy]; exact (pointGroup Γ).mul_mem hrx hry⟩ : pointGroup Γ) =
          ⟨cubicRx, hrx⟩ * ⟨cubicRy, hry⟩ := Subtype.ext cubicRx_mul_cubicRy.symm
      rw [heq, torusAct_mul, hy, hx]
    refine ⟨?_, ?_⟩
    · have h1 : (⟨cubicRx, hrx⟩ : pointGroup Γ) * ⟨cubicS, hs⟩ = ⟨cubicS, hs⟩ * ⟨cubicRy, hry⟩ :=
        Subtype.ext (by change cubicRx * cubicS = cubicS * (cubicS⁻¹ * cubicRx * cubicS); group)
      rw [← torusAct_mul, h1, torusAct_mul, hy]
    · have h2 : (⟨cubicRy, hry⟩ : pointGroup Γ) * ⟨cubicS, hs⟩ =
          ⟨cubicS, hs⟩ * ⟨cubicRz, by rw [← cubicRx_mul_cubicRy]; exact (pointGroup Γ).mul_mem hrx hry⟩ :=
        Subtype.ext (by
          change (cubicS⁻¹ * cubicRx * cubicS) * cubicS = cubicS * (cubicS * cubicRx * cubicS⁻¹)
          have hsc : cubicS * cubicS = cubicS⁻¹ := eq_inv_of_mul_eq_one_left cubicS_cube
          calc cubicS⁻¹ * cubicRx * cubicS * cubicS = cubicS⁻¹ * cubicRx * (cubicS * cubicS) := by group
            _ = (cubicS * cubicS) * cubicRx * cubicS⁻¹ := by rw [hsc])
      rw [← torusAct_mul, h2, torusAct_mul, hrz_fix]
  have hcard_not_dvd3 : V4Fix.Finite ∧ ¬ 3 ∣ Nat.card V4Fix := by
    obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective t₀
    rcases hL with hLP | hLI | hLF
    · exact fixV4_card_LP hLP hrx hry ht₀x ht₀y
    · exact fixV4_card_LI hLI hrx hry ht₀x ht₀y
    · exact fixV4_card_LF hLF hrx hry ht₀x ht₀y
  have _ : Finite V4Fix := hcard_not_dvd3.1.to_subtype
  let fS : V4Fix → V4Fix := fun t => ⟨torusAct Γ ⟨cubicS, hs⟩ t.1, hs_pres t.1 t.2⟩
  have hfS3 : ∀ t : V4Fix, fS (fS (fS t)) = t := fun t => by
    apply Subtype.ext
    show torusAct Γ ⟨cubicS, hs⟩ (torusAct Γ ⟨cubicS, hs⟩ (torusAct Γ ⟨cubicS, hs⟩ t.1)) = t.1
    rw [← torusAct_mul, ← torusAct_mul]
    have h1 : (⟨cubicS, hs⟩ : pointGroup Γ) * ⟨cubicS, hs⟩ * ⟨cubicS, hs⟩ = 1 :=
      Subtype.ext cubicS_cube
    rw [h1, torusAct_one]
  rcases exists_fixed_of_order_three_not_dvd fS hfS3 hcard_not_dvd3.2 with ⟨⟨tStar, htStarV4⟩, htStarS⟩
  have htStarS' : torusAct Γ ⟨cubicS, hs⟩ tStar = tStar := congrArg Subtype.val htStarS
  refine ⟨⟨tStar, htStarV4, htStarS'⟩, ?_⟩
  obtain ⟨xStar, rfl⟩ := QuotientAddGroup.mk_surjective tStar
  rcases hL with hLP | hLI | hLF
  · rcases fixV4_orbits_LP hLP hrx hry hs htStarV4.1 htStarV4.2 htStarS' with ⟨reps, hlen, hcov⟩
    exact ⟨reps, hlen, fun t ht => hcov t ht.1 ht.2⟩
  · rcases fixV4_orbits_LI hLI hrx hry htStarV4.1 htStarV4.2 with ⟨reps, hlen, hcov⟩
    exact ⟨reps, hlen, fun t ht => hcov t ht.1 ht.2⟩
  · rcases fixV4_orbits_LF hLF hrx hry htStarV4.1 htStarV4.2 with ⟨reps, hlen, hcov⟩
    exact ⟨reps, hlen, fun t ht => hcov t ht.1 ht.2⟩

/-- **`|Fix_T(-I)| ≤ 8`** on `L ∈ {L_P, L_I, L_F}`. -/
theorem cubic_fixNeg_card_le_eight {Γ : Subgroup (EucIsom 3)}
    (hL : IsStdCubicLattice (transLattice Γ)) (hneg : negOrth 3 ∈ pointGroup Γ) :
    let S : Set (Torus Γ) := {t | torusAct Γ ⟨negOrth 3, hneg⟩ t = t}
    S.Finite ∧ Nat.card S ≤ 8 := by
  intro S
  by_cases hne : S.Nonempty
  · rcases hne with ⟨t₀, ht₀⟩
    obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective t₀
    have hbasis : ∃ (b₀ b₁ b₂ : Euc 3),
        ∀ u ∈ transLattice Γ, ∃ k₀ k₁ k₂ : ℤ, u = (k₀ : ℝ) • b₀ + (k₁ : ℝ) • b₁ + (k₂ : ℝ) • b₂ ∧
          ∀ m₀ m₁ m₂ : ℤ, (m₀ : ℝ) • b₀ + (m₁ : ℝ) • b₁ + (m₂ : ℝ) • b₂ ∈ transLattice Γ := by
      rcases hL with hLP | hLI | hLF
      · refine ⟨WithLp.toLp 2 ![(1 : ℝ), 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1],
          fun u hu => ?_⟩
        rw [hLP, mem_cubicLP_iff] at hu
        rcases hu with ⟨a, b, c, h0, h1, h2⟩
        refine ⟨a, b, c, by ext i; fin_cases i <;> simp [h0, h1, h2], fun m₀ m₁ m₂ => ?_⟩
        rw [hLP, mem_cubicLP_iff]
        exact ⟨m₀, m₁, m₂, by simp, by simp, by simp⟩
      · refine ⟨WithLp.toLp 2 ![(1 : ℝ), 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2],
          fun u hu => ?_⟩
        rw [hLI] at hu
        have hmem : ∀ m₀ m₁ m₂ : ℤ, (m₀ : ℝ) • WithLp.toLp 2 ![(1 : ℝ), 0, 0] +
            (m₁ : ℝ) • WithLp.toLp 2 ![0, 1, 0] + (m₂ : ℝ) • WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2] ∈ transLattice Γ := by
          intro m₀ m₁ m₂; rw [hLI]
          rcases int_even_or_odd m₂ with ⟨q, hq⟩ | ⟨q, hq⟩
          · exact ⟨m₀ + q, m₁ + q, q, Or.inl ⟨by rw [hq]; push_cast; simp; ring,
              by rw [hq]; push_cast; simp; ring, by rw [hq]; push_cast; simp; ring⟩⟩
          · exact ⟨m₀ + q, m₁ + q, q, Or.inr ⟨by rw [hq]; push_cast; simp; ring,
              by rw [hq]; push_cast; simp; ring, by rw [hq]; push_cast; simp; ring⟩⟩
        rcases hu with ⟨a, b, c, ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩⟩
        · refine ⟨a - c, b - c, 2 * c, ?_, hmem⟩
          ext i; fin_cases i <;> (push_cast; simp [h0, h1, h2]; ring)
        · refine ⟨a - c, b - c, 2 * c + 1, ?_, hmem⟩
          ext i; fin_cases i <;> (push_cast; simp [h0, h1, h2]; ring)
      · refine ⟨WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 0], WithLp.toLp 2 ![1 / 2, 0, 1 / 2],
          WithLp.toLp 2 ![0, 1 / 2, 1 / 2], fun u hu => ?_⟩
        rw [hLF] at hu
        have hmem : ∀ m₀ m₁ m₂ : ℤ, (m₀ : ℝ) • WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 0] +
            (m₁ : ℝ) • WithLp.toLp 2 ![1 / 2, 0, 1 / 2] + (m₂ : ℝ) • WithLp.toLp 2 ![0, 1 / 2, 1 / 2] ∈ transLattice Γ := by
          intro m₀ m₁ m₂; rw [hLF]
          exact ⟨m₀ + m₁, m₀ + m₂, m₁ + m₂, by push_cast; simp; ring, by push_cast; simp; ring,
            by push_cast; simp; ring, ⟨m₀ + m₁ + m₂, by ring⟩⟩
        rcases hu with ⟨a, b, c, h0, h1, h2, ⟨t, ht⟩⟩
        refine ⟨t - c, t - b, t - a, ?_, hmem⟩
        have htR : (a : ℝ) + b + c = 2 * t := by
          have : a + b + c = 2 * t := by omega
          exact_mod_cast this
        ext i; fin_cases i <;> (push_cast; simp [h0, h1, h2]; linarith)
    rcases hbasis with ⟨b₀, b₁, b₂, hgen⟩
    let Lpts : List (Torus Γ) :=
      [0, 1].flatMap fun i0 => [0, 1].flatMap fun i1 => [0, 1].map fun i2 =>
        QuotientAddGroup.mk (x₀ + ((i0 : ℝ) / 2) • b₀ + ((i1 : ℝ) / 2) • b₁ + ((i2 : ℝ) / 2) • b₂)
    have hsub : ∀ t ∈ S, t ∈ Lpts := by
      intro t ht
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
      let w : Euc 3 := x - x₀
      have hx : (QuotientAddGroup.mk x : Torus Γ) = QuotientAddGroup.mk x₀ + QuotientAddGroup.mk w := by
        rw [← QuotientAddGroup.mk_add]; congr 1; dsimp only [w]; abel
      rw [hx] at ht
      have hw : negOrth 3 w - w ∈ transLattice Γ :=
        (torusAct_add_mk_eq_self_iff Γ ⟨negOrth 3, hneg⟩ ht₀ w).mp ht
      rcases hgen _ hw with ⟨k₀, k₁, k₂, hkeq, hmem⟩
      have hw_eq : w = ((-(k₀ : ℝ)) / 2) • b₀ + ((-(k₁ : ℝ)) / 2) • b₁ + ((-(k₂ : ℝ)) / 2) • b₂ := by
        have h2w : (-2 : ℝ) • w = (k₀ : ℝ) • b₀ + (k₁ : ℝ) • b₁ + (k₂ : ℝ) • b₂ := by
          rw [← hkeq]; change (-2 : ℝ) • w = -w - w; module
        calc w = (-(1 / 2 : ℝ)) • ((-2 : ℝ) • w) := by module
          _ = (-(1 / 2 : ℝ)) • ((k₀ : ℝ) • b₀ + (k₁ : ℝ) • b₁ + (k₂ : ℝ) • b₂) := by rw [h2w]
          _ = ((-(k₀ : ℝ)) / 2) • b₀ + ((-(k₁ : ℝ)) / 2) • b₁ + ((-(k₂ : ℝ)) / 2) • b₂ := by module
      let r0 : ℤ := (-k₀) % 2; let r1 : ℤ := (-k₁) % 2; let r2 : ℤ := (-k₂) % 2
      have hr0 : r0 = 0 ∨ r0 = 1 := by omega
      have hr1 : r1 = 0 ∨ r1 = 1 := by omega
      have hr2 : r2 = 0 ∨ r2 = 1 := by omega
      have hmem_pts : QuotientAddGroup.mk (x₀ + ((r0 : ℝ) / 2) • b₀ + ((r1 : ℝ) / 2) • b₁ + ((r2 : ℝ) / 2) • b₂) ∈ Lpts := by
        rcases hr0 with h0' | h0' <;> rcases hr1 with h1' | h1' <;> rcases hr2 with h2' | h2' <;>
        simp [Lpts, h0', h1', h2']
      have heq_t : (QuotientAddGroup.mk x : Torus Γ) =
          QuotientAddGroup.mk (x₀ + ((r0 : ℝ) / 2) • b₀ + ((r1 : ℝ) / 2) • b₁ + ((r2 : ℝ) / 2) • b₂) := by
        rw [QuotientAddGroup.eq]
        have hd0 : (-(k₀ : ℝ)) / 2 - (r0 : ℝ) / 2 = (((-k₀) / 2 : ℤ) : ℝ) := by
          have : (-k₀ : ℤ) = 2 * ((-k₀) / 2) + r0 := by omega
          have hR : (-(k₀ : ℝ)) = 2 * (((-k₀) / 2 : ℤ) : ℝ) + (r0 : ℝ) := by exact_mod_cast this
          linarith
        have hd1 : (-(k₁ : ℝ)) / 2 - (r1 : ℝ) / 2 = (((-k₁) / 2 : ℤ) : ℝ) := by
          have : (-k₁ : ℤ) = 2 * ((-k₁) / 2) + r1 := by omega
          have hR : (-(k₁ : ℝ)) = 2 * (((-k₁) / 2 : ℤ) : ℝ) + (r1 : ℝ) := by exact_mod_cast this
          linarith
        have hd2 : (-(k₂ : ℝ)) / 2 - (r2 : ℝ) / 2 = (((-k₂) / 2 : ℤ) : ℝ) := by
          have : (-k₂ : ℤ) = 2 * ((-k₂) / 2) + r2 := by omega
          have hR : (-(k₂ : ℝ)) = 2 * (((-k₂) / 2 : ℤ) : ℝ) + (r2 : ℝ) := by exact_mod_cast this
          linarith
        have hdiff : -x + (x₀ + ((r0 : ℝ) / 2) • b₀ + ((r1 : ℝ) / 2) • b₁ + ((r2 : ℝ) / 2) • b₂) =
            (-(((-k₀) / 2 : ℤ) : ℝ)) • b₀ + (-(((-k₁) / 2 : ℤ) : ℝ)) • b₁ + (-(((-k₂) / 2 : ℤ) : ℝ)) • b₂ := by
          have hwx0 : -x + x₀ = -w := by dsimp only [w]; abel
          calc -x + (x₀ + ((r0 : ℝ) / 2) • b₀ + ((r1 : ℝ) / 2) • b₁ + ((r2 : ℝ) / 2) • b₂)
              = -w + ((r0 : ℝ) / 2) • b₀ + ((r1 : ℝ) / 2) • b₁ + ((r2 : ℝ) / 2) • b₂ := by rw [← hwx0]; abel
            _ = (-((-(k₀ : ℝ)) / 2 - (r0 : ℝ) / 2)) • b₀ +
                (-((-(k₁ : ℝ)) / 2 - (r1 : ℝ) / 2)) • b₁ +
                (-((-(k₂ : ℝ)) / 2 - (r2 : ℝ) / 2)) • b₂ := by rw [hw_eq]; module
            _ = _ := by rw [hd0, hd1, hd2]
        rw [hdiff]
        simpa using hmem (-((-k₀) / 2)) (-((-k₁) / 2)) (-((-k₂) / 2))
      rwa [heq_t]
    have ⟨hfin, hcard⟩ := finite_and_card_le_of_subset_list S Lpts hsub
    exact ⟨hfin, hcard.trans (by simp [Lpts])⟩
  · have hemp : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hemp]; exact ⟨Set.finite_empty, by simp⟩

/-- **Free `V_4` Action on `Fix_T(-I)` when `Fix_T(V_4) = ∅` (paper line 344):**
if `-I ∈ G` and `Fix_T(V_4) = ∅`, then no element of `{r_x, r_y, r_z}` fixes any point of `Fix_T(-I)`. -/
theorem cubic_V4_free_on_fixNeg_of_V4_empty {Γ : Subgroup (EucIsom 3)}
    (hL : IsStdCubicLattice (transLattice Γ))
    (hrx : cubicRx ∈ pointGroup Γ) (hry : cubicRy ∈ pointGroup Γ) (hrz : cubicRz ∈ pointGroup Γ)
    (hs : cubicS ∈ pointGroup Γ) (hneg : negOrth 3 ∈ pointGroup Γ)
    (hV4_empty : ∀ t : Torus Γ, ¬ (torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t))
    {p : Torus Γ} (hp_neg : torusAct Γ ⟨negOrth 3, hneg⟩ p = p) :
    torusAct Γ ⟨cubicRx, hrx⟩ p ≠ p ∧
    torusAct Γ ⟨cubicRy, hry⟩ p ≠ p ∧
    torusAct Γ ⟨cubicRz, hrz⟩ p ≠ p := by
  have hrx_ne : ∀ q : Torus Γ, torusAct Γ ⟨negOrth 3, hneg⟩ q = q →
      torusAct Γ ⟨cubicRx, hrx⟩ q ≠ q := by
    intro q hq_neg hq_rx
    obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective q
    let γs : EucIsom 3 := (⟨cubicS, hs⟩ : pointGroup Γ).2.choose
    have hγs_lin : linearPart γs = cubicS := (⟨cubicS, hs⟩ : pointGroup Γ).2.choose_spec.2
    let vs : Euc 3 := γs x₀ - x₀
    have hs_act : ∀ y : Euc 3,
        torusAct Γ ⟨cubicS, hs⟩ (QuotientAddGroup.mk x₀ + QuotientAddGroup.mk y) =
        QuotientAddGroup.mk x₀ + QuotientAddGroup.mk (cubicS y + vs) := by
      intro y
      rw [← QuotientAddGroup.mk_add]
      show QuotientAddGroup.mk (γs (x₀ + y)) = QuotientAddGroup.mk x₀ + QuotientAddGroup.mk (cubicS y + vs)
      rw [← QuotientAddGroup.mk_add]
      congr 1
      have h1 := isom_sub_eq_linearPart γs (x₀ + y) x₀
      rw [hγs_lin, add_sub_cancel_left] at h1
      have h2 : γs (x₀ + y) = γs x₀ + cubicS y := eq_add_of_sub_eq' h1
      rw [h2]; dsimp only [vs]; abel
    have hs_inv_act : ∀ y : Euc 3,
        torusAct Γ ⟨cubicS, hs⟩⁻¹ (QuotientAddGroup.mk x₀ + QuotientAddGroup.mk y) =
        QuotientAddGroup.mk x₀ + QuotientAddGroup.mk (cubicS⁻¹ (y - vs)) := by
      intro y
      have h1 := hs_act (cubicS⁻¹ (y - vs))
      have h2 : cubicS (cubicS⁻¹ (y - vs)) + vs = y := by
        have hs' : cubicS (cubicS⁻¹ (y - vs)) = y - vs := cubicS.apply_symm_apply _
        rw [hs']; abel
      rw [h2] at h1
      have h3 := congrArg (torusAct Γ ⟨cubicS, hs⟩⁻¹) h1
      rw [torusAct_inv_apply] at h3
      exact h3.symm
    have h2vs : (2 : ℝ) • vs ∈ transLattice Γ := by
      have hcomm : (⟨negOrth 3, hneg⟩ : pointGroup Γ) * ⟨cubicS, hs⟩ =
          ⟨cubicS, hs⟩ * ⟨negOrth 3, hneg⟩ := Subtype.ext (negOrth_comm_cubic cubicS)
      have h1 : torusAct Γ ⟨negOrth 3, hneg⟩ (torusAct Γ ⟨cubicS, hs⟩ (QuotientAddGroup.mk x₀)) =
          torusAct Γ ⟨cubicS, hs⟩ (torusAct Γ ⟨negOrth 3, hneg⟩ (QuotientAddGroup.mk x₀)) := by
        rw [← torusAct_mul, ← torusAct_mul, hcomm]
      have hs0 : torusAct Γ ⟨cubicS, hs⟩ (QuotientAddGroup.mk x₀) =
          QuotientAddGroup.mk x₀ + QuotientAddGroup.mk vs := by
        have := hs_act 0; simpa using this
      rw [hq_neg, hs0, torusAct_add_mk, hq_neg] at h1
      rw [add_right_inj, QuotientAddGroup.eq] at h1
      have heq : -(negOrth 3 vs) + vs = (2 : ℝ) • vs := by change -(-vs) + vs = (2 : ℝ) • vs; module
      rwa [heq] at h1
    have hsum_vs : vs + cubicS vs + cubicS (cubicS vs) ∈ transLattice Γ := by
      have hs0 : torusAct Γ ⟨cubicS, hs⟩ (QuotientAddGroup.mk x₀) =
          QuotientAddGroup.mk x₀ + QuotientAddGroup.mk vs := by simpa using hs_act 0
      have hs2 : torusAct Γ ⟨cubicS, hs⟩ (torusAct Γ ⟨cubicS, hs⟩ (QuotientAddGroup.mk x₀)) =
          QuotientAddGroup.mk x₀ + QuotientAddGroup.mk (cubicS vs + vs) := by
        rw [hs0, hs_act]
      have hs3 : torusAct Γ ⟨cubicS, hs⟩ (torusAct Γ ⟨cubicS, hs⟩ (torusAct Γ ⟨cubicS, hs⟩ (QuotientAddGroup.mk x₀))) =
          QuotientAddGroup.mk x₀ + QuotientAddGroup.mk (cubicS (cubicS vs + vs) + vs) := by
        rw [hs2, hs_act]
      have h3id : torusAct Γ ⟨cubicS, hs⟩ (torusAct Γ ⟨cubicS, hs⟩ (torusAct Γ ⟨cubicS, hs⟩ (QuotientAddGroup.mk x₀))) =
          QuotientAddGroup.mk x₀ := by
        rw [← torusAct_mul, ← torusAct_mul]
        have h1 : (⟨cubicS, hs⟩ : pointGroup Γ) * ⟨cubicS, hs⟩ * ⟨cubicS, hs⟩ = 1 :=
          Subtype.ext cubicS_cube
        rw [h1, torusAct_one]
      rw [h3id] at hs3
      have h0 : (QuotientAddGroup.mk x₀ : Torus Γ) + QuotientAddGroup.mk 0 =
          QuotientAddGroup.mk x₀ + QuotientAddGroup.mk (cubicS (cubicS vs + vs) + vs) := by
        simpa using hs3
      rw [add_right_inj, QuotientAddGroup.eq] at h0
      have heq : -0 + (cubicS (cubicS vs + vs) + vs) = vs + cubicS vs + cubicS (cubicS vs) := by
        rw [map_add]; abel
      rwa [heq] at h0
    have hrz_fix : ∀ z₀ : ℝ,
        let w : Euc 3 := WithLp.toLp 2 ![vs 0, vs 1, z₀]
        torusAct Γ ⟨cubicRz, hrz⟩ (QuotientAddGroup.mk x₀ + QuotientAddGroup.mk w) =
          QuotientAddGroup.mk x₀ + QuotientAddGroup.mk w := by
      intro z₀ w
      have hconj : (⟨cubicRz, hrz⟩ : pointGroup Γ) = ⟨cubicS, hs⟩ * ⟨cubicRx, hrx⟩ * ⟨cubicS, hs⟩⁻¹ :=
        Subtype.ext rfl
      rw [hconj, torusAct_mul, torusAct_mul, hs_inv_act, torusAct_add_mk, hq_rx, hs_act]
      congr 2
      have hlin : cubicS (cubicRx (cubicS⁻¹ (w - vs))) = cubicRz (w - vs) := rfl
      rw [hlin]
      ext i; fin_cases i
      · change cubicRz (w - vs) 0 + vs 0 = w 0
        rw [(cubicRz_apply _).1]; change -(vs 0 - vs 0) + vs 0 = vs 0; ring
      · change cubicRz (w - vs) 1 + vs 1 = w 1
        rw [(cubicRz_apply _).2.1]; change -(vs 1 - vs 1) + vs 1 = vs 1; ring
      · change cubicRz (w - vs) 2 + vs 2 = w 2
        rw [(cubicRz_apply _).2.2]; change (z₀ - vs 2) + vs 2 = z₀; ring
    have hex_z0 : ∃ z₀ : ℝ,
        let w : Euc 3 := WithLp.toLp 2 ![vs 0, vs 1, z₀]
        cubicRx w - w ∈ transLattice Γ := by
      rcases hL with hLP | hLI | hLF
      · rw [hLP, mem_cubicLP_iff] at h2vs
        rcases h2vs with ⟨_, b, _, _, h1, _⟩
        change 2 * vs 1 = (b : ℝ) at h1
        refine ⟨0, ?_⟩; rw [hLP, mem_cubicLP_iff]
        exact ⟨0, -b, 0, by simp [cubicRx], by simp [cubicRx]; linarith, by simp [cubicRx]⟩
      · rw [hLI] at h2vs hsum_vs
        rcases h2vs with ⟨m0, m1, m2, ⟨_, h1, _⟩ | ⟨h0, h1, h2⟩⟩
        · change 2 * vs 1 = (m1 : ℝ) at h1
          refine ⟨0, ?_⟩; rw [hLI]
          exact ⟨0, -m1, 0, Or.inl ⟨by simp [cubicRx], by simp [cubicRx]; linarith, by simp [cubicRx]⟩⟩
        · exfalso
          change 2 * vs 0 = (m0 : ℝ) + 1 / 2 at h0
          change 2 * vs 1 = (m1 : ℝ) + 1 / 2 at h1
          change 2 * vs 2 = (m2 : ℝ) + 1 / 2 at h2
          rcases hsum_vs with ⟨a', _, _, ⟨hs0, _, _⟩ | ⟨hs0, _, _⟩⟩
          · change vs 0 + vs 1 + vs 2 = (a' : ℝ) at hs0
            exact real_not_half_int (a := m0 + m1 + m2 + 1 - 2 * a') (by push_cast; linarith)
          · change vs 0 + vs 1 + vs 2 = (a' : ℝ) + 1 / 2 at hs0
            exact real_not_half_int (a := m0 + m1 + m2 - 2 * a') (by push_cast; linarith)
      · rw [hLF] at h2vs
        rcases h2vs with ⟨_, b, _, _, h1, _, _⟩
        change 2 * vs 1 = (b : ℝ) / 2 at h1
        rcases int_even_or_odd b with ⟨k, hk⟩ | ⟨k, hk⟩
        · refine ⟨0, ?_⟩; rw [hLF]
          exact ⟨0, -b, 0, by simp [cubicRx], by simp [cubicRx]; linarith,
            by simp [cubicRx], ⟨-k, by omega⟩⟩
        · refine ⟨1 / 4, ?_⟩; rw [hLF]
          exact ⟨0, -b, -1, by simp [cubicRx], by simp [cubicRx]; linarith,
            by simp [cubicRx]; ring, ⟨-k - 1, by omega⟩⟩
    rcases hex_z0 with ⟨z₀, hz₀⟩
    let w : Euc 3 := WithLp.toLp 2 ![vs 0, vs 1, z₀]
    let tV4 : Torus Γ := QuotientAddGroup.mk x₀ + QuotientAddGroup.mk w
    have hfix_x : torusAct Γ ⟨cubicRx, hrx⟩ tV4 = tV4 :=
      (torusAct_add_mk_eq_self_iff Γ ⟨cubicRx, hrx⟩ hq_rx w).mpr hz₀
    have hfix_z : torusAct Γ ⟨cubicRz, hrz⟩ tV4 = tV4 := hrz_fix z₀
    have hfix_y : torusAct Γ ⟨cubicRy, hry⟩ tV4 = tV4 := by
      have heq : (⟨cubicRy, hry⟩ : pointGroup Γ) = ⟨cubicRx, hrx⟩ * ⟨cubicRz, hrz⟩ :=
        Subtype.ext cubicRx_mul_cubicRz.symm
      rw [heq, torusAct_mul, hfix_z, hfix_x]
    exact hV4_empty tV4 ⟨hfix_x, hfix_y⟩
  refine ⟨hrx_ne p hp_neg, ?_, ?_⟩
  · intro hp_ry
    have hs_neg : torusAct Γ ⟨negOrth 3, hneg⟩ (torusAct Γ ⟨cubicS, hs⟩ p) =
        torusAct Γ ⟨cubicS, hs⟩ p := by
      rw [← torusAct_mul, show (⟨negOrth 3, hneg⟩ : pointGroup Γ) * ⟨cubicS, hs⟩ =
        ⟨cubicS, hs⟩ * ⟨negOrth 3, hneg⟩ from Subtype.ext (negOrth_comm_cubic cubicS),
        torusAct_mul, hp_neg]
    have hs_rx : torusAct Γ ⟨cubicRx, hrx⟩ (torusAct Γ ⟨cubicS, hs⟩ p) =
        torusAct Γ ⟨cubicS, hs⟩ p := by
      rw [← torusAct_mul, show (⟨cubicRx, hrx⟩ : pointGroup Γ) * ⟨cubicS, hs⟩ =
        ⟨cubicS, hs⟩ * ⟨cubicRy, hry⟩ from Subtype.ext (by change cubicRx * cubicS = cubicS * (cubicS⁻¹ * cubicRx * cubicS); group),
        torusAct_mul, hp_ry]
    exact hrx_ne _ hs_neg hs_rx
  · intro hp_rz
    have hs_neg : torusAct Γ ⟨negOrth 3, hneg⟩ (torusAct Γ ⟨cubicS, hs⟩⁻¹ p) =
        torusAct Γ ⟨cubicS, hs⟩⁻¹ p := by
      rw [← torusAct_mul, show (⟨negOrth 3, hneg⟩ : pointGroup Γ) * ⟨cubicS, hs⟩⁻¹ =
        ⟨cubicS, hs⟩⁻¹ * ⟨negOrth 3, hneg⟩ from Subtype.ext (negOrth_comm_cubic cubicS⁻¹),
        torusAct_mul, hp_neg]
    have hs_rx : torusAct Γ ⟨cubicRx, hrx⟩ (torusAct Γ ⟨cubicS, hs⟩⁻¹ p) =
        torusAct Γ ⟨cubicS, hs⟩⁻¹ p := by
      rw [← torusAct_mul, show (⟨cubicRx, hrx⟩ : pointGroup Γ) * ⟨cubicS, hs⟩⁻¹ =
        ⟨cubicS, hs⟩⁻¹ * ⟨cubicRz, hrz⟩ from Subtype.ext (by change cubicRx * cubicS⁻¹ = cubicS⁻¹ * (cubicS * cubicRx * cubicS⁻¹); group),
        torusAct_mul, hp_rz]
    exact hrx_ne _ hs_neg hs_rx

/-- **`|Fix_T(D_2')| ≤ 4`** on `L ∈ {L_P, L_I, L_F}`: at most 2 `g_{110}`-components,
and on each `g_{110}`-component at most 2 points fixed by `g_{1\bar 1 0}`! -/
theorem cubic_fixD2p_card_le_four {Γ : Subgroup (EucIsom 3)}
    (hL : IsStdCubicLattice (transLattice Γ))
    (hg : cubicG110 ∈ pointGroup Γ) (hgm : cubicG1m10 ∈ pointGroup Γ) :
    let S : Set (Torus Γ) :=
      {t | torusAct Γ ⟨cubicG110, hg⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t}
    S.Finite ∧ Nat.card S ≤ 4 := by
  intro S
  by_cases hne : S.Nonempty
  · rcases hne with ⟨t₀, ht₀g, ht₀gm⟩
    obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective t₀
    rcases cubic_g110_shifts hL with ⟨R, hRlen, _, hRcov⟩
    have hline2 : ∀ (t₁ : Torus Γ), t₁ ∈ S →
        ∃ P : List (Torus Γ), P.length ≤ 2 ∧
          ∀ t₂ ∈ S, (∃ a : ℝ, t₂ = t₁ + QuotientAddGroup.mk (WithLp.toLp 2 ![a, a, 0])) → t₂ ∈ P := by
      intro t₁ ⟨h1g, h1gm⟩
      rcases hL with hLP | hLI | hLF
      · refine ⟨[t₁, t₁ + QuotientAddGroup.mk (WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 0])], by simp, ?_⟩
        rintro t₂ ⟨_, h2gm⟩ ⟨a, rfl⟩
        have hgm_mem := (torusAct_add_mk_eq_self_iff Γ ⟨cubicG1m10, hgm⟩ h1gm (WithLp.toLp 2 ![a, a, 0])).mp h2gm
        rw [hLP, mem_cubicLP_iff] at hgm_mem
        rcases hgm_mem with ⟨k, _, _, h0, _, _⟩
        change cubicG1m10 (WithLp.toLp 2 ![a, a, 0]) 0 - a = (k : ℝ) at h0
        rw [(cubicG1m10_apply _).1] at h0
        change -a - a = (k : ℝ) at h0
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases int_even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
        · left; rw [add_eq_left, QuotientAddGroup.eq_zero_iff, hLP, mem_cubicLP_iff]
          exact ⟨-q, -q, 0, by rw [hq] at h0; push_cast at h0 ⊢; change a = -(q : ℝ); linarith,
            by rw [hq] at h0; push_cast at h0 ⊢; change a = -(q : ℝ); linarith, by simp⟩
        · right; rw [add_right_inj, QuotientAddGroup.eq, hLP, mem_cubicLP_iff]
          exact ⟨q + 1, q + 1, 0, by rw [hq] at h0; push_cast at h0 ⊢; simp; linarith,
            by rw [hq] at h0; push_cast at h0 ⊢; simp; linarith, by simp⟩
      · refine ⟨[t₁, t₁ + QuotientAddGroup.mk (WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 0])], by simp, ?_⟩
        rintro t₂ ⟨_, h2gm⟩ ⟨a, rfl⟩
        have hgm_mem := (torusAct_add_mk_eq_self_iff Γ ⟨cubicG1m10, hgm⟩ h1gm (WithLp.toLp 2 ![a, a, 0])).mp h2gm
        rw [hLI] at hgm_mem
        rcases hgm_mem with ⟨k, _, c, ⟨h0, _, _⟩ | ⟨_, _, h2⟩⟩
        · change cubicG1m10 (WithLp.toLp 2 ![a, a, 0]) 0 - a = (k : ℝ) at h0
          rw [(cubicG1m10_apply _).1] at h0; change -a - a = (k : ℝ) at h0
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rcases int_even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
          · left; rw [add_eq_left, QuotientAddGroup.eq_zero_iff, hLI]
            exact ⟨-q, -q, 0, Or.inl ⟨by rw [hq] at h0; push_cast at h0 ⊢; change a = -(q : ℝ); linarith,
              by rw [hq] at h0; push_cast at h0 ⊢; change a = -(q : ℝ); linarith, by simp⟩⟩
          · right; rw [add_right_inj, QuotientAddGroup.eq, hLI]
            exact ⟨q + 1, q + 1, 0, Or.inl ⟨by rw [hq] at h0; push_cast at h0 ⊢; simp; linarith,
              by rw [hq] at h0; push_cast at h0 ⊢; simp; linarith, by simp⟩⟩
        · exfalso
          change cubicG1m10 (WithLp.toLp 2 ![a, a, 0]) 2 - 0 = (c : ℝ) + 1 / 2 at h2
          rw [(cubicG1m10_apply _).2.2] at h2; change -(0 : ℝ) - 0 = (c : ℝ) + 1 / 2 at h2
          exact real_not_half_int (a := c) (by linarith)
      · refine ⟨[t₁, t₁ + QuotientAddGroup.mk (WithLp.toLp 2 ![(1 : ℝ) / 4, 1 / 4, 0])], by simp, ?_⟩
        rintro t₂ ⟨_, h2gm⟩ ⟨a, rfl⟩
        have hgm_mem := (torusAct_add_mk_eq_self_iff Γ ⟨cubicG1m10, hgm⟩ h1gm (WithLp.toLp 2 ![a, a, 0])).mp h2gm
        rw [hLF] at hgm_mem
        rcases hgm_mem with ⟨k, _, _, h0, _, _, _⟩
        change cubicG1m10 (WithLp.toLp 2 ![a, a, 0]) 0 - a = (k : ℝ) / 2 at h0
        rw [(cubicG1m10_apply _).1] at h0; change -a - a = (k : ℝ) / 2 at h0
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases int_even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
        · left; rw [add_eq_left, QuotientAddGroup.eq_zero_iff, hLF]
          exact ⟨-q, -q, 0, by rw [hq] at h0; push_cast at h0 ⊢; change a = -(q : ℝ) / 2; linarith,
            by rw [hq] at h0; push_cast at h0 ⊢; change a = -(q : ℝ) / 2; linarith, by simp, ⟨-q, by ring⟩⟩
        · right; rw [add_right_inj, QuotientAddGroup.eq, hLF]
          exact ⟨q + 1, q + 1, 0, by rw [hq] at h0; push_cast at h0 ⊢; simp; linarith,
            by rw [hq] at h0; push_cast at h0 ⊢; simp; linarith, by simp, ⟨q + 1, by ring⟩⟩
    classical
    let ptsFor : Euc 3 → List (Torus Γ) := fun r =>
      if h : ∃ t₁ ∈ S, ∃ a : ℝ, t₁ = QuotientAddGroup.mk (x₀ + r) + QuotientAddGroup.mk (WithLp.toLp 2 ![a, a, 0])
      then (hline2 h.choose h.choose_spec.1).choose
      else []
    have hpts_len : ∀ r, (ptsFor r).length ≤ 2 := fun r => by
      dsimp only [ptsFor]; split_ifs with h
      · exact (hline2 h.choose h.choose_spec.1).choose_spec.1
      · simp
    let allPts : List (Torus Γ) := R.flatMap ptsFor
    have hall_len : allPts.length ≤ 4 := by
      have hflat : ∀ L : List (Euc 3), (L.flatMap ptsFor).length ≤ L.length * 2 := fun L => by
        induction L with
        | nil => simp
        | cons r rs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have := hpts_len r
          omega
      have := hflat R
      dsimp only [allPts]
      omega
    have hsub : ∀ t ∈ S, t ∈ allPts := by
      intro t ht
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
      let w : Euc 3 := x - x₀
      have hx : (QuotientAddGroup.mk x : Torus Γ) = QuotientAddGroup.mk x₀ + QuotientAddGroup.mk w := by
        rw [← QuotientAddGroup.mk_add]; congr 1; dsimp only [w]; abel
      rw [hx] at ht
      have hw : cubicG110 w - w ∈ transLattice Γ :=
        (torusAct_add_mk_eq_self_iff Γ ⟨cubicG110, hg⟩ ht₀g w).mp ht.1
      rcases hRcov w hw with ⟨r, hrR, ℓ, hℓ, h01, h2⟩
      have heq_t : (QuotientAddGroup.mk x : Torus Γ) =
          QuotientAddGroup.mk (x₀ + r) + QuotientAddGroup.mk (WithLp.toLp 2 ![(w - r - ℓ) 0, (w - r - ℓ) 0, 0]) := by
        rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
        have : -x + (x₀ + r + WithLp.toLp 2 ![(w - r - ℓ) 0, (w - r - ℓ) 0, 0]) = -ℓ := by
          ext i; fin_cases i
          · change -x 0 + (x₀ 0 + r 0 + ((x 0 - x₀ 0) - r 0 - ℓ 0)) = -ℓ 0; ring
          · have h01' : (x 0 - x₀ 0) - r 0 - ℓ 0 = (x 1 - x₀ 1) - r 1 - ℓ 1 := h01
            change -x 1 + (x₀ 1 + r 1 + ((x 0 - x₀ 0) - r 0 - ℓ 0)) = -ℓ 1; linarith
          · have h2' : (x 2 - x₀ 2) - r 2 - ℓ 2 = 0 := h2
            change -x 2 + (x₀ 2 + r 2 + 0) = -ℓ 2; linarith
        rw [this]; exact (transLattice Γ).neg_mem hℓ
      have hex : ∃ t₁ ∈ S, ∃ a : ℝ, t₁ = QuotientAddGroup.mk (x₀ + r) + QuotientAddGroup.mk (WithLp.toLp 2 ![a, a, 0]) :=
        ⟨QuotientAddGroup.mk x, by rwa [hx], (w - r - ℓ) 0, heq_t⟩
      rw [List.mem_flatMap]
      refine ⟨r, hrR, ?_⟩
      have hpts_eq : ptsFor r = (hline2 hex.choose hex.choose_spec.1).choose := by
        dsimp only [ptsFor]; split_ifs; rfl
      rw [hpts_eq]
      rcases hex.choose_spec with ⟨_, a₁, ha₁⟩
      apply (hline2 hex.choose hex.choose_spec.1).choose_spec.2 (QuotientAddGroup.mk x) (by rwa [hx])
      refine ⟨(w - r - ℓ) 0 - a₁, ?_⟩
      rw [heq_t, ha₁, add_assoc, ← QuotientAddGroup.mk_add]
      congr 2; ext i; fin_cases i <;> simp
    have ⟨hfin, hcard⟩ := finite_and_card_le_of_subset_list S allPts hsub
    exact ⟨hfin, hcard.trans hall_len⟩
  · have hemp : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hemp]; exact ⟨Set.finite_empty, by simp⟩

/-- **`|Fix_T(D_3)| ≤ 2`** on `L ∈ {L_P, L_I, L_F}`: `c(s) ≤ 1`, and on the unique `s`-component
at most 2 points are fixed by `g_{1\bar 1 0}`! -/
theorem cubic_fixD3_card_le_two {Γ : Subgroup (EucIsom 3)}
    (hL : IsStdCubicLattice (transLattice Γ))
    (hs : cubicS ∈ pointGroup Γ) (hgm : cubicG1m10 ∈ pointGroup Γ) :
    let S : Set (Torus Γ) :=
      {t | torusAct Γ ⟨cubicS, hs⟩ t = t ∧ torusAct Γ ⟨cubicG1m10, hgm⟩ t = t}
    S.Finite ∧ Nat.card S ≤ 2 := by
  intro S
  by_cases hne : S.Nonempty
  · rcases hne with ⟨t₀, ht₀s, ht₀gm⟩
    have hpts : ∃ P : List (Torus Γ), P.length ≤ 2 ∧ ∀ t ∈ S, t ∈ P := by
      rcases hL with hLP | hLI | hLF
      · refine ⟨[t₀, t₀ + QuotientAddGroup.mk (WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 1 / 2])], by simp, ?_⟩
        rintro t ⟨hts, htgm⟩
        rcases cubic_cS_le_one (Or.inl hLP) hs ht₀s hts with ⟨v, hv, rfl⟩
        rcases (fixSubspace_cubicS_finrank hs).1 v |>.mp hv with ⟨h01, h12⟩
        have hv_eq : v = WithLp.toLp 2 ![v 0, v 0, v 0] := by
          ext i; fin_cases i; rfl; exact h01.symm; exact (h01.trans h12).symm
        rw [hv_eq] at htgm ⊢
        have hgm_mem := (torusAct_add_mk_eq_self_iff Γ ⟨cubicG1m10, hgm⟩ ht₀gm _).mp htgm
        rw [hLP, mem_cubicLP_iff] at hgm_mem
        rcases hgm_mem with ⟨k, _, _, h0, _, _⟩
        change cubicG1m10 (WithLp.toLp 2 ![v 0, v 0, v 0]) 0 - v 0 = (k : ℝ) at h0
        rw [(cubicG1m10_apply _).1] at h0; change -v 0 - v 0 = (k : ℝ) at h0
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases int_even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
        · left; rw [add_eq_left, QuotientAddGroup.eq_zero_iff, hLP, mem_cubicLP_iff]
          exact ⟨-q, -q, -q, by rw [hq] at h0; push_cast at h0 ⊢; change v 0 = -(q : ℝ); linarith,
            by rw [hq] at h0; push_cast at h0 ⊢; change v 0 = -(q : ℝ); linarith,
            by rw [hq] at h0; push_cast at h0 ⊢; change v 0 = -(q : ℝ); linarith⟩
        · right; rw [add_right_inj, QuotientAddGroup.eq, hLP, mem_cubicLP_iff]
          exact ⟨q + 1, q + 1, q + 1, by rw [hq] at h0; push_cast at h0 ⊢; simp; linarith,
            by rw [hq] at h0; push_cast at h0 ⊢; simp; linarith,
            by rw [hq] at h0; push_cast at h0 ⊢; simp; linarith⟩
      · refine ⟨[t₀, t₀ + QuotientAddGroup.mk (WithLp.toLp 2 ![(1 : ℝ) / 4, 1 / 4, 1 / 4])], by simp, ?_⟩
        rintro t ⟨hts, htgm⟩
        rcases cubic_cS_le_one (Or.inr (Or.inl hLI)) hs ht₀s hts with ⟨v, hv, rfl⟩
        rcases (fixSubspace_cubicS_finrank hs).1 v |>.mp hv with ⟨h01, h12⟩
        have hv_eq : v = WithLp.toLp 2 ![v 0, v 0, v 0] := by
          ext i; fin_cases i; rfl; exact h01.symm; exact (h01.trans h12).symm
        rw [hv_eq] at htgm ⊢
        have hgm_mem := (torusAct_add_mk_eq_self_iff Γ ⟨cubicG1m10, hgm⟩ ht₀gm _).mp htgm
        rw [hLI] at hgm_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hgm_mem with ⟨k, _, _, ⟨h0, _, _⟩ | ⟨h0, _, _⟩⟩
        · change cubicG1m10 (WithLp.toLp 2 ![v 0, v 0, v 0]) 0 - v 0 = (k : ℝ) at h0
          rw [(cubicG1m10_apply _).1] at h0; change -v 0 - v 0 = (k : ℝ) at h0
          rcases int_even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
          · left; rw [add_eq_left, QuotientAddGroup.eq_zero_iff, hLI]
            exact ⟨-q, -q, -q, Or.inl ⟨by rw [hq] at h0; push_cast at h0 ⊢; change v 0 = -(q : ℝ); linarith,
              by rw [hq] at h0; push_cast at h0 ⊢; change v 0 = -(q : ℝ); linarith,
              by rw [hq] at h0; push_cast at h0 ⊢; change v 0 = -(q : ℝ); linarith⟩⟩
          · left; rw [add_eq_left, QuotientAddGroup.eq_zero_iff, hLI]
            exact ⟨-q - 1, -q - 1, -q - 1, Or.inr ⟨by rw [hq] at h0; push_cast at h0 ⊢; simp; linarith,
              by rw [hq] at h0; push_cast at h0 ⊢; simp; linarith,
              by rw [hq] at h0; push_cast at h0 ⊢; simp; linarith⟩⟩
        · change cubicG1m10 (WithLp.toLp 2 ![v 0, v 0, v 0]) 0 - v 0 = (k : ℝ) + 1 / 2 at h0
          rw [(cubicG1m10_apply _).1] at h0; change -v 0 - v 0 = (k : ℝ) + 1 / 2 at h0
          rcases int_even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
          · right; rw [add_right_inj, QuotientAddGroup.eq, hLI]
            exact ⟨q, q, q, Or.inr ⟨by rw [hq] at h0; push_cast at h0 ⊢; simp; linarith,
              by rw [hq] at h0; push_cast at h0 ⊢; simp; linarith,
              by rw [hq] at h0; push_cast at h0 ⊢; simp; linarith⟩⟩
          · right; rw [add_right_inj, QuotientAddGroup.eq, hLI]
            exact ⟨q + 1, q + 1, q + 1, Or.inl ⟨by rw [hq] at h0; push_cast at h0 ⊢; simp; linarith,
              by rw [hq] at h0; push_cast at h0 ⊢; simp; linarith,
              by rw [hq] at h0; push_cast at h0 ⊢; simp; linarith⟩⟩
      · refine ⟨[t₀, t₀ + QuotientAddGroup.mk (WithLp.toLp 2 ![(1 : ℝ) / 2, 1 / 2, 1 / 2])], by simp, ?_⟩
        rintro t ⟨hts, htgm⟩
        rcases cubic_cS_le_one (Or.inr (Or.inr hLF)) hs ht₀s hts with ⟨v, hv, rfl⟩
        rcases (fixSubspace_cubicS_finrank hs).1 v |>.mp hv with ⟨h01, h12⟩
        have hv_eq : v = WithLp.toLp 2 ![v 0, v 0, v 0] := by
          ext i; fin_cases i; rfl; exact h01.symm; exact (h01.trans h12).symm
        rw [hv_eq] at htgm ⊢
        have hgm_mem := (torusAct_add_mk_eq_self_iff Γ ⟨cubicG1m10, hgm⟩ ht₀gm _).mp htgm
        rw [hLF] at hgm_mem
        rcases hgm_mem with ⟨a, b, c, h0, h1, h2, ⟨t', ht'⟩⟩
        change cubicG1m10 (WithLp.toLp 2 ![v 0, v 0, v 0]) 0 - v 0 = (a : ℝ) / 2 at h0
        change cubicG1m10 (WithLp.toLp 2 ![v 0, v 0, v 0]) 1 - v 0 = (b : ℝ) / 2 at h1
        change cubicG1m10 (WithLp.toLp 2 ![v 0, v 0, v 0]) 2 - v 0 = (c : ℝ) / 2 at h2
        rw [(cubicG1m10_apply _).1] at h0; rw [(cubicG1m10_apply _).2.1] at h1; rw [(cubicG1m10_apply _).2.2] at h2
        change -v 0 - v 0 = (a : ℝ) / 2 at h0
        change -v 0 - v 0 = (b : ℝ) / 2 at h1
        change -v 0 - v 0 = (c : ℝ) / 2 at h2
        have hab : a = b := by exact_mod_cast (by linarith : (a : ℝ) = b)
        have hbc : b = c := by exact_mod_cast (by linarith : (b : ℝ) = c)
        rcases (⟨t' - a, by omega⟩ : ∃ k : ℤ, a = 2 * k) with ⟨k, hk⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases int_even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
        · left; rw [add_eq_left, QuotientAddGroup.eq_zero_iff, hLF]
          exact ⟨-2 * q, -2 * q, -2 * q, by rw [hk, hq] at h0; push_cast at h0 ⊢; simp; linarith,
            by rw [hk, hq] at h0; push_cast at h0 ⊢; simp; linarith,
            by rw [hk, hq] at h0; push_cast at h0 ⊢; simp; linarith, ⟨-3 * q, by ring⟩⟩
        · right; rw [add_right_inj, QuotientAddGroup.eq, hLF]
          exact ⟨2 * q + 2, 2 * q + 2, 2 * q + 2, by rw [hk, hq] at h0; push_cast at h0 ⊢; simp; linarith,
            by rw [hk, hq] at h0; push_cast at h0 ⊢; simp; linarith,
            by rw [hk, hq] at h0; push_cast at h0 ⊢; simp; linarith, ⟨3 * q + 3, by ring⟩⟩
    rcases hpts with ⟨P, hPlen, hPcov⟩
    have ⟨hfin, hcard⟩ := finite_and_card_le_of_subset_list S P hPcov
    exact ⟨hfin, hcard.trans hPlen⟩
  · have hemp : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hemp]; exact ⟨Set.finite_empty, by simp⟩

/-- **Free Mirror Action when `Fix_T(V_4) = ∅` (paper line 353):**
if `-I ∈ G` and `Fix_T(V_4) = ∅`, then the mirror `m_x = r_x * (-I)` acts freely on `T`. -/
theorem cubic_mx_free_of_V4_empty {Γ : Subgroup (EucIsom 3)}
    (hrx : cubicRx ∈ pointGroup Γ) (hry : cubicRy ∈ pointGroup Γ)
    (hs : cubicS ∈ pointGroup Γ) (hneg : negOrth 3 ∈ pointGroup Γ)
    (hV4_empty : ∀ t : Torus Γ, ¬ (torusAct Γ ⟨cubicRx, hrx⟩ t = t ∧ torusAct Γ ⟨cubicRy, hry⟩ t = t)) :
    let hmx : cubicMx ∈ pointGroup Γ := (pointGroup Γ).mul_mem hrx hneg
    ∀ t : Torus Γ, torusAct Γ ⟨cubicMx, hmx⟩ t ≠ t := by
  intro hmx t hfix
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective t
  let γx0 : EucIsom 3 := (⟨cubicMx, hmx⟩ : pointGroup Γ).2.choose
  have hγx0Γ : γx0 ∈ Γ := (⟨cubicMx, hmx⟩ : pointGroup Γ).2.choose_spec.1
  have hγx0_lin : linearPart γx0 = cubicMx := (⟨cubicMx, hmx⟩ : pointGroup Γ).2.choose_spec.2
  have hdiff : -(γx0 x₀) + x₀ ∈ transLattice Γ := QuotientAddGroup.eq.mp hfix
  let γx : EucIsom 3 := transIsom (-(γx0 x₀) + x₀) * γx0
  have hγxΓ : γx ∈ Γ := Γ.mul_mem hdiff hγx0Γ
  have hγx_lin : linearPart γx = cubicMx := by
    rw [map_mul, linearPart_transIsom, one_mul, hγx0_lin]
  have hγx_fix : γx x₀ = x₀ := by
    change γx0 x₀ + (-(γx0 x₀) + x₀) = x₀; abel
  let γs : EucIsom 3 := (⟨cubicS, hs⟩ : pointGroup Γ).2.choose
  have hγsΓ : γs ∈ Γ := (⟨cubicS, hs⟩ : pointGroup Γ).2.choose_spec.1
  have hγs_lin : linearPart γs = cubicS := (⟨cubicS, hs⟩ : pointGroup Γ).2.choose_spec.2
  let γy : EucIsom 3 := γs⁻¹ * γx * γs
  let γz : EucIsom 3 := γs * γx * γs⁻¹
  have hγyΓ : γy ∈ Γ := Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγsΓ) hγxΓ) hγsΓ
  have hγzΓ : γz ∈ Γ := Γ.mul_mem (Γ.mul_mem hγsΓ hγxΓ) (Γ.inv_mem hγsΓ)
  have hγy_lin : linearPart γy = cubicMy := by
    rw [map_mul, map_mul, map_inv, hγs_lin, hγx_lin]; exact cubicS_conj_cubicMx
  have hγz_lin : linearPart γz = cubicMz := by
    rw [map_mul, map_mul, map_inv, hγs_lin, hγx_lin]; exact cubicS_conj_cubicMx'
  let py : Euc 3 := γs⁻¹ x₀
  let pz : Euc 3 := γs x₀
  have hγy_fix : γy py = py := by
    change γs⁻¹ (γx (γs (γs⁻¹ x₀))) = γs⁻¹ x₀
    have h1 : γs (γs⁻¹ x₀) = x₀ := γs.apply_symm_apply x₀
    rw [h1, hγx_fix]
  have hγz_fix : γz pz = pz := by
    change γs (γx (γs⁻¹ (γs x₀))) = γs x₀
    have h1 : γs⁻¹ (γs x₀) = x₀ := γs.symm_apply_apply x₀
    rw [h1, hγx_fix]
  let q : Euc 3 := WithLp.toLp 2 ![x₀ 0, py 1, pz 2]
  have hqx : γx q = q := by
    have h1 := isom_sub_eq_linearPart γx q x₀
    rw [hγx_fix, hγx_lin] at h1
    ext i; fin_cases i
    · have hi := congrArg (fun z : Euc 3 => z 0) h1
      rw [(cubicMx_apply _).1] at hi; change γx q 0 - x₀ 0 = -(x₀ 0 - x₀ 0) at hi; change γx q 0 = x₀ 0; linarith
    · have hi := congrArg (fun z : Euc 3 => z 1) h1
      rw [(cubicMx_apply _).2.1] at hi; change γx q 1 - x₀ 1 = py 1 - x₀ 1 at hi; change γx q 1 = py 1; linarith
    · have hi := congrArg (fun z : Euc 3 => z 2) h1
      rw [(cubicMx_apply _).2.2] at hi; change γx q 2 - x₀ 2 = pz 2 - x₀ 2 at hi; change γx q 2 = pz 2; linarith
  have hqy : γy q = q := by
    have h1 := isom_sub_eq_linearPart γy q py
    rw [hγy_fix, hγy_lin] at h1
    ext i; fin_cases i
    · have hi := congrArg (fun z : Euc 3 => z 0) h1
      rw [(cubicMy_apply _).1] at hi; change γy q 0 - py 0 = x₀ 0 - py 0 at hi; change γy q 0 = x₀ 0; linarith
    · have hi := congrArg (fun z : Euc 3 => z 1) h1
      rw [(cubicMy_apply _).2.1] at hi; change γy q 1 - py 1 = -(py 1 - py 1) at hi; change γy q 1 = py 1; linarith
    · have hi := congrArg (fun z : Euc 3 => z 2) h1
      rw [(cubicMy_apply _).2.2] at hi; change γy q 2 - py 2 = pz 2 - py 2 at hi; change γy q 2 = pz 2; linarith
  have hqz : γz q = q := by
    have h1 := isom_sub_eq_linearPart γz q pz
    rw [hγz_fix, hγz_lin] at h1
    ext i; fin_cases i
    · have hi := congrArg (fun z : Euc 3 => z 0) h1
      rw [(cubicMz_apply _).1] at hi; change γz q 0 - pz 0 = x₀ 0 - pz 0 at hi; change γz q 0 = x₀ 0; linarith
    · have hi := congrArg (fun z : Euc 3 => z 1) h1
      rw [(cubicMz_apply _).2.1] at hi; change γz q 1 - pz 1 = py 1 - pz 1 at hi; change γz q 1 = py 1; linarith
    · have hi := congrArg (fun z : Euc 3 => z 2) h1
      rw [(cubicMz_apply _).2.2] at hi; change γz q 2 - pz 2 = -(pz 2 - pz 2) at hi; change γz q 2 = pz 2; linarith
  have hact_of_fix : ∀ (g : pointGroup Γ) (γ : EucIsom 3), γ ∈ Γ → linearPart γ = g.1 → γ q = q →
      torusAct Γ g (QuotientAddGroup.mk q) = QuotientAddGroup.mk q := by
    intro g γ hγΓ hγlin hγq
    show QuotientAddGroup.mk (g.2.choose q) = QuotientAddGroup.mk q
    rw [QuotientAddGroup.eq]
    have hsub := sub_apply_mem_transLattice_of_linearPart_eq
      (γ₁ := ⟨γ, hγΓ⟩) (γ₂ := ⟨g.2.choose, g.2.choose_spec.1⟩) (hγlin.trans g.2.choose_spec.2.symm) q
    rw [hγq] at hsub
    simpa [sub_eq_neg_add] using hsub
  have hq_rx : torusAct Γ ⟨cubicRx, hrx⟩ (QuotientAddGroup.mk q) = QuotientAddGroup.mk q :=
    hact_of_fix ⟨cubicRx, hrx⟩ (γy * γz) (Γ.mul_mem hγyΓ hγzΓ)
      (by rw [map_mul, hγy_lin, hγz_lin]; exact cubicMy_mul_cubicMz)
      (by change γy (γz q) = q; rw [hqz, hqy])
  have hq_ry : torusAct Γ ⟨cubicRy, hry⟩ (QuotientAddGroup.mk q) = QuotientAddGroup.mk q :=
    hact_of_fix ⟨cubicRy, hry⟩ (γx * γz) (Γ.mul_mem hγxΓ hγzΓ)
      (by rw [map_mul, hγx_lin, hγz_lin]; exact cubicMx_mul_cubicMz)
      (by change γx (γz q) = q; rw [hqz, hqx])
  exact hV4_empty (QuotientAddGroup.mk q) ⟨hq_rx, hq_ry⟩

end LebedevaOrbifolds.Proofs
