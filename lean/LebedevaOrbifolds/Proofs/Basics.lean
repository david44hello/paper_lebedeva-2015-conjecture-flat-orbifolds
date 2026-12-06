module

/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
public import LebedevaOrbifolds.Defs.Basic
public import LebedevaOrbifolds.Defs.ExternalHyps
public import LebedevaOrbifolds.Defs.Midpoint
public import LebedevaOrbifolds.Defs.Constructions
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.CompleteLattice.Basic

@[expose] public section

/-!
# Foundational Euclidean Isometry Lemmas and Section 1 / 1D Proofs

Proves reusable Euclidean isometry foundations (Cartan fixed-point barycenter,
affine fixed-flat structure, finite point stabilizers, torsion-free invariants)
along with `C01` (`basic_M_eq_N_add_Mpos`), `C02` (`basic_equality_rigidity`),
`C03` (`example_zn_MW`), `C06` (`distinct_lifts_disjoint`), and
`C24` (`thm_1_4_dim1_exact`).
-/

namespace LebedevaOrbifolds.Proofs

open LebedevaOrbifolds

/-! ### 0. Small Helpers -/

lemma norm_euc1 (v : Euc 1) : ‖v‖ = |v 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

@[simp]
lemma transIsom_vec1_zero : transIsom (WithLp.toLp 2 ![(0 : ℝ)]) = 1 := by
  rw [← transIsom_zero]
  congr 1
  ext i; fin_cases i; rfl

lemma isOfFinOrder_pow_eq_one {G : Type*} [Monoid G] {g : G} (h : IsOfFinOrder g) :
    ∃ k : ℕ, 0 < k ∧ g ^ k = 1 :=
  isOfFinOrder_iff_pow_eq_one.mp h

lemma isOfFinOrder_of_mem_finite {G : Type*} [Group G] {H : Subgroup G}
    (hH : (H : Set G).Finite) {g : G} (hg : g ∈ H) : IsOfFinOrder g := by
  have : Finite H := hH
  rcases isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨g, hg⟩ : H)) with ⟨k, hk, hpow⟩
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, by simpa using congrArg Subtype.val hpow⟩

/-! ### 1. Cartan Fixed-Point Barycenter, Fixed Flats, and Point Stabilizers -/

/-- **Cartan fixed-point theorem in `E^n`:** every finite subgroup `F ≤ Γ`
fixes the barycenter `|F|⁻¹ ∑_{g ∈ F} g(0)`. -/
theorem cartan_fixed_point {n : ℕ} {Γ : Subgroup (EucIsom n)} (F : Subgroup Γ)
    (hfin : (F : Set Γ).Finite) :
    (fixSet F).Nonempty := by
  classical
  let : Fintype F := hfin.fintype
  have hpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨1⟩
  have hne : (Fintype.card F : ℝ) ≠ 0 := ne_of_gt hpos
  let b : Euc n := ((Fintype.card F : ℝ)⁻¹) • ∑ g : F, g.1.1 0
  refine ⟨b, fun h hh => ?_⟩
  rw [isom_apply_eq]
  let hF : F := ⟨h, hh⟩
  have hsum : linearPart h.1 (∑ g : F, g.1.1 0) + (Fintype.card F : ℝ) • h.1 0 =
      ∑ g : F, g.1.1 0 := by
    rw [map_sum]
    have hcard : (Fintype.card F : ℝ) • h.1 0 = ∑ _g : F, h.1 0 := by
      rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    rw [hcard, ← Finset.sum_add_distrib]
    have hterm : ∀ g : F, linearPart h.1 (g.1.1 0) + h.1 0 = (hF * g).1.1 0 := fun g => by
      change linearPart h.1 (g.1.1 0) + h.1 0 = h.1 (g.1.1 0)
      exact (isom_apply_eq h.1 (g.1.1 0)).symm
    simp_rw [hterm]
    exact Equiv.sum_comp (Equiv.mulLeft hF) (fun g : F => g.1.1 0)
  calc linearPart h.1 b + h.1 0
      = (Fintype.card F : ℝ)⁻¹ • linearPart h.1 (∑ g : F, g.1.1 0) +
          (Fintype.card F : ℝ)⁻¹ • ((Fintype.card F : ℝ) • h.1 0) := by
        simp only [b, map_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = (Fintype.card F : ℝ)⁻¹ •
          (linearPart h.1 (∑ g : F, g.1.1 0) + (Fintype.card F : ℝ) • h.1 0) := by
        rw [← smul_add]
    _ = (Fintype.card F : ℝ)⁻¹ • ∑ g : F, g.1.1 0 := by rw [hsum]
    _ = b := rfl

/-- Fixed-point set is an affine translate of `fixDir F`. -/
theorem mem_fixSet_iff_sub_mem_fixDir {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (F : Subgroup Γ) {p x : Euc n} (hp : p ∈ fixSet F) :
    x ∈ fixSet F ↔ x - p ∈ fixDir F := by
  constructor
  · intro hx g hg
    show linearPart g.1 (x - p) = x - p
    rw [map_sub]
    have hgx : linearPart g.1 x + g.1 0 = x := by rw [← isom_apply_eq]; exact hx g hg
    have hgp : linearPart g.1 p + g.1 0 = p := by rw [← isom_apply_eq]; exact hp g hg
    calc linearPart g.1 x - linearPart g.1 p
        = (linearPart g.1 x + g.1 0) - (linearPart g.1 p + g.1 0) := by abel
      _ = x - p := by rw [hgx, hgp]
  · intro hx g hg
    have hgp : linearPart g.1 p + g.1 0 = p := by rw [← isom_apply_eq]; exact hp g hg
    have hsub : linearPart g.1 (x - p) = x - p := hx g hg
    rw [isom_apply_eq]
    calc linearPart g.1 x + g.1 0
        = linearPart g.1 (x - p) + (linearPart g.1 p + g.1 0) := by
          rw [map_sub]; abel
      _ = (x - p) + p := by rw [hsub, hgp]
      _ = x := sub_add_cancel x p

/-- Point stabilizer subgroup `Stab_Γ(x) ≤ Γ`. -/
def pointStab {n : ℕ} (Γ : Subgroup (EucIsom n)) (x : Euc n) : Subgroup Γ where
  carrier := {γ : Γ | γ.1 x = x}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    show a.1 (b.1 x) = x
    rw [hb, ha]
  inv_mem' {a} ha := by
    show a.1⁻¹ x = x
    calc a.1⁻¹ x = a.1⁻¹ (a.1 x) := by rw [ha]
      _ = x := a.1.symm_apply_apply x

/-- Every point stabilizer of a discrete isometry group is finite. -/
theorem pointStab_finite {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hdisc : IsDiscreteIsomGroup Γ) (x : Euc n) :
    (pointStab Γ x : Set Γ).Finite := by
  refine (hdisc (2 * ‖x‖)).subset ?_
  intro γ hγ
  show ‖γ.1 0‖ ≤ 2 * ‖x‖
  have hgx : γ.1 x = x := hγ
  have h1 : dist (γ.1 0) x = dist (0 : Euc n) x := by
    conv_lhs => rw [← hgx]
    exact γ.1.dist_eq 0 x
  have htri : dist (γ.1 0) 0 ≤ dist (γ.1 0) x + dist x 0 := dist_triangle _ _ _
  rw [h1, dist_comm x 0, dist_zero_right, dist_zero_left] at htri
  linarith

/-- Every maximal finite subgroup `F ≤ Γ` equals `Stab_Γ(x)` for any `x ∈ Fix(F)`. -/
theorem eq_pointStab_of_isMaximalFinite {n : ℕ} {Γ : Subgroup (EucIsom n)}
    (hdisc : IsDiscreteIsomGroup Γ) {F : Subgroup Γ} (hF : IsMaximalFinite Γ F)
    {x : Euc n} (hx : x ∈ fixSet F) :
    F = pointStab Γ x := by
  have hle : F ≤ pointStab Γ x := fun g hg => hx g hg
  exact (hF.2 (pointStab Γ x) (pointStab_finite hdisc x) hle).symm

/-- **C06 (`distinct_lifts_disjoint`):** distinct fixed flats of maximal finite subgroups are disjoint. -/
theorem distinct_lifts_disjoint_proved {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hdisc : IsDiscreteIsomGroup Γ)
    {c₁ c₂ : MaxFiniteClasses Γ} {B₁ B₂ : Set (Euc n)}
    (hB₁ : B₁ ∈ orbitFlats Γ c₁) (hB₂ : B₂ ∈ orbitFlats Γ c₂)
    (hne : B₁ ≠ B₂) :
    Disjoint B₁ B₂ := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases hB₁ with ⟨F₁, hF₁, _, rfl⟩
  rcases hB₂ with ⟨F₂, hF₂, _, rfl⟩
  have e₁ : F₁ = pointStab Γ x := eq_pointStab_of_isMaximalFinite hdisc hF₁ hx₁
  have e₂ : F₂ = pointStab Γ x := eq_pointStab_of_isMaximalFinite hdisc hF₂ hx₂
  have hF : F₁ = F₂ := e₁.trans e₂.symm
  exact hne (by rw [hF])

/-! ### 2. Basic Invariant Identities (`C01`, `C02`, Torsion-Free Helper) -/

/-- **C01 (`basic_M_eq_N_add_Mpos`):** `M(Γ) = N(Γ) + M_+(Γ)` and `M(Γ) ≤ W(Γ)`. -/
theorem basic_M_eq_N_add_Mpos_proved {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hfin : Finite (MaxFiniteClasses Γ)) :
    M Γ = N Γ + Mpos Γ ∧ M Γ ≤ W Γ := by
  classical
  let : Fintype (MaxFiniteClasses Γ) := Fintype.ofFinite _
  constructor
  · unfold M N Mpos
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let e : MaxFiniteClasses Γ ≃
        {c : MaxFiniteClasses Γ // classDim c = 0} ⊕
        {c : MaxFiniteClasses Γ // 0 < classDim c} :=
      { toFun := fun c =>
          if h : classDim c = 0 then Sum.inl ⟨c, h⟩
          else Sum.inr ⟨c, Nat.pos_of_ne_zero h⟩
        invFun := fun s => Sum.elim Subtype.val Subtype.val s
        left_inv := fun c => by by_cases h : classDim c = 0 <;> simp [h]
        right_inv := fun s => by
          rcases s with ⟨c, hc⟩ | ⟨c, hc⟩
          · simp [hc]
          · simp [Nat.ne_of_gt hc] }
    rw [Fintype.card_congr e, Fintype.card_sum]
  · unfold M W
    rw [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]
    calc Fintype.card (MaxFiniteClasses Γ)
        = ∑ _c : MaxFiniteClasses Γ, (1 : ℕ) := by simp
      _ ≤ ∑ c : MaxFiniteClasses Γ, (2 : ℕ) ^ classDim c := by
        apply Finset.sum_le_sum
        intro c _
        exact Nat.one_le_two_pow

/-- **C02 (`basic_equality_rigidity`):** `M(Γ) = 2^n` and `W(Γ) ≤ 2^n` force all `d_F = 0`. -/
theorem basic_equality_rigidity_proved {n : ℕ} (Γ : Subgroup (EucIsom n))
    (hfin : Finite (MaxFiniteClasses Γ))
    (hM : M Γ = 2 ^ n) (hW : W Γ ≤ 2 ^ n) :
    (∀ c : MaxFiniteClasses Γ, classDim c = 0) ∧
    (IsCocompactCryst Γ → LebedevaBoxRigidityProp n Γ →
      ∀ g ∈ pointGroup Γ, g * g = 1) := by
  classical
  let : Fintype (MaxFiniteClasses Γ) := Fintype.ofFinite _
  have hall0 : ∀ c : MaxFiniteClasses Γ, classDim c = 0 := by
    intro c₀
    by_contra hne
    have hpos : 1 ≤ classDim c₀ := Nat.pos_of_ne_zero hne
    have h2 : 2 ≤ (2 : ℕ) ^ classDim c₀ := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ classDim c₀ := Nat.pow_le_pow_right (by decide) hpos
    have hsum : Fintype.card (MaxFiniteClasses Γ) + 1 ≤
        ∑ c : MaxFiniteClasses Γ, (2 : ℕ) ^ classDim c := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
      have herase : (Finset.univ.erase c₀).card ≤
          ∑ c ∈ Finset.univ.erase c₀, (2 : ℕ) ^ classDim c := by
        calc (Finset.univ.erase c₀).card
            = ∑ _c ∈ Finset.univ.erase c₀, (1 : ℕ) := by simp
          _ ≤ ∑ c ∈ Finset.univ.erase c₀, (2 : ℕ) ^ classDim c :=
            Finset.sum_le_sum fun _ _ => Nat.one_le_two_pow
      have hcard : (Finset.univ.erase c₀).card + 1 = Fintype.card (MaxFiniteClasses Γ) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ]
        have : 1 ≤ Fintype.card (MaxFiniteClasses Γ) := Fintype.card_pos_iff.mpr ⟨c₀⟩
        omega
      omega
    have hMeq : M Γ = Fintype.card (MaxFiniteClasses Γ) := by
      unfold M; exact Nat.card_eq_fintype_card
    have hWeq : W Γ = ∑ c : MaxFiniteClasses Γ, (2 : ℕ) ^ classDim c := by
      unfold W; exact finsum_eq_sum_of_fintype _
    omega
  refine ⟨hall0, fun hΓ hLeb => ?_⟩
  have hN : N Γ = 2 ^ n := by
    have h1 := (basic_M_eq_N_add_Mpos_proved Γ hfin).1
    have hMpos : Mpos Γ = 0 := by
      unfold Mpos
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨c, hc⟩ => by have := hall0 c; omega⟩
    omega
  exact hLeb hΓ hN

/-- Any torsion-free subgroup `Γ ≤ Isom(E^n)` has unique maximal finite class `[⊥]`
with `M(Γ) = 1` and `W(Γ) = 2^n`. -/
theorem torsionFree_MW {n : ℕ} (Γ : Subgroup (EucIsom n)) (htf : IsTorsionFree Γ) :
    Finite (MaxFiniteClasses Γ) ∧ M Γ = 1 ∧ W Γ = 2 ^ n := by
  have hbot : IsMaximalFinite Γ ⊥ := by
    refine ⟨Set.finite_singleton 1, fun H hH _ => ?_⟩
    apply le_antisymm _ bot_le
    intro g hg
    exact htf g (isOfFinOrder_of_mem_finite hH hg)
  have huniq : ∀ F : Subgroup Γ, IsMaximalFinite Γ F → F = ⊥ := fun F hF => by
    apply le_antisymm _ bot_le
    intro g hg
    exact htf g (isOfFinOrder_of_mem_finite hF.1 hg)
  let c0 : MaxFiniteClasses Γ := Quotient.mk (conjSetoid Γ) ⟨⊥, hbot⟩
  have hsub : ∀ c : MaxFiniteClasses Γ, c = c0 := by
    intro c
    induction c using Quotient.inductionOn' with
    | h F =>
      have hFbot : F.1 = ⊥ := huniq F.1 F.2
      apply Quotient.sound
      show IsConjSubgroup F.1 ⊥
      rw [hFbot]
      exact isConjSubgroup_refl ⊥
  let : Unique (MaxFiniteClasses Γ) := ⟨⟨c0⟩, hsub⟩
  have hdim0 : classDim c0 = n := by
    change fixDim (⊥ : Subgroup Γ) = n
    have htop : fixDir (⊥ : Subgroup Γ) = ⊤ := by
      ext v
      simp only [Submodule.mem_top, iff_true]
      intro g hg
      have h1 : g = 1 := hg
      rw [h1]
      simp
    unfold fixDim
    rw [htop, finrank_top]
    simp [Euc]
  refine ⟨inferInstance, ?_, ?_⟩
  · unfold M
    rw [Nat.card_eq_fintype_card, Fintype.card_unique]
  · unfold W
    rw [finsum_eq_sum_of_fintype, Fintype.sum_unique]
    exact congrArg (fun d => (2 : ℕ) ^ d) hdim0

/-! ### 3. Pure Translation Lattice `ℤ^n` (`C03`) -/

/-- Elements of `znGroup n` are precisely translations by integer vectors `znLattice n`. -/
theorem mem_znGroup_iff {n : ℕ} (f : EucIsom n) :
    f ∈ znGroup n ↔ ∃ v ∈ znLattice n, f = transIsom v := by
  let S : Subgroup (EucIsom n) :=
    { carrier := transIsom '' znLattice n
      one_mem' := ⟨0, fun _ => ⟨0, by simp⟩, transIsom_zero⟩
      mul_mem' := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
        refine ⟨u + v, fun i => ?_, transIsom_add u v⟩
        rcases hu i with ⟨a, ha⟩
        rcases hv i with ⟨b, hb⟩
        exact ⟨a + b, by simp [ha, hb]⟩
      inv_mem' := by
        rintro _ ⟨v, hv, rfl⟩
        refine ⟨-v, fun i => ?_, transIsom_neg v⟩
        rcases hv i with ⟨a, ha⟩
        exact ⟨-a, by simp [ha]⟩ }
  have hEq : znGroup n = S := by
    apply le_antisymm
    · rw [znGroup, Subgroup.closure_le]
      exact fun _ h => h
    · exact fun _ h => Subgroup.subset_closure h
  rw [hEq]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩

/-- `transIsom` is injective. -/
theorem transIsom_injective {n : ℕ} : Function.Injective (@transIsom n) := by
  intro u v h
  have := congrArg (fun f : EucIsom n => f 0) h
  simpa [transIsom] using this

theorem transIsom_pow {n : ℕ} (v : Euc n) (k : ℕ) :
    (transIsom v) ^ k = transIsom ((k : ℝ) • v) := by
  induction k with
  | zero => simp [transIsom_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← transIsom_add]
    congr 1
    push_cast
    rw [add_smul, one_smul]

/-- **C03 (`example_zn_MW`):** `ℤ^n` is cocompact crystallographic with `M = 1` and `W = 2^n`. -/
theorem example_zn_MW_proved (n : ℕ) :
    IsCocompactCryst (znGroup n) ∧
    Finite (MaxFiniteClasses (znGroup n)) ∧
    M (znGroup n) = 1 ∧
    W (znGroup n) = 2 ^ n := by
  have hdisc : IsDiscreteIsomGroup (znGroup n) := by
    intro R
    let N : ℕ := Nat.ceil (max R 0)
    let box : Set (Fin n → ℤ) := Set.univ.pi (fun _ : Fin n => Set.Icc (-(N : ℤ)) (N : ℤ))
    have hboxFin : box.Finite := Set.Finite.pi fun _ => Set.finite_Icc (-(N : ℤ)) (N : ℤ)
    let φ : (Fin n → ℤ) → EucIsom n := fun k => transIsom (WithLp.toLp 2 (fun i => (k i : ℝ)))
    have hsub : {γ : znGroup n | ‖γ.1 0‖ ≤ R} ⊆ Subtype.val ⁻¹' (φ '' box) := by
      intro γ hγ
      rcases (mem_znGroup_iff γ.1).mp γ.2 with ⟨v, hv, hvEq⟩
      choose k hk using hv
      refine ⟨k, fun i _ => ?_, ?_⟩
      · have hle : |v i| ≤ ‖v‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
        have hv0 : γ.1 0 = v := by rw [hvEq]; simp [transIsom]
        have hnorm : ‖v‖ ≤ R := by simpa [hv0] using hγ
        have hRN : R ≤ (N : ℝ) := le_trans (le_max_left R 0) (Nat.le_ceil _)
        have habs : |(k i : ℝ)| ≤ (N : ℝ) := by rw [← hk i]; linarith
        rw [abs_le] at habs
        exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
      · rw [hvEq]
        exact congrArg transIsom (by ext i; exact (hk i).symm)
    exact (hboxFin.image φ |>.preimage Subtype.val_injective.injOn).subset hsub
  have hspan : Submodule.span ℝ (transLattice (znGroup n) : Set (Euc n)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let evec : Fin n → Euc n := fun i => WithLp.toLp 2 (Pi.single i (1 : ℝ))
    have hbasis : ∀ i : Fin n, evec i ∈ transLattice (znGroup n) := by
      intro i
      show transIsom (evec i) ∈ znGroup n
      rw [mem_znGroup_iff]
      refine ⟨evec i, fun j => ?_, rfl⟩
      by_cases hji : j = i
      · subst hji; exact ⟨1, by simp [evec]⟩
      · exact ⟨0, by simp [evec, Pi.single_eq_of_ne hji]⟩
    have hv : v = ∑ i : Fin n, v i • evec i := by
      ext j
      simp [evec, Pi.single_apply]
    rw [hv]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hbasis i))
  have hpt : (pointGroup (znGroup n) : Set (Orth n)).Finite := by
    refine (Set.finite_singleton (1 : Orth n)).subset ?_
    rintro g ⟨f, hf, rfl⟩
    rcases (mem_znGroup_iff f).mp hf with ⟨v, _, rfl⟩
    simp
  have htf : IsTorsionFree (znGroup n) := by
    intro γ hord
    rcases (mem_znGroup_iff γ.1).mp γ.2 with ⟨v, _, hvEq⟩
    rcases isOfFinOrder_pow_eq_one hord with ⟨k, hk, hpow⟩
    have h1 : γ.1 ^ k = 1 := by rw [← Subgroup.coe_pow, hpow]; rfl
    rw [hvEq, transIsom_pow, ← transIsom_zero] at h1
    have hkv : (k : ℝ) • v = 0 := transIsom_injective h1
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
    have hv0 : v = 0 := (smul_eq_zero.mp hkv).resolve_left hk0
    apply Subtype.ext
    rw [hvEq, hv0, transIsom_zero]
    rfl
  have hMW := torsionFree_MW (znGroup n) htf
  exact ⟨⟨hdisc, hspan, hpt⟩, hMW⟩

/-! ### 4. Complete 1D Crystallographic Classification (`C24`: Table 2 `n = 1` row) -/

/-- Every orthogonal transformation of `E^1` is either `1` or `-I_1`. -/
theorem orth1_eq_one_or_neg (g : Orth 1) : g = 1 ∨ g = negOrth 1 := by
  let e0 : Euc 1 := WithLp.toLp 2 ![1]
  have hn : |g e0 0| = 1 := by
    rw [← norm_euc1, g.norm_map, norm_euc1]
    simp [e0]
  have hval : g e0 0 = 1 ∨ g e0 0 = -1 := abs_eq (by norm_num) |>.mp hn
  rcases hval with h1 | hm1
  · left
    apply LinearIsometryEquiv.ext
    intro v
    ext i
    fin_cases i
    have hv : v = v 0 • e0 := by ext j; fin_cases j; simp [e0]
    conv_lhs => rw [hv, map_smul]
    simp [h1]
  · right
    apply LinearIsometryEquiv.ext
    intro v
    ext i
    fin_cases i
    have hv : v = v 0 • e0 := by ext j; fin_cases j; simp [e0]
    conv_lhs => rw [hv, map_smul]
    simp [negOrth, hm1]

/-- A discrete full-rank additive subgroup of `E^1` is generated by a single positive real `a > 0`. -/
theorem exists_pos_gen_dim1 {Γ : Subgroup (EucIsom 1)} (hΓ : IsCocompactCryst Γ) :
    ∃ a : ℝ, 0 < a ∧ ∀ v : Euc 1, v ∈ transLattice Γ ↔ ∃ k : ℤ, v 0 = (k : ℝ) * a := by
  have hne_pos : ∃ v ∈ transLattice Γ, 0 < v 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∀ v ∈ transLattice Γ, v = 0 := by
      intro v hv
      have hle1 : v 0 ≤ 0 := hall v hv
      have hle2 : (-v) 0 ≤ 0 := hall (-v) ((transLattice Γ).neg_mem hv)
      have h0 : v 0 = 0 := by simp at hle2; linarith
      ext i; fin_cases i; exact h0
    have hbot : Submodule.span ℝ (transLattice Γ : Set (Euc 1)) = ⊥ := by
      rw [Submodule.span_eq_bot]
      exact hzero
    rw [hΓ.2.1] at hbot
    have h1mem : (WithLp.toLp 2 ![1] : Euc 1) ∈ (⊥ : Submodule ℝ (Euc 1)) := by
      rw [← hbot]; trivial
    rw [Submodule.mem_bot] at h1mem
    have h0 : (1 : ℝ) = 0 := by
      have := congrArg (fun w : Euc 1 => w 0) h1mem
      simp at this
    norm_num at h0
  rcases hne_pos with ⟨v₀, hv₀, hv₀pos⟩
  let S : Set ℝ := {x : ℝ | 0 < x ∧ x ≤ v₀ 0 ∧ WithLp.toLp 2 ![x] ∈ transLattice Γ}
  have hSfin : S.Finite := by
    have hdisc := hΓ.1 (v₀ 0)
    let φ : EucIsom 1 → ℝ := fun f => (f 0) 0
    have hsub : S ⊆ (fun γ : Γ => φ γ.1) '' {γ : Γ | ‖γ.1 0‖ ≤ v₀ 0} := by
      intro x hx
      have hmem : transIsom (WithLp.toLp 2 ![x]) ∈ Γ := hx.2.2
      refine ⟨⟨transIsom (WithLp.toLp 2 ![x]), hmem⟩, ?_, ?_⟩
      · show ‖transIsom (WithLp.toLp 2 ![x]) 0‖ ≤ v₀ 0
        rw [norm_euc1]
        have h0 : (transIsom (WithLp.toLp 2 ![x]) 0) 0 = x := by simp [transIsom]
        rw [h0, abs_of_pos hx.1]
        exact hx.2.1
      · simp [φ, transIsom]
    exact (hdisc.image (fun γ : Γ => φ γ.1)).subset hsub
  have hSne : S.Nonempty := ⟨v₀ 0, hv₀pos, le_refl _, by
    convert hv₀ using 1; ext i; fin_cases i; rfl⟩
  let Sfs : Finset ℝ := hSfin.toFinset
  have hSfsne : Sfs.Nonempty := by
    rcases hSne with ⟨x, hx⟩
    exact ⟨x, hSfin.mem_toFinset.mpr hx⟩
  let a : ℝ := Sfs.min' hSfsne
  have haS : a ∈ S := hSfin.mem_toFinset.mp (Finset.min'_mem Sfs hSfsne)
  have ha_pos : 0 < a := haS.1
  have ha_mem : WithLp.toLp 2 ![a] ∈ transLattice Γ := haS.2.2
  have ha_min : ∀ x : ℝ, 0 < x → WithLp.toLp 2 ![x] ∈ transLattice Γ → a ≤ x := by
    intro x hxpos hxmem
    by_cases hle : x ≤ v₀ 0
    · exact Finset.min'_le Sfs x (hSfin.mem_toFinset.mpr ⟨hxpos, hle, hxmem⟩)
    · linarith [haS.2.1]
  refine ⟨a, ha_pos, fun v => ?_⟩
  constructor
  · intro hv
    let k : ℤ := Int.floor (v 0 / a)
    let r : ℝ := v 0 - (k : ℝ) * a
    have hr_nonneg : 0 ≤ r := by
      have hk : (k : ℝ) ≤ v 0 / a := Int.floor_le (v 0 / a)
      have := (mul_le_mul_iff_left₀ ha_pos).mpr hk
      rw [div_mul_cancel₀ _ (ne_of_gt ha_pos)] at this
      dsimp only [r]; linarith
    have hr_lt : r < a := by
      have hk : v 0 / a < (k : ℝ) + 1 := Int.lt_floor_add_one (v 0 / a)
      have := (mul_lt_mul_iff_left₀ ha_pos).mpr hk
      rw [div_mul_cancel₀ _ (ne_of_gt ha_pos)] at this
      dsimp only [r]; linarith
    have hr_mem : WithLp.toLp 2 ![r] ∈ transLattice Γ := by
      have hkmem : k • WithLp.toLp 2 ![a] ∈ transLattice Γ := (transLattice Γ).zsmul_mem ha_mem k
      have hsub := (transLattice Γ).sub_mem hv hkmem
      convert hsub using 1
      ext i; fin_cases i
      simp [r, zsmul_eq_mul]
    have hr0 : r = 0 := by
      by_contra hne
      have hrpos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hne)
      have := ha_min r hrpos hr_mem
      linarith
    exact ⟨k, by dsimp only [r] at hr0; linarith⟩
  · rintro ⟨k, hk⟩
    have hkmem : k • WithLp.toLp 2 ![a] ∈ transLattice Γ := (transLattice Γ).zsmul_mem ha_mem k
    convert hkmem using 1
    ext i; fin_cases i
    simp [hk, zsmul_eq_mul]

/-- Every 1D cocompact crystallographic group satisfies `M ≤ 2`, `W ≤ 2`, and equality rigidity. -/
theorem dim1_cocompact_classification (Γ : Subgroup (EucIsom 1)) (hΓ : IsCocompactCryst Γ) :
    Finite (MaxFiniteClasses Γ) ∧ M Γ ≤ 2 ∧ W Γ ≤ 2 ∧
    (M Γ = 2 → ∀ c : MaxFiniteClasses Γ, classDim c = 0) := by
  by_cases hneg : negOrth 1 ∈ pointGroup Γ
  · rcases exists_pos_gen_dim1 hΓ with ⟨a, ha_pos, ha_lat⟩
    rcases hneg with ⟨γ₀, hγ₀Γ, hγ₀lin⟩
    let c₀ : ℝ := (γ₀ 0) 0
    have hform : ∀ g : Γ,
        (∃ k : ℤ, g.1 = transIsom (WithLp.toLp 2 ![(k : ℝ) * a])) ∨
        (∃ k : ℤ, g.1 = transIsom (WithLp.toLp 2 ![(k : ℝ) * a]) * γ₀) := by
      intro g
      rcases orth1_eq_one_or_neg (linearPart g.1) with h1 | hm1
      · left
        have htr : g.1 = transIsom (g.1 0) := by
          ext x; rw [isom_apply_eq, h1]; simp [transIsom]
        have hv : g.1 0 ∈ transLattice Γ := by
          show transIsom (g.1 0) ∈ Γ; rw [← htr]; exact g.2
        rcases (ha_lat (g.1 0)).mp hv with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [htr]; congr 1; ext i; fin_cases i; exact hk
      · right
        have hlin : linearPart (g.1 * γ₀⁻¹) = 1 := by
          rw [map_mul, map_inv, hm1, hγ₀lin, mul_inv_cancel]
        have htr : g.1 * γ₀⁻¹ = transIsom ((g.1 * γ₀⁻¹) 0) := by
          ext x; rw [isom_apply_eq, hlin]; simp [transIsom]
        have hv : (g.1 * γ₀⁻¹) 0 ∈ transLattice Γ := by
          show transIsom _ ∈ Γ; rw [← htr]; exact Γ.mul_mem g.2 (Γ.inv_mem hγ₀Γ)
        rcases (ha_lat ((g.1 * γ₀⁻¹) 0)).mp hv with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have heq : g.1 = (g.1 * γ₀⁻¹) * γ₀ := by simp [mul_assoc]
        rw [heq, htr]
        congr 2; ext i; fin_cases i; exact hk
    have hγ₀_apply : ∀ x : Euc 1, (γ₀ x) 0 = -x 0 + c₀ := by
      intro x
      have h1 := congrArg (fun v : Euc 1 => v 0) (isom_apply_eq γ₀ x)
      rw [hγ₀lin] at h1
      simpa [negOrth, c₀] using h1
    have hrefl_apply : ∀ (k : ℤ) (x : Euc 1),
        ((transIsom (WithLp.toLp 2 ![(k : ℝ) * a]) * γ₀) x) 0 = -x 0 + c₀ + (k : ℝ) * a := by
      intro k x
      change (γ₀ x) 0 + (k : ℝ) * a = _
      rw [hγ₀_apply x]
    have hrefl_sq : ∀ (k : ℤ), (transIsom (WithLp.toLp 2 ![(k : ℝ) * a]) * γ₀) *
        (transIsom (WithLp.toLp 2 ![(k : ℝ) * a]) * γ₀) = 1 := by
      intro k
      apply IsometryEquiv.ext
      intro x
      ext i; fin_cases i
      change ((transIsom (WithLp.toLp 2 ![(k : ℝ) * a]) * γ₀)
        ((transIsom (WithLp.toLp 2 ![(k : ℝ) * a]) * γ₀) x)) 0 = x 0
      rw [hrefl_apply, hrefl_apply]
      ring
    have hg_mem : ∀ k : ℤ, transIsom (WithLp.toLp 2 ![(k : ℝ) * a]) * γ₀ ∈ Γ := fun k => by
      have ht : transIsom (WithLp.toLp 2 ![(k : ℝ) * a]) ∈ Γ :=
        (ha_lat (WithLp.toLp 2 ![(k : ℝ) * a])).mpr ⟨k, rfl⟩
      exact Γ.mul_mem ht hγ₀Γ
    let rk : ℤ → Γ := fun k => ⟨transIsom (WithLp.toLp 2 ![(k : ℝ) * a]) * γ₀, hg_mem k⟩
    let Fk : ℤ → Subgroup Γ := fun k => Subgroup.closure {rk k}
    have hFk_elems : ∀ k : ℤ, ∀ x : Γ, x ∈ Fk k ↔ x = 1 ∨ x = rk k := by
      intro k x
      let S : Subgroup Γ :=
        { carrier := {1, rk k}
          one_mem' := Or.inl rfl
          mul_mem' := by
            rintro u v (rfl | rfl) (rfl | rfl)
            · exact Or.inl (mul_one 1)
            · exact Or.inr (one_mul _)
            · exact Or.inr (mul_one _)
            · left; apply Subtype.ext; exact hrefl_sq k
          inv_mem' := by
            rintro u (rfl | rfl)
            · exact Or.inl inv_one
            · right; apply inv_eq_of_mul_eq_one_left; apply Subtype.ext; exact hrefl_sq k }
      have hEq : Fk k = S := by
        apply le_antisymm
        · rw [Subgroup.closure_le]
          intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact Or.inr rfl
        · rintro y (rfl | rfl)
          · exact (Fk k).one_mem
          · exact Subgroup.subset_closure (Set.mem_singleton _)
      rw [hEq]; rfl
    have htrans_fin_zero : ∀ {m : ℤ} {x : Γ},
        x.1 = transIsom (WithLp.toLp 2 ![(m : ℝ) * a]) → IsOfFinOrder x → m = 0 := by
      intro m x hm hord
      rcases isOfFinOrder_pow_eq_one hord with ⟨d, hd, hpow⟩
      have h1 : x.1 ^ d = 1 := by rw [← Subgroup.coe_pow, hpow]; rfl
      rw [hm, transIsom_pow, ← transIsom_zero] at h1
      have hv := congrArg (fun w : Euc 1 => w 0) (transIsom_injective h1)
      simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        PiLp.zero_apply] at hv
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
      have hmR : (m : ℝ) = 0 := by
        rcases mul_eq_zero.mp hv with h | h
        · exact absurd h hd0
        · exact (mul_eq_zero.mp h).resolve_right (ne_of_gt ha_pos)
      exact_mod_cast hmR
    have hFk_max : ∀ k : ℤ, IsMaximalFinite Γ (Fk k) := by
      intro k
      have hfin : (Fk k : Set Γ).Finite := by
        refine ((Set.finite_singleton (1 : Γ)).union (Set.finite_singleton (rk k))).subset ?_
        intro x hx; exact (hFk_elems k x).mp hx
      refine ⟨hfin, fun H hH hle => ?_⟩
      apply le_antisymm _ hle
      intro x hx
      rcases hform x with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm0 := htrans_fin_zero hm (isOfFinOrder_of_mem_finite hH hx)
        have hx1 : x = 1 := Subtype.ext (by rw [hm, hm0]; simp)
        rw [hx1]; exact (Fk k).one_mem
      · have hrm : x = rk m := Subtype.ext hm
        have hprod : x * rk k ∈ H := H.mul_mem hx (hle ((hFk_elems k (rk k)).mpr (Or.inr rfl)))
        have htr : (x * rk k).1 = transIsom (WithLp.toLp 2 ![((m - k : ℤ) : ℝ) * a]) := by
          rw [hrm]
          apply IsometryEquiv.ext; intro y; ext i; fin_cases i
          change (rk m).1 ((rk k).1 y) 0 = _
          rw [hrefl_apply, hrefl_apply]
          simp [transIsom]; ring
        have hmk0 := htrans_fin_zero htr (isOfFinOrder_of_mem_finite hH hprod)
        have hmeq : m = k := sub_eq_zero.mp hmk0
        rw [hrm, hmeq]
        exact (hFk_elems k (rk k)).mpr (Or.inr rfl)
    have hconj_shift : ∀ k t : ℤ, IsConjSubgroup (Fk k) (Fk (k + 2 * t)) := by
      intro k t
      let τ : Γ := ⟨transIsom (WithLp.toLp 2 ![(t : ℝ) * a]),
        (ha_lat (WithLp.toLp 2 ![(t : ℝ) * a])).mpr ⟨t, rfl⟩⟩
      refine ⟨τ, fun x => ?_⟩
      rw [hFk_elems, hFk_elems]
      have hconj : τ⁻¹ * rk (k + 2 * t) * τ = rk k := by
        apply Subtype.ext; apply IsometryEquiv.ext; intro y; ext i; fin_cases i
        change (τ.1⁻¹ ((rk (k + 2 * t)).1 (τ.1 y))) 0 = (rk k).1 y 0
        have hinv : τ.1⁻¹ = transIsom (WithLp.toLp 2 ![-(t : ℝ) * a]) := by
          have := (transIsom_neg (WithLp.toLp 2 ![(t : ℝ) * a])).symm
          convert this using 2; ext j; fin_cases j; simp
        rw [hinv]
        change ((rk (k + 2 * t)).1 (τ.1 y)) 0 + -(t : ℝ) * a = (rk k).1 y 0
        rw [hrefl_apply, hrefl_apply]
        change -(y 0 + (t : ℝ) * a) + c₀ + ((k + 2 * t : ℤ) : ℝ) * a + -(t : ℝ) * a =
          -y 0 + c₀ + (k : ℝ) * a
        push_cast; ring
      constructor
      · rintro (rfl | rfl)
        · left; simp
        · right; exact hconj
      · rintro (h1 | hr)
        · left
          have := congrArg (fun z => τ * z * τ⁻¹) h1
          simpa [mul_assoc] using this
        · right
          have := congrArg (fun z => τ * z * τ⁻¹) (hr.trans hconj.symm)
          simpa [mul_assoc] using this
    have hex_Fk : ∀ (F : Subgroup Γ), IsMaximalFinite Γ F → ∃ k : ℤ, F = Fk k := by
      intro F hF
      by_cases hbot : F = ⊥
      · exfalso
        have hle : F ≤ Fk 0 := by rw [hbot]; exact bot_le
        have heq := hF.2 (Fk 0) (hFk_max 0).1 hle
        have hr0 : rk 0 ∈ F := by rw [← heq]; exact (hFk_elems 0 (rk 0)).mpr (Or.inr rfl)
        rw [hbot] at hr0
        have hlin := congrArg (fun g : Γ => linearPart g.1) hr0
        simp only [rk, Subgroup.coe_one, map_one, map_mul, linearPart_transIsom, one_mul,
          hγ₀lin] at hlin
        have h1 := congrArg (fun f : Orth 1 => f (WithLp.toLp 2 ![1]) 0) hlin
        simp [negOrth] at h1
        norm_num at h1
      · have hne : ∃ x ∈ F, x ≠ 1 := by
          by_contra h
          push Not at h
          exact hbot (le_antisymm (fun x hx => h x hx) bot_le)
        rcases hne with ⟨x, hxF, hx1⟩
        rcases hform x with ⟨m, hm⟩ | ⟨m, hm⟩
        · exfalso
          have hm0 := htrans_fin_zero hm (isOfFinOrder_of_mem_finite hF.1 hxF)
          exact hx1 (Subtype.ext (by rw [hm, hm0]; simp))
        · refine ⟨m, ?_⟩
          have hle : Fk m ≤ F := by
            intro y hy
            rcases (hFk_elems m y).mp hy with rfl | rfl
            · exact F.one_mem
            · convert hxF using 1; exact Subtype.ext hm.symm
          exact (hFk_max m).2 F hF.1 hle
    have hall_dim0 : ∀ c : MaxFiniteClasses Γ, classDim c = 0 := by
      intro c
      induction c using Quotient.inductionOn' with
      | h F =>
        change fixDim F.1 = 0
        rcases hex_Fk F.1 F.2 with ⟨k, hk⟩
        rw [hk]
        have hdir : fixDir (Fk k) = ⊥ := by
          rw [eq_bot_iff]
          intro v hv
          have hr := hv (rk k) ((hFk_elems k (rk k)).mpr (Or.inr rfl))
          have hlin : linearPart (rk k).1 = negOrth 1 := by
            simp [rk, map_mul, linearPart_transIsom, hγ₀lin]
          rw [hlin] at hr
          have hv0 : -(v 0) = v 0 := congrArg (fun w : Euc 1 => w 0) hr
          ext i; fin_cases i; simp; linarith
        unfold fixDim
        rw [hdir, finrank_bot]
    let f : Bool → MaxFiniteClasses Γ := fun b =>
      if b then Quotient.mk (conjSetoid Γ) ⟨Fk 1, hFk_max 1⟩
      else Quotient.mk (conjSetoid Γ) ⟨Fk 0, hFk_max 0⟩
    have hsurj : Function.Surjective f := by
      intro c
      induction c using Quotient.inductionOn' with
      | h F =>
        rcases hex_Fk F.1 F.2 with ⟨k, hk⟩
        have hmod : k % 2 = 0 ∨ k % 2 = 1 := Int.emod_two_eq_zero_or_one k
        have hdiv : k = k % 2 + 2 * (k / 2) := by omega
        rcases hmod with h0 | h1
        · refine ⟨false, ?_⟩
          apply Quotient.sound
          show IsConjSubgroup (Fk 0) F.1
          rw [hk, hdiv, h0]
          exact hconj_shift 0 (k / 2)
        · refine ⟨true, ?_⟩
          apply Quotient.sound
          show IsConjSubgroup (Fk 1) F.1
          rw [hk, hdiv, h1]
          exact hconj_shift 1 (k / 2)
    have hfin : Finite (MaxFiniteClasses Γ) := Finite.of_surjective f hsurj
    let : Fintype (MaxFiniteClasses Γ) := Fintype.ofFinite _
    have hMle : M Γ ≤ 2 := by
      unfold M
      rw [Nat.card_eq_fintype_card]
      calc Fintype.card (MaxFiniteClasses Γ) ≤ Fintype.card Bool :=
            Fintype.card_le_of_surjective f hsurj
        _ = 2 := by decide
    have hWeq : W Γ = M Γ := by
      unfold W M
      rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
      simp [hall_dim0]
    exact ⟨hfin, hMle, by omega, fun _ => hall_dim0⟩
  · have htf : IsTorsionFree Γ := by
      intro γ hord
      have hlin : linearPart γ.1 = 1 := by
        rcases orth1_eq_one_or_neg (linearPart γ.1) with h1 | hm1
        · exact h1
        · exfalso; exact hneg ⟨γ.1, γ.2, hm1⟩
      have htr : γ.1 = transIsom (γ.1 0) := by
        ext x; rw [isom_apply_eq, hlin]; simp [transIsom]
      rcases isOfFinOrder_pow_eq_one hord with ⟨k, hk, hpow⟩
      have h1 : γ.1 ^ k = 1 := by rw [← Subgroup.coe_pow, hpow]; rfl
      rw [htr, transIsom_pow, ← transIsom_zero] at h1
      have hkv : (k : ℝ) • γ.1 0 = 0 := transIsom_injective h1
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
      have hv0 : γ.1 0 = 0 := (smul_eq_zero.mp hkv).resolve_left hk0
      apply Subtype.ext
      rw [htr, hv0, transIsom_zero]
      rfl
    rcases torsionFree_MW Γ htf with ⟨hfin, hM, hW⟩
    exact ⟨hfin, by omega, by omega, fun h2 => by omega⟩

/-- Elements of `dihedralInf1D` are `transIsom k` or `transIsom k * (-I_1)`. -/
theorem mem_dihedralInf1D_iff (f : EucIsom 1) :
    f ∈ dihedralInf1D ↔
      (∃ k : ℤ, f = transIsom (WithLp.toLp 2 ![(k : ℝ)])) ∨
      (∃ k : ℤ, f = transIsom (WithLp.toLp 2 ![(k : ℝ)]) * (negOrth 1).toIsometryEquiv) := by
  let S : Subgroup (EucIsom 1) :=
    { carrier := {f | (∃ k : ℤ, f = transIsom (WithLp.toLp 2 ![(k : ℝ)])) ∨
        (∃ k : ℤ, f = transIsom (WithLp.toLp 2 ![(k : ℝ)]) * (negOrth 1).toIsometryEquiv)}
      one_mem' := Or.inl ⟨0, by simp⟩
      mul_mem' := by
        rintro _ _ (⟨a, rfl⟩ | ⟨a, rfl⟩) (⟨b, rfl⟩ | ⟨b, rfl⟩)
        · left; refine ⟨a + b, ?_⟩
          apply IsometryEquiv.ext; intro x; ext i; fin_cases i
          simp [transIsom, IsometryEquiv.mul_apply]; ring
        · right; refine ⟨a + b, ?_⟩
          apply IsometryEquiv.ext; intro x; ext i; fin_cases i
          simp [transIsom, IsometryEquiv.mul_apply, negOrth]; ring
        · right; refine ⟨a - b, ?_⟩
          apply IsometryEquiv.ext; intro x; ext i; fin_cases i
          simp [transIsom, IsometryEquiv.mul_apply, negOrth]; ring
        · left; refine ⟨a - b, ?_⟩
          apply IsometryEquiv.ext; intro x; ext i; fin_cases i
          simp [transIsom, IsometryEquiv.mul_apply, negOrth]; ring
      inv_mem' := by
        rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
        · left; refine ⟨-a, ?_⟩
          apply IsometryEquiv.ext; intro x; ext i; fin_cases i
          change (transIsom (WithLp.toLp 2 ![(a : ℝ)]))⁻¹ x 0 = _
          rw [← transIsom_neg]
          simp [transIsom]
        · right; refine ⟨a, ?_⟩
          apply inv_eq_of_mul_eq_one_left
          apply IsometryEquiv.ext; intro x; ext i; fin_cases i
          simp [transIsom, IsometryEquiv.mul_apply, negOrth] }
  have hEq : dihedralInf1D = S := by
    apply le_antisymm
    · rw [dihedralInf1D, Subgroup.closure_le]
      rintro f (rfl | ⟨v, hv, rfl⟩)
      · exact Or.inr ⟨0, by simp⟩
      · rcases hv 0 with ⟨k, hk⟩
        left; refine ⟨k, ?_⟩; congr 1; ext i; fin_cases i; exact hk
    · rintro f (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact Subgroup.subset_closure (Or.inr ⟨WithLp.toLp 2 ![(k : ℝ)], fun i => by
          fin_cases i; exact ⟨k, rfl⟩, rfl⟩)
      · apply Subgroup.mul_mem
        · exact Subgroup.subset_closure (Or.inr ⟨WithLp.toLp 2 ![(k : ℝ)], fun i => by
            fin_cases i; exact ⟨k, rfl⟩, rfl⟩)
        · exact Subgroup.subset_closure (Or.inl rfl)
  rw [hEq]; rfl

/-- **C24 (`thm_1_4_dim1_exact`):** complete 1D classification plus `ℤ` and `D_∞` values. -/
theorem thm_1_4_dim1_exact_proved :
    (∀ Γ : Subgroup (EucIsom 1), IsCocompactCryst Γ →
      Finite (MaxFiniteClasses Γ) ∧ M Γ ≤ 2 ∧ W Γ ≤ 2 ∧
      (M Γ = 2 → ∀ c : MaxFiniteClasses Γ, classDim c = 0)) ∧
    IsCocompactCryst (znGroup 1) ∧ M (znGroup 1) = 1 ∧ W (znGroup 1) = 2 ∧
    IsCocompactCryst dihedralInf1D ∧ M dihedralInf1D = 2 ∧ W dihedralInf1D = 2 := by
  have hZ := example_zn_MW_proved 1
  have hD_cryst : IsCocompactCryst dihedralInf1D := by
    refine ⟨?_, ?_, ?_⟩
    · intro R
      let N : ℕ := Nat.ceil (max R 0)
      let I : Set ℤ := Set.Icc (-(N : ℤ)) (N : ℤ)
      have hIfin : I.Finite := Set.finite_Icc _ _
      let f0 : ℤ → EucIsom 1 := fun k => transIsom (WithLp.toLp 2 ![(k : ℝ)])
      let f1 : ℤ → EucIsom 1 := fun k => transIsom (WithLp.toLp 2 ![(k : ℝ)]) * (negOrth 1).toIsometryEquiv
      refine (((hIfin.image f0).union (hIfin.image f1)).preimage Subtype.val_injective.injOn).subset ?_
      intro γ hγ
      have hRN : R ≤ (N : ℝ) := le_trans (le_max_left R 0) (Nat.le_ceil _)
      rcases (mem_dihedralInf1D_iff γ.1).mp γ.2 with ⟨k, hk⟩ | ⟨k, hk⟩
      · left; refine ⟨k, ?_, hk.symm⟩
        have h0 : (γ.1 0) 0 = (k : ℝ) := by rw [hk]; simp [transIsom]
        have hnorm : |(k : ℝ)| ≤ R := by
          have hn : ‖γ.1 0‖ ≤ R := hγ
          rwa [norm_euc1, h0] at hn
        rw [abs_le] at hnorm
        exact ⟨by exact_mod_cast (by linarith : -(N : ℝ) ≤ (k : ℝ)),
          by exact_mod_cast (by linarith : (k : ℝ) ≤ (N : ℝ))⟩
      · right; refine ⟨k, ?_, hk.symm⟩
        have h0 : (γ.1 0) 0 = (k : ℝ) := by
          rw [hk]; simp [transIsom, IsometryEquiv.mul_apply, negOrth]
        have hnorm : |(k : ℝ)| ≤ R := by
          have hn : ‖γ.1 0‖ ≤ R := hγ
          rwa [norm_euc1, h0] at hn
        rw [abs_le] at hnorm
        exact ⟨by exact_mod_cast (by linarith : -(N : ℝ) ≤ (k : ℝ)),
          by exact_mod_cast (by linarith : (k : ℝ) ≤ (N : ℝ))⟩
    · rw [eq_top_iff]
      intro v _
      have h1 : WithLp.toLp 2 ![(1 : ℝ)] ∈ transLattice dihedralInf1D := by
        show transIsom (WithLp.toLp 2 ![(1 : ℝ)]) ∈ dihedralInf1D
        rw [mem_dihedralInf1D_iff]; exact Or.inl ⟨1, by simp⟩
      have hv : v = v 0 • WithLp.toLp 2 ![(1 : ℝ)] := by ext i; fin_cases i; simp
      rw [hv]
      exact Submodule.smul_mem _ _ (Submodule.subset_span h1)
    · refine ((Set.finite_singleton (1 : Orth 1)).union (Set.finite_singleton (negOrth 1))).subset ?_
      intro g _; exact orth1_eq_one_or_neg g
  have hD_cls := dim1_cocompact_classification dihedralInf1D hD_cryst
  let r0 : dihedralInf1D := ⟨(negOrth 1).toIsometryEquiv,
    (mem_dihedralInf1D_iff _).mpr (Or.inr ⟨0, by simp⟩)⟩
  let r1 : dihedralInf1D := ⟨transIsom (WithLp.toLp 2 ![(1 : ℝ)]) * (negOrth 1).toIsometryEquiv,
    (mem_dihedralInf1D_iff _).mpr (Or.inr ⟨1, by simp⟩)⟩
  let F0 : Subgroup dihedralInf1D := pointStab dihedralInf1D 0
  let F1 : Subgroup dihedralInf1D := pointStab dihedralInf1D (WithLp.toLp 2 ![(1 / 2 : ℝ)])
  have hF0_mem : ∀ g : dihedralInf1D, g ∈ F0 ↔ g = 1 ∨ g = r0 := by
    intro g
    constructor
    · intro hg
      have hg0 : g.1 0 = 0 := hg
      rcases (mem_dihedralInf1D_iff g.1).mp g.2 with ⟨k, hk⟩ | ⟨k, hk⟩
      · left; apply Subtype.ext
        have hk0 : (k : ℝ) = 0 := by
          have := congrArg (fun v : Euc 1 => v 0) hg0
          simpa [hk, transIsom] using this
        have hkZ : k = 0 := by exact_mod_cast hk0
        rw [hk, hkZ]; simp
      · right; apply Subtype.ext
        have hk0 : (k : ℝ) = 0 := by
          have := congrArg (fun v : Euc 1 => v 0) hg0
          simpa [hk, transIsom, IsometryEquiv.mul_apply, negOrth] using this
        have hkZ : k = 0 := by exact_mod_cast hk0
        rw [hk, hkZ]; simp [r0]
    · rintro (rfl | rfl)
      · rfl
      · show (negOrth 1).toIsometryEquiv 0 = 0; simp [negOrth]
  have hF1_mem : ∀ g : dihedralInf1D, g ∈ F1 ↔ g = 1 ∨ g = r1 := by
    intro g
    constructor
    · intro hg
      have hg1 : g.1 (WithLp.toLp 2 ![(1 / 2 : ℝ)]) = WithLp.toLp 2 ![(1 / 2 : ℝ)] := hg
      rcases (mem_dihedralInf1D_iff g.1).mp g.2 with ⟨k, hk⟩ | ⟨k, hk⟩
      · left; apply Subtype.ext
        have hval : (1 / 2 : ℝ) + (k : ℝ) = 1 / 2 := by
          have := congrArg (fun v : Euc 1 => v 0) hg1
          simpa [hk, transIsom] using this
        have hkZ : k = 0 := by exact_mod_cast (by linarith : (k : ℝ) = 0)
        rw [hk, hkZ]; simp
      · right; apply Subtype.ext
        have hval : -(1 / 2 : ℝ) + (k : ℝ) = 1 / 2 := by
          have := congrArg (fun v : Euc 1 => v 0) hg1
          simpa [hk, transIsom, IsometryEquiv.mul_apply, negOrth] using this
        have hkZ : k = 1 := by exact_mod_cast (by linarith : (k : ℝ) = 1)
        rw [hk, hkZ]; simp [r1]
    · rintro (rfl | rfl)
      · rfl
      · ext i; fin_cases i
        change -(1 / 2 : ℝ) + (1 : ℝ) = 1 / 2
        ring
  have hF0_max : IsMaximalFinite dihedralInf1D F0 := by
    refine ⟨pointStab_finite hD_cryst.1 0, fun H hH hle => ?_⟩
    rcases cartan_fixed_point H hH with ⟨p, hp⟩
    have hr0H : r0 ∈ H := hle ((hF0_mem r0).mpr (Or.inr rfl))
    have hp0 : p = 0 := by
      have h := congrArg (fun v : Euc 1 => v 0) (hp r0 hr0H)
      change -(p 0) = p 0 at h
      ext i; fin_cases i; simp; linarith
    subst hp0
    exact le_antisymm (fun g hg => hp g hg) hle
  have hF1_max : IsMaximalFinite dihedralInf1D F1 := by
    refine ⟨pointStab_finite hD_cryst.1 _, fun H hH hle => ?_⟩
    rcases cartan_fixed_point H hH with ⟨p, hp⟩
    have hr1H : r1 ∈ H := hle ((hF1_mem r1).mpr (Or.inr rfl))
    have hp1 : p = WithLp.toLp 2 ![(1 / 2 : ℝ)] := by
      have h := congrArg (fun v : Euc 1 => v 0) (hp r1 hr1H)
      change -(p 0) + 1 = p 0 at h
      ext i; fin_cases i; change p 0 = 1 / 2; linarith
    subst hp1
    exact le_antisymm (fun g hg => hp g hg) hle
  have hne : Quotient.mk (conjSetoid dihedralInf1D) ⟨F0, hF0_max⟩ ≠
      Quotient.mk (conjSetoid dihedralInf1D) ⟨F1, hF1_max⟩ := by
    intro heq
    rcases Quotient.exact heq with ⟨γ, hγ⟩
    have hconj : γ⁻¹ * r1 * γ ∈ F0 := (hγ r1).mp ((hF1_mem r1).mpr (Or.inr rfl))
    have h1 : γ⁻¹ * r1 * γ = r0 := by
      rcases (hF0_mem _).mp hconj with h1 | hr0
      · exfalso
        have hlin := congrArg (fun g : dihedralInf1D => linearPart g.1) h1
        have hneg1 : linearPart (negOrth 1).toIsometryEquiv = negOrth 1 := by
          ext v i; fin_cases i; simp [linearPart, negOrth, IsometryEquiv.toRealLinearIsometryEquiv_apply]
        have heq1 : (linearPart γ.1)⁻¹ * negOrth 1 * linearPart γ.1 = 1 := by
          simpa [r1, map_mul, map_inv, linearPart_transIsom, hneg1] using hlin
        have : negOrth 1 = 1 := by
          have := congrArg (fun u => linearPart γ.1 * u * (linearPart γ.1)⁻¹) heq1
          simpa [mul_assoc] using this
        have hval := congrArg (fun u : Orth 1 => u (WithLp.toLp 2 ![1]) 0) this
        simp [negOrth] at hval
        norm_num at hval
      · exact hr0
    have hmul : r1 * γ = γ * r0 := by
      have := congrArg (fun z => γ * z) h1
      simpa [mul_assoc] using this
    have h0 := congrArg (fun g : dihedralInf1D => (g.1 0) 0) hmul
    rcases (mem_dihedralInf1D_iff γ.1).mp γ.2 with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hL : ((r1 * γ).1 0) 0 = -(k : ℝ) + 1 := by
        change -(γ.1 0 0) + 1 = _
        rw [hk]; simp [transIsom]
      have hR : ((γ * r0).1 0) 0 = (k : ℝ) := by
        change γ.1 (r0.1 0) 0 = _
        rw [hk]; simp [r0, transIsom, negOrth]
      rw [hL, hR] at h0
      have h2k : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * (k : ℝ)) = 1)
      omega
    · have hL : ((r1 * γ).1 0) 0 = -(k : ℝ) + 1 := by
        change -(γ.1 0 0) + 1 = _
        rw [hk]; simp [transIsom, IsometryEquiv.mul_apply, negOrth]
      have hR : ((γ * r0).1 0) 0 = (k : ℝ) := by
        change γ.1 (r0.1 0) 0 = _
        rw [hk]; simp [r0, transIsom, IsometryEquiv.mul_apply, negOrth]
      rw [hL, hR] at h0
      have h2k : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * (k : ℝ)) = 1)
      omega
  have : Finite (MaxFiniteClasses dihedralInf1D) := hD_cls.1
  let : Fintype (MaxFiniteClasses dihedralInf1D) := Fintype.ofFinite _
  have hMge2 : 2 ≤ M dihedralInf1D := by
    unfold M
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩
  have hMeq2 : M dihedralInf1D = 2 := le_antisymm hD_cls.2.1 hMge2
  have hWge2 : 2 ≤ W dihedralInf1D := by
    have := (basic_M_eq_N_add_Mpos_proved dihedralInf1D hD_cls.1).2
    omega
  have hWeq2 : W dihedralInf1D = 2 := le_antisymm hD_cls.2.2.1 hWge2
  exact ⟨dim1_cocompact_classification, hZ.1, hZ.2.2.1, hZ.2.2.2, hD_cryst, hMeq2, hWeq2⟩

end LebedevaOrbifolds.Proofs
