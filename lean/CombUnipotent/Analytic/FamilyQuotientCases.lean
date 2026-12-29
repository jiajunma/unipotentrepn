import CombUnipotent.Analytic.FamilyQuotientRows
import CombUnipotent.Analytic.FamilyCommonSigns
import CombUnipotent.Analytic.FamilyConstantSigns

/-! # The sign intersection and the three distinguished product quotients -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Orbit BMSZ.Orbit.Jordan

theorem family_quotient_rank {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) (N : Subgroup (FamilyAlgebra n)ˣ) [N.Normal]
    (hN : N ≤ Subgroup.center (FamilyAlgebra n)ˣ) (hd : IsDiscrete (N : Set (FamilyAlgebra n)ˣ)) :
    AnalyticOrbit (quotientData (unitData (FamilyAlgebra n)) N hN hd) (familyPrincipal n)
      (adjointOrbit (unitData (FamilyAlgebra n)) x) ↔ ∃ k : ι → ℕ, (∀ i j, 2 * powerRank
      (Matrix.toLin' (x i)) (j+1) < powerRank (Matrix.toLin' (x i)) j + powerRank (Matrix.toLin'
      (x i)) (j+2) → (-1 : ℂ)^j = (-1 : ℂ)^(k i)) ∧ familySigns n k * (familySigns n (fun i => n
      i + 1))⁻¹ ∈ N := by
  refine (family_quotient_rows hx N hN hd).trans ?_
  simp only [chain_uniform_rank_test]

theorem family_quotient_finite_test {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) (N : Subgroup (FamilyAlgebra n)ˣ) [N.Normal]
    (hN : N ≤ Subgroup.center (FamilyAlgebra n)ˣ) (hd : IsDiscrete (N : Set (FamilyAlgebra n)ˣ)) :
    AnalyticOrbit (quotientData (unitData (FamilyAlgebra n)) N hN hd) (familyPrincipal n)
      (adjointOrbit (unitData (FamilyAlgebra n)) x) ↔ ∃ k : ι → Fin 2, (∀ i, chainUniform
      (Matrix.toLin' (x i)) ((-1 : ℂ)^(k i).val)) ∧ familySigns n (fun i => (k i).val) *
      (familySigns n (fun i => n i + 1))⁻¹ ∈ N := by
  obtain ⟨h, f, r⟩ := family_nilpotent_represented hx
  refine (family_quotient_rows hx N hN hd).trans ?_
  constructor
  · rintro ⟨k, hs, hk⟩
    refine ⟨fun i => ⟨k i % 2, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
    · apply (family_sign_test r.1 (fun i => k i % 2)).mp
      exact ((family_sign_test r.1 k).mpr hs).trans
        (family_signs_reduce (n := n) k).symm
    · change familySigns n (fun i => k i % 2) *
        (familySigns n (fun i => n i + 1))⁻¹ ∈ N
      rw [family_signs_reduce]
      exact hk
  · rintro ⟨k, hs, hk⟩
    exact ⟨fun i => (k i).val, hs, hk⟩

theorem family_quotient_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) (N : Subgroup (FamilyAlgebra n)ˣ) [N.Normal]
    (hN : N ≤ Subgroup.center (FamilyAlgebra n)ˣ) (hd : IsDiscrete (N : Set (FamilyAlgebra n)ˣ))
    (M : Subgroup (FamilyAlgebra n)ˣ) [M.Normal] (hM : M ≤ Subgroup.center (FamilyAlgebra n)ˣ) (he
    : IsDiscrete (M : Set (FamilyAlgebra n)ˣ)) (hle : N ≤ M) :
    AnalyticOrbit (quotientData (unitData (FamilyAlgebra n)) N hN hd) (familyPrincipal n)
      (adjointOrbit (unitData (FamilyAlgebra n)) x) → AnalyticOrbit (quotientData (unitData
      (FamilyAlgebra n)) M hM he) (familyPrincipal n) (adjointOrbit (unitData (FamilyAlgebra n))
      x) := by
  intro ha
  obtain ⟨h, f, r⟩ := family_nilpotent_represented hx
  have hp := family_principal_generators n
  exact (unit_quotient_neutral M hM he hp r).mpr
    (hle ((unit_quotient_neutral N hN hd hp r).mp ha))

theorem family_quotient_sign_intersection {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) (N : Subgroup (FamilyAlgebra n)ˣ) [N.Normal]
    (hN : N ≤ Subgroup.center (FamilyAlgebra n)ˣ) (hd : IsDiscrete (N : Set (FamilyAlgebra n)ˣ))
    (M : Subgroup (FamilyAlgebra n)ˣ) [M.Normal] (hM : M ≤ Subgroup.center (FamilyAlgebra n)ˣ) (he
    : IsDiscrete (M : Set (FamilyAlgebra n)ˣ)) (hs : N ⊓ (familySignKernel n) = M ⊓
    (familySignKernel n)) :
    AnalyticOrbit (quotientData (unitData (FamilyAlgebra n)) N hN hd) (familyPrincipal n)
      (adjointOrbit (unitData (FamilyAlgebra n)) x) ↔ AnalyticOrbit (quotientData (unitData
      (FamilyAlgebra n)) M hM he) (familyPrincipal n) (adjointOrbit (unitData (FamilyAlgebra n))
      x) := by
  rw [family_quotient_rows hx N hN hd, family_quotient_rows hx M hM he]
  apply exists_congr
  intro k
  apply and_congr_right
  intro _
  let u := familySigns n k * (familySigns n (fun i => n i + 1))⁻¹
  have hu : u ∈ familySignKernel n := by
    dsimp [u]
    rw [family_signs_ratio]
    exact (family_sign_kernel_iff _).mpr ⟨_, rfl⟩
  constructor
  · intro hn
    have hv : u ∈ N ⊓ familySignKernel n := ⟨hn, hu⟩
    rw [hs] at hv
    exact hv.1
  · intro hm
    have hv : u ∈ M ⊓ familySignKernel n := ⟨hm, hu⟩
    rw [← hs] at hv
    exact hv.1

theorem family_quotient_disjoint_signs {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) (N : Subgroup (FamilyAlgebra n)ˣ) [N.Normal]
    (hN : N ≤ Subgroup.center (FamilyAlgebra n)ˣ) (hd : IsDiscrete (N : Set (FamilyAlgebra n)ˣ))
    (hs : N ⊓ (familySignKernel n) = ⊥) :
    AnalyticOrbit (quotientData (unitData (FamilyAlgebra n)) N hN hd) (familyPrincipal n)
      (adjointOrbit (unitData (FamilyAlgebra n)) x) ↔ AnalyticOrbit (unitData (FamilyAlgebra n))
      (familyPrincipal n) (adjointOrbit (unitData (FamilyAlgebra n)) x) := by
  obtain ⟨h, f, r⟩ := family_nilpotent_represented hx
  have hp := family_principal_generators n
  have hm := unit_quotient_neutral N hN hd hp r
  have he := unit_orbit_neutral_spec hp r
  constructor
  · intro ha
    have hdN := hm.mp ha
    obtain ⟨k, hu, hk⟩ := (family_quotient_rows hx N hN hd).mp ha
    have hmem :
        neutralDefect (unitData (FamilyAlgebra n)) (familyPrincipal n) h ∈
          familySignKernel n := by
      rw [family_relative_sign r.1 hu, family_signs_ratio]
      exact (family_sign_kernel_iff _).mpr ⟨_, rfl⟩
    have hinter :
        neutralDefect (unitData (FamilyAlgebra n)) (familyPrincipal n) h ∈
          N ⊓ familySignKernel n := by
      exact ⟨hdN, hmem⟩
    rw [hs] at hinter
    have hdef :
        neutralDefect (unitData (FamilyAlgebra n)) (familyPrincipal n) h = 1 :=
      Subgroup.mem_bot.mp hinter
    apply he.mpr
    apply mul_inv_eq_one.mp
    simpa only [neutralDefect] using hdef
  · intro ha
    apply hm.mpr
    have hdef :
        neutralDefect (unitData (FamilyAlgebra n)) (familyPrincipal n) h = 1 := by
      unfold neutralDefect
      rw [he.mp ha]
      exact mul_inv_cancel _
    rw [hdef]
    exact N.one_mem

theorem family_quotient_trivial {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) (hd : IsDiscrete ((⊥ : Subgroup (FamilyAlgebra
    n)ˣ) : Set (FamilyAlgebra n)ˣ)) :
    AnalyticOrbit (quotientData (unitData (FamilyAlgebra n)) (⊥ : Subgroup (FamilyAlgebra n)ˣ)
      bot_le hd) (familyPrincipal n) (adjointOrbit (unitData (FamilyAlgebra n)) x) ↔
      AnalyticOrbit (unitData (FamilyAlgebra n)) (familyPrincipal n) (adjointOrbit (unitData
      (FamilyAlgebra n)) x) := by
  obtain ⟨h, f, r⟩ := family_nilpotent_represented hx
  refine (unit_quotient_neutral (⊥ : Subgroup (FamilyAlgebra n)ˣ) bot_le hd (family_principal_generators n) r).trans ?_
  rw [unit_orbit_neutral_spec (family_principal_generators n) r, Subgroup.mem_bot, neutralDefect, mul_inv_eq_one]

theorem family_quotient_independent {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) [(familySignKernel n).Normal] :
    AnalyticOrbit (quotientData (unitData (FamilyAlgebra n)) (familySignKernel n)
      (family_sign_kernel_central n) (family_sign_kernel_discrete n)) (familyPrincipal n)
      (adjointOrbit (unitData (FamilyAlgebra n)) x) ↔ EvenOrbit (unitData (FamilyAlgebra n))
      (adjointOrbit (unitData (FamilyAlgebra n)) x) := by
  obtain ⟨h, f, r⟩ := family_nilpotent_represented hx
  exact (unit_quotient_neutral (familySignKernel n) (family_sign_kernel_central n) (family_sign_kernel_discrete n) (family_principal_generators n) r).trans ((family_defect_even r.1).trans (unit_orbit_even_spec r).symm)

theorem family_quotient_simultaneous {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x :
    FamilyAlgebra n} (hx : ∀ i, IsNilpotent (x i)) [(familyCommonKernel n).Normal] :
    AnalyticOrbit (quotientData (unitData (FamilyAlgebra n)) (familyCommonKernel n)
      (family_common_central n) (family_common_discrete n)) (familyPrincipal n) (adjointOrbit
      (unitData (FamilyAlgebra n)) x) ↔ ∃ k : ι → ℕ, (∀ i, chainUniform (Matrix.toLin' (x i))
      ((-1 : ℂ)^(k i))) ∧ (familySigns n k * (familySigns n (fun i => n i + 1))⁻¹ = 1 ∨
      familySigns n k * (familySigns n (fun i => n i + 1))⁻¹ = -1) := by
  refine (family_quotient_rows hx (familyCommonKernel n) (family_common_central n) (family_common_discrete n)).trans ?_
  apply exists_congr
  intro k
  exact and_congr Iff.rfl (family_common_iff _)

end BMSZ.Counting.Analytic
