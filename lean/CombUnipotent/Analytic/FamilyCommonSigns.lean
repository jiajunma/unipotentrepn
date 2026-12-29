import CombUnipotent.Analytic.FamilyKernels

/-! # Membership in the cyclic subgroup of simultaneous signs -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_common_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (u : (FamilyAlgebra
    n)ˣ) :
    u ∈ (familyCommonKernel n) ↔ u = 1 ∨ u = -1 := by
  change u ∈ Subgroup.zpowers (-1 : (FamilyAlgebra n)ˣ) ↔ _
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | ofNat k =>
      change (-1 : (FamilyAlgebra n)ˣ) ^ (k : ℤ) = u at hk
      rw [zpow_natCast] at hk
      rw [← hk]
      exact neg_one_pow_eq_or (FamilyAlgebra n)ˣ k
    | negSucc k =>
      rw [zpow_negSucc] at hk
      rw [← hk]
      rcases neg_one_pow_eq_or (FamilyAlgebra n)ˣ (k + 1) with h | h
      · simp [h]
      · simp [h]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

end BMSZ.Counting.Analytic
