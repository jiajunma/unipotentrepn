import CombUnipotent.Analytic.FamilyKernelTests
import CombUnipotent.Analytic.FamilyExponential
import CombUnipotent.Analytic.MatrixDiagonalAction

/-! # Discrete sign kernels and the reference value -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_sign_kernel_discrete {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    IsDiscrete ((familySignKernel n) : Set (FamilyAlgebra n)ˣ) := by exact (family_sign_kernel_finite n).isDiscrete

theorem family_common_finite {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    ((familyCommonKernel n) : Set (FamilyAlgebra n)ˣ).Finite := by
  exact (family_sign_kernel_finite n).subset (fun x hx => family_common_le_sign n hx)

theorem family_common_discrete {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    IsDiscrete ((familyCommonKernel n) : Set (FamilyAlgebra n)ˣ) := by
  apply Set.Finite.isDiscrete
  exact (family_sign_kernel_finite n).subset (family_common_le_sign n)

theorem family_sign_membership {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (u :
    (FamilyAlgebra n)ˣ) :
    u ∈ (familySignKernel n) ↔ ∀ i, (familyUnitAt n i u) = 1 ∨ (familyUnitAt n i u) = -1 := by
  exact (family_sign_kernel_iff u).trans (family_signs_lift u)

theorem family_sign_order_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (u :
    (FamilyAlgebra n)ˣ) (hu : u ∈ (familySignKernel n)) :
    u ^ 2 = 1 := by
  obtain ⟨k, rfl⟩ := (family_sign_kernel_iff u).mp hu
  rw [pow_two]
  calc
    familySigns n k * familySigns n k =
        familySigns n k * (familySigns n k)⁻¹ := by
      rw [family_signs_inverse]
    _ = 1 := mul_inv_cancel _

theorem family_sign_of_involutions {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (u :
    (FamilyAlgebra n)ˣ) (hc : ∀ i, (familyUnitAt n i u) ∈ Subgroup.center (Matrix (Fin (n i)) (Fin
    (n i)) ℂ)ˣ) (hu : u ^ 2 = 1) :
    u ∈ (familySignKernel n) := by
  apply (family_sign_kernel_iff u).mpr
  apply (family_signs_lift u).mpr
  intro i
  apply matrix_central_involution (hc i)
  rw [← map_pow, hu, map_one]

theorem family_reference_in_sign_kernel {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) :
    neutralExp (unitData (FamilyAlgebra n)) (familyPrincipal n) ∈ (familySignKernel n) := by
  exact (family_sign_kernel_iff (n := n) _).mpr
    ⟨fun i => n i + 1, (family_standard_sign n).symm⟩

end BMSZ.Counting.Analytic
