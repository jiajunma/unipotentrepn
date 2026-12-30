import CombUnipotent.LeviExtension.MiddleTensorRestriction
import CombUnipotent.LeviExtension.MiddleTensorRecovery
import CombUnipotent.LeviExtension.MiddleLiftCompression
import CombUnipotent.LeviExtension.WittSeparation
import CombUnipotent.LeviExtension.EffectiveLift

/-! # Nilpotence of the tensor compression follows by lifting a positive power and applying its left inverse -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Nilpotence of the tensor compression follows by lifting a positive power and applying its left inverse. -/
theorem middle_tensor_nilpotent (T : Ω ⊗[ℂ] End ℂ V)
    (hl : ((1 : Ω) ⊗ₜ[ℂ] grading hE) * T = 0)
    (hr : T * ((1 : Ω) ⊗ₜ[ℂ] grading hE) = 0)
    (hn : IsNilpotent T) :
    IsNilpotent ((middleLiftCompression hE).lTensor Ω T) := by
  rcases hn with ⟨n, hn⟩
  let C := (middleLiftCompression hE).lTensor Ω
  let L := (middleLift hE).lTensor Ω
  let y := C T
  have hpow : L (y ^ (n + 1)) = (L y) ^ (n + 1) := by
    first
    | exact Effective.lift_power (middleLift hE) (middle_mul hE) y (Nat.succ_pos n)
    | exact (Effective.lift_power (middleLift hE) (middle_mul hE) y (Nat.succ_pos n)).symm
  have hrec : L y = T := by
    exact middle_tensor_recovery hE T hl hr
  have hLzero : L (y ^ (n + 1)) = 0 := by
    rw [hpow, hrec, pow_succ, hn, zero_mul]
  have hy : y ^ (n + 1) = 0 := by
    calc
      y ^ (n + 1) = C (L (y ^ (n + 1))) := by
        symm
        exact middle_tensor_restriction hE (y ^ (n + 1))
      _ = C 0 := congrArg C hLzero
      _ = 0 := map_zero C
  refine ⟨n + 1, ?_⟩
  change y ^ (n + 1) = 0
  exact hy

end BMSZ.Theory.LeviExtension.CompactBase
