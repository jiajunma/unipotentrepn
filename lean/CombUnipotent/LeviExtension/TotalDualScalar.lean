import CombUnipotent.LeviExtension.TotalDualValue
import CombUnipotent.LeviExtension.MatrixDualReadScalar
import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Scalar multiplication commutes with totalCoefficient on some dual vectors -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- Scalar multiplication commutes with totalCoefficient on some dual vectors. -/
theorem total_dual_scalar (z : ℂ) (l : Dual ℂ X) : totalCoefficient u c d (some (z • l)) = z • totalCoefficient u c d (some l) := by
  apply Subtype.ext
  funext g
  change read (z • l) (u g) = z • read l (u g)
  exact matrix_dual_read_scalar z l (u g)

end BMSZ.Theory.LeviExtension.Effective
