import CombUnipotent.LeviExtension.TotalDualValue
import CombUnipotent.LeviExtension.MatrixDualReadAdd
import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Total coefficient is additive in the dual form -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- Total coefficient is additive in the dual form. -/
theorem total_dual_add (l m : Dual ℂ X) : totalCoefficient u c d (some (l + m)) = totalCoefficient u c d (some l) + totalCoefficient u c d (some m) := by
  apply Subtype.ext
  funext g
  change read (l + m) (u g) = read l (u g) + read m (u g)
  exact matrix_dual_read_add l m (u g)

end BMSZ.Theory.LeviExtension.Effective
