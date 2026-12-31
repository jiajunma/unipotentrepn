import CombUnipotent.LeviExtension.FormalPointPair
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.MatrixChartBase
import CombUnipotent.LeviExtension.EffectiveEntry

/-! # The chart-entry form restricts to l.comp j and vanishes at v -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X S R : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    (U : Submodule ℂ X) (D : S ⊗[ℂ] ↥U) (z : S)

/-- The chart-entry form restricts to l.comp j and vanishes at v. -/
theorem formal_point_entry (l : Dual ℂ X) :
    read (matrixChartEntry U (some l))
      ((LinearMap.inl ℂ ↥U ℂ).lTensor S D + z ⊗ₜ[ℂ] ((0 : ↥U), (1 : ℂ))) =
      read l (U.subtype.lTensor S D) := by
  have hcomp :
      (matrixChartEntry U (some l)).comp (LinearMap.inl ℂ ↥U ℂ) =
        l.comp U.subtype := by
    ext u
    simp [matrixChartEntry]
  have hv :
      matrixChartEntry U (some l) ((0 : ↥U), (1 : ℂ)) = 0 := by
    simp [matrixChartEntry]
  rw [formal_point_pair, hcomp, hv, zero_smul, add_zero]
  exact (read_map U.subtype l D).symm

end BMSZ.Theory.LeviExtension.Effective
