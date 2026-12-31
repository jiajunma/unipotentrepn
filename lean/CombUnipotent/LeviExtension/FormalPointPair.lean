import CombUnipotent.LeviExtension.MatrixChartBase
import CombUnipotent.LeviExtension.MatrixChartEntry
import CombUnipotent.LeviExtension.EffectiveEntry

/-! # The read of the sum splits and evaluates on each summand -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X S R : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    (U : Submodule ℂ X) (D : S ⊗[ℂ] ↥U) (z : S)

/-- The read of the sum splits and evaluates on each summand. -/
theorem formal_point_pair (l : Dual ℂ (↥U × ℂ)) :
    read l ((LinearMap.inl ℂ ↥U ℂ).lTensor S D + z ⊗ₜ[ℂ] ((0 : ↥U), (1 : ℂ))) =
      read (l.comp (LinearMap.inl ℂ ↥U ℂ)) D + l ((0 : ↥U), (1 : ℂ)) • z := by
  rw [map_add, read_map (LinearMap.inl ℂ ↥U ℂ) l D,
    read_pure l z ((0 : ↥U), (1 : ℂ))]

end BMSZ.Theory.LeviExtension.Effective
