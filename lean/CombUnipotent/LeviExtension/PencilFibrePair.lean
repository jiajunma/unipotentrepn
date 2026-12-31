import CombUnipotent.LeviExtension.PencilFibrePositive
import CombUnipotent.LeviExtension.PencilFibreNegative
import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # The two sign fibres give the column dimension -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Analysis
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} (n : ℕ)

/-- The two sign fibres give the column dimension. -/
theorem pencil_fibre_pair (ht : T ∈ Q.p) :
    column T n = finrank ℂ (Q.kernelEnd T n 1) + finrank ℂ (Q.kernelEnd T n (-1)) := by
  have hp := pencil_fibre_positive (n := n) (Q := Q) (T := T) ht
  have hm := pencil_fibre_negative (n := n) (Q := Q) (T := T) ht
  have hr := range_layer ht n
  have hr' := range_layer ht (n + 1)
  have hs := rank_step T n
  omega

end BMSZ.Theory.LeviExtension.Effective
