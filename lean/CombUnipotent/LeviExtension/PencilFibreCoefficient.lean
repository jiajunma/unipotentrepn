import CombUnipotent.LeviExtension.PencilFibrePair
import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # The column difference equals the two end-piece finranks -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Analysis
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} (n : ℕ)

/-- The column difference equals the two end-piece finranks. -/
theorem pencil_fibre_coefficient (ht : T ∈ Q.p) :
    column T n - column T (n + 1) =
      finrank ℂ (Q.kernelEndPiece T n 1) + finrank ℂ (Q.kernelEndPiece T n (-1)) := by
  have hcn := pencil_fibre_pair n ht
  have hcn_next := pencil_fibre_pair (n + 1) ht
  have hp_one := Q.kernelEndPiece_add_finrank T n 1
  have hp_neg := Q.kernelEndPiece_add_finrank T n (-1)
  omega

end BMSZ.Theory.LeviExtension.Effective
