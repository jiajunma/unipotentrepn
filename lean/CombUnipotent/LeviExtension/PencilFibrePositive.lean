import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # Specialize the layer dimension formula at the scalar one -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Analysis
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} (n : ℕ)

/-- Specialize the layer dimension formula at the scalar one. -/
theorem pencil_fibre_positive (ht : T ∈ Q.p) :
    finrank ℂ (layer Q T n 1) =
      finrank ℂ (Q.kernelEnd T n 1) + finrank ℂ (layer Q T (n + 1) (-1)) := by
  exact dim_layer (a := (1 : ℂ)) ht n (one_mul (1 : ℂ))

end BMSZ.Theory.LeviExtension.Effective
