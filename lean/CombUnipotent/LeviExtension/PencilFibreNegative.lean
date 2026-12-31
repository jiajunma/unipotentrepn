import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # Specialize the layer dimension formula to scalar minus one -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Analysis
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} (n : ℕ)

/-- Specialize the layer dimension formula to scalar minus one. -/
theorem pencil_fibre_negative (ht : T ∈ Q.p) :
    finrank ℂ (layer Q T n (-1)) =
      finrank ℂ (Q.kernelEnd T n (-1)) + finrank ℂ (layer Q T (n+1) 1) := by
  have h := dim_layer (a := (-1 : ℂ)) ht n (by simp)
  rw [neg_neg] at h
  exact h

end BMSZ.Theory.LeviExtension.Effective
