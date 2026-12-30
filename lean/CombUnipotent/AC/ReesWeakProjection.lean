import CombUnipotent.AC.ReesTopReading
import CombUnipotent.Analysis.IntegralCycleReflectionReading

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Orbit
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q) (xs : DualPart)

/-- The orbit projections recover the entire virtual stabilizer class. -/
theorem sum_atOrbit (z : KGroup s xs) :
    ∑ i : (orbitRanks Q xs).points, atOrbit s i z = z := by
  exact sum_projections (Stabilizer.groupAt s (orbitRanks Q xs))
    (Stabilizer.coordinates s) (atOrbit s)
    (fun i ↦ (choose_orbit (Stabilizer.groupAt s (orbitRanks Q xs))
      (Stabilizer.coordinates s) i).choose_spec.2) z

end BMSZ.AC.Rees
