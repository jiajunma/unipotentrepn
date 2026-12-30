import CombUnipotent.AC.ReesTopReading
import CombUnipotent.Analysis.IntegralCycleReflectionReading

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Orbit
open scoped Classical Fibres

variable {V : Type} [AddCommGroup V] [Module ℂ V] {xs : DualPart}
    (O : OrbitRanks V xs) {M : Type} [AddCommGroup M] [Module (Poly V) M]
    [Module ℂ M] [IsScalarTower ℂ (Poly V) M]

/-- A single reading determines all readings of this module on the table. -/
theorem reads_iff_of_reads {w : SYD.Cycle} (hw : O.reads M w) (c : SYD.Cycle) : O.reads M c ↔ c = w := by
  constructor
  · intro hc
    exact Stabilizer.SquareRoot.reads_unique O hc hw
  · intro h
    subst c
    exact hw

end BMSZ.AC.Rees
