import CombUnipotent.AC.ExactProjection
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.WitnessDimension

noncomputable section
namespace BMSZ.AC.HC.Projection
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {M : HC s X} {N : HC s Y} {R : HC s Z}
  [FiniteDimensional ℂ V] {xs : DualPart}
open BMSZ.Theory.Annihilator Counting.Continuation
attribute [local instance 2000] LieRing.ofAssociativeRing

/-- An annihilator dimension lower bound forces a support dimension lower bound. -/
theorem growth_lower (F : Filtration M)
    (hd : AV.DualSpace.dim (tracePoint Q '' shape Q xs) ≤
      AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).av M.fibre)) :
    AV.DualSpace.dim (tracePoint Q '' shape Q xs) ≤
      2 * AV.DualSpace.dim (tracePoint Q '' Symbols.support Q F.levels.Gr) := by
  exact hd.trans (Growth.symbol_growth s X M F.levels F.good F.agrees)

end BMSZ.AC.HC.Projection
