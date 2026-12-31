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

/-- A bounded module supported strictly below the stratum has strictly smaller growth. -/
theorem growth_on_boundary [Nontrivial X] (hx : (shape Q xs).Nonempty) (hb : M.bounded xs) (F : Filtration M) (hd : Disjoint (Symbols.support Q F.levels.Gr) (shape Q xs)) :
  2 * AV.DualSpace.dim (tracePoint Q '' Symbols.support Q F.levels.Gr) <
    AV.DualSpace.dim (tracePoint Q '' shape Q xs) := by
  apply Boundary.strict_boundary Q xs hx (Symbols.support Q F.levels.Gr)
  · exact Symbols.nonempty_of_good F.good F.agrees
  · intro x hx'
    exact hx'.1
  · exact Symbols.of_bounded F.good F.agrees hb
  · exact hd

end BMSZ.AC.HC.Projection
