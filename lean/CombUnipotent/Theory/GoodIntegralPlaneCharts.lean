import CombUnipotent.Theory.GoodIntegralPlaneNative

/-! # Obtaining both principal-series tests from the native geometry -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

open Analysis.OpenCell.Induction.Packing Analysis.OpenCell.Kernel
open Analysis.OpenCell Analysis.Positive

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
  rowUniform conjugateUniform rowGroup

variable {A : Stage} {UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {i : Cases s xs} (Z : Weak.Diagrams A.toClassicalGroup UG RG s xs q i)
  {X : Smooth A}

variable {Z} {P : Z.family.SiegelFactors}

theorem Geometries.parameterTests (g : Geometries Z P X) : ParameterTests Z P := by
  obtain ⟨a⟩ := native_multiplication P.chart
  exact parameter_tests a g

theorem Geometries.charts (g : Geometries Z P X) : P.Charts Z X :=
  g.parameterTests.charts g

end Directional

end BMSZ.Theory.GoodIntegral
