import CombUnipotent.Theory.WavefrontGermDisintegration

/-! # A Haar system from the given test spaces and ambient group -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

def canonicalMeasure (d : TraceTests u) : ProductMeasure u d where
  dl := (normalized_haar u d.dn).choose
  haar := (normalized_haar u d.dn).choose_spec.1
  proper := pair_proper u
  decompose := by
    have := (normalized_haar u d.dn).choose_spec.1
    exact disintegrate u _ _ (normalized_haar u d.dn).choose_spec.2

end BMSZ.Theory.WavefrontRow.Incidence.Germs
