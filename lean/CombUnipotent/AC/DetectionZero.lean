import CombUnipotent.AC.ExactProjection
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.WitnessDimension
import CombUnipotent.AC.DetectionMeet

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

/-- Dimension zero requires no lower estimate on the annihilator. -/
theorem meets_zero [Nontrivial X] (hx : (shape Q xs).Nonempty) (hb : M.bounded xs) (F : Filtration M) (hz : AV.DualSpace.dim (tracePoint Q '' shape Q xs) = 0) : ∃ x ∈ Symbols.support Q F.levels.Gr, x ∈ shape Q xs := by
  apply meets_stratum hx hb F
  rw [hz]
  exact Nat.zero_le _

end BMSZ.AC.HC.Projection
