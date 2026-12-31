import CombUnipotent.AC.ExactProjection
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.WitnessDimension
import CombUnipotent.AC.DetectionGrowth
import CombUnipotent.AC.DetectionBoundary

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

/-- A nonzero bounded pair reaches the top stratum at the prescribed dimension. -/
theorem meets_stratum [Nontrivial X] (hx : (shape Q xs).Nonempty) (hb : M.bounded xs)
    (F : Filtration M)
    (hd : AV.DualSpace.dim (tracePoint Q '' shape Q xs) ≤
      AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).av M.fibre)) :
    ∃ x ∈ Symbols.support Q F.levels.Gr, x ∈ shape Q xs := by
  by_contra h
  have hdisj : Disjoint (Symbols.support Q F.levels.Gr) (shape Q xs) := by
    rw [Set.disjoint_left]
    intro x hxs hxshape
    exact h ⟨x, hxs, hxshape⟩
  have hlt := growth_on_boundary hx hb F hdisj
  have hle := growth_lower F hd
  omega

end BMSZ.AC.HC.Projection
