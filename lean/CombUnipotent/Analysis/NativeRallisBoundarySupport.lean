import CombUnipotent.Theory.GoodIntegralResidualQuotient

/-! # An ideal power bound on a smooth action -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Boundary
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open Symplectic Symplectic.Two Module Heisenberg MeasureTheory Topology
open BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open QuotientDual BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal StarExact.Decay BMSZ.Orbit.MYD _root_.ILS
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded PolynomialImage Moment.Cycle Moment.Cycle.Stabilizer
open Moment.Cycle.Stabilizer.SquareRoot
open scoped Classical Fibres

variable {A : ClassicalGroup}

/-- A bound for the symbol module of the given action. The entries of
the list are used only through their tail sums, including at degree zero. -/
def Supported (d : A.CoverData) (xs : DualPart) {X : Type}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (r : A.G → X →L[ℂ] X) : Prop :=
  ∃ F : Layers A.V X, Layers.Good (A.native.paths d.finite) A.native.K.subtype r F ∧
    ∃ n, power F.Gr (Polarized.output A.space xs) n = ⊥

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Boundary
