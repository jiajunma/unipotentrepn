import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionActual
import CombUnipotent.Analysis.IntegralFockNativeCovariance

/-! # Covariance for the weak assignment of the actual row -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Weak

variable {A : ClassicalGroup} (d : A.CoverData)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [T2Space X]
  {π : A.G →* (X →L[ℂ] X)}

/-- Compact covariance on the actual lifted axes. The scalar twist of
the compact cover acts trivially by conjugation. -/
theorem adjoint (h : ∀ x, Continuous fun g ↦ π g x) : covariance d π := by
  have : SeparatingDual ℂ X := Moment.separating
  intro D k z x
  exact A.native.covariance d.finite D h k z x

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
