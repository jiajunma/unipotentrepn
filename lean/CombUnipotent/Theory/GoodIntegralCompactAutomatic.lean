import CombUnipotent.Theory.GoodIntegralCompactExistence

/-! # The two scalar tests before the choice of any predecessor -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology ContDiff
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

/-- This works for nonunitary characters as well. In particular the
quaternionic reciprocal test does not require a second input model. -/
theorem automatic_scalar (u : F.Coordinates k) (ψ : u.frame.native.large →* ℂ)
    (hψ : Continuous ψ) : ScalarTests u ψ := by
  obtain ⟨m⟩ := native_multiplication u
  obtain ⟨X,⟨S⟩⟩ := normalized_exists u ψ hψ
  obtain ⟨Y,⟨T⟩⟩ := reciprocal_exists S hψ
  have h : Continuous (reciprocal ψ) := hψ.comp continuous_inv
  exact ⟨⟨X,⟨S⟩,induced_first S m hψ⟩,fun _ ↦ ⟨Y,⟨T⟩,induced_first T m h⟩⟩

variable {A₀ : Stage} {i : Cases s xs}
  (Z : Weak.Diagrams A₀.toClassicalGroup U R s xs q i)

theorem automatic_parameters (P : Z.family.SiegelFactors) : ParameterTests Z P := by
    obtain ⟨m⟩ := native_multiplication P.chart
    exact ⟨fun j ↦ induced_first (P.normalized j) m (P.natural j).continuous,
      fun h j ↦ (automatic_scalar P.chart _ (P.natural j).continuous).dual h⟩

end Directional

end BMSZ.Theory.GoodIntegral
