import CombUnipotent.Theory.SiegelSymTangentReal

/-! # Velocities of the graph and the determinant -/

noncomputable section

namespace BMSZ.Theory.SiegelSymGeometry
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
open GoodIntegral.OscillatorChoice.Rallis
open GoodIntegral.OscillatorChoice
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient Weight)
open ClassicalGroup.Family.SiegelFactors
open SiegelSymSpectrum
open SiegelSeed
open scoped Matrix
open Analysis.OpenCell.Compact
open Analysis.Polar.Lie (real)
open ClassicalSpace
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open Complex (I)
open Analysis.Symplectic.OrthogonalSum
open GradeBasis
open SiegelCharacter (determinant sign)
open SiegelFrobenius (weight)
open SiegelGraph (Tangent)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Adapted
variable {D : Picture B n} (E : Adapted D)

variable {i : Fin n} {c : ℂ} (g : E.Blocks i c) (x : R.native.K)

theorem denominator : HasDerivAt (fun t ↦ (E.move E.bottom x (g.path t)).det)
    (conj c * D.Z x (i,i)) 0 := by
  have h₀ : E.move E.bottom x (g.path 0) = 1 := by rw [g.direction.zero,E.lower]
  rw [← trace_root]
  exact Fock.jacobi_one h₀ (E.below g x)

theorem quotient_velocity : Tangent
    (fun t ↦ E.move E.top x (g.path t) * (E.move E.bottom x (g.path t))⁻¹)
    (root i c + D.coords x * (-(root i (conj c) * D.coords x))) := by
  have h₀ : E.move E.bottom x (g.path 0) = 1 := by rw [g.direction.zero,E.lower]
  have hd := (E.above g x).mul ((E.below g x).inverse h₀)
  rwa [h₀,inv_one,mul_one,g.direction.zero,E.upper] at hd

end Adapted

end BMSZ.Theory.SiegelSymGeometry
