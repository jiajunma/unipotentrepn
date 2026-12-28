import CombUnipotent.Theory.GoodIntegralOscillatorTubeGraph
import CombUnipotent.Theory.SiegelGraphEvaluation

/-! # An isotropic basis adapted to skew graph coordinates -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}
open Fischer.Motion
namespace Picture
variable (D : Picture B n)
open Fischer.Variation
open Analysis.OpenCell.Compact
open Complex (I)
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open scoped Matrix
open SiegelLength (plane)
open SiegelGraph (Tangent)

/-- The bottom coordinate is the positive grade. Its determinant
on a compact inverse translate is the inverse grading determinant. -/
structure Adapted (D : Picture B n) extends SiegelGraph.Frame u (Point (Fin n)) where
  quotient : ∀ x : R.native.K,
    toFrame.block top x.val = D.coords x * toFrame.block bottom x.val
  compact : ∀ x : R.native.K, (toFrame.block bottom x.val).det = (Quat.det R x)⁻¹

namespace Adapted
variable {D : Picture B n} (E : D.Adapted)

def move (T : R.V →ₗ[ℂ] (Point (Fin n) → ℂ)) (x : R.native.K) (g : R.G) :=
  E.block T (x.val * g) * (E.block E.bottom x.val)⁻¹

theorem volume (x : R.native.K) : ‖(E.block E.bottom x.val).det‖ = 1 := by
  rw [E.compact,norm_inv,Quat.unitary,inv_one]

theorem invertible (x : R.native.K) : IsUnit (E.block E.bottom x.val).det :=
  isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp ((E.volume x).trans_ne one_ne_zero))

theorem lower (x : R.native.K) : E.move E.bottom x 1 = 1 := by
  rw [move,mul_one,Matrix.mul_nonsing_inv _ (E.invertible x)]

theorem upper (x : R.native.K) : E.move E.top x 1 = D.coords x := by
  rw [move,mul_one,E.quotient,mul_assoc,Matrix.mul_nonsing_inv _ (E.invertible x),mul_one]

theorem ratio {x y : R.native.K} {g : R.G} {p : u.frame.native.large}
    (he : x.val * g = p.val * y.val) :
    E.move E.top x g = D.coords y * E.move E.bottom x g := by
  rw [move,move,he,E.toFrame.product,E.toFrame.product,E.quotient]
  simp only [mul_assoc]

end Adapted
end Picture
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
