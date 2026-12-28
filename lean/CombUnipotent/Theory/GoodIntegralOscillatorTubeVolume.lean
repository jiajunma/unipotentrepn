import CombUnipotent.Theory.GoodIntegralOscillatorTubeAdapted

/-! # The actual positive Levi determinant controls the compact phase -/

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

namespace Adapted
variable {D : Picture B n} (E : D.Adapted)

theorem positive (hc : s = .Cstar) (p : u.frame.native.large) :
    (‖SiegelCharacter.determinant u.frame.native p‖:ℂ) =
      SiegelCharacter.determinant u.frame.native p :=
  u.frame.native.siegel.quaternionic_det u.frame.native.paper
    (u.frame.native.quaternionic (.inl hc)) _ (u.frame.native.siegel.topUnit p).isUnit

variable {x y : R.native.K} {g : R.G} {p : u.frame.native.large}
  (he : x.val * g = p.val * y.val)
include he

theorem determinant :
    (E.move E.bottom x g).det =
      (Quat.det R y)⁻¹ * SiegelCharacter.determinant u.frame.native p⁻¹ * Quat.det R x := by
  rw [move,he,E.toFrame.product,Matrix.det_mul,Matrix.det_mul,E.toFrame.det,
    Matrix.det_nonsing_inv,Ring.inverse_eq_inv,E.compact,E.compact,inv_inv]
  rfl

theorem norm :
    ‖(E.move E.bottom x g).det‖ = ‖SiegelCharacter.determinant u.frame.native p⁻¹‖ := by
  rw [E.determinant he,norm_mul,norm_mul,norm_inv,Quat.unitary,Quat.unitary,inv_one,
    one_mul,mul_one]

theorem reciprocal :
    ‖(E.move E.bottom x g).det‖ * ‖SiegelCharacter.determinant u.frame.native p‖ = 1 := by
  rw [E.norm he,← norm_mul,← map_mul,inv_mul_cancel,map_one,norm_one]

theorem nonzero : (E.move E.bottom x g).det ≠ 0 :=
  norm_ne_zero_iff.mp (left_ne_zero_of_mul_eq_one (E.reciprocal he))

theorem phase (hc : s = .Cstar) : Quat.det R y =
    Quat.det R x * ((‖(E.move E.bottom x g).det‖:ℂ) / (E.move E.bottom x g).det) := by
  have hn : Quat.det R y ≠ 0 := norm_ne_zero_iff.mp ((Quat.unitary y).trans_ne one_ne_zero)
  rw [E.norm he,positive (u := u) hc p⁻¹,← mul_div_assoc,eq_div_iff (E.nonzero he),E.determinant he]
  field_simp

end Adapted
end Picture
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
