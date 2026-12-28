import CombUnipotent.Theory.GoodIntegralOscillatorTubeArc

/-! # Orienting the actual determinant correction on compact points -/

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

variable (b : Bool)

theorem star_derivative {d : ℝ → ℂ} {v : ℂ} (h : HasDerivAt d v 0) :
    HasDerivAt (fun t ↦ star b (d t)) (star b v) 0 := by
  cases b
  · exact h
  exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 h

theorem scalar_tangent {d : ℝ → ℂ} {v c : ℂ} (h : HasDerivAt d (-2 * (star b c * v)) 0) :
    HasDerivAt (fun t ↦ star b (d t)) (-2 * (c * star b v)) 0 := by
  have he := star_derivative b h
  cases b <;> simpa [star,map_ofNat] using he

theorem weight {x y : R.native.K} {d : ℂ}
    (hz : Quat.det R y = Quat.det R x * ((‖d‖:ℂ) / d))
    (a : ℤ) (p : Polynomials n) :
    (‖d‖:ℂ)⁻¹ ^ n * B.compact (D.embed b a p) y =
      star b (Quat.det R x) ^ (-a - (n:ℤ)) *
        (Variation.factor n a (star b d) * MvPolynomial.eval (half (reflected b (D.Z y))) p) := by
  have he : star b (Quat.det R y) = star b (Quat.det R x) * ((‖d‖:ℂ) / star b d) := by
    cases b <;> simp [star,hz]
  have hn : ‖star b d‖ = ‖d‖ := by cases b <;> simp [star]
  rw [D.evaluate,he,mul_zpow,Variation.factor,hn]
  unfold half reflected
  ring

end Picture
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
