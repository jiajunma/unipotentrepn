import CombUnipotent.Theory.SiegelSymVolumeRatio

/-! # The compact determinant in both real components -/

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


theorem determinant_fixed (p : u.frame.native.large) :
    conj (determinant u.frame.native p) = determinant u.frame.native p := by
  have hn := Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr ((Group.isUnit p).map (determinant u.frame.native)).ne_zero)
  have he : determinant u.frame.native p / ‖determinant u.frame.native p‖ = 1 ∨
      determinant u.frame.native p / ‖determinant u.frame.native p‖ = -1 :=
    SiegelCharacter.orientation_value u.frame.native.siegel u.frame.native.paper p
  rcases he with h|h <;>
    rw [(div_eq_iff hn).mp h] <;> simp

namespace Adapted
variable {D : Picture B n} (E : Adapted D)
variable {x y : R.native.K} {g : R.G} {p : u.frame.native.large}

theorem phase (he : x.val * g = p.val * y.val) :
    delta R y = delta R x * (conj (E.move E.bottom x g).det / (E.move E.bottom x g).det) := by
  have hn := Picture.monoid_ne (Quat.det R) x
  have hm := Picture.monoid_ne (Quat.det R) y
  rw [delta_apply,delta_apply,← mul_div_assoc,eq_div_iff (E.nonzero he),
    E.determinant he,map_mul,map_mul,map_inv₀,determinant_fixed,
    ← Complex.inv_eq_conj (Quat.unitary x),← Complex.inv_eq_conj (Quat.unitary y)]
  field_simp

end Adapted

end BMSZ.Theory.SiegelSymGeometry
