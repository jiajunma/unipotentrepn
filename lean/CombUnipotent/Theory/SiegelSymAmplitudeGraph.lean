import CombUnipotent.Theory.SiegelSymAmplitudeSmooth

/-! # Moving polynomial coordinates and their derivatives -/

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
open GoodIntegral
open SiegelSymmetric (Slot)
open Fischer.Variation (rate chain rate_combine)
open MvPolynomial

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}


def shift (i : Fin n) (c : ℂ) (Z : Slot (Fin n) → ℂ) (j : Slot (Fin n)) : ℂ :=
  root i c j.1 j.2 - Z (j.1,i) * (conj c * Z (i,j.2))

namespace Adapted
variable {D : Picture B n} (E : Adapted D) (b : Bool) (x : R.native.K)

def entry (g : R.G) (j : Slot (Fin n)) : ℂ :=
  Tube.star b ((E.move E.top x g * (E.move E.bottom x g)⁻¹) j.1 j.2)

theorem initial : E.entry b x 1 = D.point b x := by
  funext j
  rw [entry,E.upper,E.lower,inv_one,mul_one]
  rfl

theorem moving (g : R.G) (a : ℤ) (p : Polynomials n) :
    B.compact (L.τ g (D.embed b a p)) x =
      line D b a x * (amplitude D b a x g * eval (E.entry b x g) p) := by
  obtain ⟨_,y,_,hy,hv⟩ := E.evaluate x g
  have ht : E.entry b x g = D.point b y := by
    funext j
    rw [entry,hy]
    rfl
  rw [ht,factor D b a x hv]

variable {i : Fin n} {c : ℂ} (g : E.Blocks i (Tube.star b c))

theorem velocity (j : Slot (Fin n)) : HasDerivAt (fun t ↦ E.entry b x (g.path t) j)
    (shift i c (D.point b x) j) 0 := by
  have ht := Tube.Picture.star_derivative b (E.quotient_velocity g x j.1 j.2)
  convert ht using 1 <;> try rfl
  rw [mul_neg,Matrix.add_apply,Matrix.neg_apply,sandwich]
  cases b <;> simp [shift,root,Matrix.single_apply,Tube.star,Picture.point,sub_eq_add_neg]
  split <;> simp

theorem polynomial (p : Polynomials n) :
    HasDerivAt (fun t ↦ eval (E.entry b x (g.path t)) p)
      (rate (D.point b x) (shift i c (D.point b x)) p) 0 := by
  exact Fischer.Variation.chain (Z := fun t ↦ E.entry b x (g.path t)) (by rw [g.direction.zero,E.initial])
    (E.velocity b x g) p

end Adapted

end BMSZ.Theory.SiegelSymGeometry
