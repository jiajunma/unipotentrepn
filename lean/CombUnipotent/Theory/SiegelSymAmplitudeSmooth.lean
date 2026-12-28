import CombUnipotent.Theory.SiegelSymAmplitudeDerivative

/-! # Smoothness of the amplitude by a single compact evaluation -/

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

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}


variable (D : Picture B n) (b : Bool) (a : ℤ) (x : R.native.K)

theorem amplitude_smooth (hψ : u.frame.native.Natural ψ)
    (γ : ℝ → R.G) (hγ : Direction γ) :
    DifferentiableAt ℝ (fun t ↦ amplitude D b a x (γ t)) 0 := by
  obtain ⟨d⟩ := Directional.native_multiplication u
  obtain ⟨w,hw⟩ := Directional.induced_first B d hψ.continuous _ hγ (D.embed b a 1)
  exact (hw ((ContinuousMap.evalCLM ℂ x).comp B.compact)).differentiableAt.div_const _

namespace Adapted
variable {D : Picture B n} (E : Adapted D)
variable {i : Fin n} {c : ℂ} (g : E.Blocks i (Tube.star b c))

theorem tangent : HasDerivAt (fun t ↦ E.det b x (g.path t))
    (conj c * D.point b x (i,i)) 0 := by
  have ht := Tube.Picture.star_derivative b (E.denominator g x)
  convert ht using 1 <;> try rfl
  cases b <;> simp [Tube.star,Picture.point]

theorem derivative (hs : Setup s xs q) (hr : s = .B ∨ s = .D)
    (hψ : u.frame.native.Natural ψ) {α : ℕ} (hδ : D.δ = delta R)
    (h : ∀ x, D.twist x ^ 4 = D.δ x ^ α) :
    HasDerivAt (fun t ↦ amplitude D b a x (g.path t))
      (slope xs.sum (exponent α b a) (conj c * D.point b x (i,i))) 0 := by
  refine slope_of_power ?_ ?_ (amplitude_smooth D b a x hψ g.path g.direction)
    (E.tangent b x g) (fun t ↦ E.identity b a x (g.path t) hs hr hψ hδ h)
  · rw [g.direction.zero,amplitude_one]
  rw [g.direction.zero,E.det_one]

end Adapted

end BMSZ.Theory.SiegelSymGeometry
