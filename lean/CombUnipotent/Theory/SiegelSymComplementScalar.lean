import CombUnipotent.Theory.SiegelSymComplementProduct

/-! # The compact denominator under inversion -/

noncomputable section

namespace BMSZ.Theory.SiegelSymSpectrum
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
open Fischer SiegelSymmetric SiegelCongruence SiegelSymCasimir
open Skew.Compact (Adjacent liftWeight)
open ClassicalGroup.Family.SiegelFactors
open Tube (star)
open Fischer.Motion
open scoped Matrix
open Tube (generated contains generated_le stable_generated finite_generated)
open Skew (Entries row)
open MvPolynomial
open SiegelJacobi (entry minor minor_ne)
open Skew.Compact (column)
open Matrix (fromBlocks)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable (D : Picture B n)

variable (H : D.Data)
include H

theorem det_unitary (y : R.native.K) :
    conj (D.coords y).det * (D.coords y).det = 1 := by
  have h := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff'.mp (H.unitary y))
  change ((D.coords y)ᴴ * D.coords y).det = _ at h
  rw [Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_one] at h
  exact h

theorem delta_inverse (y : R.native.K) : conj (D.δ y) = (D.δ y)⁻¹ := by
  have h := D.det_unitary H y
  rw [H.det y,map_mul,mul_mul_mul_comm,D.det_unitary H 1,one_mul] at h
  exact eq_inv_of_mul_eq_one_left h

theorem translate_reverse (k : R.native.K) (m a : ℤ) {p q : Polynomials n}
    (he : ∀ y, eval (D.point false (y*k)) q =
        (D.coords y).det ^ m * eval (D.point true y) p) :
    L.τ (R.native.K.subtype k) (D.embed false (m-a) q) =
      (D.twist k * D.δ k ^ (-(m-a)) * (D.coords 1).det ^ m) • D.embed true a p := by
  apply B.inj
  apply ContinuousMap.ext
  intro y
  rw [SiegelFourier.translate,D.evaluate,map_smul,smul_apply,smul_eq_mul,D.evaluate]
  change D.twist (y*k) * D.δ (y*k) ^ (-(m-a)) * eval (D.point false (y*k)) q =
    _ * (D.twist y * (conj (D.δ y)) ^ (-a) * eval (D.point true y) p)
  rw [he,H.det y,map_mul,map_mul,mul_zpow,mul_zpow,D.delta_inverse H y,inv_zpow,
    zpow_neg (D.δ y) a,inv_inv]
  have hu : D.δ y ^ (-(m-a)) * D.δ y ^ m = D.δ y ^ a := by
    rw [← zpow_add₀ (monoid_ne _ _)]
    congr 1
    ring
  rw [← hu]
  ring

end Picture

end BMSZ.Theory.SiegelSymSpectrum
