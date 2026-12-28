import CombUnipotent.Theory.SiegelSymActionRotation

/-! # The compact twist in row covariance -/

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

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable (D : Picture B n)

theorem monoid_ne (ρ : R.native.K →* ℂ) (k : R.native.K) : ρ k ≠ 0 := by
  intro e
  have h : ρ k * ρ k⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  simp [e] at h

theorem factor_ne (b : Bool) (a : ℤ) (k : R.native.K) :
    D.twist k * star b (D.δ k) ^ (-a) ≠ 0 := by
  refine mul_ne_zero (monoid_ne _ _) (zpow_ne_zero _ ?_)
  cases b <;> simp [Tube.star,monoid_ne]

theorem pullback (b : Bool) (a : ℤ) (p : Polynomials n) (k : R.native.K)
    (M : Fin n → Fin n → ℂ)
    (hz : ∀ x j, star b (D.Z (x*k) j) =
      substitute (tensor M) (fun i ↦ star b (D.Z x i)) j) :
    L.τ (R.native.K.subtype k) (D.embed b a p) = (D.twist k * star b (D.δ k) ^ (-a)) •
      D.embed b a (Motion.apply (tensor M) p) := by
  apply B.inj
  apply ContinuousMap.ext
  intro x
  have he : star b (D.δ (x*k)) = star b (D.δ x) * star b (D.δ k) := by
    cases b <;> simp [Tube.star]
  rw [SiegelFourier.translate,D.evaluate,map_smul,smul_apply,smul_eq_mul,D.evaluate,
    evaluation,he,mul_zpow,map_mul]
  simp only [hz]
  ring

theorem stable_rows (h : D.Rotations false) : D.Rows := by
  intro b a V hv
  apply Motion.rows
  intro H hh
  obtain ⟨A,h₀,hd,hk⟩ := D.orient h b H hh
  refine ⟨A,h₀,hd,fun t p hp ↦ ?_⟩
  obtain ⟨k,hk⟩ := hk t
  have he := hv k _ (show D.embed b a p ∈ V from hp)
  change L.τ (R.native.K.subtype k) (D.embed b a p) ∈ V at he
  rw [D.pullback b a p k (A t) hk] at he
  exact (V.smul_mem_iff (D.factor_ne b a k)).mp he

end Picture

end BMSZ.Theory.SiegelSymSpectrum
