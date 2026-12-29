import CombUnipotent.Analysis.NativeRallisSpectrumVelocity

/-! # Frequency of a shifted skew highest vector after the determinant twist -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open Diagonal.Forms SiegelResidual
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

open MeasureTheory QuotientDual StarExact BMSZ.Analysis.Positive
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

open Theory.SiegelBarrier (Simple Stable)
open Module
namespace ScalarSpectrum
variable {R : ClassicalGroup} {Y : Sections R}

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {j : Cases s xs} {u : F.Coordinates j}
  {ψ : u.frame.native.large →* ℂ} (S : ScalarSection u ψ Y)
  {V W : Submodule ℂ Y.X}

open Theory.SiegelBarrier (pair definite adjoint)

open Tube Fischer Fischer.Skew Fischer.Skew.Compact
open scoped Matrix
open Complex (I)
variable {n : ℕ}

namespace Circles
variable (r : Point (Fin n))

theorem weight_derivative {w : Fin n → ℤ} {p : Polynomials n} {a : ℤ}
    (hp : Fischer.Skew.Compact.Model p (liftWeight w a))
    (f : Polynomials n →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t ↦ (turn r t).det ^ (-a - (n:ℤ)) *
      f (Motion.apply (Motion.tensor (turn r t)) p))
      (frequencyAt w r.1 * f p) 0 := by
  have hs := Motion.begin_tensor (begin_turn r)
  have hd := Motion.derivative hs
    (Motion.tangent_tensor (begin_turn r) (tangent_turn r)) p f
  rw [Motion.delta_smul,Motion.delta_basic,Motion.field_smul,hp.degree] at hd
  have ha := (tangent_det r (-a - (n:ℤ))).fun_mul hd
  rw [Motion.identity hs,turn_zero,Matrix.det_one,one_zpow,one_mul] at ha
  simp only [map_smul,smul_eq_mul,liftWeight,Int.cast_add,Int.cast_sub,Int.cast_neg,
    Int.cast_natCast] at ha
  convert ha using 1 <;> first | rfl | (unfold frequencyAt; ring)

end Circles
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
