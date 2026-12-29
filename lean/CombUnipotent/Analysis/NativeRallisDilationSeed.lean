import CombUnipotent.Analysis.NativeRallisDilationPositive
import CombUnipotent.Analysis.NativeRallisDilationRealize

/-! # One compact-finite section with polynomial attenuation and localization -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open RootDensity Symplectic StarExact StarExact.Dilation QuotientDual
open Filter Topology MeasureTheory
open scoped Classical


attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv

variable {R : ClassicalGroup}
open StarExact.IntegralTests Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open OpenCell OpenCell.Compact Family Theory.GoodIntegral
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds

open Theory Theory.SiegelLength Theory.SiegelSeed
open scoped Matrix
namespace DilationCoordinates

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {ι : Type} [Fintype ι] [DecidableEq ι]

open OscillatorChoice.Rallis
open Tube (FiniteFunction)
variable {ψ : u.frame.native.large →* ℂ} {Y Y' : Sections R}

theorem finite_pow {K : Type} [Group K] [TopologicalSpace K] {f : K → ℂ}
    (hf : FiniteFunction f) (n : ℕ) : FiniteFunction fun x ↦ f x ^ n := by
  induction n with
  | zero => simp only [pow_zero]; exact Tube.FiniteFunction.constant _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

variable (e : (ι → ℂ) ≃ₗ[ℂ] u.frame.native.X)

theorem finite_even (N : ℕ) :
    FiniteFunction (fun x ↦ ((height e x ^ (2*N) : ℝ) : ℂ)) := by
  have h := finite_pow ((det_finite e).mul (det_finite e).conjugate) N
  simpa only [height,pow_mul,Complex.ofReal_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq] using h

theorem finite_taper (D E : ℝ) (j : ℕ) :
    FiniteFunction (fun x ↦ ((taper D E (defect e x) ^ j : ℝ) : ℂ)) := by
  simp only [Complex.ofReal_pow]
  apply finite_pow
  simp only [taper,Complex.ofReal_div,Complex.ofReal_sub]
  have h := ((Tube.FiniteFunction.constant (D:ℂ)).add
    ((Tube.FiniteFunction.constant (-1)).mul (defect_finite e))).mul
      (Tube.FiniteFunction.constant ((D:ℂ) - E)⁻¹)
  simpa only [neg_one_mul,div_eq_mul_inv,sub_eq_add_neg] using h

theorem seed (B : ScalarSection u ψ Y) (f : C(R.native.K,ℂ)) (hf : FiniteFunction f)
    (ht : Covariant (restricted ψ) f) (N : ℕ) (D E : ℝ) (j : ℕ) :
    ∃ y : Y.X, FiniteOrbit R.native.K.subtype Y.τ y ∧ ∀ x, B.compact y x =
      f x * ((height e x ^ (2*N) : ℝ) : ℂ) * ((taper D E (defect e x) ^ j : ℝ) : ℂ) := by
  refine realize_finite B _ ((hf.mul (finite_even e N)).mul (finite_taper e D E j)) ?_
  intro m x
  rw [ht,height_fixed,defect_fixed,mul_assoc,mul_assoc,mul_assoc]

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
