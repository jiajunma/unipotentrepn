import CombUnipotent.Analysis.NativeRallisSpectrumAverage

/-! # An integral bound for the absolute compact coefficients -/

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

variable (hm : CW.ModuleOf R Y.τ)


def mass (v : Y.X) := ∫ k, ‖S.compact v k‖ ∂R.dk

theorem mass_nonneg (v : Y.X) : 0 ≤ mass S v := integral_nonneg fun _ ↦ norm_nonneg _

theorem volume_pos (R : ClassicalGroup) : 0 < R.dk.real Set.univ :=
  ENNReal.toReal_pos ((isOpen_univ.measure_pos R.dk Set.univ_nonempty).ne')
    (measure_ne_top _ _)

theorem energy (v : Y.X) :
    ‖pair S v v‖ = ∫ k, ‖S.compact v k‖ ^ 2 ∂R.dk := by
  change ‖∫ k, conj (S.compact v k) * S.compact v k ∂R.dk‖ = _
  simp_rw [mul_comm _ (S.compact v _),Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [integral_complex_ofReal,Complex.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]

theorem mass_sq (v : Y.X) :
    mass S v ^ 2 ≤ R.dk.real Set.univ * ‖pair S v v‖ := by
  let f (k) := ‖S.compact v k‖
  have hc : Continuous f := (S.compact v).continuous.norm
  have hi := hc.integrable_of_hasCompactSupport (μ := R.dk) (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun k ↦ f k ^ 2) R.dk := (hc.pow 2).integrable_of_hasCompactSupport (μ := R.dk)
    (HasCompactSupport.of_compactSpace _)
  let m := mass S v / R.dk.real Set.univ
  have h : (∫ k, (2*m) * f k ∂R.dk) ≤ ∫ k, m^2 + f k ^ 2 ∂R.dk :=
    integral_mono (hi.const_mul _) ((integrable_const _).add hj)
      (fun k ↦ by dsimp; nlinarith [sq_nonneg (f k - m)])
  rw [integral_const_mul,integral_add (integrable_const (m^2)) hj,integral_const,smul_eq_mul] at h
  have he : R.dk.real Set.univ * m = mass S v :=
    mul_div_cancel₀ _ (volume_pos R).ne'
  rw [energy]
  change mass S v ^ 2 ≤ R.dk.real Set.univ * ∫ k, f k ^ 2 ∂R.dk
  change 2*m*mass S v ≤ _ at h
  rw [← he] at h ⊢
  nlinarith [mul_le_mul_of_nonneg_left h (volume_pos R).le]

theorem coefficient_bound (v x : Y.X) : ‖pair S v x‖ ≤ mass S v * ‖S.compact x‖ := by
  have hi := (S.compact v).continuous.norm.integrable_of_hasCompactSupport (μ := R.dk)
    (HasCompactSupport.of_compactSpace _)
  unfold mass
  rw [← integral_mul_const]
  refine le_trans (norm_integral_le_integral_norm _)
    (integral_mono (SiegelBarrier.integrable S v x).norm (hi.mul_const _) (fun k ↦ ?_))
  change ‖conj (S.compact v k) * S.compact x k‖ ≤ _
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left ((S.compact x).norm_coe_le_norm k) (norm_nonneg _)
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
