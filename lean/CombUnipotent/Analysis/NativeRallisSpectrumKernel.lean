import CombUnipotent.Analysis.NativeRallisSpectrumMass
import CombUnipotent.Analysis.NativeRallisSpectrumTrace

/-! # Uniform projection estimates from a single compact matrix coefficient -/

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


variable (ha : CountableTypes Y) (hV : Simple Y V)
include hm ha

theorem frame {v : Y.X} (hv : v ∈ V) (x : Y.X) (L : Y.X →L[ℂ] ℂ) :
    (R.dk.real Set.univ:ℂ) * pair S v v * L (component S hV x) =
      (finrank ℂ V : ℂ) * ∫ k : R.native.K, coefficient S v x k * L (Y.τ k.val v) ∂R.dk := by
  have := hV.finite
  obtain ⟨z,hz,h⟩ := trace_average S hm ha hV hv
  rw [← hz,mul_comm z,mul_assoc,h _ (component_mem S hV x)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  exact congrArg (· * L (Y.τ k.val v)) (project_pair S x _ (hV.stable k v hv))

theorem uniform_estimate {v : Y.X} (hv : v ∈ V) (hne : v ≠ 0)
    (x : Y.X) {b : ℝ} (hb : 0 ≤ b)
    (hc : ∀ k, ‖coefficient S v x k‖ ≤ b * mass S v) :
    ‖S.compact (component S hV x)‖ ≤ (finrank ℂ V : ℝ) * b := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro a
  let L := (ContinuousMap.evalCLM ℂ a).comp S.compact
  have ht := congrArg norm (frame S hm ha hV hv x L)
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg measureReal_nonneg,norm_mul,
    Complex.norm_natCast] at ht
  have hl : 0 < R.dk.real Set.univ * ‖pair S v v‖ :=
    mul_pos (volume_pos R) (norm_pos_iff.mpr fun h ↦ hne (definite S h))
  apply le_of_mul_le_mul_left _ hl
  change _ * ‖L _‖ ≤ _
  rw [ht,mul_left_comm _ (finrank ℂ V:ℝ),mul_comm _ b]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hi := ((S.compact v).continuous.norm.comp (continuous_const.mul continuous_id :
    Continuous (fun k ↦ a*k))).integrable_of_hasCompactSupport (μ := R.dk)
      (HasCompactSupport.of_compactSpace _)
  refine le_trans (norm_integral_le_integral_norm _) (le_trans
    (integral_mono (coefficient_integrable S hm v x L).norm
      (hi.const_mul (b * mass S v)) ?_) ?_)
  · intro k
    change ‖coefficient S v x k * S.compact (Y.τ k.val v) a‖ ≤ b * mass S v * ‖S.compact v (a*k)‖
    rw [norm_mul,SiegelBarrier.shift]
    exact mul_le_mul_of_nonneg_right (hc k) (norm_nonneg _)
  change (∫ k, b * mass S v * ‖S.compact v (a*k)‖ ∂R.dk) ≤ _
  rw [integral_const_mul,integral_mul_left_eq_self (fun k ↦ ‖S.compact v k‖) a,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [sq,mass] using mass_sq S v) hb
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
