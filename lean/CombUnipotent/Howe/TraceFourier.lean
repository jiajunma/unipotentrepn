import CombUnipotent.Howe.TraceFrequency
import CombUnipotent.Analysis.HeisenbergFourier

/-!
# The Fourier convention in the product chart

Use the existing Fourier isomorphism on real coordinates. The
additional minus sign below comes from transferring derivatives
to the test function.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Heisenberg.Fourier FourierTransform
open Filter Topology
open scoped Classical SchwartzMap LineDeriv InnerProductSpace

variable {n : ℕ}

def phase : ℂ := -(2 * Real.pi * Complex.I)

theorem phase_ne : phase ≠ 0 := by
  unfold phase
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)

theorem axis_inner (ξ : Box n) (j : Fin n) :
    ⟪(forget n).symm ξ, (forget n).symm (axis j)⟫_ℝ = ξ j := by
  rw [PiLp.inner_apply]
  change (∑ k, ⟪ξ k, axis j k⟫_ℝ) = _
  simp [axis,Pi.single_apply]

theorem raw_derivative (φ : 𝓢(Box n, ℂ)) (j : Fin n) (ξ : Box n) :
    raw n (∂_{axis j} φ) ξ = (2 * Real.pi * Complex.I) * ξ j * raw n φ ξ := by
  let v := (forget n).symm (axis j)
  have hl : lift n (∂_{axis j} φ) = ∂_{v} (lift n φ) := by
    change SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (forget n) _ =
      ∂_{v} (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (forget n) φ)
    rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
    simp [v]
  change 𝓕 (lift n (∂_{axis j} φ)) ((forget n).symm ξ) =
    (2 * Real.pi * Complex.I) * ξ j * 𝓕 (lift n φ) ((forget n).symm ξ)
  rw [hl,SchwartzMap.fourier_lineDerivOp_eq]
  have hg : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  rw [smul_apply,SchwartzMap.smulLeftCLM_apply_apply hg,Complex.real_smul,
    smul_eq_mul,← mul_assoc,show inner ℝ ((forget n).symm ξ) v = ξ j from axis_inner ξ j]

theorem raw_signed (φ : 𝓢(Box n, ℂ)) (j : Fin n) (ξ : Box n) :
    raw n (-∂_{axis j} φ) ξ = phase * ξ j * raw n φ ξ := by
  rw [map_neg,neg_apply,raw_derivative,phase,neg_mul,neg_mul]

end BMSZ.Howe.Scale
