import CombUnipotent.Analysis.IntegralFockCauchy

/-! # Gaussian packets on complex lines -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Packets
open MeasureTheory Heisenberg Heisenberg.Kernel Heisenberg.Fourier Real Complex
open scoped SchwartzMap InnerProductSpace Classical

variable {l : ℕ}

def factor (v : E l) := Complex.exp ((⟪v,v⟫_ℝ : ℂ) / 2)

def linear (p : E l × E l) (x : E l) : ℂ :=
  (⟪p.1,x⟫_ℝ : ℂ) + (2 * π * ⟪p.2,x⟫_ℝ : ℝ) * I

def rotate (p : E l × E l) (z : ℂ) : E l × E l :=
  (z.re • p.1 - (2 * π * z.im) • p.2,z.re • p.2 + (z.im / (2 * π)) • p.1)

theorem rotate_one (p : E l × E l) : rotate p 1 = p := by simp [rotate]

theorem linear_rotate (p : E l × E l) (x : E l) (z : ℂ) :
    linear (rotate p z) x = linear p x * z := by
  simp only [linear,rotate,inner_sub_left,inner_add_left,real_inner_smul_left]
  have he : 2 * π * (z.re * ⟪p.2,x⟫_ℝ + z.im / (2 * π) * ⟪p.1,x⟫_ℝ) =
      z.re * (2 * π * ⟪p.2,x⟫_ℝ) + z.im * ⟪p.1,x⟫_ℝ := by
    field_simp [Real.pi_pos.ne']
  rw [he]
  apply Complex.ext <;>
    simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem gaussian_eq (x : E l) :
    gaussian l x = (Vacuum.normal l : ℂ) * Complex.exp (-(⟪x,x⟫_ℝ : ℂ) / 2) := by
  change Vacuum.vector l (forget l x) = _
  rw [Vacuum.vector_apply,exponent_eq,dot_inner,ofReal_mul,ofReal_exp]
  push_cast
  rfl

theorem shift_eq (v x : E l) :
    factor v * gaussian l (x-v) = gaussian l x * Complex.exp (⟪v,x⟫_ℝ : ℂ) := by
  rw [factor,gaussian_eq,gaussian_eq,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_comm x v]
  rw [mul_left_comm,← Complex.exp_add,mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

def curve (p : E l × E l) (z : ℂ) := factor (rotate p z).1 • packet (gaussian l) (rotate p z)

theorem curve_cont (p : E l × E l) : Continuous (curve p) := by
  have hc : Continuous (rotate p) := by unfold rotate; fun_prop
  have hf : Continuous (factor (l := l)) := by unfold factor; fun_prop
  exact (hf.comp hc.fst).smul ((packet_poly (gaussian l)).continuous.comp hc)

theorem curve_eval (p : E l × E l) (x : E l) (z : ℂ) :
    curve p z x = gaussian l x * Complex.exp (linear p x * z) := by
  rw [← linear_rotate]
  change factor (rotate p z).1 * packet (gaussian l) (rotate p z) x = _
  rw [packet_apply,OpenCell.Kernel.phase,Real.fourierChar_apply,mul_left_comm,shift_eq]
  rw [linear,Complex.exp_add]
  ring

end BMSZ.Analysis.SectionTen.Moment.Fock.Packets
