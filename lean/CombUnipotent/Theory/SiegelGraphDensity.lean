import CombUnipotent.Theory.SiegelGeneratorRows

/-! # Differentiating the reciprocal determinant density -/

noncomputable section

namespace BMSZ.Theory.SiegelGraph
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}

variable {M N : ℝ → Matrix ι ι ℂ} {X Y : Matrix ι ι ℂ}

theorem coordinate_real {Q : Form ι b} (hx : Q.sharp X = Xᴴ) (hy : Q.sharp Y = Yᴴ) :
    conj (Q.coordinate X Y) = Q.coordinate X Y := by
  rw [Form.coordinate]
  change star (Q.sharp X * Y).trace = _
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hx,
    Matrix.conjTranspose_conjTranspose,← hy,Matrix.trace_mul_comm,Q.adjoint,hx]

theorem real_norm {g : ℝ → ℂ} {z : ℂ} (h : HasDerivAt g z 0)
    (h₀ : g 0 = 1) : HasDerivAt (fun t ↦ ‖g t‖) z.re 0 := by
  have he := h.norm_sq.sqrt (show ‖g 0‖ ^ 2 ≠ 0 by simp [h₀])
  have hr : inner ℝ (g 0) z = z.re := by
    rw [h₀]
    change (z * conj 1).re = z.re
    simp
  rw [hr] at he
  simpa only [Real.sqrt_sq (norm_nonneg _),h₀,norm_one,one_pow,Real.sqrt_one,mul_one,
    mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)] using he

theorem jacobian {Q : Form ι b} (hx : Q.sharp X = Xᴴ) (hy : Q.sharp Y = Yᴴ)
    (h₀ : M 0 = 1) (hd : ∀ i j, HasDerivAt (fun t ↦ M t i j) ((-(Q.sharp Y * X)) i j) 0)
    (n : ℕ) :
    HasDerivAt (fun t ↦ ((‖(M t).det‖⁻¹ ^ n : ℝ) : ℂ)) (n * Q.coordinate X Y) 0 := by
  have he := Fock.jacobi_one h₀ hd
  have ht : (M 0).det = 1 := by rw [h₀,Matrix.det_one]
  rw [Matrix.trace_neg,Matrix.trace_mul_comm,Q.adjoint] at he
  have hm := real_norm he ht
  have hv := ((hm.inv (by simp [ht])).pow n).ofReal_comp
  have hh := Complex.conj_eq_iff_re.mp (coordinate_real hx hy)
  simp only [Form.coordinate] at hh ⊢
  simpa only [Pi.inv_apply,ht,norm_one,inv_one,one_pow,mul_one,Complex.neg_re,neg_neg,div_one,
    Complex.ofReal_mul,Complex.ofReal_natCast,hh,Pi.pow_apply] using hv

end BMSZ.Theory.SiegelGraph
