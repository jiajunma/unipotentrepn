import CombUnipotent.Theory.JAMSSpectrum
import CombUnipotent.Theory.JAMSSpectrumProofs
import CombUnipotent.Theory.JAMSSpectrumIdentities
import Mathlib.Topology.Instances.Matrix

/-! # Real powers of a positive matrix preserving an indefinite form -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.PolarPath

open Matrix
open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The positive eigenvalues of the Gram matrix, including the empty spectrum. -/
theorem positive_spectrum (A B : Matrix ι ι ℂ) (h : B * A = 1) :
    ∃ (W : Matrix ι ι ℂ) (d : ι → ℝ), Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      (∀ i, 0 < d i) ∧ Aᴴ * A = W * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Wᴴ := by
  have hi : Function.Injective A.mulVec := by
    intro x y hxy
    have he := congrArg B.mulVec hxy
    simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using he
  have hp := Matrix.PosDef.conjTranspose_mul_self A hi
  let w := hp.isHermitian.eigenvectorUnitary
  refine ⟨w.val, hp.isHermitian.eigenvalues, w.property.1, w.property.2,
    hp.eigenvalues_pos, ?_⟩
  exact hp.isHermitian.spectral_theorem

def axis (d : ι → ℝ) (t : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i ↦ (Real.exp (t * Real.log (d i)) : ℂ)

omit [Fintype ι] in
theorem axis_zero (d : ι → ℝ) : axis d 0 = 1 := by
  simp [axis]

omit [Fintype ι] in
theorem axis_one (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    axis d 1 = Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
  simp [axis, Real.exp_log, hd]

theorem axis_add (d : ι → ℝ) (s t : ℝ) :
    axis d (s + t) = axis d s * axis d t := by
  unfold axis
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simp only [add_mul, Real.exp_add, Complex.ofReal_mul]

omit [Fintype ι] in
theorem axis_star (d : ι → ℝ) (t : ℝ) : (axis d t)ᴴ = axis d t := by
  unfold axis
  rw [Matrix.diagonal_conjTranspose]
  congr 1

/-- In a spectral basis the form can pair two eigenspaces nontrivially
only if their eigenvalues are reciprocal. This persists at all real times. -/
theorem axis_metric (d : ι → ℝ) (hd : ∀ i, 0 < d i) (J : Matrix ι ι ℂ)
    (h : Matrix.diagonal (fun i ↦ (d i : ℂ)) * J *
      Matrix.diagonal (fun i ↦ (d i : ℂ)) = J) (t : ℝ) :
    axis d t * J * axis d t = J := by
  apply Matrix.ext
  intro i j
  have he := congrArg (fun M : Matrix ι ι ℂ ↦ M i j) h
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  simp only [axis, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h0 : J i j = 0
  · simp [h0]
  have hrec := pair_reciprocal _ _ _ he h0
  have hr := reciprocal_powers _ _ t (hd i) (hd j) hrec
  rw [mul_right_comm, ← Complex.ofReal_mul, hr, Complex.ofReal_one, one_mul]

def power (W : Matrix ι ι ℂ) (d : ι → ℝ) (t : ℝ) : Matrix ι ι ℂ :=
  W * axis d t * Wᴴ

theorem power_continuous (W : Matrix ι ι ℂ) (d : ι → ℝ) : Continuous (power W d) := by
  have ha : Continuous (axis d) :=
    (continuous_pi fun i ↦ ((continuous_id.mul continuous_const).rexp).ofReal).matrix_diagonal
  exact (continuous_const.matrix_mul ha).matrix_mul continuous_const

theorem power_star (W : Matrix ι ι ℂ) (d : ι → ℝ) (t : ℝ) :
    (power W d t)ᴴ = power W d t := by
  simp only [power, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    axis_star, mul_assoc]

theorem power_add {W : Matrix ι ι ℂ} (hw : Wᴴ * W = 1) (d : ι → ℝ) (s t : ℝ) :
    power W d (s + t) = power W d s * power W d t := by
  unfold power
  rw [axis_add]
  have e : Wᴴ * (W * axis d t) = axis d t := by rw [← mul_assoc, hw, one_mul]
  rw [← mul_assoc (W * axis d s * Wᴴ) (W * axis d t) Wᴴ,
    mul_assoc (W * axis d s) Wᴴ (W * axis d t), e]
  simp only [mul_assoc]

end BMSZ.Theory.Paper.JAMS.PolarPath
