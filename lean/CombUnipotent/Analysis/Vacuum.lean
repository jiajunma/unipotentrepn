import CombUnipotent.Analysis.RankOne
import CombUnipotent.Analysis.Oscillator
import Mathlib.MeasureTheory.Integral.Pi

/-!
# A normalized Gaussian vector of the real Schrödinger model

The rapid decay of every derivative is proved in the product norm. In
particular the vector is available in the smooth model in every dimension.
-/

noncomputable section
namespace BMSZ.Analysis.Vacuum
open Real Finset MeasureTheory
open scoped ContDiff SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : ℕ}

/-- A negative exponent of temperate growth with a linear decay bound
gives all Schwartz estimates by the Leibniz rule for the derivative. -/
theorem decay_exp {f : E → ℝ} (hf : Function.HasTemperateGrowth f) {a : ℝ}
    (h : ∀ x, 1 + ‖x‖ + f x ≤ a) (n k : ℕ) :
    ∃ C : ℝ, ∀ x, (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n (fun y ↦ exp (f y)) x‖ ≤ C := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨(k.factorial : ℝ) * exp a, fun x ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (exp_pos _).le]
      have hfac : 0 < (k.factorial : ℝ) := by positivity
      have hx := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (1 + ‖x‖) (by positivity) k)
      calc
        _ ≤ exp (1 + ‖x‖) * k.factorial * exp (f x) :=
          mul_le_mul_of_nonneg_right hx (exp_pos _).le
        _ = k.factorial * exp (1 + ‖x‖ + f x) := by rw [exp_add (1 + ‖x‖) (f x)]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (h x)) hfac.le
    | succ n =>
      obtain ⟨d, A, hA, hd⟩ := hf.norm_iteratedFDeriv_le_uniform (n+1)
      have hi : ∀ i ∈ range (n+1), ∃ C : ℝ, ∀ x,
          (1 + ‖x‖) ^ (k+d) * ‖iteratedFDeriv ℝ i (fun y ↦ exp (f y)) x‖ ≤ C :=
        fun i hi ↦ ih i (mem_range.mp hi) (k + d)
      choose! C hC using hi
      refine ⟨∑ i ∈ range (n+1), (n.choose i : ℝ) * A * C i, fun x ↦ ?_⟩
      have he : fderiv ℝ (fun y ↦ exp (f y)) =
          fun y ↦ exp (f y) • fderiv ℝ f y :=
        funext fun y ↦ fderiv_exp (hf.1.differentiable (by simp) y)
      rw [← norm_iteratedFDeriv_fderiv, he]
      refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le
        hf.1.exp (hf.1.fderiv_right (by simp)) x (n := n) (by simp)) (by positivity)).trans ?_
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [norm_iteratedFDeriv_fderiv]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hd (n-i+1) (by omega) x) (by positivity)) (by positivity)).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hC i hi x) (by positivity))
      rw [pow_add]
      ring

def exponent (x : Coord l) := -(∑ i, x i ^ 2) / 2

theorem tempered : Function.HasTemperateGrowth (exponent (l := l)) := by
  have hs : Function.HasTemperateGrowth (fun x : Coord l ↦ ∑ i, x i ^ 2) :=
    Function.HasTemperateGrowth.sum (s := univ) (f := fun i (x : Coord l) ↦ x i ^ 2) fun i _ ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l ↦ ℝ) i).hasTemperateGrowth.pow 2
  have he : (exponent (l := l)) =
      (-(fun x : Coord l ↦ ∑ i, x i ^ 2)) * (fun _ ↦ (2 : ℝ)⁻¹) :=
    funext fun x ↦ div_eq_mul_inv _ _
  rw [he]
  exact hs.neg.mul (Function.HasTemperateGrowth.const (2 : ℝ)⁻¹)

theorem exponent_le (x : Coord l) : 1 + ‖x‖ + exponent x ≤ 3 / 2 := by
  have h : ‖x‖ ≤ (1 + ∑ i, x i ^ 2) / 2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hsq := single_le_sum (f := fun j ↦ x j ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)
    rw [norm_eq_abs]
    nlinarith [sq_abs (x i), sq_nonneg (|x i| - 1)]
  unfold exponent
  linarith

def bell (l : ℕ) : 𝓢(Coord l, ℝ) where
  toFun x := exp (exponent x)
  smooth' := tempered.1.exp
  decay' k n := by
    obtain ⟨C, hC⟩ := decay_exp (tempered (l := l)) exponent_le n k
    refine ⟨C, fun x ↦ le_trans ?_ (hC x)⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (le_add_of_nonneg_left zero_le_one) _) (norm_nonneg _)

def normal (l : ℕ) : ℝ := (√(√π))⁻¹ ^ l

def vector (l : ℕ) : Model l :=
  (normal l : ℂ) • (bell l).postcompCLM Complex.ofRealCLM

theorem vector_apply (x : Coord l) :
    vector l x = ((normal l * exp (exponent x) : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul]
  rfl

end BMSZ.Analysis.Vacuum
