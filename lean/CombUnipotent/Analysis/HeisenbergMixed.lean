import CombUnipotent.Analysis.HeisenbergSign

/-! # Differentiation along arbitrary Heisenberg lines -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open MeasureTheory Real
open scoped ENNReal

variable {l : ℕ}

def rayPoint (q p : Coord l) (t : ℝ) : Point l := ⟨t • q,t • p,0⟩

def generator (q p : Coord l) := position q + momentum p

theorem rayPoint_deriv (q p : Coord l) (u : Model l) (x : Coord l) (t : ℝ) :
    HasDerivAt (fun s ↦ rho (rayPoint q p s) u x)
      (rho (rayPoint q p t) (generator q p u) x) t := by
  let a (s : ℝ) := √2 * (s * dot p x) + s * (s * dot p q)
  have ha : HasDerivAt a (√2 * dot p x + 2 * t * dot p q) t := by
    have hi := hasDerivAt_id' t
    convert (((hi.mul_const (dot p x)).const_mul (√2)).add
      (hi.mul (hi.mul_const (dot p q)))) using 1
    ring
  have hχ := (ha.ofReal_comp.mul_const Complex.I).cexp
  have hu := along u x (√2 • q) t
  rw [map_smul,Complex.real_smul] at hu
  have he (s : ℝ) : phase (rayPoint q p s) x = a s := by
    simp [rayPoint,phase,smul_dot,dot_smul,a]
  have hz : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have hr : (√2:ℂ) * (√2:ℂ) = 2 := by exact_mod_cast hz
  simp only [rho_apply,he]
  simp only [rayPoint,generator,add_apply,position_apply,momentum_apply,chi,smul_comm (√2:ℝ) t]
  convert (hχ.mul hu) using 1
  · ext s
    rw [smul_comm (√2:ℝ) s]
    rfl
  · simp only [dot_add,dot_smul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
    linear_combination (Complex.exp ((a t:ℂ) * Complex.I) * Complex.I * (t:ℂ) *
      (dot p q : ℂ) * u (x + t • (√2 • q))) * hr

theorem generator_vacuum (q p : Coord l) :
    generator q p (Vacuum.vector l) -
      Complex.I • generator (-p) q (Vacuum.vector l) = 0 := by
  ext x
  change position q _ x + momentum p _ x - Complex.I *
    (position (-p) _ x + momentum q _ x) = 0
  rw [position_apply,momentum_apply,position_apply,momentum_apply,map_neg,
    vector_derivative,vector_derivative]
  linear_combination -(√2 : ℂ) * (dot q x : ℂ) * Vacuum.vector l x * Complex.I_sq

end BMSZ.Analysis.Heisenberg
