import CombUnipotent.Analysis.SharpAxis
import CombUnipotent.Analysis.SharpTranslation

/-! # The exact radial kernel after both Jacobians are included -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar Real MeasureTheory
open scoped Classical

variable {a b D E : ℝ} {S T : Signature}
abbrev Pair (S T : Signature) := Coord S.rank × Coord T.rank

/-- The first margin multiplies the source mass. The second
multiplies the intermediate mass. -/
def logRate (S T : Signature) (a b D E : ℝ) (z : Pair S T) :=
  -a * E * mass z.1 - 2*b * moment z.1 - a * D * mass z.2 - b * moment z.2 +
    b * mixed z.1 z.2

def kernel (S T : Signature) (a b D E : ℝ) (z : Pair S T) :=
  exp (logRate S T a b D E z) * (jac S z.1 * jac T z.2)

theorem kernel_measurable (S T : Signature) (a b D E : ℝ) :
    Measurable (kernel S T a b D E) := by
  have h : Continuous (logRate S T a b D E) := by
    unfold logRate mass moment mixed
    fun_prop
  exact h.rexp.measurable.mul (((jac_measurable S).comp measurable_fst).mul
    ((jac_measurable T).comp measurable_snd))

theorem kernel_nonneg (S T : Signature) (a b D E : ℝ) (z : Pair S T) :
    0 ≤ kernel S T a b D E z :=
  mul_nonneg (exp_pos _).le (mul_nonneg (jac_nonneg _ _) (jac_nonneg _ _))

theorem kernel_pos {z : Pair S T} (hz : z ∈ (ordered S \ walls S) ×ˢ (ordered T \ walls T)) :
    0 < kernel S T a b D E z :=
  mul_pos (exp_pos _) (mul_pos (jac_pos hz.1) (jac_pos hz.2))

theorem kernel_zero {z : Pair S T} (hz : z ∉ ordered S ×ˢ ordered T) :
    kernel S T a b D E z = 0 := by
  by_cases h : z.1 ∈ ordered S
  · have ht : z.2 ∉ ordered T := fun ht ↦ hz ⟨h,ht⟩
    simp [kernel,jac_zero ht]
  · simp [kernel,jac_zero h]

theorem rate_add {x u : Pair S T} (hx : x ∈ ordered S ×ˢ ordered T)
    (hu : u ∈ ordered S ×ˢ ordered T) (hb : 0 ≤ b) :
    logRate S T a b D E x + logRate S T a b D E u ≤ logRate S T a b D E (x+u) := by
  have h := mul_le_mul_of_nonneg_left (mixed_add hx.1 hu.1 hx.2 hu.2) hb
  simp only [logRate,Prod.fst_add,Prod.snd_add,mass_add hx.1 hu.1,mass_add hx.2 hu.2,
    moment_add hx.1 hu.1,moment_add hx.2 hu.2]
  linarith

theorem kernel_shift {u : Pair S T} (hu : u ∈ ordered S ×ˢ ordered T) (hb : 0 ≤ b)
    (h : 0 ≤ logRate S T a b D E u) (x : Pair S T) :
    kernel S T a b D E x ≤ kernel S T a b D E (x+u) := by
  by_cases hx : x ∈ ordered S ×ˢ ordered T
  · have h₁ := (le_add_of_nonneg_right h).trans (rate_add hx hu hb)
    exact mul_le_mul (exp_le_exp.mpr h₁)
      (mul_le_mul (jac_add _ hu.1) (jac_add _ hu.2) (jac_nonneg _ _) (jac_nonneg _ _))
      (mul_nonneg (jac_nonneg _ _) (jac_nonneg _ _)) (exp_pos _).le
  rw [kernel_zero hx]
  exact kernel_nonneg _ _ _ _ _ _ _

end BMSZ.Analysis.Sharp
