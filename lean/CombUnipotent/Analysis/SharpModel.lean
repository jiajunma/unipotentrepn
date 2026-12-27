import CombUnipotent.Analysis.SharpPolar
import CombUnipotent.Analysis.ActualMargins

/-! # The critical rate before taking absolute values of the two Haar integrals -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar Real MeasureTheory
open scoped Classical

variable {S T : Signature} {μ W : ℝ}
open ActualMargins

def last (S T : Signature) (W : ℝ) := (T.dim : ℝ) + W - 2 * S.kind.nu S.dim

def model (S T : Signature) (μ W : ℝ) (z : Pair S T) :=
  exp (joint S.kind.alpha S.kind.beta S.dim T.dim z.1 z.2) *
  exp (growth T.kind.alpha T.kind.beta (T.kind.nu T.dim) μ z.2) *
  exp (-S.kind.alpha * W * mass z.1)

theorem model_measurable (S T : Signature) (μ W : ℝ) : Measurable (model S T μ W) := by
  apply Continuous.measurable
  unfold model joint growth rho mixed mass moment
  fun_prop

theorem model_pos (S T : Signature) (μ W : ℝ) (z : Pair S T) : 0 < model S T μ W z :=
  mul_pos (mul_pos (exp_pos _) (exp_pos _)) (exp_pos _)

theorem model_density (h : T.kind = S.kind.dual) (μ W c d : ℝ) (z : Pair S T) :
    model S T μ W z * T.restricted (ordered T) d z.2 * S.restricted (ordered S) c z.1 =
    c * d * kernel S T S.kind.alpha S.kind.beta (first S T μ) (last S T W) z := by
  have he : T.kind.alpha = S.kind.alpha := by simp [Kind.alpha,h,Kind.dual_mult]
  have hb : T.kind.beta = S.kind.beta := by simp [Kind.beta,h,Kind.dual_mult]
  have eq :
      joint S.kind.alpha S.kind.beta S.dim T.dim z.1 z.2 +
      growth T.kind.alpha T.kind.beta (T.kind.nu T.dim) μ z.2 +
      (-S.kind.alpha * W * mass z.1) +
      2 * rho T.kind.alpha T.kind.beta (T.kind.nu T.dim) z.2 +
      2 * rho S.kind.alpha S.kind.beta (S.kind.nu S.dim) z.1 =
      logRate S T S.kind.alpha S.kind.beta (first S T μ) (last S T W) z := by
    rw [he,hb]
    unfold logRate last first growth joint rho
    ring
  rw [jac_eq,jac_eq,kernel,← eq,model]
  simp only [exp_add]
  ring

def profile (S T : Signature) (μ W : ℝ) (k l : ℕ) (z : Pair S T) :=
  poly k z.1 * poly l z.2 * model S T μ W z

theorem profile_measurable (S T : Signature) (μ W : ℝ) (k l : ℕ) :
    Measurable (profile S T μ W k l) := by
  have h : Continuous fun z : Pair S T ↦ poly k z.1 * poly l z.2 := by
    unfold poly mass
    fun_prop
  exact h.measurable.mul (model_measurable S T μ W)

theorem profile_nonneg (S T : Signature) (μ W : ℝ) (k l : ℕ) (z : Pair S T) :
    0 ≤ profile S T μ W k l z :=
  mul_nonneg (mul_nonneg (poly_nonneg _ _) (poly_nonneg _ _)) (model_pos _ _ _ _ _).le

end BMSZ.Analysis.Sharp
