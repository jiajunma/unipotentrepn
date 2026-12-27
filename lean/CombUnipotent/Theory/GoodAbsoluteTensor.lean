import CombUnipotent.Theory.GoodAbsoluteEstimate

/-! # Weighted integrals control every realization of the original pairing -/

noncomputable section

namespace BMSZ.Theory.GoodAbsolute
open Analysis MeasureTheory
open scoped Classical

variable {G E F U V : Type} [MeasurableSpace G] {dg : Measure G}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {t : G → ℝ} {η : ℝ} {A : G → Pairing E U} {B : G → Pairing F V}
    {p p' : Seminorm ℂ (CompletedTensor E F)}
    {q q' : Seminorm ℂ (CompletedTensor U V)} {c c' : ℝ}

omit [MeasurableSpace G] [TopologicalSpace F] [TopologicalSpace V] in
def weight (t : G → ℝ) (η : ℝ) (B : G → Pairing F V) (g : G) : Pairing F V :=
  (Real.exp (η * t g) : ℂ) • B g

variable (I : MatrixIntegral dg A B p q c)
  (J : MatrixIntegral dg A (weight t η B) p' q' c')

theorem eq_weight (g : G) :
    J.integrand g = (Real.exp (η * t g) : ℂ) • I.integrand g := by
  apply tensor_ext _ _ (J.cont g)
  · exact continuous_const.mul (I.cont g)
  intro x y u v
  rw [J.pure]
  change _ * ((Real.exp (η * t g) : ℂ) * B g y v) =
    (Real.exp (η * t g) : ℂ) * I.integrand g (pureTensor x y) (pureTensor u v)
  rw [I.pure,mul_left_comm]

theorem weighted_norm (g : G) (x : CompletedTensor E F) (y : CompletedTensor U V) :
    ‖J.integrand g x y‖ = Real.exp (η * t g) * ‖I.integrand g x y‖ := by
  rw [eq_weight I J]
  change ‖(Real.exp (η * t g) : ℂ) * I.integrand g x y‖ = _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]

def estimate (hc : 0 < c') : Estimate dg t η I.integrand where
  p := p'
  q := q'
  c := c'
  left := J.left
  right := J.right
  pos := hc
  integrable x y := by simpa only [weighted_norm I J] using (J.absolute x y).norm
  bound x y := by simpa only [weighted_norm I J] using J.bound x y

end BMSZ.Theory.GoodAbsolute
