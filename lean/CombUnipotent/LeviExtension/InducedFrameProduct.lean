import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix
open scoped Classical Topology ComplexConjugate

variable {κ ι : Type} [Fintype κ]

/-- Real-parameter derivative of each entry of a matrix product. -/
theorem frame_product_derivative (F : ℝ → Matrix κ κ ℂ) (J : ℝ → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (W : Matrix κ κ ℂ) (hF : ∀ a b : κ, HasDerivAt (fun t : ℝ => F t a b) (U a b) 0) (hJ : ∀ a b : κ, HasDerivAt (fun t : ℝ => J t a b) (W a b) 0) (i j : κ) : HasDerivAt (fun t : ℝ => (F t * J t) i j) ((U * J 0 + F 0 * W) i j) 0 := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum (u := Finset.univ)
  intro k hk
  exact (hF i k).mul (hJ k j)

end BMSZ.Theory.LeviExtension
