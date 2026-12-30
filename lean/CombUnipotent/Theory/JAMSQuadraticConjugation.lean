import CombUnipotent.Theory.JAMSConjugationDuality

/-! # The ordered contraction under the full group action -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic

theorem quadratic_conjugation {n : ℕ} {R : Type} [Ring R] [Algebra ℂ R] (T : Mat n →ₗ[ℂ] R) (g :
    (Mat n)ˣ) :
    (∑ i : Fin n, ∑ j : Fin n, T (g.val * Matrix.single i j 1 * g.inv) * T (g.val *
      Matrix.single j i 1 * g.inv)) = ∑ i : Fin n, ∑ j : Fin n, T (Matrix.single i j 1) * T
      (Matrix.single j i 1) := by
  exact linear_ordered_contraction T
    (fun i j ↦ g.val * Matrix.single i j 1 * g.inv)
    (fun i j ↦ g.val * Matrix.single j i 1 * g.inv)
    (conjugate_units_dual g)

theorem quadratic_full_action {f : Family} {n : ℕ} (hc : classicalSize f n) (g : f.fullGroup n) :
    f.fullAction n g (formQuadratic hc) = ∑ i : Fin n, ∑ j : Fin n, skewLift hc (g.val.val *
      Matrix.single i j 1 * g.val.inv) * skewLift hc (g.val.val * Matrix.single j i 1 *
      g.val.inv) := by
  simp only [formQuadratic, map_sum, map_mul, skew_lift_conjugate hc g]

end BMSZ.Theory.Paper.JAMS.Family
