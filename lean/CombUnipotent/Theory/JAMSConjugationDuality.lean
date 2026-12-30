import CombUnipotent.Theory.JAMSFormQuadratic

/-! # The dual basis under conjugation and the projected generators -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic

theorem conjugate_units_dual {n : ℕ} (g : (Mat n)ˣ) (a b : Fin n) :
    (∑ i, ∑ j, (g.val * Matrix.single i j (1 : ℂ) * g.inv) a b • (g.val * Matrix.single j i 1 *
      g.inv)) = Matrix.single b a 1 := by
  have h : (∑ i, ∑ j, (g.val * Matrix.single i j (1 : ℂ) * g.inv) a b •
      Matrix.single j i (1 : ℂ)) = g.inv * Matrix.single b a 1 * g.val := by
    rw [Finset.sum_comm]
    refine Eq.trans ?_ (matrix_unit_expansion (g.inv * Matrix.single b a 1 * g.val))
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [matrix_unit_sandwich, matrix_unit_sandwich, mul_comm]
  rw [conjugate_weighted_sum g (fun i j =>
    (g.val * Matrix.single i j (1 : ℂ) * g.inv) a b), h]
  calc
    g.val * (g.inv * Matrix.single b a 1 * g.val) * g.inv =
        (g.val * g.inv) * Matrix.single b a 1 * (g.val * g.inv) := by
      simp only [mul_assoc]
    _ = Matrix.single b a 1 := by
      simp [g.val_inv]

theorem linear_ordered_contraction {n : ℕ} {R : Type} [Ring R] [Algebra ℂ R] (T : Mat n →ₗ[ℂ] R) (A
    B : Fin n → Fin n → Mat n) (hd : ∀ a b, (∑ i, ∑ j, A i j a b • B i j) = Matrix.single b a 1) :
    (∑ i, ∑ j, T (A i j) * T (B i j)) = ∑ a : Fin n, ∑ b : Fin n, T (Matrix.single a b 1) * T
      (Matrix.single b a 1) := by
  calc
    (∑ i, ∑ j, T (A i j) * T (B i j)) =
        ∑ i, ∑ j, ∑ a, ∑ b,
          A i j a b • (T (Matrix.single a b (1 : ℂ)) * T (B i j)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      refine Finset.sum_congr rfl ?_
      intro j hj
      exact linear_product_expansion T (A i j) (B i j)
    _ = ∑ a, ∑ b, ∑ i, ∑ j,
          A i j a b • (T (Matrix.single a b (1 : ℂ)) * T (B i j)) := by
      exact contraction_sum_swap
        (fun i j a b =>
          A i j a b • (T (Matrix.single a b (1 : ℂ)) * T (B i j)))
    _ = ∑ a : Fin n, ∑ b : Fin n,
          T (Matrix.single a b 1) * T (Matrix.single b a 1) := by
      refine Finset.sum_congr rfl ?_
      intro a ha
      refine Finset.sum_congr rfl ?_
      intro b hb
      rw [linear_second_contraction T (T (Matrix.single a b (1 : ℂ)))
        (fun i j => A i j a b) B, hd a b]

theorem skew_lift_conjugate {f : Family} {n : ℕ} (hc : classicalSize f n) (g : f.fullGroup n) (A :
    Mat n) :
    f.fullAction n g (skewLift hc A) = skewLift hc (g.val.val * A * g.val.inv) := by
  change f.fullAction n g (ι ℂ (matrixSkew hc A)) =
    ι ℂ (matrixSkew hc (g.val.val * A * g.val.inv))
  rw [fullAction_gen, matrix_skew_conjugate hc g A]

end BMSZ.Theory.Paper.JAMS.Family
