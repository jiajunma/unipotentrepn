import CombUnipotent.Theory.JAMSProjectedBrackets

/-! # The reflected generators in the enveloping algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic

theorem enveloping_coroot {f : Family} {n : ℕ} (hc : classicalSize f n) (i j : Fin n) :
    (ι ℂ (projectedUnit hc i i) - ι ℂ (projectedUnit hc j j)) * ι ℂ (projectedUnit hc i j) - ι ℂ
      (projectedUnit hc i j) * (ι ℂ (projectedUnit hc i i) - ι ℂ (projectedUnit hc j j)) =
      projectedIncrement i j • ι ℂ (projectedUnit hc i j) := by
  have eqi := gen_lie (projectedUnit hc i i) (projectedUnit hc i j)
  have eqj := gen_lie (projectedUnit hc j j) (projectedUnit hc i j)
  rw [projected_diagonal, map_smul] at eqi eqj
  have hinc : projectedIncrement i j =
      projectedWeight i i j - projectedWeight j i j := rfl
  rw [hinc, sub_smul, eqi, eqj, sub_mul, mul_sub]
  abel

theorem enveloping_diagonal {f : Family} {n : ℕ} (hc : classicalSize f n) (k i j : Fin n) :
    ι ℂ (projectedUnit hc k k) * ι ℂ (projectedUnit hc i j) - ι ℂ (projectedUnit hc i j) * ι ℂ
      (projectedUnit hc k k) = projectedWeight k i j • ι ℂ (projectedUnit hc i j) := by
  rw [← gen_lie, projected_diagonal, map_smul]

theorem enveloping_diagonal_rev {f : Family} {n : ℕ} (hc : classicalSize f n) (i : Fin n) :
    ι ℂ (projectedUnit hc i.rev i.rev) = -ι ℂ (projectedUnit hc i i) := by
  rw [projected_diagonal_rev, map_neg]

theorem enveloping_positive_coroot {f : Family} {n : ℕ} (hc : classicalSize f n) {i j : Fin n} (hij
    : i ≠ j) :
    ∃ m : ℕ, 0 < m ∧ (ι ℂ (projectedUnit hc i i) - ι ℂ (projectedUnit hc j j)) * ι ℂ
      (projectedUnit hc i j) - ι ℂ (projectedUnit hc i j) * (ι ℂ (projectedUnit hc i i) - ι ℂ
      (projectedUnit hc j j)) = (m : ℂ) • ι ℂ (projectedUnit hc i j) := by
  obtain ⟨m, hm, he⟩ := projected_coroot_positive hij
  refine ⟨m, hm, ?_⟩
  rw [← he, projectedIncrement, sub_smul]
  have h (k : Fin n) :
      projectedWeight k i j • ι ℂ (projectedUnit hc i j) =
        ι ℂ (projectedUnit hc k k) * ι ℂ (projectedUnit hc i j) -
          ι ℂ (projectedUnit hc i j) * ι ℂ (projectedUnit hc k k) := by
    rw [← gen_lie, projected_diagonal hc, map_smul]
  rw [h i, h j, sub_mul, mul_sub]
  abel

end BMSZ.Theory.Paper.JAMS.Family
