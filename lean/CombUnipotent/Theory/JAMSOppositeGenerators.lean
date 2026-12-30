import CombUnipotent.Theory.JAMSEnvelopingBrackets

/-! # Opposite generators and weight zero in the enveloping algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.Quadratic

theorem enveloping_lower_coroot {f : Family} {n : ℕ} (hc : classicalSize f n) (i j : Fin n) :
    (ι ℂ (projectedUnit hc i i) - ι ℂ (projectedUnit hc j j)) * ι ℂ (projectedUnit hc j i) - ι ℂ
      (projectedUnit hc j i) * (ι ℂ (projectedUnit hc i i) - ι ℂ (projectedUnit hc j j)) =
      -projectedIncrement i j • ι ℂ (projectedUnit hc j i) := by
  have h (k : Fin n) := enveloping_diagonal hc k j i
  have hi := h i
  have hj := h j
  rw [projected_weight_reverse i i j, neg_smul] at hi
  rw [projected_weight_reverse j i j, neg_smul] at hj
  unfold projectedIncrement
  rw [neg_smul, sub_smul]
  rw [sub_mul, mul_sub]
  calc
    _ =
        (ι ℂ (projectedUnit hc i i) * ι ℂ (projectedUnit hc j i) -
          ι ℂ (projectedUnit hc j i) * ι ℂ (projectedUnit hc i i)) -
        (ι ℂ (projectedUnit hc j j) * ι ℂ (projectedUnit hc j i) -
          ι ℂ (projectedUnit hc j i) * ι ℂ (projectedUnit hc j j)) := by
      abel
    _ = _ := by
      rw [hi, hj]
      abel

theorem enveloping_opposite {f : Family} {n : ℕ} (hc : classicalSize f n) (i j : Fin n) :
    ι ℂ (projectedUnit hc i j) * ι ℂ (projectedUnit hc j i) - ι ℂ (projectedUnit hc j i) * ι ℂ
      (projectedUnit hc i j) = oppositeFactor f i j • (ι ℂ (projectedUnit hc i i) - ι ℂ
      (projectedUnit hc j j)) := by
  rw [← gen_lie, projected_opposite, map_smul, map_sub]

theorem enveloping_opposite_weight_zero {f : Family} {n : ℕ} (hc : classicalSize f n) (k i j : Fin
    n) :
    ι ℂ (projectedUnit hc k k) * (ι ℂ (projectedUnit hc i j) * ι ℂ (projectedUnit hc j i)) = (ι
      ℂ (projectedUnit hc i j) * ι ℂ (projectedUnit hc j i)) * ι ℂ (projectedUnit hc k k) := by
  have h := enveloping_diagonal hc k i j
  have h' := enveloping_diagonal hc k j i
  rw [projected_weight_reverse k i j, neg_smul] at h'
  apply sub_eq_zero.mp
  have hrearr :
      ι ℂ (projectedUnit hc k k) * (ι ℂ (projectedUnit hc i j) * ι ℂ (projectedUnit hc j i)) -
          (ι ℂ (projectedUnit hc i j) * ι ℂ (projectedUnit hc j i)) * ι ℂ (projectedUnit hc k k) =
        (ι ℂ (projectedUnit hc k k) * ι ℂ (projectedUnit hc i j) -
            ι ℂ (projectedUnit hc i j) * ι ℂ (projectedUnit hc k k)) * ι ℂ (projectedUnit hc j i) +
          ι ℂ (projectedUnit hc i j) *
            (ι ℂ (projectedUnit hc k k) * ι ℂ (projectedUnit hc j i) -
              ι ℂ (projectedUnit hc j i) * ι ℂ (projectedUnit hc k k)) := by
    simp only [sub_mul, mul_sub, mul_assoc]
    abel
  rw [hrearr, h, h', smul_mul_assoc, mul_neg, mul_smul_comm, add_neg_cancel]

end BMSZ.Theory.Paper.JAMS.Family
