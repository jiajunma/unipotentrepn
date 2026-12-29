import CombUnipotent.Theory.JAMSCommonWeight
import CombUnipotent.Theory.JAMSCommonWeightProofs
import CombUnipotent.Theory.JAMSCommonWeightIdentities
import CombUnipotent.Theory.JAMSRootString
import CombUnipotent.Theory.JAMSRootStringProofs
import CombUnipotent.Theory.JAMSRootStringIdentities
import CombUnipotent.Theory.JAMSWeightSquare
import CombUnipotent.Theory.JAMSWeightSquareProofs
import CombUnipotent.Theory.JAMSWeightSquareIdentities
import CombUnipotent.Theory.JAMSQuadraticAction

/-! # A highest vector on a finite-dimensional space for the matrix relations -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Highest

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The weight of a nonzero vector annihilated by all strictly upper entries. -/
def TopWeight (X : Fin n → Fin n → Module.End ℂ V) (μ : Fin n → ℂ) (v : V) : Prop :=
  v ≠ 0 ∧ (∀ i, X i i v = μ i • v) ∧ ∀ i j, i < j → X i j v = 0

variable {X : Fin n → Fin n → Module.End ℂ V} {μ : Fin n → ℂ} {v : V}

theorem highest_vector [FiniteDimensional ℂ V] [Nontrivial V] (hr : Relations X) :
    ∃ μ v, TopWeight X μ v := by
  let H := fun i ↦ X i i
  let T := {a : Fin n → ℂ | ∃ w : V, w ≠ 0 ∧ ∀ i, H i w = a i • w}
  let height := fun a : Fin n → ℂ ↦ ∑ k : Fin n, -(k.val : ℝ) * (a k).re
  have ht : T.Nonempty := simultaneous_weight H (diagonal_commute X hr)
  obtain ⟨a, ⟨w, hw, he⟩, hm⟩ := weight_maximum T (finite_weights H) ht height
  refine ⟨a, w, hw, he, ?_⟩
  intro i j hij
  by_contra hn
  let b := fun k ↦ a k + (if k = i then 1 else 0) - (if k = j then 1 else 0)
  have hb : b ∈ T := by
    refine ⟨X i j w, hn, fun k ↦ ?_⟩
    exact weight_raise i j (H k) (X i j) k (a k) w (he k) (diagonal_root X hr k i j)
  exact (height_increases a i j hij).not_ge (hm b hb)

theorem integral_difference [FiniteDimensional ℂ V]
    (hr : Relations X) (hw : TopWeight X μ v) (i j : Fin n) (hij : i < j) :
    ∃ m : ℕ, μ i - μ j = m := by
  obtain ⟨he, hf⟩ := coroot_brackets X hr i j hij.ne
  exact primitive_difference (X i i - X j j) (X i j) (X j i) v _ hw.1
    (diagonal_difference _ _ v _ _ (hw.2.1 i) (hw.2.1 j)) (hw.2.2 i j hij)
    (opposite_roots X hr i j) he hf

theorem highest_scalar (hr : Relations X) (hw : TopWeight X μ v) :
    (∑ i, ∑ j, X i j (X j i v)) = Quadratic.eigenvalue μ • v := by
  let x := fun i j ↦ X i j (X j i v)
  have hd : ∀ i, x i i = μ i ^ 2 • v :=
    fun i ↦ diagonal_square (X i i) v _ (hw.2.1 i)
  have hp : ∀ i j, i < j → x i j + x j i = (μ i - μ j) • v := by
    intro i j hij
    exact paired_product (X i i - X j j) (X i j) (X j i) v _
      (diagonal_difference _ _ v _ _ (hw.2.1 i) (hw.2.1 j))
      (hw.2.2 i j hij) (opposite_roots X hr i j)
  change (∑ i, ∑ j, x i j) = _
  rw [Quadratic.upper_triangle_sum x, weight_diagonal_sum μ x v hd,
    weight_pair_sum μ x v hp, ← add_smul]
  rfl

theorem highest_nonnegative [FiniteDimensional ℂ V]
    (hr : Relations X) (hw : TopWeight X μ v) (hz : ∑ i, X i i v = 0) :
    0 ≤ (Quadratic.eigenvalue μ).re := by
  have hsum := weight_sum_zero (fun i ↦ X i i) μ v hw.1 hw.2.1 hz
  have hd := integral_difference hr hw
  have hreal := weight_real μ hsum (imaginary_equal μ hd)
  rw [Quadratic.eigenvalue, Complex.add_re]
  exact add_nonneg (square_sum_nonneg μ hreal)
    (difference_sum_nonneg μ (ordered_difference μ hd))

end BMSZ.Theory.Paper.JAMS.Highest
