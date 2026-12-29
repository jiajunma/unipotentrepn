import CombUnipotent.Theory.JAMSQuaternionSkew
import CombUnipotent.Theory.JAMSCompactSignature
import CombUnipotent.Theory.JAMSQuaternionBounds
import CombUnipotent.Theory.JAMSQuaternionBoundsProofs
import CombUnipotent.Theory.JAMSQuaternionBoundsIdentities

/-! # The common compact set in the quaternionic general linear group -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal

open Matrix Family CompactRow Analysis
open scoped Matrix.Norms.Operator

variable {m : ℕ}

theorem quaternion_column_length (A : QuaternionSquare m)
    (ha : star A * A = 1) (j : Fin m) : (∑ i, ‖A i j‖ * ‖A i j‖) = 1 := by
  have h := congrArg (fun q : Quaternion ℝ ↦ q.re) (quaternion_unitary_column A ha j)
  simpa only [quaternion_real_sum, quaternion_star_norm, Quaternion.re_one] using h

theorem quaternion_unitary_compact (m : ℕ) :
    CompactSpace (_root_.unitary (QuaternionSquare m)) := by
  have hb := compact_matrix_box (ι := Fin m)
    (isCompact_closedBall (0 : Quaternion ℝ) 1)
  refine compact_unitary_subset _ hb ?_
  intro A h i j
  have ht := quaternion_column_length A h.1 j
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_column_le (fun k ↦ ‖A k j‖) (fun _ ↦ norm_nonneg _) ht i

def quaternionK (m : ℕ) : Set (QuaternionGL m) :=
  Set.range (_root_.Unitary.toUnits :
    _root_.unitary (QuaternionSquare m) → (QuaternionSquare m)ˣ)

theorem quaternionK_compact (m : ℕ) : IsCompact (quaternionK m) := by
  letI := quaternion_unitary_compact m
  exact ambient_compact

theorem quaternionK_one (m : ℕ) : (1 : QuaternionGL m) ∈ quaternionK m :=
  in_unitary_range 1 (_root_.unitary (QuaternionSquare m)).one_mem

theorem quaternionK_right {x : QuaternionSquare m} (hx : star x = -x)
    (t : ℝ) (k : QuaternionGL m) (hk : k ∈ quaternionK m) :
    k * realUnitExp (t • x) ∈ quaternionK m := by
  refine in_unitary_range _ (unitary_range_mul hk ?_)
  have hs : StarModule ℝ (QuaternionSquare m) := by
    constructor
    intro r y
    apply Matrix.ext
    intro i j
    simp only [Matrix.star_apply, Matrix.smul_apply, star_trivial, Quaternion.star_smul]
  exact @skew_real_exponential (QuaternionSquare m) _ _ _ _
    ⟨continuous_id.matrix_conjTranspose⟩ hs x hx t

/-- An actual one-parameter subgroup and all matrix coordinate derivatives,
with the right translation property on a fixed compact subset. -/
def CompactVelocity (K : Set (QuaternionGL m)) (Z : Mat (m + m)) : Prop :=
  ∃ c : ℝ → QuaternionGL m, OpenCell.Compact.Direction c ∧
    (∀ i j, HasDerivAt (fun t ↦ quaternionMatrix (c t) i j) (Z i j) 0) ∧
    ∀ t, ∀ k ∈ K, k * c t ∈ K

theorem quaternion_exponential_velocity (x : QuaternionSquare m) (hx : star x = -x) :
    CompactVelocity (quaternionK m) (quaternionColumns x) := by
  refine ⟨fun t ↦ realUnitExp (t • x), real_line x, ?_, quaternionK_right hx⟩
  intro i j
  let L : QuaternionSquare m →ₗ[ℝ] ℂ :=
    { toFun := fun a ↦ quaternionColumns a i j
      map_add' := fun a b ↦ by rw [quaternion_columns_add, Matrix.add_apply]
      map_smul' := fun t a ↦ by rw [quaternion_columns_smul, Matrix.smul_apply]; rfl }
  exact direction_coordinate (real_exp_deriv x) L.toContinuousLinearMap

theorem compact_velocity_of_paired {Z : Mat (m + m)} (h : pairedStar Z = Z ∧ Zᴴ = -Z) :
    CompactVelocity (quaternionK m) Z := by
  obtain ⟨x, rfl, hx⟩ := paired_skew_lift Z h
  exact quaternion_exponential_velocity x hx

/-- The compact set is common to both families and all ordered pairs. -/
theorem quaternion_compact_paths (m : ℕ) :
    ∃ K : Set (QuaternionGL m), IsCompact K ∧ 1 ∈ K ∧ ∀ i j : Fin (m + m),
      CompactVelocity K (compactP (exchange m) polarity singleEntry i j) ∧
      CompactVelocity K (compactQ (exchange m) polarity singleEntry i j) :=
  ⟨quaternionK m, quaternionK_compact m, quaternionK_one m, fun i j ↦
    ⟨compact_velocity_of_paired (compactP_real i j),
      compact_velocity_of_paired (compactQ_real i j)⟩⟩

end BMSZ.Theory.Paper.JAMS.Minimal
