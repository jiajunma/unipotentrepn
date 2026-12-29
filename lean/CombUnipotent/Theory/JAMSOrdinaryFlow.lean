import CombUnipotent.Theory.JAMSCompactPart
import CombUnipotent.Theory.JAMSUnitaryColumns
import CombUnipotent.Theory.JAMSUnitaryLines
import CombUnipotent.Theory.JAMSMatrixFlow
import CombUnipotent.Theory.JAMSQuaternionBoundsIdentities
import CombUnipotent.Theory.JAMSOrdinaryCoordinates
import CombUnipotent.Theory.JAMSOrdinaryCoordinatesProofs
import CombUnipotent.Theory.JAMSOrdinaryCoordinatesIdentities

/-! # Compact exponential lines on the original ordinary unitary group -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal

open Matrix Family Analysis InducedUnitary Orbit RankTwo PolarPath
open UnitaryFock UnitaryFock.Covariant UnitaryFock.Covariant.Signature
open UnitaryFock.Opposition
open scoped Matrix.Norms.Operator Real

variable {z : Signs} {X : Action (Unitary false z)}
  {d : Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V}

/-- Record an actual path, its compact lift at every time and the weak
derivatives on the original space. Only a coordinate circle needs a return. -/
def OrdinaryFlow (X : Action (Unitary false z)) (A : Module.End ℂ X.V)
    (circle : Prop) : Prop :=
  ∃ c : ℝ → Unitary false z, OpenCell.Compact.Direction c ∧
    (∀ t, ∃ k, c t = includeCompact (false, z) k) ∧
    WeakFlow (fun t ↦ operators X (c t)) A ∧ (circle → c (2 * π) = 1)

def blockAction (X : Action (Unitary false z))
    (d : Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V) :
    Sq (false, z) →ₗ[ℂ] Module.End ℂ X.V :=
  (matrixAction X d).comp
    (Matrix.reindexLinearEquiv ℂ ℂ finSumFinEquiv finSumFinEquiv).toLinearMap

theorem block_entry (i j : Axis (false, z)) :
    blockAction X d (single i j 1) =
      d (Quadratic.generator (finSumFinEquiv i) (finSumFinEquiv j)) := by
  change matrixAction X d (Matrix.reindex finSumFinEquiv finSumFinEquiv (single i j 1)) = _
  rw [entry_reindex]
  rfl

theorem ordinary_identity {x : Unitary false z} (h : projection (false, z) x = 1) :
    x = 1 := by
  apply group_ext
  · rw [map_one, h]
  · rw [map_one]
    exact phase_eq x

theorem positive_skew_line (A : Sq (false, z)) (h : Aᴴ = -A) (t : ℝ) :
    (realUnitExp (t • A)).valᴴ * (realUnitExp (t • A)).val = 1 := by
  have hs : StarModule ℝ (Sq (false, z)) := by
    constructor
    intro r y
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul]
  have hu := @skew_real_exponential (Sq (false, z)) _ _ _ _
    ⟨continuous_id.matrix_conjTranspose⟩ hs A h t
  exact hu.1

theorem ordinary_flow_of_skew (hd : Differentiates unitaryMatrix X d)
    (A : Sq (false, z)) (ha : Aᴴ = -A)
    (hc : metric (false, z) * A = A * metric (false, z))
    {p : Prop} (hr : p → NormedSpace.exp ((2 * π : ℝ) • A) = 1) :
    OrdinaryFlow X (blockAction X d A) p := by
  have h : formSkew (false, z) A := by rw [formSkew, ha, neg_neg, hc]
  obtain ⟨c, hdir, hm, _⟩ := skew_exp_lift h
  refine ⟨c, hdir, ?_, ?_, ?_⟩
  · intro t
    apply in_compact_part
    rw [hm]
    exact positive_skew_line A ha t
  · apply matrix_flow hd c hdir (unitaryColumns false z A)
    intro i j
    let L : Sq (false, z) →ₗ[ℝ] ℂ :=
      { toFun := fun a ↦ unitaryColumns false z a i j
        map_add' := by intros; simp [Matrix.add_apply]
        map_smul' := by intros; simp [Matrix.smul_apply] }
    have he (t : ℝ) : unitaryMatrix (c t) = unitaryColumns false z (realUnitExp (t • A)).val :=
      congrArg (unitaryColumns false z) (hm t)
    simp_rw [he]
    exact direction_coordinate (real_exp_deriv A) L.toContinuousLinearMap
  · intro hp
    apply ordinary_identity
    rw [hm]
    exact hr hp

end BMSZ.Theory.Paper.JAMS.Minimal
