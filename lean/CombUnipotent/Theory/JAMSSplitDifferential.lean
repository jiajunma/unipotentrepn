import CombUnipotent.Theory.JAMSCayleyPaths
import CombUnipotent.Theory.JAMSConjugatedPath
import CombUnipotent.Theory.JAMSRealTransport
import CombUnipotent.Theory.JAMSLiftedConjugation
import CombUnipotent.Theory.JAMSLiftedConjugationProofs
import CombUnipotent.Theory.JAMSLiftedConjugationIdentities

/-! # The actual differential in Cayley coordinates -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open Analysis InducedUnitary

/-- Both inverses are checked before using the full adjoint action. -/
def cayleyFull : Family.linear.fullGroup 2 :=
  ⟨⟨cayleyBasis, cayleyInverse, cayley_right_inverse, cayley_left_inverse⟩,
    Family.linear_full_group _⟩

variable {cv : Bool}

/-- Only the coordinates of the defining matrices change. -/
def splitMatrix (g : Unitary cv (1, 1)) : Mat 2 :=
  cayleyInverse * unitaryMatrix g * cayleyBasis

theorem split_matrix_lift (x : ↥generated) :
    splitMatrix (cayleyLift cv x) = realMatrix x.val := by
  rw [splitMatrix, lift_matrix, cayley_recovery]

variable {X : Action (Unitary cv (1, 1))}
  {d : Family.linear.U 2 →ₐ[ℂ] Module.End ℂ X.V}

/-- Use the same adjoint automorphism for the derivative and the annihilator. -/
theorem split_differential (hd : Differentiates unitaryMatrix X d)
    (hz : Family.Killed (linearValues [1, 1]) d) :
    ∃ δ : Family.linear.U 2 →ₐ[ℂ] Module.End ℂ X.V, Differentiates splitMatrix X δ ∧
      Family.Killed (linearValues [1, 1]) δ :=
  ⟨_, Family.transport_differential cayleyFull (fun _ ↦ rfl) hd,
    Family.killed_precompose cayleyFull hz⟩

variable {c : ℝ → RealGL 2} {Y : RealTwoMat}

theorem split_matrix_flow (hd : Differentiates splitMatrix X d)
    {u : ℝ → Unitary cv (1, 1)} (hu : OpenCell.Compact.Direction u)
    (he : ∀ t, splitMatrix (u t) = realMatrix (c t)) (hY : Tangent c Y) :
    WeakFlow (fun t ↦ operators X (u t)) (rootAction X d Y) := by
  apply matrix_flow hd u hu (Y.map Complex.ofReal)
  exact transport_real_derivative (fun t ↦ (c t).val) (fun t ↦ splitMatrix (u t)) Y
    (fun t i j ↦ by rw [he]; rfl) hY

theorem lifted_flow (hd : Differentiates splitMatrix X d)
    (hp : ∀ t, c t ∈ generated) (hc : OpenCell.Compact.Direction c) (hY : Tangent c Y) :
    WeakFlow (fun t ↦ operators X (liftedPath cv c hp t)) (rootAction X d Y) := by
  have h := transport_original_path generated (cayleyLift cv) c hp splitMatrix
    realMatrix split_matrix_lift
  exact split_matrix_flow hd (lifted_direction cv hp hc) (congrFun h) hY

theorem lifted_transport [SeparatingDual ℂ X.V] (hd : Differentiates splitMatrix X d)
    (hp : ∀ t, c t ∈ generated) (hc : OpenCell.Compact.Direction c)
    (hY : Tangent c Y) (g : ↥generated) :
    Transports X d (cayleyLift cv g) g.val Y := by
  refine conjugate_flow X (liftedPath cv c hp) (cayleyLift cv g)
    (lifted_flow hd hp hc hY) ?_
  exact split_matrix_flow hd (conjugate_direction (lifted_direction cv hp hc) _)
    (transport_conjugated_path generated (cayleyLift cv) c hp g splitMatrix realMatrix
      split_matrix_lift) (tangent_conjugate hY g.val)

end BMSZ.Theory.Paper.JAMS.RankTwo
