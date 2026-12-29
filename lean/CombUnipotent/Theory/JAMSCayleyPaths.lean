import CombUnipotent.Theory.JAMSCayleyLift
import CombUnipotent.Theory.JAMSMatrixFlow
import CombUnipotent.Theory.JAMSOddGenuine
import CombUnipotent.Theory.JAMSFiniteTranslate

/-! # The lifted one-parameter groups and all operators in signature (1,1) -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open Analysis Orbit UnitaryLift
open scoped Real

variable (cv : Bool)

/-- Transport any path in the real subgroup with the phase fixed to one. -/
def liftedPath (p : ℝ → RealGL 2) (hp : ∀ t, p t ∈ generated) (t : ℝ) : Unitary cv (1, 1) :=
  cayleyLift cv ⟨p t, hp t⟩

theorem lifted_direction {p : ℝ → RealGL 2} (hp : ∀ t, p t ∈ generated)
    (hd : OpenCell.Compact.Direction p) : OpenCell.Compact.Direction (liftedPath cv p hp) :=
  ⟨image_continuous generated p hp _ (cayley_lift_continuous cv) hd.cont,
    image_at_one generated p hp _ hd.zero, image_at_sum generated p hp _ hd.add⟩

theorem lifted_coordinates (p : ℝ → RealGL 2) (hp : ∀ t, p t ∈ generated) (t : ℝ) :
    cayleyInverse * unitaryMatrix (liftedPath cv p hp t) * cayleyBasis = realMatrix (p t) := by
  rw [liftedPath, lift_matrix]
  exact cayley_recovery _

def splitRot := liftedPath cv rotGL rot_mem

def splitTorus := liftedPath cv torusGL torus_mem

def splitLow := liftedPath cv lowGL low_mem

def splitUp := liftedPath cv upGL up_mem

theorem split_rot_direction : OpenCell.Compact.Direction (splitRot cv) :=
  lifted_direction cv rot_mem rot_direction

theorem split_torus_direction : OpenCell.Compact.Direction (splitTorus cv) :=
  lifted_direction cv torus_mem torus_direction

theorem split_low_direction : OpenCell.Compact.Direction (splitLow cv) :=
  lifted_direction cv low_mem low_direction

theorem split_up_direction : OpenCell.Compact.Direction (splitUp cv) :=
  lifted_direction cv up_mem up_direction

theorem split_rot_periodic : Function.Periodic (splitRot cv) (2 * π) :=
  image_periodic generated rotGL rot_mem (cayleyLift cv) (2 * π) rot_periodic

theorem split_torus_height (t : ℝ) (ht : 0 ≤ t) :
    height unitaryMatrix (splitTorus cv t) ≤ 5 * Real.exp t := by
  have hm (u : ℝ) : unitaryMatrix (splitTorus cv u) = cayley (torusGL u) :=
    lift_matrix cv ⟨torusGL u, torus_mem u⟩
  have h := cayley_height t ht
  rw [height, inverse_direction torus_direction] at h
  rw [height, inverse_direction (split_torus_direction cv), hm, hm]
  exact h

theorem lifted_generation (x : ↥generated) :
    cayleyLift cv x ∈ Subgroup.closure (Set.range (splitRot cv) ∪ Set.range (splitLow cv)) :=
  image_generated generated rotGL lowGL rot_mem low_mem rfl (cayleyLift cv) x

/-- Every operator is represented by an element of the algebraically
generated subgroup. This includes both phase choices on the cover. -/
theorem unitary_translates {cv : Bool} {xs : DualPart} {X : Action (Unitary cv (1, 1))}
    (h : SpecialUnitary cv (1, 1) xs X) :
    FiniteTranslates X (Subgroup.closure (Set.range (splitRot cv) ∪ Set.range (splitLow cv)))
      (fun _ : Unit ↦ 1) := by
  refine ⟨⟨(), rfl⟩, fun g ↦ ?_⟩
  obtain ⟨y, hd, hz, hy⟩ := unitary_normalize h (by decide) g
  obtain ⟨x, rfl⟩ := lift_surjective y hd hz
  refine ⟨Equiv.refl Unit, fun _ ↦ ⟨cayleyLift cv x, lifted_generation cv x, ?_⟩⟩
  rw [one_mul, mul_one]
  exact hy.symm

end BMSZ.Theory.Paper.JAMS.RankTwo
