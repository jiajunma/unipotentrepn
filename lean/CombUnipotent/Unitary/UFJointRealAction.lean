import CombUnipotent.Unitary.UFJointReal
import CombUnipotent.Unitary.UFJointModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K E F X Y W V : Type} [Group K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The real action agrees with the given complex action on every group element. -/
theorem paired_orbit_real_action (U : K →* (V ≃ₗᵢ[ℂ] V)) : ∃ R : K →* (V ≃ₗᵢ[ℝ] V), ∀ k x, R k x = U k x := by
  classical
  choose A hA using fun k => paired_orbit_real (U k)
  refine ⟨{ toFun := A, map_one' := ?_, map_mul' := ?_ }, ?_⟩
  · apply LinearIsometryEquiv.ext
    intro x
    change A 1 x = x
    calc
      A 1 x = U 1 x := hA 1 x
      _ = (1 : V ≃ₗᵢ[ℂ] V) x := by rw [map_one U]
      _ = x := rfl
  · intro k l
    apply LinearIsometryEquiv.ext
    intro x
    change A (k * l) x = A k (A l x)
    calc
      A (k * l) x = U (k * l) x := hA (k * l) x
      _ = (U k * U l) x := by rw [map_mul U]
      _ = U k (U l x) := rfl
      _ = A k (U l x) := (hA k (U l x)).symm
      _ = A k (A l x) := congrArg (fun z => A k z) (hA l x).symm
  · intro k x
    exact hA k x

end BMSZ.Theory.Paper.JAMS
