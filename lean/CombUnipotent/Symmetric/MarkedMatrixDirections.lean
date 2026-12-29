import CombUnipotent.Symmetric.MarkedCircleLift
import CombUnipotent.Symmetric.MarkedCartanFlag

/-! # Velocities of the greatest compact subgroups in adapted bases -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Standard _root_.BMSZ.Counting.Symmetric.Marked.Frame Cartan

variable {n : ℕ} {x : Marked n} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {B : Basis (Fin n) ℂ W}

theorem LinearFrame.linear_coordinates {q : Bool} {X : LinearData q W}
    (h : x.LinearFrame X B) :
    letI := matrixTopology B
    CircleCoordinates X.group.subtype 1
      (((x.circleGroup false).map h.linearEquiv.toMonoidHom).map
        (lineGroup B X.group.subtype).subtype) B x false := by
  let := matrixTopology B
  rw [Subgroup.map_map]
  exact ordinary_coordinates _ _ _ _ (continuous_subtypeVal.comp h.linear_homeomorph.continuous)
    h.linear_apply (fun _ ↦ rfl)

theorem UnitaryFrame.unitary_coordinates {X : UnitaryData W} (h : x.UnitaryFrame X B) :
    letI := matrixTopology B
    CircleCoordinates X.group.subtype 1
      (((x.circleGroup true).map h.unitaryEquiv.toMonoidHom).map
        (lineGroup B X.group.subtype).subtype) B x true := by
  let := matrixTopology B
  rw [Subgroup.map_map]
  exact ordinary_coordinates _ _ _ _ (continuous_subtypeVal.comp h.unitary_homeomorph.continuous)
    h.unitary_apply (fun _ ↦ rfl)

attribute [local instance 100] LieRing.ofAssociativeRing

theorem Cartan.CircleCoordinates.imaginary_iff {G V : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {C : Basis (Fin n) ℂ V}
    {ρ : G →* V ≃ₗ[ℂ] V} {φ : G →* ℂ} {K : Subgroup G} {u : Bool}
    (h : CircleCoordinates ρ φ K C x u) (a : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    ((roots C a).coroot (root C i j)).val ∈ complexTangent ρ φ K ↔ x.imaginary u i j := by
  rw [roots_coroot]
  exact h.coroot_mem_iff hij

end BMSZ.Counting.Symmetric.Marked
