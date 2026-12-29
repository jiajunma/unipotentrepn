import CombUnipotent.Annihilator.LayerAdmissible

/-! # Recovery of the Harish-Chandra pair on a simple joint subquotient
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall
open scoped Classical

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F}
  {X : HCModule S} {N : Fibre S.PairAlgebra} {U V : Submodule ℂ X.joint.V}
  (f : Factor X.joint N U V)

def simplePair (h : N.Simple) : HCModule S where
  M := { V := N.V, d := layerAlgebra f }
  action := layerCompact f
  generated := layer_generated f h
  locallyFinite := layer_locally_finite f
  admissible E _ _ _ δ _ := layer_admissible f E δ
  differential v l t := by
    obtain ⟨w, rfl⟩ := f.surj v
    exact layer_differential f w l t
  compatible := layer_compatible f

theorem simplePair_joint (h : N.Simple) : (simplePair f h).joint.d = N.d := by
  apply FreeAlgebra.hom_ext
  funext i
  rcases i with a | k
  · exact (simplePair f h).joint_left a
  · exact (simplePair f h).joint_right k

theorem simplePair_simple (h : N.Simple) : (simplePair f h).Simple := by
  apply (simplePair f h).joint_simple.mp
  refine ⟨h.1, fun W hw ↦ h.2 W ?_⟩
  rw [← simplePair_joint f h]
  exact hw

end BMSZ.Counting.Continuation.AV.Composition
