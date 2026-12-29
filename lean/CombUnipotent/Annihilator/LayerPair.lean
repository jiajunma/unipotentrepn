import CombUnipotent.Annihilator.LayerActions
import CombUnipotent.Annihilator.FiniteGenerators

/-! # Finite-dimensional joint factors retain all Harish-Chandra pair data
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall
open scoped Classical

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F}
  {X : HCModule S} {N : Fibre S.PairAlgebra} {U V : Submodule ℂ X.joint.V}
  (f : Factor X.joint N U V)

variable [FiniteDimensional ℂ N.V]

def finitePair : HCModule S where
  M := { V := N.V, d := layerAlgebra f }
  action := layerCompact f
  generated := generated_of_finite _
  locallyFinite _ := Module.Finite.iff_fg.mp inferInstance
  admissible _ _ := inferInstance
  differential v l t := by
    obtain ⟨w, rfl⟩ := f.surj v
    exact layer_differential f w l t
  compatible := layer_compatible f

/-- Both sets of generators act as they did on the given factor. -/
theorem finitePair_joint : (finitePair f).joint.d = N.d := by
  apply FreeAlgebra.hom_ext
  funext i
  rcases i with a | k
  · exact (finitePair f).joint_left a
  · exact (finitePair f).joint_right k

theorem finitePair_simple (h : N.Simple) : (finitePair f).Simple := by
  apply (finitePair f).joint_simple.mp
  refine ⟨h.1, fun W hw ↦ h.2 W ?_⟩
  rw [← finitePair_joint f]
  exact hw

end BMSZ.Counting.Continuation.AV.Composition
