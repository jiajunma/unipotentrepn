import CombUnipotent.JInduction.JSupportCoordinates
import CombUnipotent.JInduction.JSupportApply
import CombUnipotent.JInduction.JSupportModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι I U V Z W : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- A map on the coordinate product splits over the individual actions. -/
theorem column_sample_components [Fintype ι] (S : Representation ℂ G Z) (c : ι → MonoidAlgebra ℂ G) (F : (ι → Z) →ₗ[ℂ] Z) : ∃ A : ι → Module.End ℂ Z, F.comp (columnSamples S c) = (∑ j : ι, (A j).comp (S.asAlgebraHom (c j))) := by
  classical
  refine ⟨fun j => F.comp (LinearMap.single ℂ (fun _ : ι => Z) j), ?_⟩
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply, LinearMap.sum_apply]
  calc
    F (columnSamples S c z) =
        F (∑ j : ι, LinearMap.single ℂ (fun _ : ι => Z) j (columnSamples S c z j)) := by
      rw [column_reconstruct_pi]
    _ = ∑ j : ι, F (LinearMap.single ℂ (fun _ : ι => Z) j (columnSamples S c z j)) := by
      rw [map_sum]
    _ = ∑ j : ι, F (LinearMap.single ℂ (fun _ : ι => Z) j (S.asAlgebraHom (c j) z)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [column_samples_apply]

end BMSZ.Counting.JInduction
