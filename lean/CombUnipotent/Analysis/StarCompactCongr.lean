import CombUnipotent.Analysis.StarExactIrreducible

/-! # Changing a full lift by a tensor identification -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open Topology


variable {H E X : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousConstSMul ℂ X]
  {a : H → E →L[ℂ] E} {b : H → X →L[ℂ] X}

theorem full_congr (u : X ≃L[ℂ] E) (hu : ∀ h x, u (b h x) = a h (u x)) :
    ∃ e : Full a ≃L[ℂ] Full b, ∀ x, e (proj a (u x)) = proj b x := by
  let c := fun _ : Unit ↦ ContinuousLinearMap.id ℂ E
  let d := fun _ : Unit ↦ ContinuousLinearMap.id ℂ X
  have A := (canonical_stage a c (fun _ _ _ ↦ rfl)).precompose (b' := d) u hu
    (fun _ _ ↦ rfl)
  obtain ⟨e,he,_⟩ := A.iso (fun _ _ _ ↦ rfl)
  refine ⟨e.symm,fun x ↦ ?_⟩
  apply e.injective
  rw [e.apply_symm_apply]
  exact (he x).symm
end BMSZ.Analysis.StarExact
