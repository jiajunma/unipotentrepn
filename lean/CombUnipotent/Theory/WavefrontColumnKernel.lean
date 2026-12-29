import CombUnipotent.Theory.WavefrontColumnProfiles
import CombUnipotent.Analysis.OpenCellGeometryKernels

/-! # Translation profiles of a compact kernel -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.QuotientDual

theorem translate_profiles {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {κ : H → ℂ} (hc : Continuous κ) (hf : FiniteKernel κ) :
    FiniteProfiles (fun a z ↦ κ (z*a)) := by
  refine ⟨Kernels.span κ,hf,?_,Kernels.translate κ⟩
  intro f h
  induction h using Submodule.span_induction with
  | mem f h => obtain ⟨a,rfl⟩ := h; exact hc.comp (continuous_id.mul continuous_const)
  | zero => exact continuous_const
  | add _ _ _ _ h g => exact h.add g
  | smul _ _ _ h => exact continuous_const.smul h

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
