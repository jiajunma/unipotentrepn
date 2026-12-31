import CombUnipotent.LeviExtension.AmbientPathEntry
import CombUnipotent.LeviExtension.AmbientPathLift
import CombUnipotent.LeviExtension.GeometricReadBaseChange
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # The ambient path read expands to the stated affine expression -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct
variable {Ω M U ι : Type} [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup U] [Module ℂ U]
    (T : End ℂ M) (S : End ℂ U) (j : U →ₗ[ℂ] M)
    (x : M) (y : U) (L : ι → Dual ℂ M) (d e : ι → ℂ)

/-- The ambient path read expands to the stated affine expression. -/
theorem ambient_path_time (c : Ω) :
    (fun i ↦
      geometricRead Ω (L i)
        (T.baseChange Ω
          (c • ((1 : Ω) ⊗ₜ[ℂ] x) +
            j.lTensor Ω
              ((S.baseChange Ω) ((1 : Ω) ⊗ₜ[ℂ] y)))) +
        (algebraMap ℂ Ω (d i) + c * algebraMap ℂ Ω (e i))) =
    (fun i ↦
      algebraMap ℂ Ω (L i (T (j (S y))) + d i) +
        c * algebraMap ℂ Ω (L i (T x) + e i)) := by
  funext i
  have hsmul :
      geometricRead Ω (L i)
          (c • T.baseChange Ω ((1 : Ω) ⊗ₜ[ℂ] x)) =
        c * geometricRead Ω (L i)
          (T.baseChange Ω ((1 : Ω) ⊗ₜ[ℂ] x)) := by
    change read (L i)
        (c • T.baseChange Ω ((1 : Ω) ⊗ₜ[ℂ] x)) =
      c * read (L i) (T.baseChange Ω ((1 : Ω) ⊗ₜ[ℂ] x))
    exact read_smul (L i) c _
  have hlin :
      geometricRead Ω (L i)
          (T.baseChange Ω
            (c • ((1 : Ω) ⊗ₜ[ℂ] x) +
              j.lTensor Ω ((S.baseChange Ω) ((1 : Ω) ⊗ₜ[ℂ] y)))) =
        c * geometricRead Ω (L i)
              (T.baseChange Ω ((1 : Ω) ⊗ₜ[ℂ] x)) +
          geometricRead Ω (L i)
            (T.baseChange Ω
              (j.lTensor Ω ((S.baseChange Ω) ((1 : Ω) ⊗ₜ[ℂ] y)))) := by
    rw [map_add, map_smul, map_add, hsmul]
  rw [hlin, ambient_path_entry, ambient_path_lift]
  simp only [map_add]
  ring

end BMSZ.Theory.LeviExtension.CompactBase
