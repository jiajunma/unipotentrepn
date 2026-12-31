import CombUnipotent.LeviExtension.RegularOmegaVectorMem
import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.RegularPathBase
import CombUnipotent.LeviExtension.RegularOmegaVectorPoint
import CombUnipotent.LeviExtension.RegularOmegaPost
import CombUnipotent.LeviExtension.RegularOmegaConst
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # Postcomposition and addition by a constant preserve regularity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G Ω ι : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    (χ : A →ₐ[ℂ] Ω)
    {M : Type} [AddCommGroup M] [Module ℂ M]
    (T : G → End ℂ M) (x : Ω ⊗[ℂ] M)

/-- Postcomposition and addition by a constant preserve regularity. -/
theorem regular_path_entry (hT : ∀ m : M, (fun g ↦ T g m) ∈ regular A M)
    (L : (Ω ⊗[ℂ] M) →ₗ[Ω] Ω) (d : Ω) :
    (fun g ↦ L ((T g).baseChange Ω x) + d) ∈ regular A Ω := by
  have hf : (fun g ↦ (T g).baseChange Ω x) ∈ regular A (Ω ⊗[ℂ] M) :=
    regular_omega_vector_mem (A := A) T hT x
  have hL : (fun g ↦ L ((T g).baseChange Ω x)) ∈ regular A Ω := by
    simpa using regular_post hf (L.restrictScalars ℂ)
  have hd : (fun _ : G ↦ d) ∈ regular A Ω := regular_path_base (A := A) d
  change ((fun g ↦ L ((T g).baseChange Ω x)) + (fun _ : G ↦ d)) ∈ regular A Ω
  exact (regular A Ω).add_mem hL hd

end BMSZ.Theory.LeviExtension.CompactBase
