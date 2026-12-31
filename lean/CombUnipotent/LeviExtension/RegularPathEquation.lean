import CombUnipotent.LeviExtension.RegularPathEntry
import CombUnipotent.LeviExtension.RegularPathAction
import CombUnipotent.LeviExtension.RegularPathEval
import CombUnipotent.LeviExtension.RegularOmegaVectorMem
import CombUnipotent.LeviExtension.RegularOmegaVectorPoint
import CombUnipotent.LeviExtension.RegularOmegaPost
import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.RegularOmegaConst
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # Evaluate the regular polynomial entries at the distinguished point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G Ω ι : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    (χ : A →ₐ[ℂ] Ω)
    {M : Type} [AddCommGroup M] [Module ℂ M]
    (T : G → End ℂ M) (x : Ω ⊗[ℂ] M)

/-- Evaluate the regular polynomial entries at the distinguished point. -/
theorem regular_path_equation
    (hT : ∀ m : M, (fun g ↦ T g m) ∈ regular A M)
    (L : ι → ((Ω ⊗[ℂ] M) →ₗ[Ω] Ω))
    (d : ι → Ω)
    (F : MvPolynomial ι ℂ)
    (hF : ∀ g, MvPolynomial.aeval (fun i ↦ L i ((T g).baseChange Ω x) + d i) F = 0) :
    MvPolynomial.aeval (fun i ↦ L i ((regularOperator (regularPointMap χ M) T) x) + d i) F = 0 := by
  let u : ι → G → Ω := fun i g ↦ L i ((T g).baseChange Ω x) + d i
  let v : ι → Ω := fun i ↦ L i ((regularOperator (regularPointMap χ M) T) x) + d i
  have hu : ∀ i, u i ∈ regular A Ω := by
    intro i
    simpa [u] using (regular_path_entry (A := A) T x hT (L i) (d i))
  have hv : ∀ i, regularOmegaPoint χ Ω (u i) = v i := by
    intro i
    simpa [u, v] using (regular_path_action χ T x hT (L i) (d i))
  have hF' : ∀ g, MvPolynomial.aeval (fun i ↦ u i g) F = 0 := by
    intro g
    simpa [u] using hF g
  have h := regular_path_eval χ u hu v hv F hF'
  simpa [v] using h

end BMSZ.Theory.LeviExtension.CompactBase
