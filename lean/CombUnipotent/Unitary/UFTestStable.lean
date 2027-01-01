import CombUnipotent.Unitary.UFTestKernel
import CombUnipotent.Unitary.UFTestAction
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- Every unitary translate preserves the common kernel. -/
theorem compactTestKernel_stable (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (g : G) (v : V) (hv : v ∈ compactTestKernel U P) : U g v ∈ compactTestKernel U P := by
  rw [compactTestKernel_mem] at hv ⊢
  intro h
  rw [← compactTest_mul_apply U h g v]
  exact hv (h * g)

end BMSZ.Theory.Paper.JAMS
