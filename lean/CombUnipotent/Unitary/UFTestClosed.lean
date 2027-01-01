import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- The common kernel is a closed complex subspace. -/
theorem compactTestKernel_closed (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) : IsClosed (compactTestKernel U P : Set V) := by
  rw [compactTestKernel, Submodule.coe_iInf]
  exact isClosed_iInter fun g =>
    ContinuousLinearMap.isClosed_ker
      (P.comp (U g).toLinearIsometry.toContinuousLinearMap)

end BMSZ.Theory.Paper.JAMS
