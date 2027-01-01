import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- The common kernel is characterized pointwise. -/
theorem compactTestKernel_mem (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (v : V) :
    v ∈ compactTestKernel U P ↔ ∀ g : G, P (U g v) = 0 := by
  rw [compactTestKernel, Submodule.mem_iInf]
  constructor
  · intro h g
    exact LinearMap.mem_ker.mp (h g)
  · intro h g
    exact LinearMap.mem_ker.mpr (h g)

end BMSZ.Theory.Paper.JAMS
