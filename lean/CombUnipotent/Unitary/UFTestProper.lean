import CombUnipotent.Unitary.UFTestKernel
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- A nonzero compact projection gives a proper common kernel. -/
theorem compactTestKernel_ne_top (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (hp : P ≠ 0) :
    compactTestKernel U P ≠ ⊤ := by
  intro h
  apply hp
  apply ContinuousLinearMap.ext
  intro v
  have hv : v ∈ compactTestKernel U P := by
    rw [h]
    exact Submodule.mem_top
  have h1 := (compactTestKernel_mem U P v).mp hv 1
  rw [map_one] at h1
  simpa using h1

end BMSZ.Theory.Paper.JAMS
