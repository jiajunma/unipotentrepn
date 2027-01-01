import CombUnipotent.Unitary.UFIsomModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical ComplexConjugate InnerProductSpace

variable {K I V : Type} [Group K] [TopologicalSpace K] [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Applying one linear isometry to all columns commutes with mixing. -/
theorem mixColumns_map (L : V ≃ₗᵢ[ℂ] V) (M : Matrix I I ℂ) (x : I → V) (i : I) :
    mixColumns M (fun j => L (x j)) i = L (mixColumns M x i) := by
  simp only [mixColumns, map_sum, map_smul]

end BMSZ.Theory.Paper.JAMS
