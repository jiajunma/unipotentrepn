import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- Multiplication gives the composite unitary operator. -/
theorem compactTest_mul_apply (U : G →* (V ≃ₗᵢ[ℂ] V)) (g h : G) (v : V) : U (g*h) v = U g (U h v) := by
  simp only [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]

end BMSZ.Theory.Paper.JAMS
