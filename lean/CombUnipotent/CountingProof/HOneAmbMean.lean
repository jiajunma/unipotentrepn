import CombUnipotent.CountingProof.HeckeAmbientTypes

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

variable {H G C V Z : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

/-- Express the ambient multiplicity as a character average. -/
theorem ambientMultiplicity_mean [Fintype C] [Fintype H] [FiniteDimensional ℂ V]
    (φ : H →* G) (e : C × H ≃ G) (d : Basis H ℂ (H → ℂ)) (o : C × H)
    (X : Representation ℂ H V) :
    (ambientMultiplicity φ e d o X : ℂ) =
      mean (fun h : H => (ambientRight φ e d o).character h * X.character h⁻¹) := by
  unfold ambientMultiplicity
  exact mean_hom X (ambientRight φ e d o)

end BMSZ.Counting.Hecke
