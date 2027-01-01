import CombUnipotent.CountingProof.HeckeRightType

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation Wreath JInduction
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- Averaging computes the occurrence multiplicity. -/
theorem cellMultiplicity_mean [Fintype W] [FiniteDimensional ℂ V]
    (d : Basis W ℂ (W → ℂ)) (o : W) (X : Representation ℂ W V) :
    (cellMultiplicity d o X : ℂ) =
      mean (fun g : W => (rightCell d o).character g * X.character g⁻¹) := by
  unfold cellMultiplicity
  exact mean_hom X (rightCell d o)

end BMSZ.Counting.Hecke
