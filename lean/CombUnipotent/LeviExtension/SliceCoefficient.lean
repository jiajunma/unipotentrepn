import CombUnipotent.LeviExtension.SpreadLayerFamily
import CombUnipotent.LeviExtension.SpreadLayerOpen

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A D B C S M : Type} [CommRing A] [CommRing D] [CommRing B] [CommRing C]
    [CommRing S] [AddCommGroup M] [Module A M]
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 300000

/-- The component acts through a compatible quotient algebra. -/
theorem slice_coefficient [Algebra A C] (P : Ideal A)
    (h : ∀ x ∈ P, algebraMap A C x = 0) :
    ∃ a : Algebra (A ⧸ P) C, @IsScalarTower A (A ⧸ P) C _ a.toSMul _ := by
  letI a : Algebra (A ⧸ P) C :=
    (Ideal.Quotient.lift P (algebraMap A C) h).toAlgebra
  refine ⟨a, ?_⟩
  apply IsScalarTower.of_algebraMap_eq
  intro x
  rfl

end BMSZ.Theory.LeviExtension.Effective
