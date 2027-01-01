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

/-- A unit remains a unit after component base change. -/
theorem slice_unit (P : Ideal A) [P.IsPrime]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [Algebra (A ⧸ P) C] [IsScalarTower A (A ⧸ P) C]
    (r : A) (hr : IsUnit (algebraMap A B r)) :
    IsUnit (algebraMap (A ⧸ P) C (Ideal.Quotient.mk P r)) := by
  have h : IsUnit (algebraMap A C r) := by
    rw [IsScalarTower.algebraMap_apply A B C r]
    exact hr.map (algebraMap B C)
  change IsUnit (algebraMap (A ⧸ P) C (algebraMap A (A ⧸ P) r))
  rw [← IsScalarTower.algebraMap_apply A (A ⧸ P) C r]
  exact h

end BMSZ.Theory.LeviExtension.Effective
