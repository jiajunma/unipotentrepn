import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.LeviExtension.OrbitLayerVector

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A B S C D M : Type} [CommRing A] [CommRing B] [CommRing S] [CommRing C]
    [CommRing D] [AddCommGroup M]

/-- A basis over a chart descends along a bijective orbit section. -/
theorem section_basis [Algebra S C] [Module S M] [Module C M] [IsScalarTower S C M] (h : Function.Bijective (algebraMap S C)) (d : ℕ) (hb : Nonempty (Basis (Fin d) C M)) : Nonempty (Basis (Fin d) S M) := by
  rcases hb with ⟨b⟩
  rcases section_vector (S := S) (C := C) h d with ⟨e⟩
  exact ⟨(Pi.basisFun S (Fin d)).map (((b.equivFun.restrictScalars S).trans e.symm).symm)⟩

end BMSZ.Theory.LeviExtension.Effective
