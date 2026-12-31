import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A B S C D M : Type} [CommRing A] [CommRing B] [CommRing S] [CommRing C]
    [CommRing D] [AddCommGroup M]

/-- Tensoring from a component and tensoring directly yield the same indexed basis. -/
theorem section_component [Algebra A D] [Algebra D C] [Algebra A C]
    [IsScalarTower A D C] [Module A M] (d : ℕ)
    (hb : Nonempty (Basis (Fin d) C (C ⊗[D] (D ⊗[A] M)))) :
    Nonempty (Basis (Fin d) C (C ⊗[A] M)) := by
  obtain ⟨b⟩ := hb
  exact ⟨b.map (TensorProduct.AlgebraTensorModule.cancelBaseChange A D C C M)⟩

end BMSZ.Theory.LeviExtension.Effective
