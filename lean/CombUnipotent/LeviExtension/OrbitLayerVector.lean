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

/-- A bijective scalar map gives coordinatewise equivalences on finite powers. -/
theorem section_vector [Algebra S C] (h : Function.Bijective (algebraMap S C)) (d : ℕ) : Nonempty ((Fin d → S) ≃ₗ[S] (Fin d → C)) := by
  let e : S ≃ₗ[S] C := LinearEquiv.ofBijective (Algebra.linearMap S C) h
  exact ⟨LinearEquiv.piCongrRight (fun _ : Fin d => e)⟩

end BMSZ.Theory.LeviExtension.Effective
