import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.LeviExtension.OrbitLayerInjective
import CombUnipotent.LeviExtension.OrbitLayerSurjective

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A B S C D M : Type} [CommRing A] [CommRing B] [CommRing S] [CommRing C]
    [CommRing D] [AddCommGroup M]

/-- Residue generation and separation of scalars identify the reduced section map. -/
theorem section_bijective [Algebra S B] (K : Ideal B)
    (hf : ∀ s : S, algebraMap S B s ∈ K → s = 0)
    [Module.Finite S (B ⧸ K)] (P : Ideal S)
    (hp : P ≤ Ideal.jacobson ⊥)
    (hr : ∀ x : (B ⧸ K), ∃ s : S,
      x - algebraMap S (B ⧸ K) s ∈ P • (⊤ : Submodule S (B ⧸ K))) :
    Function.Bijective (algebraMap S (B ⧸ K)) := by
  exact ⟨section_injective K hf, section_surjective (C := B ⧸ K) P hp hr⟩

end BMSZ.Theory.LeviExtension.Effective
