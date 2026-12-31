import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.LeviExtension.OrbitLayerResidue

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment Module
open scoped TensorProduct Pointwise Classical

variable {A B S C D M : Type} [CommRing A] [CommRing B] [CommRing S] [CommRing C]
    [CommRing D] [AddCommGroup M]

/-- It is enough to test residue generation on the original completed ring. -/
theorem section_quotient_residue [Algebra S B] (K : Ideal B) (P : Ideal S)
    (hr : ∀ x : B, ∃ s : S, Ideal.Quotient.mk K (x - algebraMap S B s) ∈
      P.map (algebraMap S (B ⧸ K))) :
    ∀ x : B ⧸ K, ∃ s : S, x - algebraMap S (B ⧸ K) s ∈
      P • (⊤ : Submodule S (B ⧸ K)) := by
  refine section_residue (C := B ⧸ K) P ?_
  intro x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨s, hs⟩ := hr b
  refine ⟨s, ?_⟩
  rw [map_sub] at hs
  exact hs

end BMSZ.Theory.LeviExtension.Effective
