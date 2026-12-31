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

/-- Express a residue condition by the mapped parameter ideal. -/
theorem section_residue [Algebra S C] (P : Ideal S)
    (hr : ∀ x : C, ∃ s : S, x - algebraMap S C s ∈ P.map (algebraMap S C)) :
    ∀ x : C, ∃ s : S, x - algebraMap S C s ∈ P • (⊤ : Submodule S C) := by
  intro x
  obtain ⟨s, hs⟩ := hr x
  refine ⟨s, ?_⟩
  rw [Ideal.smul_top_eq_map P]
  exact hs

end BMSZ.Theory.LeviExtension.Effective
