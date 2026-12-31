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

/-- A spanning condition on the residue gives the upper bound needed for Nakayama. -/
theorem section_range [Algebra S C] (P : Ideal S) (hr : ∀ x : C, ∃ s : S, x - algebraMap S C s ∈ P • (⊤ : Submodule S C)) : (⊤ : Submodule S C) ≤ LinearMap.range (Algebra.linearMap S C) ⊔ P • (⊤ : Submodule S C) := by
  intro x hx
  obtain ⟨s, hs⟩ := hr x
  refine Submodule.mem_sup.mpr ⟨algebraMap S C s, LinearMap.mem_range.mpr ⟨s, rfl⟩, x - algebraMap S C s, hs, ?_⟩
  abel

end BMSZ.Theory.LeviExtension.Effective
