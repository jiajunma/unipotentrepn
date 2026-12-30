import Mathlib.LinearAlgebra.Quotient.Pi
import CombUnipotent.AC.ReesRankMultiple
import CombUnipotent.Analysis.IntegralGoodFibre

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open scoped Classical

variable {R : Type} [CommRing R] {J : Type} [Fintype J]
    (M : J → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
    (I : Ideal R)

/-- Reduction modulo an ideal commutes with a finite product. -/
theorem quotient_product_equiv :
    Nonempty (((∀ j, M j) ⧸ multiple (∀ j, M j) I) ≃ₗ[R]
      (∀ j, (M j ⧸ multiple (M j) I))) := by
  classical
  exact ⟨(Submodule.quotEquivOfEq _ _ (multiple_product M I)).trans
    (Submodule.quotientPi (fun j ↦ multiple (M j) I))⟩

end BMSZ.AC.Rees
