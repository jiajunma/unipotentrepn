import CombUnipotent.Howe.PositiveSlice
import CombUnipotent.Howe.PositiveZero

noncomputable section
namespace BMSZ.AC.PositiveQuotient

open Module
open scoped ComplexConjugate
variable {X : Type} [AddCommGroup X] [Module ℂ X]
  {B : Analysis.Positive.Form X} {U S R : Submodule ℂ X}

/-- A subspace and its right orthogonal have zero intersection. -/
theorem disjoint_orthogonal (hB : ∀ x, x ≠ 0 → 0 < (B x x).re) :
    Disjoint S (S.orthogonalBilin B) := by
  rw [Submodule.disjoint_def]
  intro x hxS hxO
  apply zero_of_diagonal hB
  exact (Submodule.mem_orthogonalBilin.mp hxO) x hxS

end BMSZ.AC.PositiveQuotient
