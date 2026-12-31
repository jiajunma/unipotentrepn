import CombUnipotent.Howe.PositiveSlice
import CombUnipotent.Howe.PositiveDisjoint
import CombUnipotent.Howe.PositiveResidual

noncomputable section
namespace BMSZ.AC.PositiveQuotient

open Module
open scoped ComplexConjugate
variable {X : Type} [AddCommGroup X] [Module ℂ X]
  {B : Analysis.Positive.Form X} {U S R : Submodule ℂ X}

/-- Orthogonal projection onto a finite subspace is defined algebraically. -/
theorem finite_complement [FiniteDimensional ℂ S] (he : ∀ x y, conj (B y x) = B x y) (hB : ∀ x, x ≠ 0 → 0 < (B x x).re) : IsCompl S (S.orthogonalBilin B) := by
  refine ⟨disjoint_orthogonal (S := S) (B := B) hB, ?_⟩
  rw [codisjoint_iff]
  apply le_antisymm le_top
  intro x hx
  obtain ⟨y, hy, hxy⟩ := finite_residual (B := B) (S := S) he hB x
  have h1 : y ∈ S ⊔ S.orthogonalBilin B := Submodule.mem_sup_left hy
  have h2 : x - y ∈ S ⊔ S.orthogonalBilin B := Submodule.mem_sup_right hxy
  have h3 := (S ⊔ S.orthogonalBilin B).add_mem h1 h2
  have heq : y + (x - y) = x := by abel
  rwa [heq] at h3

end BMSZ.AC.PositiveQuotient
