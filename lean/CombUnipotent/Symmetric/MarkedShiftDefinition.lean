import CombUnipotent.Symmetric.MarkedOrderedCartan
import CombUnipotent.Symmetric.MarkedCommonCompact
import CombUnipotent.Symmetric.MarkedRootSumModel

/-! # Counting (4.2) with the compact subgroup test in the ambient group -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G W : Type*} [Group G] [TopologicalSpace G] [AddCommGroup W] [Module ℂ W]
  {n : ℕ} (ρ : G →* W ≃ₗ[ℂ] W) (φ : G →* ℂ) (K : Subgroup G)
  (B : Basis (Fin n) ℂ W) (a : Equiv.Perm (Fin n))

/-- Here K is the distinguished compact subgroup of the line group, mapped
into the ambient group. The compact root test ranges independently over
all compact subgroups of the ambient group. -/
def matrixDelta : Dual ℂ (diagonalLie B) :=
  rootCorrection B a (complexTangent ρ φ K) (commonCompact ρ φ B)

/-- The functional on the right hand side of Definition 4.2, at a lattice
translate of a weight written with denominator two. -/
def matrixShift (w ν : Fin n → ℤ) : Dual ℂ (diagonalLie B) :=
  xiDual B a (abstractWeight (fun i ↦ (w i : ℂ) / 2 + (ν i : ℂ))) +
    matrixDelta ρ φ K B a

end BMSZ.Counting.Symmetric.Marked.Cartan
