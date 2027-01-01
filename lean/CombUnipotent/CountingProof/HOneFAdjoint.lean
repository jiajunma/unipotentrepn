import CombUnipotent.CountingProof.HeckeGram
import CombUnipotent.CountingProof.HOneFInvariant

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open scoped Classical Matrix ComplexOrder

variable {G I V : Type} [Group G] [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module ℂ V]

/-- The Gram form intertwines inverse and adjoint. -/
theorem finiteGram_adjoint [Fintype G] (M : G →* Matrix I I ℂ) (h : G) :
    (M h)ᴴ * finiteGram M = finiteGram M * M h⁻¹ := by
  have hinv := finiteGram_invariant M h
  have hmul := congrArg (fun X : Matrix I I ℂ => X * M h⁻¹) hinv
  simpa only [mul_assoc, ← map_mul M, mul_inv_cancel, map_one, mul_one] using hmul

end BMSZ.Counting.Hecke
