import CombUnipotent.CountingProof.HeckeGram
import CombUnipotent.CountingProof.HOneFTerm

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open scoped Classical Matrix ComplexOrder

variable {G I V : Type} [Group G] [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module ℂ V]

/-- The invariant Gram matrix. -/
theorem finiteGram_invariant [Fintype G] (M : G →* Matrix I I ℂ) (h : G) : (M h)ᴴ * finiteGram M * M h = finiteGram M := by
  unfold finiteGram
  rw [Finset.mul_sum, Finset.sum_mul]
  calc
    ∑ g : G, (M h)ᴴ * ((M g)ᴴ * M g) * M h =
        ∑ g : G, (M (g * h))ᴴ * M (g * h) := by
      apply Finset.sum_congr rfl
      intro g hg
      exact finiteGram_term M h g
    _ = ∑ g : G, (M g)ᴴ * M g :=
      Equiv.sum_comp (Equiv.mulRight h) (fun g => (M g)ᴴ * M g)

end BMSZ.Counting.Hecke
