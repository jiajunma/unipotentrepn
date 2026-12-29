import CombUnipotent.AC.ReesSubalgebra
import CombUnipotent.AC.PositiveGrading

/-! # Finite homogeneous decompositions of Rees polynomials -/

noncomputable section

namespace BMSZ.AC.Saturation.Rees
open Polynomial
open scoped Classical

variable {k R : Type} [Field k] [Ring R] [Algebra k R]
  (F : ℕ → Submodule k R) [SetLike.GradedMonoid F]

theorem closed (p : Polynomial R) (hp : p ∈ ring F) (i : ℕ) :
    monomial i (p.coeff i) ∈ ring F :=
  (mem_monomial F i _).mpr (hp i)

def part (i : ℕ) : ring F →+ ring F := AC.Rees.orderProjection (ring F) (closed F) i

theorem part_val (i : ℕ) (p : ring F) :
    (part F i p).val = monomial i (p.val.coeff i) := rfl

theorem decomposition (p : ring F) :
    ∑ i ∈ Finset.range (p.val.natDegree + 1), part F i p = p := by
  apply Subtype.ext
  change (ring F).val _ = p.val
  rw [map_sum]
  exact p.val.as_sum_range.symm

/-- Projections for the homogeneous-ideal proof of the ascending chain condition. -/
def pieces (h : Monotone F) : Pieces (parameter F h) :=
  AC.Rees.orderPieces (ring F) (X_mem F h) (closed F)

end BMSZ.AC.Saturation.Rees
