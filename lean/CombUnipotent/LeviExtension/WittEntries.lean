import CombUnipotent.Analysis.IntegralPolarPolynomial

/-! # Polynomial expressions for powers in arbitrary endomorphism coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

open Analysis.SectionTen.Moment OrbitFibre.Regular
variable {ι : Type} (j : Coordinate V → ι)

/-- Reconstruct the endomorphism using a finite basis among the full
coordinate set of the moment map. -/
def matrixOf (z : ι → ℂ) : End ℂ V :=
  let b := Module.finBasis ℂ (End ℂ V)
  ∑ i, z (j (b.coord i)) • b i

theorem matrixOf_at (z : ι → ℂ) (x : End ℂ V)
    (h : ∀ i, z (j i) = i x) : matrixOf j z = x := by
  simp only [matrixOf,h,Basis.coord_apply,Basis.sum_repr]

theorem matrixOf_expression : Expression (matrixOf j) := by
  unfold matrixOf
  apply Expression.sum
  exact fun i ↦ Expression.smul (Scalar.coord _) (Expression.constant _)

omit [FiniteDimensional ℂ V] in
theorem power_expression {f : (ι → ℂ) → End ℂ V} (hf : Expression f) (m : ℕ) :
    Expression (fun z ↦ f z ^ m) := by
  induction m with
  | zero => simp only [pow_zero]; exact Expression.constant 1
  | succ r ih =>
    simp only [pow_succ]
    exact ih.comp hf

end BMSZ.Theory.LeviExtension.CompactBase
