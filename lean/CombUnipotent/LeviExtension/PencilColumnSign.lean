import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # The alternating grading of a residual string, including length zero -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The alternating grading of a residual string, including length zero. -/
def pencilColumnSign (Q : ClassicalSpace V) : (n : ℕ) → End ℂ (Fin n → V)
  | 0 => 0
  | m+1 => diag Q m

end BMSZ.Theory.LeviExtension.Effective
