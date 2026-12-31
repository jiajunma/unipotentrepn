import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # The length of the residual string in a given row -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

/-- The length of the residual string in a given row. -/
def pencilColumnLength (δ : Bool) (m : ℕ) : ℕ :=
  if m = 0 then (if δ then 0 else 1) else m - 1

end BMSZ.Theory.LeviExtension.Effective
