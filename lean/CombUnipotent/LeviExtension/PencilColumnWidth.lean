import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # The multiplicity of either nonzero root on a single row -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

/-- The multiplicity of either nonzero root on a single row. -/
def pencilColumnWidth (δ : Bool) (m r : ℕ) : ℕ :=
  if m = 0 then (if δ then 1 else 0) else r

end BMSZ.Theory.LeviExtension.Effective
