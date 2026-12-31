import CombUnipotent.LeviExtension.PencilWittEntry

/-! # The graded endpoints admitting a lift through a power of the shift -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The graded endpoints admitting a lift through a power of the shift. -/
def pencilFibreKernel (D N : End ℂ V) (n : ℕ) (a : ℂ) : Submodule ℂ V :=
  LinearMap.ker N ⊓ D.eigenspace a ⊓ LinearMap.range (N ^ n)

end BMSZ.Theory.LeviExtension.Effective
