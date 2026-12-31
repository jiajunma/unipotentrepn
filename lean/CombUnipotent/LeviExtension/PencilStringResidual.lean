import CombUnipotent.Orbit.StringShift

/-! # The lowering map on the shortened string, including the empty string -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The lowering map on the shortened string, including the empty string. -/
def pencilStringResidual : (n : ℕ) → End ℂ (Fin n → V)
  | 0 => 0
  | m+1 => shift m

end BMSZ.Theory.LeviExtension.Effective
