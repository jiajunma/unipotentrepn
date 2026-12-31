import CombUnipotent.Orbit.StringShift

/-! # The positive eigenvector from a generator of a deformed string -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]

/-- The positive eigenvector from a generator of a deformed string. -/
def pencilBlockRight (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ) : U →ₗ[ℂ] V :=
  (X ^ (n+1) + z • X ^ n).comp e

end BMSZ.Theory.LeviExtension.Effective
