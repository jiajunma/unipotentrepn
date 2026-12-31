import CombUnipotent.Orbit.StringShift

/-! # A vector in the shortened string, indexed from the bottom -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]

/-- A vector in the shortened string, indexed from the bottom. -/
def pencilBlockResidual (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ) (j : Fin n) : U →ₗ[ℂ] V :=
  (X ^ (j.rev.val + 2) - z ^ 2 • X ^ j.rev.val).comp e

end BMSZ.Theory.LeviExtension.Effective
