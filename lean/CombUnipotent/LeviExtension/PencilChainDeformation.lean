import CombUnipotent.LeviExtension.PencilChainMatrix

/-! # The quadratic pencil at a reflected pair of edges -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

/-- The quadratic pencil at a reflected pair of edges. -/
def pencilChainDeformation (i : Fin n) (z : ℂ) : End ℂ (Fin (n+1) → V) :=
  shift n + z ^ 2 • pencilChainMatrix i

end BMSZ.Theory.LeviExtension.Effective
