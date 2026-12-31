import CombUnipotent.LeviExtension.PencilChainLift

/-! # Average a reversed edge with the edge reflected by the antidiagonal -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

/-- Average a reversed edge with the edge reflected by the antidiagonal. -/
def pencilChainMatrix (i : Fin n) : End ℂ (Fin (n+1) → V) :=
  (1/2 : ℂ) • (pencilChainLift i + pencilChainLift i.rev)

end BMSZ.Theory.LeviExtension.Effective
