import CombUnipotent.Analysis.IntegralMarkOrbitStrings

/-! # Reverse the edge at a specified index of a graded string -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}

/-- Reverse the edge at a specified index of a graded string. -/
def pencilChainLift (i : Fin n) : End ℂ (Fin (n+1) → V) :=
  (slot i.succ).comp (LinearMap.proj i.castSucc)

end BMSZ.Theory.LeviExtension.Effective
