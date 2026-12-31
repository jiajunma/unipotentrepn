import CombUnipotent.Analysis.IntegralGoodWeak

/-! # The fibre cycle of one polynomial module on the chosen orbit representatives -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Analysis
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {xs : DualPart}
    (O : OrbitRanks V xs) (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly V) N] [IsScalarTower ℂ (Poly V) N]

/-- The fibre cycle of one polynomial module on the chosen orbit representatives -/
def pencilRankCycle : SYD.Cycle :=
  ∑ v ∈ O.points, Finsupp.single v (finrank ℂ (Fibre N (O.matrix v)) : ℤ)

end BMSZ.Theory.LeviExtension.Effective
