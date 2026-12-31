import CombUnipotent.LeviExtension.PencilRankModel

/-! # Interchanging the two finite sums proves the cycle identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Analysis
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {xs : DualPart}
    (O : OrbitRanks V xs) (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly V) N] [IsScalarTower ℂ (Poly V) N]

/-- Interchanging the two finite sums proves the cycle identity. -/
theorem pencil_rank_sum (n : ℕ) :
    O.weak N n = ∑ j ∈ Finset.range n, pencilRankCycle O (Layer N O.ideal j) := by
  classical
  unfold OrbitRanks.weak pencilRankCycle
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro v hv
  change (Finsupp.singleAddHom v)
      (∑ j ∈ Finset.range n,
        (finrank ℂ (Fibre (Layer N O.ideal j) (O.matrix v)) : ℤ)) =
    ∑ j ∈ Finset.range n,
      (Finsupp.singleAddHom v)
        (finrank ℂ (Fibre (Layer N O.ideal j) (O.matrix v)) : ℤ)
  apply map_sum

end BMSZ.Theory.LeviExtension.Effective
