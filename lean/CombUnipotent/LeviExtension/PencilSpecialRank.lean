import CombUnipotent.LeviExtension.PencilSpecialEvaluation
import CombUnipotent.LeviExtension.PencilRankSum
import CombUnipotent.Analysis.IntegralCycleOrbitRanks
import CombUnipotent.AC.SliceSupport

/-! # A reading gives the finite pencil-rank sum -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Analysis
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.ClassicalSpace.PolarOrbit
open BMSZ.Analysis.SectionTen.Moment.Cycle
open BMSZ.AC BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {xs : DualPart}
    (O : OrbitRanks V xs) (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly V) N] [IsScalarTower ℂ (Poly V) N]
    [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {κ : Kind} {v : SYD.Point}
    {T : End ℂ V} {D : ILS} {Y : SYD}
    {k i n : ℕ} {m : SYD.Cycle}

/-- A reading gives the finite pencil-rank sum. -/
theorem pencil_special_rank (h : O.reads N m) :
    ∃ n, power N O.ideal n = ⊥ ∧ (∀ i < n, Module.Finite (Poly V) (Layer N O.ideal i)) ∧ ∀ v : SYD.Point, inductionMap κ k m v = ∑ i ∈ Finset.range n, inductionMap κ k (pencilRankCycle O (Layer N O.ideal i)) v := by
  rcases h with ⟨n, hnil, hfin, hm⟩
  refine ⟨n, hnil, hfin, ?_⟩
  intro w
  rw [hm, pencil_rank_sum O N n, map_sum, sum_apply]

end BMSZ.Theory.LeviExtension.Effective
