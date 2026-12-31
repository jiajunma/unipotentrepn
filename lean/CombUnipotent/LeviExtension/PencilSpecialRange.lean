import CombUnipotent.LeviExtension.PencilRankSum
import CombUnipotent.Analysis.IntegralCycleOrbitRanks
import CombUnipotent.AC.SliceSupport

/-! # Orbit-ideal vanishing gives the required Below statement -/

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

/-- Orbit-ideal vanishing gives the required Below statement. -/
theorem pencil_special_range {V : Type} [AddCommGroup V] [Module ℂ V] {xs : DualPart} (N : Type) [AddCommGroup N] [Module ℂ N] [Module (Poly V) N] [IsScalarTower ℂ (Poly V) N] [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {T : End ℂ V} {i : ℕ} (ht : T ∈ Symbols.support Q (Layer N (orbitRanks Q xs).ideal i)) : Below T xs := by
  apply below_of_zero (D := (Q.p : Set (End ℂ V))) (xs := xs)
  intro p hp
  exact ht.2 p (layer_killed N (orbitRanks Q xs).ideal i hp)

end BMSZ.Theory.LeviExtension.Effective
