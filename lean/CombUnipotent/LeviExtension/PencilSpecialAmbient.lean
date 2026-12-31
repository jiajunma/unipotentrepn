import CombUnipotent.LeviExtension.PencilRankSum
import CombUnipotent.Analysis.IntegralCycleOrbitRanks
import CombUnipotent.AC.SliceSupport

/-! # The layer is reduced because its defining ideal annihilates it -/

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

/-- The layer is reduced because its defining ideal annihilates it. -/
theorem pencil_special_ambient {V : Type} [AddCommGroup V] [Module ℂ V] {xs : DualPart} (N : Type) [AddCommGroup N] [Module ℂ N] [Module (Poly V) N] [IsScalarTower ℂ (Poly V) N] [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {i : ℕ} :
    Mixed.OnSlice Q (Layer N (orbitRanks Q xs).ideal i) := by
  have hi : output Q xs ≤ Module.annihilator (Poly V) (Layer N (orbitRanks Q xs).ideal i) :=
    layer_killed N (orbitRanks Q xs).ideal i
  intro p hp
  apply hi
  intro x hx _
  exact hp x hx

end BMSZ.Theory.LeviExtension.Effective
