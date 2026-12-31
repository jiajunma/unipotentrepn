import CombUnipotent.LeviExtension.PencilRankSign
import CombUnipotent.LeviExtension.PencilRankModel
import CombUnipotent.Analysis.IntegralCycleOrbitRanks
import CombUnipotent.Orbit.SignedRecognition

/-! # A representative fit converts to the positive-point fit -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Analysis
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.ClassicalSpace.PolarOrbit
open BMSZ.Analysis.SectionTen.Moment.Cycle
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {xs : DualPart}
    (O : OrbitRanks V xs) (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly V) N] [IsScalarTower ℂ (Poly V) N]
    [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {κ : Kind} {v : SYD.Point}
    {T : End ℂ V} {D : ILS} {Y : SYD}

/-- A representative fit converts to the positive-point fit. -/
theorem pencil_rank_orbit (hv : point Y ∈ (orbitRanks Q xs).points) :
    (orbitRanks Q xs).matrix (point Y) ∈ Q.p ∧
      HasColumns ((orbitRanks Q xs).matrix (point Y)) xs ∧
      Fits Q ((orbitRanks Q xs).matrix (point Y)) (MYD.positive Y) := by
  have hmem : point Y ∈ indices Q xs := orbitRanks_mem.mp hv
  obtain ⟨ht, hc, D', hf, he⟩ := representative_spec hmem
  exact ⟨ht, hc, pencil_rank_sign hf he⟩

end BMSZ.Theory.LeviExtension.Effective
