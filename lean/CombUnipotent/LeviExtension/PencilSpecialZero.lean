import CombUnipotent.LeviExtension.PencilSpecialRange
import CombUnipotent.LeviExtension.PencilRankSum
import CombUnipotent.Analysis.IntegralCycleOrbitRanks
import CombUnipotent.AC.SliceSupport

/-! # Support on the layer forces nilpotence -/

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

/-- Support on the layer forces nilpotence. -/
theorem pencil_special_zero {V : Type} [AddCommGroup V] [Module ℂ V] {xs : DualPart} (N : Type) [AddCommGroup N] [Module ℂ N] [Module (Poly V) N] [IsScalarTower ℂ (Poly V) N] [FiniteDimensional ℂ V] {Q : ClassicalSpace V} : ∀ i : ℕ, ∀ T ∈ Symbols.support Q (Layer N (orbitRanks Q xs).ideal i), IsNilpotent T := by
  intro i T hT
  have h : Below T xs := pencil_special_range N hT
  have h₀ := h xs.length
  rw [List.drop_length, List.sum_nil, Nat.le_zero] at h₀
  exact ⟨xs.length, LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h₀)⟩

end BMSZ.Theory.LeviExtension.Effective
