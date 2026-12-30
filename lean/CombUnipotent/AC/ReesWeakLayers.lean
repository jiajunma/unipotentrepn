import CombUnipotent.AC.ReesWeakProjection
import CombUnipotent.AC.ReesWeakLayer
import CombUnipotent.AC.ReesWeakTable
import CombUnipotent.AC.ReesWeakReading

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Orbit
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
    {M : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
    [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M}
variable [IsNoetherian (Poly V) M] (d : Compatible s v) (hr : Rational s (compactOp d))

/-- The integral orbitwise layer identity computes the weak cycle,
including every power of the orbit ideal. -/
theorem weak_of_layers {m : ℕ} (hm : power M (output Q xs) m = ⊥)
    (z : KGroup s xs)
    (hz : ∀ i : (orbitRanks Q xs).points,
      atOrbit s i z = ∑ n ∈ Finset.range m, layerClass d hr n i) :
    (orbitRanks Q xs).reads M (Stabilizer.weak s (orbitRanks Q xs) z) := by
  refine reads_of_value (orbitRanks Q xs) M hm ?_
  calc
    Stabilizer.weak s (orbitRanks Q xs) z =
        Stabilizer.weak s (orbitRanks Q xs)
          (∑ i : (orbitRanks Q xs).points, atOrbit s i z) := by
      rw [sum_atOrbit s xs z]
    _ = ∑ i : (orbitRanks Q xs).points,
        Stabilizer.weak s (orbitRanks Q xs) (atOrbit s i z) := by
      rw [map_sum]
    _ = ∑ i : (orbitRanks Q xs).points,
        Stabilizer.weak s (orbitRanks Q xs)
          (∑ n ∈ Finset.range m, layerClass d hr n i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hz i]
    _ = ∑ i : (orbitRanks Q xs).points, ∑ n ∈ Finset.range m,
        Stabilizer.weak s (orbitRanks Q xs) (layerClass d hr n i) := by
      simp_rw [map_sum]
    _ = (orbitRanks Q xs).weak M m := by
      simp_rw [weak_layerClass d hr]
      exact weak_table_sum (orbitRanks Q xs) M m

end BMSZ.AC.Rees
