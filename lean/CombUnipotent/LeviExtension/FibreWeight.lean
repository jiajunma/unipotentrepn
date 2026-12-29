import CombUnipotent.LeviExtension.OrbitWeight
import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionSupport

/-! # Testing a graded module by its generic lengths -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.StarExact Analysis.QuotientDual
open Module Orbit Orbit.SYD Moment
open scoped Classical
open Moment.Cycle.Stabilizer.FamilyBounds

variable {V M : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup M]
  [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  {xs : DualPart} (O : OrbitRanks V xs)
  {W : Type} [CommRing W] (w : SYD.Point → W)

/-- Evaluate the weight by the generic fibre lengths on a graded module. -/
def fibre_weight (E : Type) [AddCommGroup E] [Module (Poly V) E]
    [Module ℂ E] [IsScalarTower ℂ (Poly V) E] : W :=
  ∑ j ∈ O.points, Weak.multiplicity O E j • w j

/-- An actual rank reading turns the scalar comparison into the
sum of the individual open multiplicities. -/
theorem weight_of_reading {a : SYD.Cycle} (h : O.reads M a) :
    orbit_weight w a = fibre_weight O w M := by
  obtain ⟨n,hn,_,rfl⟩ := h
  rw [OrbitRanks.weak, map_sum, fibre_weight]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Weak.truncate O hn hj]
  simp [orbit_weight, Finset.sum_mul]

end BMSZ.Theory.LeviExtension
