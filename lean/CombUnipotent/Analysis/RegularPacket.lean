import CombUnipotent.Analysis.RegularGram
import CombUnipotent.Analysis.SphericalMean

/-! # Finite regular approximants with a common multiplicity space -/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory

structure Packet (G : Type*) [TopologicalSpace G] (r : ℕ) where
  n : ℕ
  f : Fin n → Fin r → G → ℂ
  good : ∀ a i, Continuous (f a i) ∧ HasCompactSupport (f a i)

namespace Packet
variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] {r : ℕ}

def entry [Group G] (R : Packet G r) (dg : Measure G) (i j : Fin r) (g : G) : ℂ :=
  ∑ a, regCoeff dg (R.f a i) (R.f a j) g

def energy (R : Packet G r) (dg : Measure G) (i : Fin r) : ℝ :=
  ∑ a, BMSZ.Analysis.Positive.energy dg (R.f a i)

end Packet
end BMSZ.Analysis.Positive
