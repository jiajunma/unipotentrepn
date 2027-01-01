import CombUnipotent.Unitary.UFPeakDistance
import CombUnipotent.Unitary.UFPeakDetect
import CombUnipotent.Unitary.UFPeakModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Module
open scoped Classical InnerProductSpace Topology

variable {K V ι : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Equality at one detects the common stabilizer. -/
theorem unitaryPeak_eq_one [Fintype ι] [Nonempty ι] (D : K →* (V ≃ₗᵢ[ℂ] V)) (v : ι → V) (hv : ∀ i, ‖v i‖ = 1) (k : K) : unitaryPeak D v k = 1 ↔ ∀ i, D k (v i) = v i := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hpos : (0 : ℝ) < 4 * (Fintype.card ι : ℝ) :=
    mul_pos (by norm_num) hcard
  rw [← unitaryPeak_zero_sum D v k, ← unitaryPeak_displacement D v hv k]
  constructor
  · intro hp
    rw [hp, sub_self, mul_zero]
  · intro hprod
    have h1 : 1 - unitaryPeak D v k = 0 :=
      (mul_eq_zero.mp hprod).resolve_left hpos.ne'
    exact (sub_eq_zero.mp h1).symm

end BMSZ.Theory.Paper.JAMS
