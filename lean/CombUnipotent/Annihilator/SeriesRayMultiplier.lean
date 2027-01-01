import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayChoices

/-! # Residues and the common multiplier of all linear assignments -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet

variable {ι : Type}

/-- The good coordinates are in the other half-integral residue class from
each linear coordinate, recorded using the doubled weights. -/
def rayOpposite (ls : List ℂ) (A : ι → ℕ) : Prop :=
  ∀ i : ι, ∀ z ∈ ls, ∃ w : ℤ, 2 * z = (w : ℂ) ∧ Odd ((A i : ℤ) - w)

/-- The scalar given by the absolute exponents of the linear blocks. -/
def rayMultiplier [Fintype ι] (ls : List ℂ) (A : ι → ℕ) : ℂ :=
  raySymbolProduct ls (fun i ↦ (A i : ℝ) / 2)

end BMSZ.Counting.Continuation.AV.Packet
