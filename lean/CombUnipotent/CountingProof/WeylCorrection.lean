import CombUnipotent.CountingProof.WeylDiagonal
import CombUnipotent.CountingProof.WeylRanks
import CombUnipotent.CountingProof.Count

/-! # The diagonal label on p. 55 and the exceptional count in Proposition 8.6 -/

noncomputable section

namespace BMSZ.Counting
open Analysis (Kind)
open Orbit DualPart Equiv

theorem printed_size (μ : YoungDiagram) {t : ℕ} (ht : 0 < t)
    (h : Bad.rank (μ,μ) = t) : μ.card = t/2 ∧ μ.card ≠ t := by
  change μ.card + μ.card = t at h
  omega

def Branch.eigen : Branch → ℂ
  | .I => 1
  | .II => -1

variable {xs : DualPart} {z : Signs}

theorem exceptional_count (h : DualOrbit xs (root .Dstar)) (hz : Form xs .Dstar z)
    (he : Exceptional xs .Dstar) (i : Branch) :
    count xs .Dstar z i = if i = .I then 1 else 0 := by
  have hd := form_split h hz
  rw [he.2.2,show orbitDim [] (root .Dstar) = 0 by rfl] at hd
  have hf := fits_balanced h hz rfl
  unfold Fits at hf
  have hr : reduced xs .Dstar z = (0,0) := by
    unfold reduced TypeA.residual
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  dsimp only [count]
  rw [he.2.2,hr]
  by_cases hi : i = .I
  · rw [ite_eq_left ((unique_relevant h hz he).mpr hi),ite_eq_left hi]
    change 1 * (1 * recursiveSpecial [] .Dstar (0,0)) = 1
    decide +kernel
  rw [ite_eq_right (mt (unique_relevant h hz he).mp hi),ite_eq_right hi]

namespace Paired.Metric
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Perm (Fin (nb xs .Dstar / 2))) V}

/-- Use the factor of size nb/2 from (8.6). On a purely bad D*
parameter the actual induced multiplicity is the algorithmic count. -/
theorem prop_8_6_exceptional [ρ.IsIrreducible] (M : Metric ρ)
    (h : DualOrbit xs (root .Dstar)) (hz : Form xs .Dstar z)
    (he : Exceptional xs .Dstar) (i : Branch) :
    inducedMultiplicity (V := M.part i.eigen) (intoEven _) eta (M.summand i.eigen) =
      count xs .Dstar z i := by
  rw [exceptional_count h hz he]
  cases i
  · exact M.eq_8_16.1
  · exact M.eq_8_16.2

end Paired.Metric
end BMSZ.Counting
