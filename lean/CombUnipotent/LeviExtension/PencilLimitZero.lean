import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # Exceptionality excludes the only nonzero remainder that increases multiplicity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {Y F : SYD} {c : Signs}

/-- Exceptionality excludes the only nonzero remainder that increases multiplicity. -/
theorem pencil_limit_zero {κ : Kind} {k : ℕ} {Y : SYD} (hy : Permitted κ k Y) (h : rows Y ≤ k) (ho : exceptional (orthogonal κ) k (cols Y) = false) : multiplicity κ k (rows Y) = 1 := by
  have ho' : (orthogonal κ && ((k - rows Y) % 2 == 1)) = false := by
    simpa [exceptional, first_cols, h] using ho
  unfold SYD.multiplicity
  rw [if_pos h]
  cases horth : orthogonal κ with
  | false => simp [horth]
  | true =>
      have hpar : ((k - rows Y) % 2 == 1) = false := by
        simpa [horth] using ho'
      have hne : (k - rows Y) % 2 ≠ 1 := by
        simpa using hpar
      have hlt : (k - rows Y) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hr : (k - rows Y) % 2 = 0 := by omega
      simp [horth, hr]

end BMSZ.Theory.LeviExtension.Effective
