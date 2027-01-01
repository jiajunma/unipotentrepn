import CombUnipotent.CountingProof.HeckeGram

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open scoped Classical Matrix ComplexOrder

variable {G I V : Type} [Group G] [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module ℂ V]

/-- Trace of two matrices intertwined by a unit. -/
theorem trace_unit_intertwine (A B P : Matrix I I ℂ) (hp : IsUnit P) (h : A * P = P * B) : Matrix.trace A = Matrix.trace B := by
  obtain ⟨U, rfl⟩ := hp
  have hmul := congrArg (fun X : Matrix I I ℂ => X * (↑U⁻¹ : Matrix I I ℂ)) h
  have hA : A = (↑U : Matrix I I ℂ) * B * (↑U⁻¹ : Matrix I I ℂ) := by
    calc
      A = (A * (↑U : Matrix I I ℂ)) * (↑U⁻¹ : Matrix I I ℂ) := by
        simp only [mul_assoc, Units.mul_inv, mul_one]
      _ = ((↑U : Matrix I I ℂ) * B) * (↑U⁻¹ : Matrix I I ℂ) := hmul
  rw [hA]
  exact Matrix.trace_units_conj U B

end BMSZ.Counting.Hecke
