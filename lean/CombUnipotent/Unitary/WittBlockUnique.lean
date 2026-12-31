import CombUnipotent.Unitary.WittForm
import CombUnipotent.Unitary.WittBlockDual

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The far block is forced by the first one. -/
theorem witt_unique (h : (Outer m)ˣ) (C : Outer m) : h.valᴴ * C = 1 ↔ C = (h⁻¹).valᴴ := by
  constructor
  · intro hC
    have hd : (h⁻¹).valᴴ * h.valᴴ = 1 := by
      simpa using witt_dual (h⁻¹)
    calc
      C = 1 * C := (one_mul C).symm
      _ = ((h⁻¹).valᴴ * h.valᴴ) * C := by rw [hd, one_mul]
      _ = (h⁻¹).valᴴ * (h.valᴴ * C) := mul_assoc _ _ _
      _ = (h⁻¹).valᴴ * 1 := by rw [hC]
      _ = (h⁻¹).valᴴ := mul_one _
  · intro hC
    rw [hC]
    exact witt_dual h

end BMSZ.TypeA.Induction.Hermitian
