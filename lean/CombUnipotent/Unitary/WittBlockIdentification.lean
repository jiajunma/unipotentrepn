import CombUnipotent.Unitary.WittForm
import CombUnipotent.Unitary.WittBlockForm

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The concrete block point is equivalent to the normalized Levi equations. -/
theorem witt_identification (h : (Outer m)ˣ) (v : (Sq g)ˣ) (C : Outer m) (z : ℂˣ) :
    BlockPoint g h.val v.val C z ↔ C = (h⁻¹).valᴴ ∧ InLevi m g (h, v, z) := by
  simp only [BlockPoint, InLevi, witt_form]
  constructor
  · rintro ⟨⟨hv, rfl⟩, hz⟩
    exact ⟨rfl, hv, hz⟩
  · rintro ⟨rfl, hv, hz⟩
    exact ⟨⟨hv, rfl⟩, hz⟩

end BMSZ.TypeA.Induction.Hermitian
