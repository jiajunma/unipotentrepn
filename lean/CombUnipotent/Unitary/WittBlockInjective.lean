import CombUnipotent.Unitary.WittForm

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The three coordinates are read uniquely from the vector. -/
theorem witt_injective (m : ℕ) (g : GroupLabel) : Function.Injective (pack (m := m) g) := by
  intro x y h
  apply Prod.ext
  · exact funext fun i => congrFun h (Sum.inl i)
  · apply Prod.ext
    · exact funext fun i => congrFun h (Sum.inr (Sum.inl i))
    · exact funext fun i => congrFun h (Sum.inr (Sum.inr i))

end BMSZ.TypeA.Induction.Hermitian
