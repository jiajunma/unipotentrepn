import CombUnipotent.Unitary.WittForm

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- Testing the paired coordinate against every vector separates points. -/
theorem witt_separate (y z : OuterVec m) (h : ∀ x, dualValue x y = dualValue x z) : y = z := by
  apply star_injective
  funext i
  simpa only [dualValue, dotProduct_single_one] using h (Pi.single i 1)

end BMSZ.TypeA.Induction.Hermitian
