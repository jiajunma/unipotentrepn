import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # Derive both spatial parameters from the two fibre identities -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.Analysis
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    {D : ILS}

/-- Derive both spatial parameters from the two fibre identities. -/
theorem pencil_fibre_orthogonal (he : Q.ε = 1) (hd : Q.d = 1) (i : Fin l) (hi : i.val = 0) : (A.M i).space.ε = 1 ∧ (A.M i).space.d = 1 := by
  have hz := A.d i
  rw [hd, hi, pow_zero, mul_one] at hz
  have hs := A.square i
  rw [he, hd, one_mul, ← hz, mul_one] at hs
  exact ⟨hs.symm, hz.symm⟩

end BMSZ.Theory.LeviExtension.Effective
