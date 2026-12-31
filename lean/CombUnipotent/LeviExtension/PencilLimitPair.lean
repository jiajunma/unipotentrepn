import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.Orbit.Eigenflag.SignedTerms
import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # The limit identity follows by componentwise arithmetic -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.ClassicalSpace.PolarOrbit.Graded BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open scoped Classical

variable {κ : Kind} {k : ℕ} {Y F : SYD} {c : Signs}
    {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {Q : ClassicalSpace V} {C : ClassicalSpace W} {T : End ℂ V} {y : End ℂ W}
    {D : ILS}

/-- The limit identity follows by componentwise arithmetic. -/
theorem pencil_limit_pair (hf : Fits Q T D)
    (hr : ∀ (n : ℕ) (a : ℂ),
      finrank ℂ (C.kernelEndPiece y n a) =
        finrank ℂ (Q.kernelEndPiece T (n+2) a) +
          (if n = 0 ∧ exceptional (orthogonal κ) k (cols Y) = false then
            finrank ℂ (Q.kernelEndPiece T 0 a)
          else 0))
    (n : ℕ) :
    value D.unmark (n+2) +
        (if n = 0 ∧ exceptional (orthogonal κ) k (cols Y) = false then
          value D.unmark 0
        else (0,0)) =
      (finrank ℂ (C.kernelEndPiece y n 1),
        finrank ℂ (C.kernelEndPiece y n (-1))) := by
  rw [fits_iff.mp hf (n + 2), fits_iff.mp hf 0]
  rw [hr n 1, hr n (-1)]
  by_cases h : n = 0 ∧ exceptional (orthogonal κ) k (cols Y) = false
  · simp only [if_pos h]
    rfl
  · simp only [if_neg h]
    simp

end BMSZ.Theory.LeviExtension.Effective
