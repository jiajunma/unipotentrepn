import CombUnipotent.LeviExtension.PencilLimitImage
import CombUnipotent.LeviExtension.PencilLimitPair
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.Orbit.Eigenflag.SignedTerms
import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # The pencil-limit identity gives the required fit -/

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

/-- The pencil-limit identity gives the required fit. -/
theorem pencil_limit_realization (hy : Permitted κ k Y) (hg : k < rows Y → orthogonal κ = true ∧ rows Y = k + 1) (ha : c ∈ choices κ k Y) (he : point D.unmark = point (term κ k Y c)) (hf : Fits Q T D) (hr : ∀ (n : ℕ) (a : ℂ), finrank ℂ (C.kernelEndPiece y n a) = finrank ℂ (Q.kernelEndPiece T (n + 2) a) + (if n = 0 ∧ exceptional (orthogonal κ) k (cols Y) = false then finrank ℂ (Q.kernelEndPiece T 0 a) else 0)) : Fits C y (MYD.positive Y) := by
  apply fits_iff.mpr
  intro n
  rw [MYD.positive_unmark Y]
  have h := (pencil_limit_image hy hg ha he n).symm
  exact h.trans (pencil_limit_pair hf hr n)

end BMSZ.Theory.LeviExtension.Effective
