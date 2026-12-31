import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.Orbit.Eigenflag.SignedTerms
import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # Apply diagram columns and unmark the positive marking -/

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

/-- Apply diagram columns and unmark the positive marking. -/
theorem pencil_limit_matrix (hm : y ∈ C.p) (hn : IsNilpotent y) (hf : Fits C y (MYD.positive Y)) : HasColumns y (cols Y) := by
  have h : HasColumns y (cols ((MYD.positive Y).unmark)) := diagram_columns hm hn hf
  rw [MYD.positive_unmark] at h
  exact h

end BMSZ.Theory.LeviExtension.Effective
