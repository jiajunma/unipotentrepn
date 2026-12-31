import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # Construct the string family from the typed unmark row data -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Analysis
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ}
    {A : StringFamily Q l} {T : End ℂ V} {D : ILS} {κ : Kind}

/-- Construct the string family from the typed unmark row data. -/
theorem pencil_residual_model (hr : RowType Q κ 0) (ht : T ∈ Q.p) (hf : Fits Q T D) : ∃ A : StringFamily Q D.unmark.length, A.element.read D.unmark.length = D.unmark := by
  have h : ∀ i, SYD.value D.unmark i =
      (finrank ℂ (Q.kernelEndPiece T (0 + i) 1),
        finrank ℂ (Q.kernelEndPiece T (0 + i) (-1))) := by
    intro i
    rw [zero_add]
    exact fits_iff.mp hf i
  have hTyped : SYD.Typed κ D.unmark := typed_rows (L := D.unmark) ht hr h
  obtain ⟨A, hA⟩ := SYD.Typed.family hTyped hr
  exact ⟨A, hA⟩

end BMSZ.Theory.LeviExtension.Effective
