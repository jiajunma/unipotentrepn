import CombUnipotent.LeviExtension.PencilResidualOrbit
import CombUnipotent.LeviExtension.PencilResidualModel
import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # A fitting nilpotent is realized on its residual model -/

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

/-- A fitting nilpotent is realized on its residual model. -/
theorem pencil_residual_fixed (hr : RowType Q κ 0) (ht : T ∈ Q.p) (hn : IsNilpotent T) (hf : Fits Q T D) : ∃ A : StringFamily Q D.unmark.length, A.element.read D.unmark.length = D.unmark ∧ ∃ H : Frame A, H.X = T := by
  obtain ⟨A', he⟩ := pencil_residual_model hr ht hf
  have hsig : SYD.sig (A'.element.read D.unmark.length) = Q.gradingSignature := by
    rw [he]
    exact (signature_eq ht hn hf).symm
  obtain ⟨H⟩ := frame A' hsig
  exact ⟨A', he, pencil_residual_orbit H he ht hn hf⟩

end BMSZ.Theory.LeviExtension.Effective
