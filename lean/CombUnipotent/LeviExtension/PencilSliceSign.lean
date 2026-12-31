import CombUnipotent.LeviExtension.PencilLimitOrbit
import CombUnipotent.Analysis.IntegralMarkOrbitClassification
import CombUnipotent.Analysis.IntegralMarkOrbitDiagram
import CombUnipotent.Analysis.IntegralSplit

/-! # The fitting row equations and shape produce the typed unmarked shape -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} {D : ILS} {ξ : Kind} {Y : SYD}
    {xs : DualPart} {j : ℕ} {c : Signs}

/-- The fitting row equations and shape produce the typed unmarked shape -/
theorem pencil_slice_sign (hr : RowType Q ξ.dual 0) (ht : T ∈ Q.p) (hc : HasColumns T (doubledOrbit ξ xs j)) (hf : Fits Q T D) : Typed ξ.dual D.unmark ∧ HasShape D.unmark (doubledOrbit ξ xs j) := by
  refine ⟨Graded.typed_rows (L := D.unmark) ht hr ?_, Infinitesimal.shape_of_fit ht hc hf⟩
  intro n
  rw [zero_add]
  exact Graded.fits_iff.mp hf n

end BMSZ.Theory.LeviExtension.Effective
