import CombUnipotent.LeviExtension.PencilResidualConjugate
import CombUnipotent.Analysis.IntegralMarkOrbitClassification

/-! # Conjugate the given frame into T -/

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

/-- Conjugate the given frame into T. -/
theorem pencil_residual_orbit (H : Frame A) (he : A.element.read l = D.unmark) (ht : T ∈ Q.p) (hn : IsNilpotent T) (hf : Fits Q T D) : ∃ H' : Frame A, H'.X = T := by
  have hHn : IsNilpotent H.X := ⟨l, H.power⟩
  obtain ⟨i, hi, hconj⟩ := (orbit_iff H.mem ht hHn hn (H.fits he) hf).mp rfl
  obtain ⟨H', hX⟩ := pencil_residual_conjugate H i hi
  exact ⟨H', hX.trans hconj⟩

end BMSZ.Theory.LeviExtension.Effective
