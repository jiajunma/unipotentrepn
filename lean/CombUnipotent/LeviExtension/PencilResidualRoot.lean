import CombUnipotent.LeviExtension.PencilColumnWidth

/-! # Standard coordinates for one nonzero root on a row -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ}
    (A : StringFamily Q l) (δ : Bool)

/-- Standard coordinates for one nonzero root on a row. -/
abbrev pencilResidualRoot (i : Fin l) :=
  Fin (pencilColumnWidth δ i.val (finrank ℂ (A.M i).V)) → ℂ

end BMSZ.Theory.LeviExtension.Effective
