import CombUnipotent.LeviExtension.PencilColumnLength

/-! # Primitive coordinates on the part of a row kept in the middle -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ}
    (A : StringFamily Q l) (δ : Bool)

/-- Primitive coordinates on the part of a row kept in the middle. -/
abbrev pencilResidualRow (i : Fin l) :=
  Fin (pencilColumnLength δ i.val) → (A.M i).V

end BMSZ.Theory.LeviExtension.Effective
