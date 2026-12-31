import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # Transport the value equality along the point equality -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} {D : ILS} {ξ : Kind} {Y : SYD}
    {xs : DualPart} {j : ℕ} {c : Signs}

/-- Transport the value equality along the point equality. -/
theorem pencil_limit_witness (hy : Permitted ξ.dual (kappa ξ xs.sum j) Y) (he : point D.unmark = point (term ξ.dual (kappa ξ xs.sum j) Y c)) : exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) = true → value D.unmark (position (cols Y) (kappa ξ xs.sum j)) = eqPair 1 := by
  intro hex
  exact (point_eq.mp he _).trans (exceptional_term hy hex c)

end BMSZ.Theory.LeviExtension.Effective
