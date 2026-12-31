import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilDoubleFormula

/-! # The exceptional indicator depends on its diagram only through the first column size -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} {D : ILS} {ξ : Kind} {Y : SYD}
    {xs : DualPart} {j : ℕ}

/-- The exceptional indicator depends on its diagram only through the first column size. -/
theorem pencil_limit_sign (hu : first (cols Y) = first (momentDescent xs j)) : exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) = exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (momentDescent xs j) := by
  unfold exceptional
  rw [hu]

end BMSZ.Theory.LeviExtension.Effective
