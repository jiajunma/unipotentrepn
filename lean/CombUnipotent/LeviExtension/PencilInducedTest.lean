import CombUnipotent.LeviExtension.PencilLimitWitness
import CombUnipotent.LeviExtension.PencilLimitNonzero

/-! # The pencil limit witness applies after transporting along the column-list equality -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} {D : ILS} {ξ : Kind} {Y : SYD}
    {xs : DualPart} {j : ℕ} {c : Signs}
    {m : SYD.Cycle} {p : Signs}

/-- The pencil limit witness applies after transporting along the column-list equality. -/
theorem pencil_induced_test {W : SYD} (heq : cols W = cols Y) (hW : Permitted ξ.dual (kappa ξ xs.sum j) W) (he : point D.unmark = point (term ξ.dual (kappa ξ xs.sum j) W c)) : exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) = true → value D.unmark (position (cols Y) (kappa ξ xs.sum j)) = eqPair 1 := by
  rw [← heq]
  exact pencil_limit_witness hW he

end BMSZ.Theory.LeviExtension.Effective
