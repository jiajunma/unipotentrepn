import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilShortAmbient
import CombUnipotent.LeviExtension.PencilDoubleFormula

/-! # Combine the center position with the ambient multiplier and value consequences -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} {D : ILS} {ξ : Kind} {Y : SYD}
    {xs : DualPart} {j : ℕ}

/-- Combine the center position with the ambient multiplier and value consequences. -/
theorem pencil_limit_ambient (h : Good ξ xs j) (hp : Partition (orthogonal ξ) xs) (hn : 2 ≤ xs.sum) (hy : Permitted ξ.dual (kappa ξ xs.sum j) Y) (hu : first (cols Y) = first (momentDescent xs j)) (hr : RowType Q ξ.dual 0) (hs : exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) = true → value D.unmark (position (cols Y) (kappa ξ xs.sum j)) = eqPair 1) : exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) = true → Q.ε = 1 ∧ Q.d = 1 ∧ value D.unmark 0 = (1,1) := by
  intro he
  have hj : position (cols Y) (kappa ξ xs.sum j) = 0 :=
    (pencil_double_center h hp hn hy hu he).2
  have hamb := pencil_short_ambient hr hy he hj
  have hv := hs he
  rw [hj] at hv
  exact ⟨hamb.1, hamb.2, hv⟩

end BMSZ.Theory.LeviExtension.Effective
