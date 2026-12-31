import CombUnipotent.LeviExtension.PencilLimitSign
import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.LeviExtension.PencilDoubleCenter

/-! # The limit sign rewrite reduces the claim to the double formula -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} {D : ILS} {ξ : Kind} {Y : SYD}
    {xs : DualPart} {j : ℕ}

/-- The limit sign rewrite reduces the claim to the double formula. -/
theorem pencil_limit_dimension (h : Good ξ xs j) (hp : Partition (orthogonal ξ) xs) (hn : 2 ≤ xs.sum) (hu : first (cols Y) = first (momentDescent xs j)) (hc : HasColumns T (doubledOrbit ξ xs j)) : column T 1 + (if exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) then 1 else 0) = kappa ξ xs.sum j := by
  rw [pencil_limit_sign (ξ := ξ) hu]
  exact (pencil_double_formula h hp hn hc).1

end BMSZ.Theory.LeviExtension.Effective
