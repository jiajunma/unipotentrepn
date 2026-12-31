import CombUnipotent.LeviExtension.PencilLimitWitness
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # Case splitting on exceptionality proves positivity directly -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} {D : ILS} {ξ : Kind} {Y : SYD}
    {xs : DualPart} {j : ℕ} {c : Signs}

/-- Case splitting on exceptionality proves positivity directly. -/
theorem pencil_limit_nonzero (hy : Permitted ξ.dual (kappa ξ xs.sum j) Y) (he : point D.unmark = point (term ξ.dual (kappa ξ xs.sum j) Y c)) : 0 < (if exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) then (if value D.unmark (position (cols Y) (kappa ξ xs.sum j)) = eqPair 1 then 2 else 0) else 1 : ℕ) := by
  cases hE : exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) with
  | false => simp [hE]
  | true =>
    have hterm := exceptional_term hy hE c
    have hval := (point_eq.mp he (position (cols Y) (kappa ξ xs.sum j))).trans hterm
    simp [hE, hval]

end BMSZ.Theory.LeviExtension.Effective
