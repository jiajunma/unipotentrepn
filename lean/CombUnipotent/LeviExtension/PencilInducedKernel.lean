import CombUnipotent.LeviExtension.PencilLimitWitness
import CombUnipotent.LeviExtension.PencilLimitNonzero

/-! # The cardinality identity follows by splitting on exceptionality -/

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

/-- The cardinality identity follows by splitting on exceptionality. -/
theorem pencil_induced_kernel (hbad : ¬ (exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) = true → value D.unmark (position (cols Y) (kappa ξ xs.sum j)) = eqPair 1)) : Fintype.card Empty = (if exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) then (if value D.unmark (position (cols Y) (kappa ξ xs.sum j)) = eqPair 1 then 2 else 0) else 1) := by
  classical
  by_cases hex : exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) = true
  · have hne : value D.unmark (position (cols Y) (kappa ξ xs.sum j)) ≠ eqPair 1 := by
      intro hval
      exact hbad (fun _ => hval)
    rw [if_pos hex, if_neg hne]
    simp
  · exact False.elim (hbad (fun hE => (hex hE).elim))

end BMSZ.Theory.LeviExtension.Effective
