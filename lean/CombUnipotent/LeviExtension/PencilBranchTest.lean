import CombUnipotent.LeviExtension.PencilLimitWitness
import CombUnipotent.LeviExtension.CartanTermCardinal

/-! # The cardinality follows by splitting the exceptional test -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} {D : ILS} {ξ : Kind} {Y : SYD}
    {xs : DualPart} {j : ℕ} {c : Signs}
    {Λ : Type} [Fintype Λ] {p : Signs} {m : SYD.Cycle}

/-- The cardinality follows by splitting the exceptional test. -/
theorem pencil_branch_test {D : ILS} {ξ : Kind} {Y : SYD} {xs : DualPart} {j : ℕ} {c : Signs} {Λ : Type} [Fintype Λ] (hy : Permitted ξ.dual (kappa ξ xs.sum j) Y) (he : point D.unmark = point (term ξ.dual (kappa ξ xs.sum j) Y c)) (h : Fintype.card Λ = (if exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) then 2 else 1)) : Fintype.card Λ = (if exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) then (if value D.unmark (position (cols Y) (kappa ξ xs.sum j)) = eqPair 1 then 2 else 0) else 1) := by
  rw [h]
  by_cases hex : exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) = true
  · rw [if_pos hex, if_pos hex, if_pos (pencil_limit_witness hy he hex)]
  · rw [if_neg hex, if_neg hex]

end BMSZ.Theory.LeviExtension.Effective
