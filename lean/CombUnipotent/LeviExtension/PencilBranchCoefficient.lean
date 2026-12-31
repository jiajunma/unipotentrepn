import CombUnipotent.LeviExtension.PencilBranchDimension
import CombUnipotent.LeviExtension.PencilLimitWitness
import CombUnipotent.LeviExtension.CartanTermCardinal

/-! # The branch dimension identity and the coefficient formula give the goal -/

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

/-- The branch dimension identity and the coefficient formula give the goal. -/
theorem pencil_branch_coefficient
    (hr : RowType Q ξ.dual 0)
    (hy : Permitted ξ.dual (kappa ξ xs.sum j) Y)
    (ha : c ∈ choices ξ.dual (kappa ξ xs.sum j) Y)
    (ht : T ∈ Q.p)
    (hn : IsNilpotent T)
    (hf : Fits Q T D)
    (he : point D.unmark = point (term ξ.dual (kappa ξ xs.sum j) Y c))
    (h : Fintype.card Λ = (if exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) then 2 else 1))
    (hm : SYD.Over ξ.dual (cols Y) p m) :
    inductionMap ξ.dual (kappa ξ xs.sum j) m (point D.unmark) = m (point Y) * (Fintype.card Λ : ℤ) := by
  have hdim := pencil_branch_dimension hr hy ha ht hn hf he h
  rw [he, hdim]
  exact hm.coefficient hy ha

end BMSZ.Theory.LeviExtension.Effective
