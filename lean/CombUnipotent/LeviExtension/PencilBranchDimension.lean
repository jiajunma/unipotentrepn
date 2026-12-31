import CombUnipotent.LeviExtension.PencilBranchTest
import CombUnipotent.LeviExtension.PencilLimitWitness
import CombUnipotent.LeviExtension.CartanTermCardinal

/-! # The pencil branch has the Cartan term cardinality -/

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

/-- The pencil branch has the Cartan term cardinality. -/
theorem pencil_branch_dimension
    (hr : RowType Q ξ.dual 0)
    (hy : Permitted ξ.dual (kappa ξ xs.sum j) Y)
    (ha : c ∈ choices ξ.dual (kappa ξ xs.sum j) Y)
    (ht : T ∈ Q.p)
    (hn : IsNilpotent T)
    (hf : Fits Q T D)
    (he : point D.unmark = point (term ξ.dual (kappa ξ xs.sum j) Y c))
    (h : Fintype.card Λ = (if exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) then 2 else 1)) :
    Fintype.card Λ = SYD.multiplicity ξ.dual (kappa ξ xs.sum j) (rows Y) := by
  have hJ : Fintype.card Λ =
      (if exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) then
        (if value D.unmark (position (cols Y) (kappa ξ xs.sum j)) = eqPair 1 then 2 else 0)
       else 1) := pencil_branch_test hy he h
  exact cartan_term_cardinal (J := Λ) (Λ := Λ) hr hy ha ht hn hf he hJ rfl

end BMSZ.Theory.LeviExtension.Effective
