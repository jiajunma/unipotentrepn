import CombUnipotent.LeviExtension.CartanTermShape
import CombUnipotent.LeviExtension.CartanTermGraphs
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # The Cartan term cardinality equals the SYD multiplicity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open BMSZ BMSZ.Orbit ClassicalSpace Levi MvPolynomial
open ClassicalSpace.PolarOrbit SYD BMSZ.Analysis

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {T : Module.End ℂ V} {k : ℕ}
    {s : Kind} {E : SYD} {D : ILS} {c p : Signs}
    {J Λ : Type} [Fintype J] [Fintype Λ] {m : SYD.Cycle}

/-- The Cartan term cardinality equals the SYD multiplicity. -/
theorem cartan_term_cardinal
    (hr : RowType C s 0) (hp : Permitted s k E) (ha : c ∈ choices s k E)
    (ht : T ∈ C.p) (hn : IsNilpotent T) (hf : Fits C T D)
    (he : point D.unmark = point (term s k E c))
    (hJ : Fintype.card J = (if exceptional (orthogonal s) k (cols E) then (if value D.unmark (position (cols E) k) = eqPair 1 then 2 else 0) else 1))
    (hΛ : Fintype.card Λ = Fintype.card J) :
    Fintype.card Λ = SYD.multiplicity s k (rows E) := by
  have hc : HasColumns T (induceComplex s k (cols E)) :=
    cartan_term_shape hp ha ht hn hf he
  rw [hΛ, hJ]
  exact (marked_count hr hp ht hc hf).symm.trans
    (signed_term_count hr hp ha ht hn hf he)

end BMSZ.Theory.LeviExtension.Effective
