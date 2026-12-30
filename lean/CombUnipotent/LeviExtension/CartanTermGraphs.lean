import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # The cardinality of J equals the marked choice count -/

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

/-- The cardinality of J equals the marked choice count. -/
theorem cartan_term_graphs (hr : RowType C s 0) (hp : Permitted s k E) (ht : T ∈ C.p) (hc : HasColumns T (induceComplex s k (cols E))) (hf : Fits C T D) (hJ : Fintype.card J = (if exceptional (orthogonal s) k (cols E) then (if value D.unmark (position (cols E) k) = eqPair 1 then 2 else 0) else 1)) : Fintype.card J = {P | fixed_choice C T (cols E) k P}.ncard := by exact hJ.trans (marked_count hr hp ht hc hf).symm

end BMSZ.Theory.LeviExtension.Effective
