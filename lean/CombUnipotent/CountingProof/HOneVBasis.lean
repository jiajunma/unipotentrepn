import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HeckeCanonical
import CombUnipotent.CountingProof.HOneVLinIndep
import CombUnipotent.CountingProof.HOneVSpan

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The bar-fixed basis in the normalization of H1. -/
theorem canonical_basis  : ∃ b : Module.Basis W Scalars (Regular W), ∀ x : W, b x = canonical cs x := by
  have hsp : (⊤ : Submodule Scalars (Regular W)) ≤
      Submodule.span Scalars (Set.range (canonical cs)) :=
    le_of_eq (canonical_span cs).symm
  exact ⟨Module.Basis.mk (canonical_independent cs) hsp,
    fun x => Module.Basis.mk_apply (canonical_independent cs) hsp x⟩

end BMSZ.Counting.Hecke
