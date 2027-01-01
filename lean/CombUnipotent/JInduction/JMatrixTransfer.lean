import CombUnipotent.CountingProof.WeylFibre
import CombUnipotent.JInduction.JMatrixKernel
import CombUnipotent.JInduction.JGenerateSimple
import CombUnipotent.JInduction.JMatrixEmbedding

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Extension by a projection onto the input inside the original ambient space. -/
theorem generated_matrix_transfer [Finite G] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) (hA : A.IsIrreducible) (h : finrank ℂ (A.IntertwiningMap (P.comp φ)) = 1) (q : V →ₗ[ℂ] U) (hq : q.comp f.toLinearMap = LinearMap.id) (L : V →ₗ[ℂ] (generated φ A P f).toSubmodule) : (∃ r : MonoidAlgebra ℂ G, (((generated φ A P f).toRepresentation.asAlgebraHom r).comp (f.toLinearMap.codRestrict (generated φ A P f).toSubmodule (generated_mem φ A P f))).comp q = L) ↔ LinearMap.ker q ≤ LinearMap.ker L := by
  exact action_matrix_extended (generated φ A P f).toRepresentation
    (generated_irreducible φ A P f hf h)
    (f.toLinearMap.codRestrict (generated φ A P f).toSubmodule (generated_mem φ A P f))
    (generated_matrix_injective φ A P f hf hA)
    q f.toLinearMap hq L

end BMSZ.Counting.JInduction
