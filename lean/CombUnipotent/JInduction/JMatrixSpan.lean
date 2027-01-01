import CombUnipotent.CountingProof.WeylFibre
import CombUnipotent.JInduction.JMatrixOrbit
import CombUnipotent.JInduction.JGenerateSimple
import CombUnipotent.JInduction.JMatrixEmbedding

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The orbit of the input map spans all matrices into the actual constituent. -/
theorem generated_matrix_span [Finite G] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) (hA : A.IsIrreducible) (h : finrank ℂ (A.IntertwiningMap (P.comp φ)) = 1) : Submodule.span ℂ (Set.range fun g => ((generated φ A P f).toRepresentation g).comp (f.toLinearMap.codRestrict (generated φ A P f).toSubmodule (generated_mem φ A P f))) = ⊤ := by
  exact action_matrix_orbit_span (generated φ A P f).toRepresentation
    (generated_irreducible φ A P f hf h)
    (f.toLinearMap.codRestrict (generated φ A P f).toSubmodule (generated_mem φ A P f))
    (generated_matrix_injective φ A P f hf hA)

end BMSZ.Counting.JInduction
