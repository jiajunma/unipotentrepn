import CombUnipotent.JInduction.JAssembleGlobal
import CombUnipotent.JInduction.JAssembleColumn
import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The intrinsic column on the whole ambient space. -/
theorem intrinsic_column_action [Fintype G] [Fintype C] [Fintype H] [FiniteDimensional ℂ U] (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (hA : A.IsIrreducible) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) (hm : finrank ℂ (A.IntertwiningMap (P.comp φ)) = 1) (q : Representation.IntertwiningMap (P.comp φ) A) (hq : q.toLinearMap.comp f.toLinearMap = LinearMap.id) (S : Representation ℂ G Z) (i : S.IntertwiningMap P) (a : A.IntertwiningMap (S.comp φ)) (hpost : post φ A i a = f) [FiniteDimensional ℂ Z] (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (hS : S.IsIrreducible) (T : U →ₗ[ℂ] Z) (v : V) : P.asAlgebraHom (matrixLift S (T.comp (q.comp (restrictMap φ i)).toLinearMap)) v = i (T (q v)) := by
  rw [← assembled_matrix_lift φ e he S A (q.comp (restrictMap φ i)) T
    (nonzero_restriction_domain φ A P f hf)]
  exact assembled_column_action φ A P hA f hf hm q hq S i a hpost e he hS T v

end BMSZ.Counting.JInduction
