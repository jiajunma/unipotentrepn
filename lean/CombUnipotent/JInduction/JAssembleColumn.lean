import CombUnipotent.JInduction.JAssembleEvaluate
import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The assembled section acts through the simple column. -/
theorem assembled_column_action [Fintype G] [Fintype C] [Fintype H] [FiniteDimensional ℂ U] (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (hA : A.IsIrreducible) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) (hm : finrank ℂ (A.IntertwiningMap (P.comp φ)) = 1) (q : Representation.IntertwiningMap (P.comp φ) A) (hq : q.toLinearMap.comp f.toLinearMap = LinearMap.id) (S : Representation ℂ G Z) (i : S.IntertwiningMap P) (a : A.IntertwiningMap (S.comp φ)) (hpost : post φ A i a = f) [FiniteDimensional ℂ Z] (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (hS : S.IsIrreducible) (T : U →ₗ[ℂ] Z) (v : V) : P.asAlgebraHom (cosetAssemble φ (fun c => e (c,1)) (fun c => matrixLift A ((blockRestrict S (fun c => e (c,1)) (q.comp (restrictMap φ i)).toLinearMap ((finrank ℂ Z : ℂ) / ((Fintype.card C : ℂ) * (finrank ℂ U : ℂ))) T) c))) v = i (T (q v)) := by
  rw [coset_family_action φ A P hA f hf hm q hq S i a hpost]
  rw [block_right_inverse φ e he S hS A a (q.comp (restrictMap φ i))
    (retraction_after_post φ A P S f i a hpost q hq)
    (nonzero_restriction_domain φ A P f hf) T]

end BMSZ.Counting.JInduction
