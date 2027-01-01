import CombUnipotent.JInduction.JAssembleAmbient
import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The lift gives the specified column on the actual occurrence. -/
theorem intrinsic_column_on_occurrence
    [Fintype G] [Fintype C] [Fintype H] [FiniteDimensional ℂ U]
    (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V)
    (hA : A.IsIrreducible) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0)
    (hm : finrank ℂ (A.IntertwiningMap (P.comp φ)) = 1)
    (q : Representation.IntertwiningMap (P.comp φ) A)
    (hq : q.toLinearMap.comp f.toLinearMap = LinearMap.id)
    (S : Representation ℂ G Z) (i : S.IntertwiningMap P)
    (a : A.IntertwiningMap (S.comp φ)) (hpost : post φ A i a = f)
    [FiniteDimensional ℂ Z] (e : C × H ≃ G)
    (he : ∀ c h, e (c,h) = e (c,1) * φ h) (hS : S.IsIrreducible)
    (T : U →ₗ[ℂ] Z) (u : U) :
    P.asAlgebraHom (matrixLift S (T.comp (q.comp (restrictMap φ i)).toLinearMap)) (f u) = i (T u) := by
  have hqu : q (f u) = u := by
    have h := LinearMap.congr_fun hq u
    change q (f u) = u at h
    exact h
  rw [intrinsic_column_action φ A P hA f hf hm q hq S i a hpost e he hS T (f u), hqu]

end BMSZ.Counting.JInduction
