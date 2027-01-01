import CombUnipotent.JInduction.JAssembleTranslate
import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The assembled family acts by the block evaluation. -/
theorem coset_family_action [Fintype C] [Fintype H] [FiniteDimensional ℂ U] (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (hA : A.IsIrreducible) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) (hm : finrank ℂ (A.IntertwiningMap (P.comp φ)) = 1) (q : Representation.IntertwiningMap (P.comp φ) A) (hq : q.toLinearMap.comp f.toLinearMap = LinearMap.id) (S : Representation ℂ G Z) (i : S.IntertwiningMap P) (a : A.IntertwiningMap (S.comp φ)) (hpost : post φ A i a = f) (d : C → G) (B : C → Module.End ℂ U) (v : V) : P.asAlgebraHom (cosetAssemble φ d (fun c => matrixLift A (B c))) v = i (blockEvaluate S d a.toLinearMap B (q v)) := by
  change P.asAlgebraHom (cosetAssemble φ d (fun c => matrixLift A (B c))) v =
    i.toLinearMap (blockEvaluate S d a.toLinearMap B (q v))
  rw [cosetAssemble, map_sum, LinearMap.sum_apply, blockEvaluate_apply, map_sum]
  apply Finset.sum_congr rfl
  intro c _
  exact coset_translated_action φ A P hA f hf hm q hq S i a hpost (d c) (B c) v

end BMSZ.Counting.JInduction
