import CombUnipotent.JInduction.JAssemblePost
import CombUnipotent.JInduction.JAssembleLift
import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The translated term in the ambient module. -/
theorem coset_translated_action [Fintype H] [FiniteDimensional ℂ U]
    (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V)
    (hA : A.IsIrreducible) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0)
    (hm : finrank ℂ (A.IntertwiningMap (P.comp φ)) = 1)
    (q : Representation.IntertwiningMap (P.comp φ) A)
    (hq : q.toLinearMap.comp f.toLinearMap = LinearMap.id)
    (S : Representation ℂ G Z) (i : S.IntertwiningMap P)
    (a : A.IntertwiningMap (S.comp φ)) (hpost : post φ A i a = f)
    (g : G) (L : Module.End ℂ U) (v : V) :
    P.asAlgebraHom ((MonoidAlgebra.single g (1 : ℂ)) *
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ φ (matrixLift A L)) v =
      i (S g (a (L (q v)))) := by
  rw [map_mul, P.asAlgebraHom_single_one, Module.End.mul_apply,
    coset_subgroup_action φ A P hA f hf hm q hq L v,
    ← matrix_post_apply φ S A P f i a hpost]
  exact (Representation.IntertwiningMap.isIntertwining S P i g _).symm

end BMSZ.Counting.JInduction
