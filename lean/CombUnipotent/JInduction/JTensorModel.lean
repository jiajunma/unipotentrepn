import CombUnipotent.Specht.Outer
import CombUnipotent.JInduction.Passage

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath
open scoped Classical TensorProduct MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The ambient group acts on outputs and the subgroup acts on inputs by its inverse. -/
def biOperators (S : Representation ℂ G Z) (A : Representation ℂ H U) :
    Representation ℂ (G × H) (U →ₗ[ℂ] Z) :=
  Representation.linHom (A.comp (MonoidHom.snd G H)) (S.comp (MonoidHom.fst G H))

/-- The external product in the order used for the two actions in (3.19). -/
def biTensor [FiniteDimensional ℂ U] (S : Representation ℂ G Z) (A : Representation ℂ H U) :
    (Wreath.outer S A.dual).Equiv (biOperators S A) :=
  (Representation.TensorProduct.comm (ρ := S.comp (MonoidHom.fst G H))
    (σ := Representation.dual (A.comp (MonoidHom.snd G H)))).trans
    (Representation.Equiv.dualTensorHom (A.comp (MonoidHom.snd G H)) (S.comp (MonoidHom.fst G H)))

/-- Extend the action matrix from the input by the given projection. -/
def biExtension [FiniteDimensional ℂ U] (S : Representation ℂ G Z) (A : Representation ℂ H U)
    (q : V →ₗ[ℂ] U) : (Z ⊗[ℂ] Module.Dual ℂ U) →ₗ[ℂ] V →ₗ[ℂ] Z :=
  (LinearMap.lcomp ℂ Z q).comp (biTensor S A).toLinearEquiv.toLinearMap

end BMSZ.Counting.JInduction
