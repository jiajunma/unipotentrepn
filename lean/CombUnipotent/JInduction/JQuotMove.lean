import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- A left translate acts by a single translated vector with the same row. -/
theorem supported_translate_action (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (q : V →ₗ[ℂ] U) (c : ι → MonoidAlgebra ℂ G) (v : ι → Z) (l : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, P.asAlgebraHom (c j) x = l j (q x) • i (v j)) (g : G) (j : ι) (x : V) : P.asAlgebraHom (MonoidAlgebra.single g (1 : ℂ) * c j) x = l j (q x) • i (S g (v j)) := by
  rw [map_mul, Module.End.mul_apply, Representation.asAlgebraHom_single_one, ha, map_smul,
    ← Representation.IntertwiningMap.isIntertwining S P i g (v j)]

end BMSZ.Counting.JInduction
