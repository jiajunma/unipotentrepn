import CombUnipotent.Annihilator.Powers
import CombUnipotent.JInduction.JTensorEvaluate
import CombUnipotent.JInduction.JTensorPure

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- The pure power as a vector of the actual homogeneous function space. -/
def homogeneousInput (d : ℕ) (ν : Module.Dual ℂ E) : Powers.space (E := E) ⊤ d :=
  ⟨(⇑ν : E → ℂ) ^ d, Powers.pure Submodule.mem_top d⟩

/-- A bivariate function read from the operator on the degree d space. -/
def powerRead (d : ℕ) (A : Module.End ℂ (Powers.space (E := E) ⊤ d))
    (ν : Module.Dual ℂ E) (x : E) : ℂ :=
  (A (homogeneousInput d ν)).val x

/-- The first test of a column through the prescribed inclusion and row map. -/
def powerColumn (d : ℕ) (i : Z →ₗ[ℂ] Powers.space (E := E) ⊤ d)
    (q : Powers.space (E := E) ⊤ d →ₗ[ℂ] U) (T : U →ₗ[ℂ] Z) :
    Module.Dual ℂ E → E → ℂ :=
  powerRead d (i.comp (T.comp q))

end BMSZ.Counting.JInduction
