import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RepresentationTheory.Coinvariants

/-! # The two relative arrows on exterior tensors before compact coinvariants -/

noncomputable section
namespace BMSZ.AC.Relative
open Module TensorProduct Representation
open scoped TensorProduct

variable {L U G : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup U] [Module ℂ U] [Group G]

/-- The action of each noncompact direction need not commute with
the others. We only require covariance for the two compact actions. -/
structure Operators (G L U : Type) [Group G] [AddCommGroup L] [Module ℂ L]
    [AddCommGroup U] [Module ℂ U] where
  adj : Representation ℂ G L
  coeff : Representation ℂ G U
  act : L →ₗ[ℂ] End ℂ U
  cov : ∀ (g : G) B u, coeff g (act B u) = act (adj g B) (coeff g u)

variable (T : Operators G L U)

namespace Operators

def first : L ⊗[ℂ] U →ₗ[ℂ] U :=
  TensorProduct.lift T.act

theorem first_apply (B : L) (u : U) : T.first (B ⊗ₜ[ℂ] u) = T.act B u := rfl

/-- The order of the two summands gives the commutator [B,D]. -/
def alternating : L [⋀^Fin 2]→ₗ[ℂ] (U →ₗ[ℂ] L ⊗[ℂ] U) where
  toFun w := (TensorProduct.mk ℂ L U (w 0)).comp (T.act (w 1)) -
    (TensorProduct.mk ℂ L U (w 1)).comp (T.act (w 0))
  map_update_add' w i x y := by
    apply LinearMap.ext
    intro u
    fin_cases i <;>
      simp [Function.update,TensorProduct.tmul_add] <;> abel
  map_update_smul' w i c x := by
    apply LinearMap.ext
    intro u
    fin_cases i <;>
      simp [Function.update,TensorProduct.smul_tmul',smul_sub]
  map_eq_zero_of_eq' w i j h ne := by
    have he : w 0 = w 1 := by
      fin_cases i <;> fin_cases j <;> first | exact h | exact h.symm | exact (ne rfl).elim
    rw [he,sub_self]

def second : (⋀[ℂ]^2 L) ⊗[ℂ] U →ₗ[ℂ] L ⊗[ℂ] U :=
  TensorProduct.lift (exteriorPower.alternatingMapLinearEquiv T.alternating)

theorem second_apply (w : Fin 2 → L) (u : U) :
    T.second (exteriorPower.ιMulti ℂ 2 w ⊗ₜ[ℂ] u) =
      w 0 ⊗ₜ[ℂ] T.act (w 1) u - w 1 ⊗ₜ[ℂ] T.act (w 0) u := by
  rw [second,TensorProduct.lift.tmul,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem commutator (w : Fin 2 → L) (u : U) :
    T.first (T.second (exteriorPower.ιMulti ℂ 2 w ⊗ₜ[ℂ] u)) =
      T.act (w 0) (T.act (w 1) u) - T.act (w 1) (T.act (w 0) u) := by
  rw [T.second_apply,map_sub,T.first_apply,T.first_apply]

end Operators

end BMSZ.AC.Relative
