import CombUnipotent.Annihilator.CoproductMatrix
import CombUnipotent.Annihilator.InvariantForm
import CombUnipotent.Annihilator.HighestVector
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Coadjoint action on the coefficients of a finite representation -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {n : ℕ} {M N : Fibre D.U}
namespace Arrays
open LieAlgebra
variable (K : D.InvariantForm) (e : Basis (Fin n) ℂ M.V)

def coefficient (i j : Fin n) : Dual ℂ D.L where
  toFun x := e.coord i (M.d (D.gen x) (e j))
  map_add' x y := by rw [map_add,map_add,LinearMap.add_apply,map_add]
  map_smul' c x := by rw [map_smul,map_smul,LinearMap.smul_apply,map_smul,RingHom.id_apply]

theorem coefficient_product (x y : D.L) (i j : Fin n) :
    e.coord i (M.d (D.gen x) (M.d (D.gen y) (e j))) =
      ∑ k, coefficient e i k x * coefficient e k j y := by
  rw [← e.sum_repr (M.d (D.gen y) (e j)),map_sum,map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul,map_smul,smul_eq_mul,mul_comm]
  rfl

theorem coefficient_adjoint (x : D.L) (i j : Fin n) :
    -((coefficient e i j).comp (ad ℂ D.L x)) =
    ∑ k, (coefficient e k j x • coefficient e i k - coefficient e i k x • coefficient e k j) := by
  apply LinearMap.ext
  intro y
  change - e.coord i (M.d (D.gen ⁅x,y⁆) (e j)) = _
  rw [Flag.commutator_action,map_sub,coefficient_product,coefficient_product,neg_sub,
    LinearMap.sum_apply,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_comm (coefficient e k j x)]

/-- The matrix of generators obtained using the inverse of the invariant form. -/
def universalMatrix : Matrix (Fin n) (Fin n) D.U :=
  Matrix.of fun i j ↦ D.gen (K.form.symm (coefficient e i j))

theorem universal_commutator (x : D.L) (i j : Fin n) :
    D.gen x * universalMatrix K e i j - universalMatrix K e i j * D.gen x =
      ∑ k, (coefficient e k j x • universalMatrix K e i k -
        coefficient e i k x • universalMatrix K e k j) := by
  let f := coefficient e i j
  change D.gen x * D.gen (K.form.symm f) - D.gen (K.form.symm f) * D.gen x = _
  rw [← D.bracket_gen,ad_apply,K.equivariant,← map_neg]
  unfold f
  rw [coefficient_adjoint,map_sum,map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sub,map_smul,map_smul,map_sub,map_smul,map_smul]
  rfl

end Arrays
end BMSZ.Counting.Continuation.AV
