import CombUnipotent.Theory.OrthogonalCartanDeterminant

/-! # Permutation and sign matrices on the two orthogonal signature spaces -/

noncomputable section

namespace BMSZ.Theory.OrthogonalCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open GenuineCartan (Plane scale)
open ClassicalSpace (Coord orthogonal)
open FineMatrix.RealO (split split_pad pad split_dot split_star)
open scoped Classical ComplexConjugate

variable {n r : ℕ}

open scoped Matrix
open SignedPerm (parity parity_sq)
open FineMatrix (RealO)
variable (g : SignedPerm (Fin n))

/-- Permute the orthogonal coordinates in either signature. -/
def permute (p : Equiv.Perm (Fin n)) : Coord n ≃ₗ[ℂ] Coord n where
  toFun x i := x (p i)
  invFun x i := x (p.symm i)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem permute_dot (p : Equiv.Perm (Fin n)) (x y : Coord n) :
    permute p x ⬝ᵥ permute p y = x ⬝ᵥ y :=
  Equiv.sum_comp p (fun i ↦ x i * y i)

theorem permute_det (p : Equiv.Perm (Fin n)) :
    LinearMap.det (permute p).toLinearMap * LinearMap.det (permute p).toLinearMap = 1 := by
  let M := LinearMap.toMatrix' (permute p).toLinearMap
  have he : Mᵀ * M = 1 := by
    ext i j
    have h := permute_dot p (Pi.single i 1) (Pi.single j 1)
    have hm (x) : M *ᵥ x = permute p x := LinearMap.toMatrix'_mulVec _ _
    rw [← hm,← hm,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at h
    simpa [Matrix.mul_apply,dotProduct,Matrix.one_apply,Pi.single_apply,eq_comm,Function.swap] using h
  have hd := congrArg Matrix.det he
  simpa [M,LinearMap.det_toMatrix',Matrix.det_transpose,Matrix.det_mul] using hd

def signs : Coord n ≃ₗ[ℂ] Coord n where
  toFun x i := g.ε i * x i
  invFun x i := g.ε i * x i
  left_inv x := by ext i; simp [← mul_assoc,g.sq]
  right_inv x := by ext i; simp [← mul_assoc,g.sq]
  map_add' x y := by ext i; simp [mul_add]
  map_smul' a x := by ext i; simp [mul_left_comm]

theorem signs_dot (x y : Coord n) : signs g x ⬝ᵥ signs g y = x ⬝ᵥ y := by
  apply Finset.sum_congr rfl
  intro i _
  change g.ε i * x i * (g.ε i * y i) = _
  rw [mul_mul_mul_comm,g.sq,one_mul]

theorem signs_star (x : Coord n) : star (signs g x) = signs g (star x) := by
  ext i
  rcases g.signs i with he|he <;> simp [signs,he]

theorem signs_det : LinearMap.det (signs g).toLinearMap = parity g := by
  have h : (signs g).toLinearMap = (Matrix.diagonal g.ε).mulVecLin := by
    apply LinearMap.ext
    intro x
    funext i
    exact (Matrix.mulVec_diagonal g.ε x i).symm
  rw [h,Matrix.det_mulVecLin,Matrix.det_diagonal]
  rfl

end BMSZ.Theory.OrthogonalCartan
