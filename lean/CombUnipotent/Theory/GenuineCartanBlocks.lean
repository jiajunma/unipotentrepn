import CombUnipotent.Theory.GenuineCartanLift
import CombUnipotent.Theory.FineVoganFlag

/-! # Reading the actual sign square after ordering the isotropic slots -/

noncomputable section

namespace BMSZ.Theory.GenuineCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open scoped Classical Matrix

open GoodUnitary (Slots)
open GLUnitary (standard)
open ClassicalSpace (Coord)
open FineMatrix (toCoord)
variable {n : ℕ} {b : DualPart} (e : Fin n ≃ Slots b) (a : Torus n)

/-- The diagonal matrix on the GL side in the given ordering of the
isotropic flag. -/
def block : standard b ℝ :=
  ⟨Matrix.GeneralLinearGroup.diagonal (fun i ↦ a (e.symm i)),Matrix.blockTriangular_diagonal _⟩

theorem block_val : (block e a).val.val = Matrix.diagonal fun i ↦ (a (e.symm i)).val := rfl

theorem block_axis : toCoord e (block e a).val.val = Matrix.diagonal fun i ↦ ((a i).val : ℂ) := by
  ext i j
  change ((block e a).val.val (e i) (e j) : ℂ) = _
  simp [block_val,Matrix.diagonal_apply,apply_ite Complex.ofReal]

theorem block_apply (x : Coord n) :
    toCoord e (block e a).val.val *ᵥ x = (scale a (x,0)).1 := by
  funext i
  rw [block_axis,Matrix.mulVec_diagonal]
  rfl

theorem block_det : GLUnitary.signDet _ (block e a).val = orientation n a := by
  rw [GLUnitary.signDet_apply,block_val,Matrix.det_diagonal,Equiv.prod_comp e.symm (fun i ↦ (a i).val),
    orientation_diagonal,GLUnitary.signDet_apply]
  change _ = if 0 < (Matrix.diagonal fun i ↦ (a i).val).det then 1 else -1
  rw [Matrix.det_diagonal]

theorem block_thin : FineRefine.Thin (block e a) := by
  intro j i k h
  change (block e a).val.val ⟨j,i⟩ ⟨j,k⟩ = 0
  rw [block_val,Matrix.diagonal_apply_ne]
  exact fun he ↦ (ne_of_gt h) (sigma_mk_injective he)

def upper (e : Fin n ≃ Slots b) (a : Torus n) : GLPrincipal.upper b :=
  ⟨GLUnitary.project _ _ (block e a),block_thin e a⟩

theorem sorted (f : Slots b ≃ Fin n) : FineVogan.coordinates f (upper e a) =
    pull (SignedPerm.permute ((e.trans f).symm)) a := by
  funext i
  apply Units.ext
  rw [FineVogan.coordinates_apply,SplitVogan.pull_apply,SignedPerm.permute_sign,
    ite_eq_left rfl,SignedPerm.permute_perm]
  change (block e a).val.val (f.symm i) (f.symm i) = _
  rw [block_val,Matrix.diagonal_apply_eq]
  rfl

end BMSZ.Theory.GenuineCartan
