import CombUnipotent.Theory.FinePhaseReflection
import CombUnipotent.Theory.FinePure

/-! # Real orthogonal matrices in the coordinates of the inner GL factors -/

noncomputable section

namespace BMSZ.Theory.FinePhase
open Matrix Submodule
open scoped Classical InnerProductSpace RealInnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Euclid (I : Type) := EuclideanSpace ℝ I

abbrev Rot (I : Type) [Fintype I] := Euclid I ≃ₗᵢ[ℝ] Euclid I

private def basis (I : Type) [Fintype I] [DecidableEq I] := (EuclideanSpace.basisFun I ℝ).toBasis

def matrix : Rot I →* Matrix I I ℝ where
  toFun f := LinearMap.toMatrix (basis I) (basis I) f.toLinearEquiv.toLinearMap
  map_one' := LinearMap.toMatrix_id _
  map_mul' f g := LinearMap.toMatrix_comp (basis I) (basis I) (basis I)
    f.toLinearEquiv.toLinearMap g.toLinearEquiv.toLinearMap

theorem orth (f : Rot I) : matrix f ∈ orthogonalGroup I ℝ :=
  f.toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun I ℝ) (EuclideanSpace.basisFun I ℝ)

def unit : Rot I →* GL I ℝ := matrix.toHomUnits

theorem transpose (f : Rot I) : (unit f).valᵀ = (unit f).inv := by
  have ho : (unit f).val * (unit f).valᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp (orth f)
  calc
    _ = (unit f).inv * ((unit f).val * (unit f).valᵀ) := by
      rw [← mul_assoc,Units.inv_val,one_mul]
    _ = _ := by rw [ho,mul_one]

theorem onto (M : GL I ℝ) (h : M.valᵀ = M.inv) : ∃ f, unit f = M := by
  have he (x y : Euclid I) : ⟪M.val.toEuclideanLin x,M.val.toEuclideanLin y⟫ = ⟪x,y⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial,star_trivial]
    change (M.val *ᵥ y.ofLp) ⬝ᵥ (M.val *ᵥ x.ofLp) = _
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,h,M.inv_val,one_mulVec]
  let f := M.val.toEuclideanLin.isometryOfInner he
  refine ⟨f.toLinearIsometryEquiv rfl,Units.ext ?_⟩
  change LinearMap.toMatrix (basis I) (basis I) M.val.toEuclideanLin = M.val
  rw [toEuclideanLin_eq_toLin_orthonormal]
  exact LinearMap.toMatrix_toLin _ _ _

end BMSZ.Theory.FinePhase
