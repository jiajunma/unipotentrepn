import CombUnipotent.Analysis.CompactVacuumGrades
import CombUnipotent.Classical.Weights

/-! # Determinants of the two actions on a Hom space -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}


namespace Fock
open LinearMap Module

theorem det_of_equiv {A : End ℂ V} {B : End ℂ W} (e : V ≃ₗ[ℂ] W)
    (h : ∀ v, e (A v) = B (e v)) : LinearMap.det A = LinearMap.det B := by
  have he : (e : V →ₗ[ℂ] W).comp (A.comp (e.symm : W →ₗ[ℂ] V)) = B := by
    ext w
    rw [comp_apply,comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.coe_toLinearMap,h,e.apply_symm_apply]
  exact (det_conj A e).symm.trans (congrArg LinearMap.det he)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rows (b : Basis ι ℂ W) : (V →ₗ[ℂ] W) ≃ₗ[ℂ] (ι → Dual ℂ V) where
  toFun f i := (b.coord i).comp f
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun z := b.equivFun.symm.toLinearMap.comp (LinearMap.pi z)
  left_inv f := by
    apply LinearMap.ext
    intro x
    exact b.equivFun.symm_apply_apply (f x)
  right_inv z := by
    ext i x
    exact congrFun (b.equivFun.apply_symm_apply (fun j ↦ z j x)) i

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem det_pre (A : End ℂ V) : LinearMap.det (homEnd A (1 : End ℂ W)) =
    LinearMap.det A ^ finrank ℂ W := by
  let b := finBasis ℂ W
  let F := fun (_ : Fin (finrank ℂ W)) ↦ A.dualMap
  rw [det_of_equiv (B := LinearMap.pi fun i ↦ (F i).comp (proj i))
    (rows b) (fun _ ↦ rfl),det_pi F]
  simp [F,LinearMap.det_dualMap]

theorem det_post (B : End ℂ W) : LinearMap.det (homEnd (1 : End ℂ V) B) =
    LinearMap.det B ^ finrank ℂ V := by
  let b := finBasis ℂ V
  let F := fun (_ : Fin (finrank ℂ V)) ↦ B
  rw [det_of_equiv (B := LinearMap.pi fun i ↦ (F i).comp (proj i))
    (b.constr ℂ).symm (fun _ ↦ rfl),det_pi F]
  simp [F]

theorem det_homEnd (A : End ℂ V) (B : End ℂ W) :
    LinearMap.det (homEnd A B) = LinearMap.det A ^ finrank ℂ W * LinearMap.det B ^ finrank ℂ V := by
  rw [← det_pre (W := W),← det_post (V := V),← map_mul,homEnd_mul,one_mul,one_mul]

end Fock
end BMSZ.Analysis.Symplectic.Two
