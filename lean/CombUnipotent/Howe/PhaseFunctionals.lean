import CombUnipotent.Howe.LieComponent

/-!
# Pure symbols of the two actions on the Howe space

For each phase, test the infinitesimal actions against the signed
symplectic form. Both linear functionals annihilate the compact Lie
algebra and change sign under the corresponding bilinear adjoint.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W) [FiniteDimensional ℂ V]

def preSymbol (f : V →ₗ[ℂ] W) : Dual ℂ (End ℂ V) :=
  (C.homB D f).comp (LinearMap.llcomp ℂ V V W f)

def postSymbol (f : V →ₗ[ℂ] W) : Dual ℂ (End ℂ W) :=
  (C.homB D f).comp ((LinearMap.llcomp ℂ V W W).flip f)

theorem preSymbol_adjoint (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) (A : End ℂ V) :
    C.preSymbol D f (C.bilAdjoint C A) = -C.preSymbol D f A := by
  have he : C.bilAdjoint D (f.comp A) = (C.bilAdjoint C A).comp (C.bilAdjoint D f) := by
    symm
    apply C.bilAdjoint_unique
    intro x y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, C.bilAdjoint_spec, C.bilAdjoint_spec]
  change C.homB D f (f.comp (C.bilAdjoint C A)) = -C.homB D f (f.comp A)
  rw [← C.homB_swap D hd, homB_apply, homB_apply, he, LinearMap.comp_assoc,
    ← LinearMap.trace_comp_comm' (C.bilAdjoint C A)]
  rfl

theorem postSymbol_adjoint [FiniteDimensional ℂ W] (hd : C.IsHoweDual D)
    (f : V →ₗ[ℂ] W) (A : End ℂ W) :
    C.postSymbol D f (D.bilAdjoint D A) = -C.postSymbol D f A := by
  have he : C.bilAdjoint D (A.comp f) = (C.bilAdjoint D f).comp (D.bilAdjoint D A) := by
    symm
    apply C.bilAdjoint_unique
    intro x y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, C.bilAdjoint_spec, D.bilAdjoint_spec]
  change C.homB D f ((D.bilAdjoint D A).comp f) = -C.homB D f (A.comp f)
  rw [← C.homB_swap D hd, homB_apply, homB_apply, he]
  rfl

variable {z : ℂ} (hz : z * z = -1) {f : V →ₗ[ℂ] W} (hf : C.homL D f = z • f)

include hz hf

theorem preSymbol_k (A : End ℂ V) (ha : A ∈ C.k) : C.preSymbol D f A = 0 := by
  refine C.homB_zero_of_eigen D z hz f (f.comp A) hf ?_
  ext x
  rw [homL_apply, LinearMap.comp_apply, ← C.compact_commutes_L ha]
  exact DFunLike.congr_fun hf (A x)

theorem postSymbol_k (A : End ℂ W) (ha : A ∈ D.k) : C.postSymbol D f A = 0 := by
  refine C.homB_zero_of_eigen D z hz f (A.comp f) hf ?_
  ext x
  rw [homL_apply, LinearMap.comp_apply, D.compact_commutes_L ha, ← homL_apply,
    hf, LinearMap.smul_apply, map_smul]
  rfl

end BMSZ.ClassicalSpace
