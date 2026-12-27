import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import CombUnipotent.Analysis.SymplecticSumGraded
import CombUnipotent.Classical.HoweTrace

/-! # Square roots in the positive compact block -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module ClassicalSpace
open scoped InnerProductSpace

namespace OrthogonalSum

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem unitary_square (u : E ≃ₗᵢ[ℂ] E) :
    ∃ v : E ≃ₗᵢ[ℂ] E, ∀ x, v (v x) = u x := by
  let := FiniteDimensional.completeSpace ℂ E
  let a : unitary (E →L[ℂ] E) := Unitary.linearIsometryEquiv.symm u
  let T := a.val
  have ha := isStarNormal_of_mem_unitary a.property
  choose f hf using fun x : ℂ ↦ IsAlgClosed.exists_pow_nat_eq x (show 0 < 2 by decide)
  have ht : (spectrum ℂ T).Finite := by
    rw [ContinuousLinearMap.spectrum_eq]
    exact End.finite_spectrum _
  have hc := ht.continuousOn f
  have hb : cfc f T ∈ unitary (E →L[ℂ] E) := by
    rw [cfc_unitary_iff f T ha hc]
    intro z hz
    have he := (spectrum_subset_unitary_of_mem_unitary a.property hz).1
    have h1 : ‖z‖ = 1 := by
      have hn := congrArg norm he
      rw [norm_mul,norm_star,norm_one] at hn
      nlinarith [norm_nonneg z]
    rw [RCLike.star_def,Complex.conj_mul',← Complex.ofReal_pow,← norm_pow,hf,h1,Complex.ofReal_one]
  have hsq : cfc f T ^ 2 = T := by
    rw [← cfc_pow f 2 T hc ha,show (fun z ↦ f z ^ 2) = id from funext hf,cfc_id ℂ T ha]
  refine ⟨Unitary.linearIsometryEquiv ⟨_,hb⟩,fun x ↦ ?_⟩
  rw [sq] at hsq
  exact DFunLike.congr_fun hsq x

end

variable {X : Type*} [AddCommGroup X] [Module ℂ X] (P : ClassicalSpace X)

/-- Square root of the compact action on the positive grade,
with no prescribed square root on the double cover. -/
theorem grade_square [FiniteDimensional ℂ X] (g : P.realGroup) (hg : g.val ∈ P.compactGroup) :
    ∃ v : Module.End ℂ (Module.End.eigenspace P.S 1),
      (∀ x y, P.h (v x) (v y) = P.h x y) ∧ ∀ x, (v (v x)).val = g.val x := by
  let : NormedAddCommGroup X :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ X _ _ _ P.innerCore
  let : InnerProductSpace ℂ X := InnerProductSpace.ofCore P.innerCore.toCore
  let U := Module.End.eigenspace P.S 1
  let F : U →ₗᵢ[ℂ] U := (grade P g hg).isometryOfInner
    (fun x y ↦ (P.mem_compactGroup.mp hg).2 y x)
  let e := LinearIsometryEquiv.ofSurjective F (LinearMap.surjective_of_injective F.injective)
  obtain ⟨v,hv⟩ := unitary_square e
  refine ⟨v.toLinearEquiv.toLinearMap,fun x y ↦ v.inner_map_map y x,fun x ↦ ?_⟩
  exact congrArg Subtype.val (hv x)


end OrthogonalSum
end BMSZ.Analysis.Symplectic
