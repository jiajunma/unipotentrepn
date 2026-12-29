import CombUnipotent.Annihilator.HarishChandra
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The Killing radical and alternating forms obtained from brackets -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.LieData
open Module LieAlgebra LieModule
open scoped Classical

variable (D : LieData)
attribute [local instance 2000] LieRing.ofAssociativeRing


theorem central_of_radical (h : D.Reductive) (x : D.L)
    (hx : killingForm ℂ D.L x = 0) : x ∈ center ℂ D.L := by
  rw [← show radical ℂ D.L = center ℂ D.L from h]
  apply killingCompl_top_le_radical ℂ D.L
  apply (LieIdeal.mem_killingCompl ℂ D.L ⊤).mpr
  intro y _
  rw [traceForm_comm,hx]
  rfl

theorem central_ad (x : D.L) (hx : x ∈ center ℂ D.L) :
    ad ℂ D.L x = 0 := by
  rwa [← LieHom.mem_ker,ad_ker_eq_self_module_ker,self_module_ker_eq_center]

/-- The alternating form f([x,y]) factors through the Killing form.
The representing operator is unique modulo central-valued maps. -/
theorem represents (h : D.Reductive) (f : Dual ℂ D.L) :
    ∃ b : Module.End ℂ D.L, ∀ x y, killingForm ℂ D.L (b x) y = f ⁅x,y⁆ := by
  let K : D.L →ₗ[ℂ] D.L →ₗ[ℂ] ℂ := killingForm ℂ D.L
  let F : D.L →ₗ[ℂ] Dual ℂ D.L := {
    toFun := fun x ↦ f.comp (ad ℂ D.L x)
    map_add' := by intro x y; ext z; simp
    map_smul' := by intro a x; ext z; simp }
  have hl : LinearMap.range F ≤ LinearMap.range K.flip := by
    rw [← LinearMap.dualAnnihilator_ker_eq_range_flip (B := K)]
    rintro _ ⟨x,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro y hy
    change f ⁅x,y⁆ = 0
    rw [(mem_maxTrivSubmodule ℂ D.L D.L y).mp (D.central_of_radical h y hy) x,map_zero]
  let g := K.flip.rangeRestrict
  obtain ⟨u,hu⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  let p := F.codRestrict (LinearMap.range K.flip) (fun x ↦ hl (LinearMap.mem_range_self _ x))
  refine ⟨u.comp p,fun x y ↦ ?_⟩
  have he : K.flip (u (p x)) = F x :=
    congrArg Subtype.val (DFunLike.congr_fun hu (p x))
  rw [LinearMap.comp_apply,traceForm_comm]
  exact DFunLike.congr_fun he y

end BMSZ.Counting.Continuation.AV.LieData
