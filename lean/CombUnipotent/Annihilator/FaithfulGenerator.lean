import CombUnipotent.Annihilator.CentralCharacter

/-! # Separation by the adjoint action and one-dimensional representations -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.LieData
open Module LieAlgebra LieModule
open scoped Classical

variable (D : LieData)

attribute [local instance 2000] LieRing.ofAssociativeRing

theorem gen_injective (h : D.Reductive) : Function.Injective D.gen := by
  apply (injective_iff_map_eq_zero D.gen).mpr
  intro x hx
  change UniversalEnvelopingAlgebra.ι ℂ x = 0 at hx
  have hz : x ∈ center ℂ D.L := by
    rw [← self_module_ker_eq_center,← ad_ker_eq_self_module_ker,LieHom.mem_ker,
      ← UniversalEnvelopingAlgebra.lift_ι_apply ℂ (ad ℂ D.L),hx,map_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℂ x).mp
  intro f
  obtain ⟨χ,hχ,he⟩ := D.extends_centre h f
  let ψ : D.L →ₗ⁅ℂ⁆ ℂ := {
    toLinearMap := χ
    map_lie' := fun {u v} ↦ by
      change χ ⁅u,v⁆ = ⁅χ u,χ v⁆
      rw [hχ,Ring.lie_def,mul_comm,sub_self] }
  rw [← he x hz]
  change ψ x = 0
  rw [← UniversalEnvelopingAlgebra.lift_ι_apply ℂ ψ,hx,map_zero]

/-- The counit discards all nonempty words. -/
def augmentation : D.U →ₐ[ℂ] ℂ :=
  UniversalEnvelopingAlgebra.lift ℂ (0 : D.L →ₗ⁅ℂ⁆ ℂ)

theorem augment_gen (x : D.L) : D.augmentation (D.gen x) = 0 :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ (0 : D.L →ₗ⁅ℂ⁆ ℂ) x

theorem first_jet (h : D.Reductive) (f : Dual ℂ D.L) :
    ∃ g : Dual ℂ D.U, g 1 = 0 ∧ ∀ x, g (D.gen x) = f x := by
  obtain ⟨p,hp⟩ := D.gen.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (D.gen_injective h))
  let t := f.comp p
  refine ⟨t - t 1 • D.augmentation.toLinearMap,?_,fun x ↦ ?_⟩
  · simp
  · have e : p (D.gen x) = x := DFunLike.congr_fun hp x
    simp [t,D.augment_gen,e]

end BMSZ.Counting.Continuation.AV.LieData
