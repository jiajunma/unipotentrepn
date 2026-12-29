import CombUnipotent.Annihilator.CentralCoordinates
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # A nondegenerate invariant form, also nondegenerate on the centre -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.LieData
open Module LieAlgebra LieModule
open scoped Classical

variable (D : LieData)

structure InvariantForm (D : LieData) where
  form : D.L ≃ₗ[ℂ] Dual ℂ D.L
  symm (x y) : form x y = form y x
  bracket (x y z) : form ⁅x,y⁆ z = form x ⁅y,z⁆
  central (x) : x ∈ center ℂ D.L →
    (∀ z ∈ center ℂ D.L, form x z = 0) → x = 0

theorem invariant_form (h : D.Reductive) : Nonempty (D.InvariantForm) := by
  let e := Module.finBasis ℂ D.centralSpace
  obtain ⟨f,hf,he⟩ := D.central_coordinates h e
  let K := correctedForm (D := D) f
  have hi : Function.Injective K := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hz (z : D.L) : K x z = 0 := DFunLike.congr_fun hx z
    have hn (j) : f j x = 0 := (corrected_basis f e he x j).symm.trans (hz _)
    apply corrected_zero f e he x _ (fun z _ ↦ hz z)
    apply D.central_of_radical h
    exact LinearMap.ext fun y ↦ by simpa [K,corrected_apply,hn] using hz y
  have hd : finrank ℂ D.L = finrank ℂ (Dual ℂ D.L) := by simp
  refine ⟨LinearMap.linearEquivOfInjective K hi hd,?_,?_,corrected_zero f e he⟩
  · intro x y
    change K x y = K y x
    unfold K
    rw [corrected_apply,corrected_apply,traceForm_comm ℂ D.L D.L x y]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  intro x y z
  change K ⁅x,y⁆ z = K x ⁅y,z⁆
  simpa only [K,corrected_apply,hf,zero_mul,mul_zero,Finset.sum_const_zero,add_zero] using
    traceForm_apply_lie_apply ℂ D.L D.L x y z

namespace InvariantForm
variable {D} (K : InvariantForm D)

theorem duality (f g : Dual ℂ D.L) :
    f (K.form.symm g) = g (K.form.symm f) := by
  simpa using K.symm (K.form.symm f) (K.form.symm g)

theorem equivariant (x : D.L) (f : Dual ℂ D.L) :
    ⁅x,K.form.symm f⁆ = -K.form.symm (f.comp (ad ℂ D.L x)) := by
  apply K.form.injective
  ext y
  rw [← lie_skew,map_neg,LinearMap.neg_apply,K.bracket,K.form.apply_symm_apply,
    map_neg,LinearMap.neg_apply,K.form.apply_symm_apply,LinearMap.comp_apply,ad_apply]

end InvariantForm
end BMSZ.Counting.Continuation.AV.LieData
