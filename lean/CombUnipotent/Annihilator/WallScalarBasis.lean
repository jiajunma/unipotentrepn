import CombUnipotent.Annihilator.CentreOrbit

/-! # Scalar action on singular blocks via the spanning Verma classes
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem scalar_on_simples (z : B.Weight) (F : End ℂ (KGroup I)) (n : ℕ)
    (h : ∀ w : R.weyl, F (Z.verma (w.val z)) = n • Z.verma (w.val z))
    (u : R.weyl) :
    F (irrBasis I (Z.label (u.val z))) = n • (irrBasis I (Z.label (u.val z))) := by
  let H := F - n • (LinearMap.id : End ℂ (KGroup I))
  have a : ∀ w : R.weyl, Z.verma (w.val z) ∈ H.ker := by
    intro w
    rw [LinearMap.mem_ker]
    simp only [H, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, h, sub_self]
  have b := Z.orbit_span z _ a (basic (irrBasis I) (i := Z.label (u.val z)) ⟨u, rfl⟩)
  rw [LinearMap.mem_ker] at b
  simpa only [H, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] using b

end BMSZ.Counting.Continuation.AV.Standards
