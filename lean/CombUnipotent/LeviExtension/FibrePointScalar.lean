import CombUnipotent.LeviExtension.EntryTensorForward
import CombUnipotent.LeviExtension.EntryTensorEquivalence

/-! # The scalar action survives passage to the quotient by J -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω A N : Type) [Field Ω] [Algebra ℂ Ω] [CommRing A] [Algebra ℂ A]
    [Algebra A Ω] [IsScalarTower ℂ A Ω]
    [AddCommGroup N] [Module ℂ N] [Module A N] [IsScalarTower ℂ A N]


/-- The scalar action survives passage to the quotient by J. -/
theorem fibre_point_scalar (χ : A →ₐ[ℂ] ℂ) (a : A) (n : N) :
    (RingHom.ker χ.toRingHom • (⊤ : Submodule A N)).mkQ (a • n) =
      χ a • (RingHom.ker χ.toRingHom • (⊤ : Submodule A N)).mkQ n := by
  let J : Submodule A N := RingHom.ker χ.toRingHom • (⊤ : Submodule A N)
  change J.mkQ (a • n) = χ a • J.mkQ n
  have hbker : a - algebraMap ℂ A (χ a) ∈ RingHom.ker χ.toRingHom := by
    change χ (a - algebraMap ℂ A (χ a)) = 0
    have hcomm : χ (algebraMap ℂ A (χ a)) = χ a := by
      simpa using χ.commutes (χ a)
    rw [map_sub, hcomm, sub_self]
  have hbJ : (a - algebraMap ℂ A (χ a)) • n ∈ J := by
    exact Submodule.smul_mem_smul hbker (by simp)
  have hzero : J.mkQ ((a - algebraMap ℂ A (χ a)) • n) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero J).2
    exact hbJ
  have hdiff :
      J.mkQ (a • n) - J.mkQ (algebraMap ℂ A (χ a) • n) = 0 := by
    simpa only [sub_smul, map_sub] using hzero
  have hfirst :
      J.mkQ (a • n) = J.mkQ (algebraMap ℂ A (χ a) • n) :=
    sub_eq_zero.mp hdiff
  have hc : algebraMap ℂ A (χ a) • n = χ a • n := by
    exact IsScalarTower.algebraMap_smul A (χ a) n
  calc
    J.mkQ (a • n) = J.mkQ (algebraMap ℂ A (χ a) • n) := hfirst
    _ = J.mkQ (χ a • n) := by rw [hc]
    _ = χ a • J.mkQ n := by
      simpa using (J.mkQ.restrictScalars ℂ).map_smul (χ a) n

end BMSZ.Theory.LeviExtension.Effective
