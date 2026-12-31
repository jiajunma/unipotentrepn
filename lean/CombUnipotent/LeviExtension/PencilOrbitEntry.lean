import CombUnipotent.LeviExtension.WittGrading
import CombUnipotent.LeviExtension.WittMiddle

/-! # Apply H injectively and transport both S-identities -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.Orbit.Isotropic
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] {J : End ℂ V}
    (F : ((U × U) × W) ≃ₗ[ℂ] V) (D : End ℂ U) (R : End ℂ W)
    (H : ((↥E × ↥E) × ↥(middle Q E)) ≃ₗ[ℂ] V)

/-- Apply H injectively and transport both S-identities. -/
theorem pencil_orbit_entry
    (hs : ∀ a b w, Q.S (F ((a, b), w)) = F ((D b, D a), R w))
    (ht : ∀ (a b : E) (w : middle Q E), Q.S (H ((a, b), w)) = H ((b, a), hE.adapted.space.S w)) :
    ∀ (a b : U) (w : W), (F.trans H.symm) ((D b, D a), R w) =
      ((((F.trans H.symm) ((a, b), w)).1.2, ((F.trans H.symm) ((a, b), w)).1.1), hE.adapted.space.S ((F.trans H.symm) ((a, b), w)).2) := by
  intro a b w
  let c := F.trans H.symm
  let z := c ((a, b), w)
  let T : (↥E × ↥E) × ↥(middle Q E) :=
    ((z.1.2, z.1.1), hE.adapted.space.S z.2)
  have hc (x : (U × U) × W) : H (c x) = F x := by
    change H (H.symm (F x)) = F x
    exact H.apply_symm_apply (F x)
  have Hz : H z = F ((a, b), w) := by
    change H (c ((a, b), w)) = F ((a, b), w)
    exact hc ((a, b), w)
  have ht' : Q.S (H z) = H T := by
    have h := ht z.1.1 z.1.2 z.2
    have hpair : ((z.1.1, z.1.2), z.2) = z := by
      apply Prod.ext
      · apply Prod.ext <;> rfl
      · rfl
    rw [hpair] at h
    exact h
  apply H.injective
  change H (c ((D b, D a), R w)) = H T
  calc
    H (c ((D b, D a), R w)) = F ((D b, D a), R w) := hc _
    _ = Q.S (F ((a, b), w)) := (hs a b w).symm
    _ = Q.S (H z) := congrArg Q.S Hz.symm
    _ = H T := ht'

end BMSZ.Theory.LeviExtension.Effective
