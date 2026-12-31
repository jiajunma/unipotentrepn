import CombUnipotent.LeviExtension.WittGrading
import CombUnipotent.LeviExtension.WittMiddle

/-! # The S-equivariance forces D and R to be involutions -/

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

/-- The S-equivariance forces D and R to be involutions. -/
theorem pencil_orbit_fixed
    (hs : ∀ a b w, Q.S (F ((a, b), w)) = F ((D b, D a), R w)) :
    (∀ u, D (D u) = u) ∧ (∀ w, R (R w) = w) := by
  have key : ∀ (a b : U) (w : W),
      ((a, b), w) = ((D (D a), D (D b)), R (R w)) := by
    intro a b w
    apply F.injective
    calc
      F ((a, b), w) = Q.S (Q.S (F ((a, b), w))) :=
        (Q.S_sq (F ((a, b), w))).symm
      _ = Q.S (F ((D b, D a), R w)) := by rw [hs a b w]
      _ = F ((D (D a), D (D b)), R (R w)) := hs (D b) (D a) (R w)
  constructor
  · intro u
    exact (congrArg (fun p => p.1.1) (key u 0 0)).symm
  · intro w
    exact (congrArg (fun p => p.2) (key 0 0 w)).symm

end BMSZ.Theory.LeviExtension.Effective
