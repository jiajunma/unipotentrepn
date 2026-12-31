import CombUnipotent.LeviExtension.WittMiddle
import CombUnipotent.Classical.Equivariance

/-! # Conjugation by l is multiplicative -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {X J : End ℂ V} (l : V ≃ₗ[ℂ] V)

/-- Conjugation by l is multiplicative. -/
theorem pencil_orbit_equation {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {X J : End ℂ V} (l : V ≃ₗ[ℂ] V) : l.conj (J * X) = l.conj J * l.conj X := by
  apply LinearMap.ext
  intro v
  change l ((J * X) (l.symm v)) = l (J (l.symm (l (X (l.symm v)))))
  rw [Module.End.mul_apply, l.symm_apply_apply]

end BMSZ.Theory.LeviExtension.Effective
