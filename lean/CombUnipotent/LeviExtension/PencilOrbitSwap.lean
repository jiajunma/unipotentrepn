import CombUnipotent.Analysis.IntegralMarkOrbitClassify

/-! # The induced equivalence commutes with Q.S -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.ClassicalSpace.PolarOrbit
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {X Y : End ℂ V}
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (F : ((U × U) × W) ≃ₗ[ℂ] V) (N : End ℂ W)
    {J : End ℂ V} (z : ℂ) (L : ((U × U) × W) ≃ₗ[ℂ] V) (G : End ℂ ((U × U) × W))

/-- The induced equivalence commutes with Q.S. -/
theorem pencil_orbit_swap (hs : ∀ v, Q.S (F v) = F (G v))
    (ht : ∀ v, Q.S (L v) = L (G v)) :
    ∀ v, Q.S ((F.symm.trans L) v) = (F.symm.trans L) (Q.S v) := by
  intro v
  obtain ⟨x, rfl⟩ := F.surjective v
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hs, ht]

end BMSZ.Theory.LeviExtension.Effective
