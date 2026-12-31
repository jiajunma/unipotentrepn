import CombUnipotent.Analysis.IntegralMarkOrbitSum

/-! # A finrank equivalence and the involution give the required product equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {U W Z : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [FiniteDimensional ℂ Z]
    (D : End ℂ V) (R : End ℂ W) (S : End ℂ Z)

/-- A finrank equivalence and the involution give the required product equivalence. -/
theorem pencil_orbit_left (hD : ∀ v, D (D v) = v) (he : finrank ℂ V = finrank ℂ U) : ∃ g : V ≃ₗ[ℂ] U, ∃ e : (V × V) ≃ₗ[ℂ] (U × U), ∀ a b, e (a, b) = (g a, g (D b)) := by
  let g : V ≃ₗ[ℂ] U := LinearEquiv.ofFinrankEq V U he
  have hDi : Function.Involutive D := hD
  let d : V ≃ₗ[ℂ] V := LinearEquiv.ofBijective D hDi.bijective
  refine ⟨g, g.prodCongr (d.trans g), ?_⟩
  intro a b
  have hd : d b = D b := by
    rfl
  change (g a, (d.trans g) b) = (g a, g (D b))
  simp only [LinearEquiv.trans_apply, hd]

end BMSZ.Theory.LeviExtension.Effective
