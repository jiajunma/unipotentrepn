import CombUnipotent.Analysis.IntegralMarkOrbitSum

/-! # An intertwining linear equivalence maps each eigenspace to the corresponding eigenspace -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {U W Z : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [FiniteDimensional ℂ Z]
    (A : End ℂ V) (B : End ℂ U) (R : End ℂ W) (S : End ℂ Z)

/-- An intertwining linear equivalence maps each eigenspace to the corresponding eigenspace. -/
theorem pencil_orbit_image (e : V ≃ₗ[ℂ] U) (he : ∀ v, B (e v) = e (A v)) (a : ℂ) :
    (A.eigenspace a).map e.toLinearMap = B.eigenspace a := by
  ext u
  constructor
  · intro hu
    rw [Submodule.mem_map] at hu
    rcases hu with ⟨v, hv, huv⟩
    change e v = u at huv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    calc
      B u = B (e v) := by rw [huv]
      _ = e (A v) := he v
      _ = e (a • v) := by rw [hv]
      _ = a • e v := by rw [map_smul]
      _ = a • u := by rw [huv]
  · intro hu
    rw [Module.End.mem_eigenspace_iff] at hu
    obtain ⟨v, hv⟩ := e.surjective u
    have hAv : A v = a • v := by
      apply e.injective
      calc
        e (A v) = B (e v) := (he v).symm
        _ = B u := by rw [hv]
        _ = a • u := hu
        _ = a • e v := by rw [hv]
        _ = e (a • v) := by rw [map_smul]
    apply Submodule.mem_map.mpr
    refine ⟨v, Module.End.mem_eigenspace_iff.mpr hAv, ?_⟩
    change e v = u
    exact hv

end BMSZ.Theory.LeviExtension.Effective
