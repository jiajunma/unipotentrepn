import CombUnipotent.LeviExtension.StableResidualRegular

/-! # The evaluated residual identity follows by linearity and scalar conversion -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {Ω V U Z : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup U] [Module Ω U] [AddCommGroup Z] [Module Ω Z]

/-- The evaluated residual identity follows by linearity and scalar conversion. -/
theorem laurent_evaluated_residual
    (v : V →ₗ[Ω] U)
    (e : U →ₗ[Ω] Z)
    (T : End Ω V)
    (A B : End Ω U)
    (a : ℂ)
    (c w : Ω)
    [Algebra ℂ Ω]
    [Module ℂ Z]
    [IsScalarTower ℂ Ω Z]
    (L : End Ω Z)
    (hT : ∀ x : V, v (T x) = c • A (v x) + B (v x))
    (hA : ∀ y : U, e (A y) = a • e y)
    (hB : ∀ y : U, e (B y) = L (e y)) :
    ∀ x, (e.comp v) (T x - (c * algebraMap ℂ Ω a + w) • x) =
      L ((e.comp v) x) - w • (e.comp v) x := by
  intro x
  let z : Z := e (v x)
  let d : Ω := c * algebraMap ℂ Ω a
  have hEv : e (v (T x)) = c • (a • z) + L z := by
    dsimp [z]
    rw [hT x]
    simp only [map_add, map_smul, hA, hB]
  have hscalar : a • z = (algebraMap ℂ Ω a) • z := by
    simpa only [algebraMap_smul]
  have hc : c • (a • z) = d • z := by
    rw [hscalar, ← mul_smul]
  have hsub :
      (e.comp v) (T x - (c * algebraMap ℂ Ω a + w) • x) =
        e (v (T x)) - (d + w) • z := by
    dsimp [d, z]
    simp only [LinearMap.comp_apply, map_sub, map_smul]
  calc
    (e.comp v) (T x - (c * algebraMap ℂ Ω a + w) • x) =
        e (v (T x)) - (d + w) • z := hsub
    _ = (c • (a • z) + L z) - (d + w) • z := by rw [hEv]
    _ = (d • z + L z) - (d • z + w • z) := by
      rw [hc, add_smul]
    _ = L z - w • z := by abel
    _ = L ((e.comp v) x) - w • (e.comp v) x := by
      dsimp [z]

end BMSZ.Theory.LeviExtension.Effective
