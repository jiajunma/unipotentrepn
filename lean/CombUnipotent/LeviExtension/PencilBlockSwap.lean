import CombUnipotent.LeviExtension.PencilBlockFixed
import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # The block swap follows from iterated anticommutation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)
    (S : End ℂ V) (D : End ℂ U)

/-- The block swap follows from iterated anticommutation. -/
theorem pencil_block_swap (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)
    (S : End ℂ V) (D : End ℂ U)
    (hx : ∀ v, S (X v) = -X (S v))
    (he : ∀ u, S (e u) = ((-1 : ℂ) ^ (n + 1)) • e (D u)) (u : U) :
    S (pencilBlockRight X e n z u) = pencilBlockLeft X e n z (D u) ∧
      S (pencilBlockLeft X e n z u) = pencilBlockRight X e n z (D u) := by
  have hpow_even : ((-1 : ℂ) ^ ((n + 1) + (n + 1))) = 1 := by
    rw [show (n + 1) + (n + 1) = 2 * (n + 1) by ring, pow_mul]
    norm_num [pow_two]
  have hpow_odd : ((-1 : ℂ) ^ (n + (n + 1))) = -1 := by
    rw [show n + (n + 1) = 2 * n + 1 by ring, pow_add, pow_mul]
    norm_num [pow_two]
  have hA0 := pencil_block_fixed X e n z S D hx he (n + 1) u
  have hB0 := pencil_block_fixed X e n z S D hx he n u
  rw [hpow_even] at hA0
  rw [hpow_odd] at hB0
  have hA : S ((X ^ (n + 1)) (e u)) = (X ^ (n + 1)) (e (D u)) := by
    simpa using hA0
  have hB : S ((X ^ n) (e u)) = -((X ^ n) (e (D u))) := by
    simpa using hB0
  constructor
  · simp only [pencilBlockRight, pencilBlockLeft, LinearMap.comp_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
    rw [map_add, map_smul, hA, hB]
    simp [sub_eq_add_neg]
  · simp only [pencilBlockRight, pencilBlockLeft, LinearMap.comp_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
    rw [map_sub, map_smul, hA, hB]
    simp [sub_eq_add_neg]

end BMSZ.Theory.LeviExtension.Effective
