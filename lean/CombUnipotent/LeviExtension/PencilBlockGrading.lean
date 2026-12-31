import CombUnipotent.LeviExtension.PencilBlockFixed
import CombUnipotent.LeviExtension.PencilBlockSign
import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # The residual block has the required S-grading -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)
    (S : End ℂ V) (D : End ℂ U)

/-- The residual block has the required S-grading. -/
theorem pencil_block_grading
    (hx : ∀ v, S (X v) = - X (S v))
    (he : ∀ u, S (e u) = ((-1 : ℂ) ^ (n + 1)) • e (D u))
    (j : Fin n) (u : U) :
    S ((pencilBlockResidual X e n z j) u) =
      (pencilBlockResidual X e n z j) (((-1 : ℂ) ^ j.val) • D u) := by
  have hs := pencil_block_sign (n := n) (j := j)
  have h₁ := pencil_block_fixed (X := X) (e := e) (n := n) (z := z)
    (S := S) (D := D) (hx := hx) (he := he)
    (k := j.rev.val + 2) (u := u)
  have h₂ := pencil_block_fixed (X := X) (e := e) (n := n) (z := z)
    (S := S) (D := D) (hx := hx) (he := he)
    (k := j.rev.val) (u := u)
  rw [hs.1] at h₁
  rw [hs.2] at h₂
  have hres (v : U) :
      (pencilBlockResidual X e n z j) v =
        (X ^ (j.rev.val + 2)) (e v) -
          z ^ 2 • (X ^ j.rev.val) (e v) := by
    simp only [pencilBlockResidual, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.smul_apply]
  rw [hres u, hres (((-1 : ℂ) ^ j.val) • D u)]
  simp only [map_sub, LinearMap.map_smul]
  rw [h₁, h₂]

end BMSZ.Theory.LeviExtension.Effective
