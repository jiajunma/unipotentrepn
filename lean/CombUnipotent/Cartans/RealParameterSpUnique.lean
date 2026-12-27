import CombUnipotent.Cartans.RealParameterSpPullback

/-! # A lift of the real Weyl action is forced by its values on compact signs -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Meta
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t k : ℕ} {A : Type} [Fintype A]

open CartanB.Langlands
variable (g : Normal (Fin t) A k)

theorem up_square (v : Lie t k A) :
    ∃ w : Lie t k A, up v = up w * up w := by
  refine ⟨(2:ℝ)⁻¹ • v,?_⟩
  rw [← up_add,← two_smul ℝ,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem unique_lift (f : Torus t k A →* Torus t k A)
    (hf : ∀ z, project t k A (f z) = onBase g (project t k A z))
    (hs : ∀ x : Cover.group A, phase t k A (f (signsUp t k x)) = Cover.phase A x) :
    f = pullUp g := by
  have hu (v : Lie t k A) : phase t k A (f (up v)) = phase t k A (up v) := by
    obtain ⟨w,hw⟩ := up_square v
    rw [hw,map_mul,map_mul,map_mul,phase_sq,phase_sq,hf,factor_pull]
  apply MonoidHom.ext
  intro z
  apply Subtype.ext
  apply Prod.ext
  · exact hf z
  · change phase t k A (f z) = phase t k A z
    obtain ⟨x,v,rfl⟩ := decomposition z
    rw [map_mul,map_mul,map_mul,hu,hs]
    rfl

theorem project_pull (z : Torus t k A) :
    project t k A (pullUp g z) = onBase g (project t k A z) := rfl

theorem phase_pull (z : Torus t k A) :
    phase t k A (pullUp g z) = phase t k A z := rfl

end BMSZ.Counting.CartanSp.Meta
