import CombUnipotent.LeviExtension.FibreTensorLift
import CombUnipotent.LeviExtension.FibreTensorReverse
import CombUnipotent.LeviExtension.EntryTensorEquivalence

/-! # The forward and reverse maps form mutually inverse Ω-linear maps -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω A N : Type) [Field Ω] [Algebra ℂ Ω] [CommRing A] [Algebra ℂ A]
    [Algebra A Ω] [IsScalarTower ℂ A Ω]
    [AddCommGroup N] [Module ℂ N] [Module A N] [IsScalarTower ℂ A N]


/-- The forward and reverse maps form mutually inverse Ω-linear maps. -/
theorem fibre_tensor_equivalence (χ : A →ₐ[ℂ] ℂ)
    (hχ : ∀ a : A, algebraMap A Ω a = algebraMap ℂ Ω (χ a)) :
    let J : Submodule A N := RingHom.ker χ.toRingHom • (⊤ : Submodule A N);
    ∃ e : (Ω ⊗[A] N) ≃ₗ[Ω] (Ω ⊗[ℂ] (N ⧸ J)),
      ∀ (z : Ω) (n : N), e (z ⊗ₜ[A] n) = z ⊗ₜ[ℂ] J.mkQ n := by
  dsimp only
  let J : Submodule A N := RingHom.ker χ.toRingHom • (⊤ : Submodule A N)
  change ∃ e : (Ω ⊗[A] N) ≃ₗ[Ω] (Ω ⊗[ℂ] (N ⧸ J)),
    ∀ (z : Ω) (n : N), e (z ⊗ₜ[A] n) = z ⊗ₜ[ℂ] J.mkQ n
  obtain ⟨f, hf⟩ := fibre_tensor_lift Ω A N χ hχ
  obtain ⟨g, hg⟩ := fibre_tensor_reverse Ω A N χ hχ
  have hleft : ∀ x : Ω ⊗[A] N, g (f x) = x := by
    intro x
    refine TensorProduct.inductionOn x ?_ ?_
    · intro z n
      rw [hf z n, hg z n]
    · intro x y hx hy
      calc
        g (f (x + y)) = g (f x + f y) := by rw [map_add]
        _ = g (f x) + g (f y) := by rw [map_add]
        _ = x + y := by rw [hx, hy]
  have hright : ∀ y : Ω ⊗[ℂ] (N ⧸ J), f (g y) = y := by
    intro y
    refine TensorProduct.inductionOn y ?_ ?_
    · intro z u
      obtain ⟨n, hn⟩ := (Submodule.mkQ_surjective J) u
      rw [← hn, hg z n, hf z n]
    · intro x y hx hy
      calc
        f (g (x + y)) = f (g x + g y) := by rw [map_add]
        _ = f (g x) + f (g y) := by rw [map_add]
        _ = x + y := by rw [hx, hy]
  refine ⟨{ toLinearMap := f, invFun := g, left_inv := hleft, right_inv := hright }, ?_⟩
  intro z n
  change f (z ⊗ₜ[A] n) = z ⊗ₜ[ℂ] J.mkQ n
  exact hf z n

end BMSZ.Theory.LeviExtension.Effective
