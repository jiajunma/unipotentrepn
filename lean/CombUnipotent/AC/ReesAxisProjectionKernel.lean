import CombUnipotent.AC.ReesAxisProjection
import CombUnipotent.AC.ReesLaurentReduction

/-! # The symbol projection and reduction by power torsion have the same kernel
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A R M : Type} [Ring A] [Ring R] [Algebra ℂ A] [Algebra ℂ R]
    [AddCommGroup M] [Module A M]
    (σ : A →ₐ[ℂ] R) (hs : Function.Surjective σ) (p q : End A M) (h : Commute p q)
    (hz : killed σ.toRingHom (finalFibre p q h))
    {X : Type} [AddCommGroup X] [Module ℂ X]
    (j : underlying (algebraMap ℂ A) (ModuleCat.of A M) →ₗ[ℂ] (ℤ → X))
    (hp : ∀ x : M, ∀ i, j (p x) i = j x (i-1))
    (hq : ∀ x : M, j (q x) = 0)
    (hc : ∀ x : M, j x = 0 → ∃ n : ℕ, (p ^ n) x ∈ q.range)

include hp hq hc in
theorem axis_projection_zero (x : M) :
    axisProjection σ hs p q h hz x = 0 ↔ ∃ y, ∀ i, j x i = j y (i-1) := by
  letI := Module.compHom M (algebraMap ℂ A)
  exact special_shift p q h j hp hq hc x

end BMSZ.AC.Rees
