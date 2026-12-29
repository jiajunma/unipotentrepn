import CombUnipotent.AC.ReesGradedCutoff
import CombUnipotent.AC.ReesLaurentBounded
import CombUnipotent.AC.ReesOrderEvaluation

/-! # A uniform Laurent lower bound from finite generation over the scaled Lie algebra
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A M X L : Type} [Ring A] [Algebra ℂ A] [AddCommGroup M] [Module A M]
    [Module ℂ M] [IsScalarTower ℂ A M] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup L] [Module ℂ L]
    (a b : A) (D : L →ₗ[ℂ] A) (j : M →ₗ[ℂ] (ℤ → X))
    [Module.Finite (lieAlgebraPart a b D) M]

theorem lie_cutoff (T : L → End ℂ X)
    (hp : ∀ x i, j (a • x) i = j x (i-1)) (hq : ∀ x, j (b • x) = 0)
    (hd : ∀ l x i, j (D l • x) i = T l (j x (i-1)))
    (hs : ∀ x, (Function.support (j x)).Finite) :
    ∃ c : ℤ, ∀ x, ∀ i ≤ c, j x i = 0 := by
  apply laurent_bounded (A := lieAlgebraPart a b D) j.toAddMonoidHom hs
  intro c x hx r
  have hg : ∀ z ∈ (({a,b} : Set A) ∪ Set.range D), ∀ y : M,
      (∀ i ≤ c, j y i = 0) → ∀ i ≤ c, j (z • y) i = 0 := by
    rintro z hz y hy i hi
    rcases hz with (rfl | rfl) | ⟨l,rfl⟩
    · rw [hp,hy _ (by omega)]
    · rw [hq]; rfl
    rw [hd,hy _ (by omega),map_zero]
  exact preserves_cutoff j _ c hg r.val r.prop x hx

end BMSZ.AC.Rees
