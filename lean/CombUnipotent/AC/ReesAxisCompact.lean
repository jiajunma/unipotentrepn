import CombUnipotent.AC.ReesAxisProjection

/-! # Compact lifts on the actual axis
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A R M : Type} [Ring A] [Ring R] [Algebra ℂ A] [Algebra ℂ R]
    [AddCommGroup M] [Module A M]
    (σ : A →ₐ[ℂ] R) (hs : Function.Surjective σ) (p q : End A M) (h : Commute p q)
    (hz : killed σ.toRingHom (finalFibre p q h))
    {G : Type} [Group G] (v : G →* Aˣ) (u : G →* Rˣ) (hu : ∀ g, σ (v g : A) = (u g : R))

include hu in
theorem axis_compact (g : G) (x : M) :
    axisProjection σ hs p q h hz ((v g : A) • x : M) =
      move u (atZero σ.toRingHom hs (finalFibre p q h) hz) g (axisProjection σ hs p q h hz x) := by
  rw [axis_projection_smul,hu]
  rfl

end BMSZ.AC.Rees
