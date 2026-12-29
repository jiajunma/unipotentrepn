import CombUnipotent.AC.ReesReadKernel
import CombUnipotent.AC.ReesReadCompact

/-! # The full compact action is transported along the symbol identification
-/

noncomputable section
namespace BMSZ.AC.Rees
open BMSZ Module BMSZ.Analysis.SectionTen.Moment
open scoped Classical
open ClassicalSpace ClassicalSpace.PolarOrbit OrbitFibre.Regular
open Filtered

variable {V X T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup T] [Module ℂ T] (F : Layers V X) (he : ∀ x, ∃ n, x ∈ F.space n)
    (b : ℤ) (j : T →ₗ[ℂ] (ℤ → X))
    (hr : j.range = ((Natural.levels F he).delay b).rees)
    {W : Type} [AddCommGroup W] [Module ℂ W] [Module (Poly V) W]
    (p : T →ₗ[ℂ] W) (hp : Function.Surjective p)

include hp in
theorem read_equivariant {G : Type} (k : G → End ℂ X) (hF : Good F k)
    (u : G → W →+ W)
    (hk : ∀ g x, ∃ y, p y = u g (p x) ∧ ∀ i, j y i = k g (j x i))
    (e : W ≃ₗ[Poly V] F.Gr) (heq : ∀ x, e (p x) = readSymbol F he b j hr x)
    (g : G) (w : W) : e (u g w) = hF.graded g (e w) := by
  obtain ⟨x,rfl⟩ := hp w
  obtain ⟨y,hy,hy'⟩ := hk g x
  rw [← hy,heq,heq]
  exact read_compact F he b j hr k hF g x y hy'

end BMSZ.AC.Rees
