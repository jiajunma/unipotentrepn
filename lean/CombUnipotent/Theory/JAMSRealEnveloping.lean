import CombUnipotent.Theory.JAMSRealGenerators

/-! # The unique complex enveloping action from the real differential -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem extend_real_action {f : Family} {n : ℕ} {R : Type} [LieRing R] [LieAlgebra ℝ R] {V : Type}
    [AddCommGroup V] [Module ℂ V] (i : R →+ f.Lie n) (hi : Function.Bijective (pairExpansion i))
    (his : ∀ (a : ℝ) (x : R), i (a • x) = (a : ℂ) • i x) (hib : ∀ x y : R, i ⁅x,y⁆ = ⁅i x,i y⁆) (d
    : R →ₗ⁅ℝ⁆ Module.End ℂ V) :
    ∃! D : f.U n →ₐ[ℂ] Module.End ℂ V, ∀ x, D (ι ℂ (i x)) = d x := by
  obtain ⟨D, hD⟩ := real_action_exists i hi his hib d
  refine ⟨D, hD, ?_⟩
  intro E hE
  apply real_generator_ext i hi
  intro x
  exact (hE x).trans (hD x).symm

end BMSZ.Theory.Paper.JAMS.Family
