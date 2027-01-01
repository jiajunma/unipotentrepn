import CombUnipotent.AC.SeedCharacters
import CombUnipotent.AC.SeedMatrix

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- The zero Lie algebra generates only scalars. -/
theorem enveloping_scalar (Q : ClassicalSpace V) (u : UniversalEnvelopingAlgebra ℂ (matrixLie Q)) :
    ∃ c : ℂ, algebraMap ℂ (UniversalEnvelopingAlgebra ℂ (matrixLie Q)) c = u := by
  classical
  have hgen :
      Set.range (UniversalEnvelopingAlgebra.ι ℂ :
        matrixLie Q →ₗ⁅ℂ⁆ UniversalEnvelopingAlgebra ℂ (matrixLie Q)) ⊆
        (⊥ : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ (matrixLie Q))) := by
    rintro x ⟨X, rfl⟩
    have hX : X = 0 := by
      apply Subtype.ext
      exact matrix_zero (X : Module.End ℂ V)
    rw [hX, map_zero]
    exact zero_mem _
  have hadj :
      Algebra.adjoin ℂ
          (Set.range (UniversalEnvelopingAlgebra.ι ℂ :
            matrixLie Q →ₗ⁅ℂ⁆ UniversalEnvelopingAlgebra ℂ (matrixLie Q))) ≤
        (⊥ : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ (matrixLie Q))) :=
    Algebra.adjoin_le hgen
  have hu :
      u ∈ Algebra.adjoin ℂ
        (Set.range (UniversalEnvelopingAlgebra.ι ℂ :
          matrixLie Q →ₗ⁅ℂ⁆ UniversalEnvelopingAlgebra ℂ (matrixLie Q))) := by
    rw [BMSZ.Counting.Continuation.AV.enveloping_generated (matrixLie Q)]
    simp
  have hubot :
      u ∈ (⊥ : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ (matrixLie Q))) :=
    hadj hu
  exact hubot

end BMSZ.AC.PacketDescent.Seed
