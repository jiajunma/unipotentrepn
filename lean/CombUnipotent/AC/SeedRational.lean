import CombUnipotent.AC.SeedCharacters
import CombUnipotent.AC.SeedCancel
import CombUnipotent.AC.SeedScalar

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- The two scalar lines have polynomial coefficients after twisting. -/
theorem scalar_rational (a : Label s) : BMSZ.AC.Rational s (scalar a) := by
  intro x
  rcases a.property with h | h
  · refine ⟨fun _ => (0 : ℂ), fun _ => x, Expression.constant (0 : ℂ),
      Expression.constant x, ?_⟩
    intro g
    rw [scalar_apply, h]
    simp [smul_eq_mul]
  · refine ⟨fun _ => x, fun _ => (0 : ℂ), Expression.constant x,
      Expression.constant (0 : ℂ), ?_⟩
    intro g
    rw [scalar_apply, h]
    simp only [smul_eq_mul, mul_zero, add_zero]
    rw [← mul_assoc, mul_comm (s.vacuum g) (inverseVacuum s g),
      inverseVacuum_cancel, one_mul]

end BMSZ.AC.PacketDescent.Seed
