import CombUnipotent.AC.SeedCharacters
import CombUnipotent.AC.SeedProjection
import CombUnipotent.AC.SeedCancel

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- Rationality gives two fixed coefficients for every vector. -/
theorem compact_expansion (M : Pair s) (x : M.E) :
    ∃ u v : M.E, ∀ g : G, M.action.K g x = inverseVacuum s g • u + v := by
  obtain ⟨A, B, hA, hB, hreg⟩ := M.action.reg x
  refine ⟨A (Infinitesimal.point ((1 : V ≃ₗ[ℂ] V).toLinearMap)),
    B (Infinitesimal.point ((1 : V ≃ₗ[ℂ] V).toLinearMap)), fun g => ?_⟩
  have hg := hreg g
  rw [projection_one (s := s) g] at hg
  have h := congrArg (fun y : M.E => inverseVacuum s g • y) hg
  simpa only [smul_add, smul_smul, inverseVacuum_cancel, one_smul] using h

end BMSZ.AC.PacketDescent.Seed
