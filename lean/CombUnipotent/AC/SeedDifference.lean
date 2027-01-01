import CombUnipotent.AC.SeedCharacters
import CombUnipotent.AC.SeedFibre
import CombUnipotent.AC.SeedInverseMul

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- A nonfixed vector gives an eigenvector of inverse vacuum character. -/
theorem compact_difference (M : Pair s) (x : M.E) (h g : G) : M.action.K g (M.action.K h x - x) = inverseVacuum s g • (M.action.K h x - x) := by
  obtain ⟨u, v, huv⟩ := compact_expansion M x
  have hx : x = inverseVacuum s 1 • u + v := by
    simpa using huv 1
  have hc1 : inverseVacuum s 1 = 1 := by
    simp [inverseVacuum]
  have hmul : M.action.K g (M.action.K h x) = M.action.K (g * h) x := by
    simp [map_mul]
  rw [map_sub, hmul, huv (g * h), huv g, huv h, hx, inverseVacuum_mul, hc1]
  simp only [smul_sub, smul_add, smul_smul, one_smul]
  abel

end BMSZ.AC.PacketDescent.Seed
