import CombUnipotent.AC.SeedCharacters
import CombUnipotent.AC.SeedProjection

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- Ordinary polynomial vacuum on the zero-dimensional cover. -/
theorem ordinary_vacuum (hp : ∃ p : Poly V, ∀ g, ev (s.rep g).toLinearMap p = s.vacuum g) : inverseVacuum s = 1 := by
  obtain ⟨p, hp'⟩ := hp
  funext g
  change s.vacuum g⁻¹ = 1
  calc
    s.vacuum g⁻¹ = ev (s.rep g⁻¹).toLinearMap p := (hp' g⁻¹).symm
    _ = ev (s.rep 1).toLinearMap p := by
      rw [projection_one (s := s) g⁻¹, projection_one (s := s) 1]
    _ = s.vacuum 1 := hp' 1
    _ = 1 := map_one s.vacuum

end BMSZ.AC.PacketDescent.Seed
