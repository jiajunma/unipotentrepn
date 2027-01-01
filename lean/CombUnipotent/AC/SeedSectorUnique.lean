import CombUnipotent.AC.SeedLine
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

/-- A nonzero pair has at most one sector on this cover. -/
theorem sector_unique {χ ψ : G → ℂ} (M : Pair s) (hne : Nontrivial M.E) (hχ : Sector χ M) (hψ : Sector ψ M) : χ = ψ := by
  classical
  letI := hne
  obtain ⟨x, hx⟩ := exists_ne (0 : M.E)
  funext g
  have hxg : χ g • x = ψ g • x :=
    (hχ g (projection_one g) x).symm.trans (hψ g (projection_one g) x)
  have hzero : (χ g - ψ g) • x = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr hxg
  have hscalar : χ g - ψ g = 0 :=
    (smul_eq_zero.mp hzero).resolve_right hx
  exact sub_eq_zero.mp hscalar

end BMSZ.AC.PacketDescent.Seed
