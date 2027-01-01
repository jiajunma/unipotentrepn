import CombUnipotent.AC.SeedCharacters

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- The two sector labels stay distinct over the zero matrix. -/
theorem genuine_distinct (c : G) (hv : s.vacuum c = -1) (hc : c * c = 1) :
    inverseVacuum s ≠ (1 : G → ℂ) := by
  intro h
  have hcinv : c⁻¹ = c := by
    calc
      c⁻¹ = c⁻¹ * (c * c) := by rw [hc, mul_one]
      _ = (c⁻¹ * c) * c := by rw [← mul_assoc]
      _ = c := by simp
  have hval : inverseVacuum s c = (-1 : ℂ) := by
    change s.vacuum c⁻¹ = -1
    rw [hcinv, hv]
  have heq : (-1 : ℂ) = 1 := by
    calc
      (-1 : ℂ) = inverseVacuum s c := hval.symm
      _ = (1 : G → ℂ) c := congrFun h c
      _ = 1 := by simp
  norm_num at heq

end BMSZ.AC.PacketDescent.Seed
