import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.AugmentSectorId

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- Trivial prescribed commutators imply commutation on the actual member. -/
theorem commuting_of_sector {χ : G → ℂ} (M : Pair s) (hs : Sector χ M)
    (ht : TrivialCommutators s χ) : Commuting M := by
  intro g h
  have hd : M.action.K (g * h * (h * g)⁻¹) = 1 :=
    sector_identity M hs (g * h * (h * g)⁻¹) (ht g h).1 (ht g h).2
  have harg : (g * h * (h * g)⁻¹) * (h * g) = g * h := by
    group
  have hmul : M.action.K (g * h) = M.action.K (h * g) := by
    calc
      M.action.K (g * h) =
          M.action.K ((g * h * (h * g)⁻¹) * (h * g)) :=
        congrArg M.action.K harg.symm
      _ = M.action.K (g * h * (h * g)⁻¹) * M.action.K (h * g) := by
        rw [map_mul]
      _ = 1 * M.action.K (h * g) := by rw [hd]
      _ = M.action.K (h * g) := one_mul _
  rw [map_mul, map_mul] at hmul
  exact hmul

end BMSZ.AC.PacketDescent.Augmentation
