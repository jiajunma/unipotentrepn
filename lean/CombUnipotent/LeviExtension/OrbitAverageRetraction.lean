import CombUnipotent.LeviExtension.OrbitMeanAction
import CombUnipotent.LeviExtension.OrbitMeanMap
import CombUnipotent.LeviExtension.OrbitMeanConstant
import CombUnipotent.LeviExtension.MeanLevi
import CombUnipotent.LeviExtension.BaseInvariant

/-! # The Levi mean gives the required normalized retraction -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    [Field Ω] [Algebra ℂ Ω]

/-- The Levi mean gives the required normalized retraction. -/
theorem orbit_average_retraction (hs : ClassicalCover s) (hi : orbitAlgebra s (grading hE) ≤ CoverRing.ring s) : ∃ r : CoverRing.ring s →ₗ[ℂ] orbitAlgebra s (grading hE), r 1 = 1 ∧ ∀ a : orbitAlgebra s (grading hE), ∀ b : CoverRing.ring s, r (Subalgebra.inclusion hi a * b) = a * r b := by
  obtain ⟨R, hR, hA⟩ := levi_mean (s := s) (H := levi s E) hE hs inf_le_left
  obtain ⟨r, hr⟩ := orbit_mean_map hE s R hA
  refine ⟨r, orbit_mean_constant hE s R hR r hr, ?_⟩
  intro a b
  apply Subtype.ext
  calc
    (r (Subalgebra.inclusion hi a * b)).val =
        averaged R ((Subalgebra.inclusion hi a * b).val) :=
      hr (Subalgebra.inclusion hi a * b)
    _ = averaged R (a.val * b.val) := by rfl
    _ = a.val * averaged R b.val := orbit_mean_action hE s R a b.val
    _ = a.val * (r b).val := by rw [hr b]
    _ = (a * r b).val := by rfl

end BMSZ.Theory.LeviExtension.CompactBase
