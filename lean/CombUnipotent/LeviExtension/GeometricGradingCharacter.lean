import CombUnipotent.LeviExtension.PairedCoordinates
import CombUnipotent.LeviExtension.EffectiveOrbit
import CombUnipotent.LeviExtension.BaseOrbit

/-! # Specializing paired coordinates gives the required promoted pair -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q)
    [Field Ω] [Algebra ℂ Ω]
    {S : Type} [CommRing S] [Algebra ℂ S]

/-- Specializing paired coordinates gives the required promoted pair. -/
theorem geometric_grading_character (a : End ℂ V) (D : Subalgebra ℂ ((G → S) × Ω)) (x : Ω ⊗[ℂ] End ℂ V) (h : pairedCoordinates D (fun g ↦ (1 : S) ⊗ₜ[ℂ] (s.rep g).conj a) x) (l : Dual ℂ (End ℂ V)) : (promote G S (fun g : G ↦ l ((s.rep g).conj a)), read l x) ∈ D := by
  have hl := h l
  have hfun : (fun g : G ↦ read l ((1 : S) ⊗ₜ[ℂ] (s.rep g).conj a)) =
      promote G S (fun g : G ↦ l ((s.rep g).conj a)) := by
    funext g
    rw [read_pure, Algebra.smul_def, mul_one]
    rfl
  rw [hfun] at hl
  exact hl

end BMSZ.Theory.LeviExtension.CompactBase
