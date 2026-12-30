import CombUnipotent.LeviExtension.EffectiveWitt

/-! # The middle block is still nilpotent over the value field -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V S Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]

/-- The middle block is still nilpotent over the value field. -/
theorem paired_witt_nilpotent {y : Ω ⊗[ℂ] End ℂ (middle Q E)}
    (hy : IsNilpotent y) :
    IsNilpotent ((middleLift hE).lTensor Ω y) := by
  obtain ⟨n, hn⟩ := hy
  refine ⟨n + 1, ?_⟩
  rw [← lift_power (middleLift hE) (middle_mul hE) y (Nat.succ_pos n), pow_succ, hn,
    zero_mul, map_zero]

end BMSZ.Theory.LeviExtension.Effective
