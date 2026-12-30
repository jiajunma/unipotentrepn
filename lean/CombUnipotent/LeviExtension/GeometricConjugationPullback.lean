import CombUnipotent.LeviExtension.GeometricConjugationFamily
import CombUnipotent.LeviExtension.WittSeparation

/-! # The conjugation operator is surjective through its family equivalence -/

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
    {S : Type} [CommRing S] [Algebra ℂ S]

/-- The conjugation operator is surjective through its family equivalence. -/
theorem geometric_conjugation_pullback (χ : CoverRing.ring s →ₐ[ℂ] Ω) (v : Ω ⊗[ℂ] End ℂ V) : ∃ T : Ω ⊗[ℂ] End ℂ V, geometricConjugation s χ T = v := by
  obtain ⟨e, hf, hi⟩ := geometric_conjugation_family s χ
  rw [← hf]
  exact e.surjective v

end BMSZ.Theory.LeviExtension.CompactBase
