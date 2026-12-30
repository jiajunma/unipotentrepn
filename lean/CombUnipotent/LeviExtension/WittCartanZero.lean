import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Vanishing everywhere implies vanishing after extension -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC LaurentPolynomial
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    (N : Type) [AddCommGroup N] [Module (Poly (middle Q E)) N]

/-- Vanishing everywhere implies vanishing after extension. -/
theorem witt_cartan_zero (hx : Mixed.OnSlice hE.adapted.space N) :
    ∀ q : Poly (middle Q E),
      (∀ y : End ℂ (middle Q E), ev y q = 0) →
        extension (Poly (middle Q E)) N q = 0 := by
  intro q h
  exact extension_zero _ N q (hx q (fun y _ ↦ h y))

end BMSZ.Theory.LeviExtension.Effective
