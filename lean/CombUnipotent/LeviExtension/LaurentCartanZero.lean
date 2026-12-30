import CombUnipotent.LeviExtension.LaurentCartanEntry
import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Specialize the punctured Witt point theorem to the parabolic submodule -/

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

/-- Specialize the punctured Witt point theorem to the parabolic submodule. -/
theorem laurent_cartan_zero (hx : Mixed.OnSlice hE.adapted.space N) :
    ∀ l : Coordinate V, (∀ x : ↥Q.p, l (x : End ℂ V) = 0) → ∀ g : G, read l (laurentSymbol hE s N g) = 0 := by
  intro l hl g
  exact laurent_cartan_entry (hE := hE) (s := s) (N := N) (hx := hx) (U := Q.p) (hU := le_rfl) (l := l) (hl := hl) (g := g)

end BMSZ.Theory.LeviExtension.Effective
