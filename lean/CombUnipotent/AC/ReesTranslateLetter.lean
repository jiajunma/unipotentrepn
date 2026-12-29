import CombUnipotent.AC.SliceBasis

/-! # Translation of a single symbol coordinate
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Affine MvPolynomial
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {Q : ClassicalSpace V}

theorem action_letter {G : Type} [Group G]
    (s : Cover G Q) (g : G) (l : Coordinate V) :
  action s g (coordinate Q l) = coordinate Q (conjugate (s.rep g⁻¹) l) := by
  change action s g (restrict Q (X l)) =
    restrict Q (X (conjugate (s.rep g⁻¹) l))
  rw [BMSZ.AC.Affine.action_restrict, MvPolynomial.rename_X]

end BMSZ.AC.Rees
