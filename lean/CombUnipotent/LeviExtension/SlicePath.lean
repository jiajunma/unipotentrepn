import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.CayleyPathBase
import CombUnipotent.LeviExtension.CayleyPathImage
import CombUnipotent.LeviExtension.OrbitChartLift
import CombUnipotent.LeviExtension.OrbitChartRegular
import CombUnipotent.LeviExtension.OrbitChartImage
import CombUnipotent.Orbit.ComplexExistence
import CombUnipotent.Orbit.Eigenflag.ProductVariation

/-! # The signed orbit family in translated coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag BMSZ.Analysis.SectionTen.Moment
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {T : End ℂ V}

/-- A Cayley conjugation by compact directions, with zero time parameter. -/
def signedPath (T : End ℂ V) (d : ↥(orbit_directions C T ⊓ C.p) →ₗ[ℂ] End ℂ V)
    (j : End ℂ V →ₗ[ℂ] (C.g × ℂ)) (x : ↥(orbit_directions C T ⊓ C.p)) : C.g × ℂ :=
  j (conjugated (motion d x) T - T)

end BMSZ.Theory.LeviExtension.Effective
