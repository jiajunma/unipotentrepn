import CombUnipotent.AC.BundleLayers
import CombUnipotent.AC.TopClass
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.Homogeneous.ExtendedRank
import CombUnipotent.AC.SliceSupport
import CombUnipotent.AC.FibreMove
import CombUnipotent.AC.Zeroth

noncomputable section
namespace BMSZ.AC.Bundles
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS Orbit.Levi
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
  {M : Type} [AddCommGroup M] [Module (Poly V) M] {v : G → M →+ M}
  {x y : Module.End ℂ V}

/-- A zero residual fibre makes the point ideal generate the full module. -/
theorem point_spans_of_subsingleton (hz : Subsingleton (Fibre M x)) :
    (⊤ : Submodule (Poly V) M) ≤ (point x).asIdeal • (⊤ : Submodule (Poly V) M) := by
  intro z _
  change z ∈ multiple M (point x).asIdeal
  apply (Submodule.Quotient.mk_eq_zero (multiple M (point x).asIdeal)).mp
  exact @Subsingleton.elim (Fibre M x) hz _ _

end BMSZ.AC.Bundles
