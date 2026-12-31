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
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M]

/-- Every ideal layer has nonnegative reduced class. -/
theorem layer_nonnegative [IsNoetherian (Poly V) M] (d : Compatible s v)
    (hr : Rational s (compactOp d)) (xs : DualPart) (n : ℕ) :
    0 ≤ reducedClass (d.layer (preserve d xs) n) xs := by
  haveI : Module.Finite (Poly V) (power M (output Q xs) n) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  exact Mixed.reduced_pos (rational_layer hr (preserve d xs) n) xs

end BMSZ.AC.Bundles
