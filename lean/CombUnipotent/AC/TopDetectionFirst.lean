import CombUnipotent.AC.BundleLayers
import CombUnipotent.AC.TopClass
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.Homogeneous.ExtendedRank
import CombUnipotent.AC.SliceSupport
import CombUnipotent.AC.FibreMove
import CombUnipotent.AC.Zeroth
import CombUnipotent.AC.TopDetectionPositive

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

/-- The ordinary reduced class is bounded by the entire sum of layers. -/
theorem reduced_le_value [IsNoetherian (Poly V) M] (d : Compatible s v)
    (hr : Rational s (compactOp d)) (hv : (Mixed.classes s xs).valid v) {m : ℕ}
    (hm : power M (output Q xs) m = ⊥) :
    reducedClass d xs ≤ (Mixed.classes s xs).value v := by
  have hn' : power M (output Q xs) (m + 1) = ⊥ :=
    le_bot_iff.mp ((power_le _ _ m).trans hm.le)
  rw [← Mixed.first_fibres d (preserve d xs), Mixed.layers d hv hn']
  exact Finset.single_le_sum (fun i _ => layer_nonnegative d hr xs i) (by simp)

end BMSZ.AC.Bundles
