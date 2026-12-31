import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Equiv
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.CentralLayerMapPower

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- The quotient by time maps the polynomial power onto the corresponding central power. -/
theorem central_special_image (t : A) (I : Ideal A) (i : ℕ) :
    (power M I i).map (t • (⊤ : Submodule A M)).mkQ =
      power (M ⧸ (t • (⊤ : Submodule A M))) I i := by
  exact central_map_power _ (Submodule.mkQ_surjective _) I i

end BMSZ.Theory.LeviExtension.Effective
