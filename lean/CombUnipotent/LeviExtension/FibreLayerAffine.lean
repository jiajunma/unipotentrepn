import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.FibreLayerOrbit

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {S : Type} [CommRing S]

/-- Convert a basis of the actual special layer to the affine orbit basis. -/
theorem fibre_affine [Algebra S B] (z : B) (K : Ideal B) (i : ℕ) (d : ℕ)
    (hb : Nonempty (Basis (Fin d) S (Layer (QuotSMulTop z (B ⊗[A] N)) K i))) :
    Nonempty (affine_layer_basis N (algebraMap A B) (algebraMap S B) z K i d) := by
  have h := fibre_orbit (S := S) (B := B)
    (M := QuotSMulTop z (B ⊗[A] N)) K i d hb
  let P : Algebra A B → Algebra S B → Prop := fun a c =>
    letI : Algebra A B := a
    letI : Algebra S B := c
    let X := B ⊗[A] N
    let Y := X ⧸ (z • (⊤ : Submodule B X))
    Nonempty (Basis (Fin d) S
      (orbit_power S Y K i ⧸
        (orbit_power S Y K (i + 1)).comap (orbit_power S Y K i).subtype))
  change P (algebraMap A B).toAlgebra (algebraMap S B).toAlgebra
  have ha : (algebraMap A B).toAlgebra = (inferInstance : Algebra A B) := by
    exact Algebra.algebra_ext _ _ (fun _ => rfl)
  have hc : (algebraMap S B).toAlgebra = (inferInstance : Algebra S B) := by
    exact Algebra.algebra_ext _ _ (fun _ => rfl)
  rw [ha, hc]
  exact h

end BMSZ.Theory.LeviExtension.Effective
