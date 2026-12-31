import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Tower
import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis
import CombUnipotent.LeviExtension.CentralLayerOrbitLayer

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open BMSZ.Analysis.SectionTen.Moment BMSZ.Orbit.Eigenflag Module
open scoped TensorProduct Pointwise

variable {A R B M N : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {S : Type} [CommRing S]

/-- A layer basis over the orbit section yields the basis of consecutive powers. -/
theorem fibre_orbit [Algebra S B] [Module B M] [Module S M] [IsScalarTower S B M]
    (K : Ideal B) (i : ℕ) (d : ℕ)
    (hb : Nonempty (Basis (Fin d) S (Layer M K i))) :
    Nonempty (Basis (Fin d) S
      (orbit_power S M K i ⧸
        (orbit_power S M K (i + 1)).comap (orbit_power S M K i).subtype)) := by
  obtain ⟨e⟩ := central_orbit_layer (A := B) (R := S) (M := M) K i
  obtain ⟨b⟩ := hb
  exact ⟨b.map e⟩

end BMSZ.Theory.LeviExtension.Effective
