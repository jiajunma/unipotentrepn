import CombUnipotent.Orbit.Eigenflag.OrbitPowerBasis
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Bases of individual layers over a given orbit section -/

noncomputable section
namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct Pointwise

/-- Bases on the j-th orbit layer of the central quotient of an
extended module. Both scalar actions are specified by ring maps. -/
def affine_layer_basis {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    (P : Type) [AddCommGroup P] [Module A P] (a : A →+* B) (q : R →+* B)
    (z : B) (J : Ideal B) (j d : ℕ) :=
  letI := a.toAlgebra
  letI := q.toAlgebra
  let M := B ⊗[A] P
  let Q := M ⧸ (z • (⊤ : Submodule B M))
  Basis (Fin d) R (orbit_power R Q J j ⧸
    (orbit_power R Q J (j+1)).comap (orbit_power R Q J j).subtype)

end BMSZ.Orbit.Eigenflag
