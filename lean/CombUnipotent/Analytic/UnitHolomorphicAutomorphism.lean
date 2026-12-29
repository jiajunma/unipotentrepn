import CombUnipotent.Analytic.UnitLieMap
import CombUnipotent.Analytic.UnitEquations
import CombUnipotent.Analytic.ReferenceTransport
import CombUnipotent.Analytic.OrbitCriteria
import CombUnipotent.Analytic.PrincipalGeometry
import CombUnipotent.Analytic.AutomorphismCriteria
import CombUnipotent.Analytic.IntegralImages

/-! # Actual automorphisms with a complex differential -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_holomorphic_principal {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] (σ : Rˣ ≃* Rˣ) (A : R →L[ℂ] R) (h : UnitDerivative σ.toMonoidHom A)
    (hu : UniquePrincipal (unitData R)) {p u v : R} (w : PrincipalWitness p u v) :
    σ (neutralExp (unitData R) p) = neutralExp (unitData R) p := by
  letI : PathConnectedSpace Rˣ := unit_group_path_connected (R := R)
  let B : R ≃ₗ⁅ℂ⁆ R := unitAutLie σ A h
  have hc : ExpCompatible (unitData R) (unitData R) σ.toMonoidHom B.toLieHom.toLinearMap :=
    unit_hom_exp σ.toMonoidHom A h
  exact principal_aut_fixed (unitData R) σ B hc hu w

theorem unit_holomorphic_orbit {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] (σ : Rˣ ≃* Rˣ) (A : R →L[ℂ] R) (h : UnitDerivative σ.toMonoidHom A)
    (hu : UniquePrincipal (unitData R)) {p u v : R} (w : PrincipalWitness p u v) (O : Set R) :
    AnalyticOrbit (unitData R) p (A '' O) ↔ AnalyticOrbit (unitData R) p O := by
  letI : PathConnectedSpace Rˣ := unit_group_path_connected (R := R)
  let B := unitAutLie σ A h
  have hc : ExpCompatible (unitData R) (unitData R) σ.toMonoidHom B.toLieHom.toLinearMap :=
    unit_hom_exp σ.toMonoidHom A h
  exact principal_automorphism_orbit (unitData R) σ B hc hu w O

theorem unit_holomorphic_integral {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] (σ : Rˣ ≃* Rˣ) (A : R →L[ℂ] R) (h : UnitDerivative σ.toMonoidHom A)
    (hu : UniquePrincipal (unitData R)) {p u v : R} (w : PrincipalWitness p u v) (x : R) :
    AnalyticallyIntegral (unitData R) p (A x) ↔ AnalyticallyIntegral (unitData R) p x := by
  letI : PathConnectedSpace Rˣ := unit_group_path_connected (R := R)
  let B := unitAutLie σ A h
  have hc : ExpCompatible (unitData R) (unitData R) σ.toMonoidHom
      B.toLieHom.toLinearMap := unit_hom_exp σ.toMonoidHom A h
  have hs : σ.toMonoidHom (neutralExp (unitData R) p) =
      neutralExp (unitData R) p :=
    principal_aut_fixed (unitData R) σ B hc hu w
  exact integral_reference_transport (unitData R) (unitData R)
    σ.toMonoidHom B hc σ.injective (p := p) (q := p) hs x

theorem unit_hom_integral_image {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [FiniteDimensional ℂ R] {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    [FiniteDimensional ℂ S] (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S) (h : UnitDerivative φ A)
    (ha : Function.Surjective A) {p x : R} (hi : AnalyticallyIntegral (unitData R) p x) :
    AnalyticallyIntegral (unitData S) (A p) (A x) := by
  let B : R →ₗ⁅ℂ⁆ S := unitLieMap φ A h
  have hc : ExpCompatible (unitData R) (unitData S) φ B.toLinearMap := unit_hom_exp φ A h
  exact integral_map_surjective (unitData R) (unitData S) φ B hc ha hi

end BMSZ.Counting.Analytic
