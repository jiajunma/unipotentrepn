import CombUnipotent.Analytic.DifferentialComparison
import CombUnipotent.Analytic.OrbitDescent
import CombUnipotent.Analytic.PrincipalGeometry
import CombUnipotent.Analytic.DefectLattice

/-! # Analytic integrality and preservation of a principal orbit -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem integral_isomorphism {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (σ : G ≃* H) (A : L ≃ₗ⁅ℂ⁆ M)
    (hc : ExpCompatible D E σ.toMonoidHom A.toLieHom.toLinearMap) [IsTopologicalGroup H]
    [PreconnectedSpace H] [T2Space H] (hu : UniquePrincipal E) {p u v : L}
    (w : PrincipalWitness p u v) {q x y : M} (s : PrincipalWitness q x y) (a : L) :
    AnalyticallyIntegral E q (A a) ↔ AnalyticallyIntegral D p a := by
  have hpq : σ (neutralExp D p) = neutralExp E q :=
    principal_map_neutral D E σ.toMonoidHom A hc hu w s
  have he : σ (D.exp ((2 * π * Complex.I : ℂ) • a)) =
      E.exp ((2 * π * Complex.I : ℂ) • A a) := by
    calc
      σ (D.exp ((2 * π * Complex.I : ℂ) • a)) =
          E.exp (A ((2 * π * Complex.I : ℂ) • a)) := hc _
      _ = E.exp ((2 * π * Complex.I : ℂ) • A a) := by rw [map_smul]
  unfold AnalyticallyIntegral
  rw [semisimple_equiv A a, ← he, ← hpq, σ.injective.eq_iff]

end BMSZ.Counting.Analytic
