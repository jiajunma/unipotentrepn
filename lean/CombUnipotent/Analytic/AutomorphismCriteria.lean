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

theorem principal_automorphism_orbit {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G]
    [PreconnectedSpace G] [T2Space G] (σ : G ≃* G) (A : L ≃ₗ⁅ℂ⁆ L)
    (hc : ExpCompatible D D σ.toMonoidHom A.toLieHom.toLinearMap) (hu : UniquePrincipal D)
    {p u v : L} (w : PrincipalWitness p u v) (O : Set L) :
    AnalyticOrbit D p (A '' O) ↔ AnalyticOrbit D p O := by
  have hpre : ∀ {h e f : L}, Triple h e f → (AnalyticallyEven D p (A h) ↔ AnalyticallyEven D p h) := by
    intro h e f t
    have tA : Triple (A h) (A e) (A f) := (map_triple_equiv A h e f).mpr t
    have hσ : σ (neutralExp D h) = neutralExp D (A h) := by
      calc
        σ (neutralExp D h) = D.exp (A.toLieHom.toLinearMap ((π * Complex.I : ℂ) • h)) :=
          hc ((π * Complex.I : ℂ) • h)
        _ = D.exp ((π * Complex.I : ℂ) • A h) := by rw [map_smul] <;> rfl
    have hfix : σ (neutralExp D p) = neutralExp D p := principal_aut_fixed D σ A hc hu w
    rw [analytic_equation (D := D) (p := p) (h := A h) (hs := neutral_span tA),
      analytic_equation (D := D) (p := p) (h := h) (hs := neutral_span t)]
    constructor
    · intro heq
      apply σ.injective
      calc
        σ (neutralExp D h) = neutralExp D (A h) := hσ
        _ = neutralExp D p := heq
        _ = σ (neutralExp D p) := hfix.symm
    · intro heq
      calc
        neutralExp D (A h) = σ (neutralExp D h) := hσ.symm
        _ = σ (neutralExp D p) := by rw [heq]
        _ = neutralExp D p := hfix
  constructor
  · intro ha
    rcases ha with ⟨H, X, Y, s, he⟩
    obtain ⟨h, rfl⟩ := A.surjective H
    obtain ⟨e, rfl⟩ := A.surjective X
    obtain ⟨f, rfl⟩ := A.surjective Y
    have s' : Represents D O h e f :=
      (represented_image_iff D D σ.toMonoidHom A hc σ.surjective O h e f).mp s
    exact ⟨h, e, f, s', (hpre s'.1).mp he⟩
  · intro ho
    rcases ho with ⟨h, e, f, s, he⟩
    have s' : Represents D (A '' O) (A h) (A e) (A f) :=
      (represented_image_iff D D σ.toMonoidHom A hc σ.surjective O h e f).mpr s
    exact ⟨A h, A e, A f, s', (hpre s.1).mpr he⟩

end BMSZ.Counting.Analytic
