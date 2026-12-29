import CombUnipotent.Analytic.OrbitComparison
import CombUnipotent.Analytic.AutomorphismCriteria
import CombUnipotent.Analytic.OrbitPreimage
import CombUnipotent.Analytic.QuotientPeriods

/-! # Analytic tests under an isomorphism preserving the reference value -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem integral_reference_transport {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H]
    [TopologicalSpace H] {M : Type*} [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M)
    (φ : G →* H) (A : L ≃ₗ⁅ℂ⁆ M) (hc : ExpCompatible D E φ A.toLieHom.toLinearMap)
    (hi : Function.Injective φ) {p : L} {q : M} (hs : φ (neutralExp D p) = neutralExp E q) (x : L) :
    AnalyticallyIntegral E q (A x) ↔ AnalyticallyIntegral D p x := by
  unfold AnalyticallyIntegral
  have key : φ (D.exp ((2 * π * Complex.I : ℂ) • x)) =
      E.exp ((2 * π * Complex.I : ℂ) • A x) := by
    have h0 := hc ((2 * π * Complex.I : ℂ) • x)
    change φ (D.exp ((2 * π * Complex.I : ℂ) • x)) =
      E.exp (A ((2 * π * Complex.I : ℂ) • x)) at h0
    rw [map_smul] at h0
    exact h0
  rw [semisimple_equiv A x, ← key, ← hs, hi.eq_iff]

theorem orbit_neutral_transport {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (σ : G ≃* H) (A : L ≃ₗ⁅ℂ⁆ M)
    (hc : ExpCompatible D E σ.toMonoidHom A.toLieHom.toLinearMap) {p : L} {q : M}
    (hs : σ (neutralExp D p) = neutralExp E q) (O : Set L) :
    AnalyticOrbit E q (A '' O) ↔ AnalyticOrbit D p O := by
  have heven : ∀ {h e f : L}, Triple h e f →
      (AnalyticallyEven E q (A h) ↔ AnalyticallyEven D p h) := by
    intro h e f t
    have t' := (map_triple_equiv A h e f).mpr t
    have hmap : σ (neutralExp D h) = neutralExp E (A h) := by
      have h0 := hc ((π * Complex.I : ℂ) • h)
      change σ (neutralExp D h) = E.exp (A ((π * Complex.I : ℂ) • h)) at h0
      rw [map_smul] at h0
      exact h0
    rw [analytic_equation E q (h := A h) (neutral_span t'),
        analytic_equation D p (h := h) (neutral_span t),
        ← hmap, ← hs]
    exact σ.injective.eq_iff
  constructor
  · rintro ⟨h', e', f', hr, ha⟩
    obtain ⟨h, rfl⟩ := A.surjective h'
    obtain ⟨e, rfl⟩ := A.surjective e'
    obtain ⟨f, rfl⟩ := A.surjective f'
    have hr' := (represented_image_iff D E σ.toMonoidHom A hc σ.surjective O h e f).mp hr
    exact ⟨h, e, f, hr', (heven hr'.1).mp ha⟩
  · rintro ⟨h, e, f, hr, ha⟩
    exact ⟨A h, A e, A f,
      (represented_image_iff D E σ.toMonoidHom A hc σ.surjective O h e f).mpr hr,
      (heven hr.1).mpr ha⟩

end BMSZ.Counting.Analytic
