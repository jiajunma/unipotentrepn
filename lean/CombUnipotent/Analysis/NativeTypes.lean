import CombUnipotent.Analysis.NativeTypeIntegral
import CombUnipotent.Analysis.NativeNormal
import CombUnipotent.Analysis.IntegralGradedDifferential

/-! # Compact convolution and ascending chains for the commuting Lie action -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock

open MeasureTheory Module QuotientDual

variable {K ι X W : Type} [Group K] [TopologicalSpace K] [Fintype ι]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [AddCommGroup W] [Module ℂ W]
  (r : PolynomialMotion K ι) (φ : Pol ι →ₗ[ℂ] X)
  (π : K →* (X →L[ℂ] X)) (χ : K →* ℂ)
  (he : ∀ k p, π k (φ p) = χ k • φ (r.op k p))
  (d : Coordinate W → Module.End ℂ (Pol ι))

include he in
omit [Fintype ι] in
theorem PolynomialMotion.commute [SeparatingDual ℂ X] {G I : Type} [Fintype I]
    {Y : Paths W G I} {σ : G → X →L[ℂ] X} (B : Differential Y σ)
    (hi : Function.Injective φ) (hc : ∀ g k x, π k (σ g x) = σ g (π k x))
    (hd : ∀ u p, φ (d u p) = B.act u (φ p)) :
    ∀ u k p, d u (r.op k p) = r.op k (d u p) := by
  intro u k p
  have hn : χ k ≠ 0 := by
    have h : χ k * χ k⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    exact left_ne_zero_of_mul (h.symm ▸ one_ne_zero)
  apply hi
  apply smul_right_injective X hn
  dsimp only
  rw [hd, ← map_smul, ← he, ← he, hd, B.intertwines_act (π k) (fun g ↦ hc g k) B]

variable [MeasurableSpace K] (dk : Measure K)

/-- A scalar kernel selects a single Noetherian subspace of polynomials
for every input vector, before any tensor product or quotient is taken. -/
def CompactTypes (dk : Measure K) (φ : Pol ι →ₗ[ℂ] X)
    (π : K →* (X →L[ℂ] X)) (d : Coordinate W → Module.End ℂ (Pol ι)) : Prop :=
  ∀ κ : K → ℂ, Continuous κ → FiniteKernel κ →
    ∃ U : Submodule ℂ (Pol ι), NoetherianAction d U ∧
      ∀ p, ∃ q ∈ U, ∀ L : X →L[ℂ] ℂ,
        L (φ q) = ∫ k, κ k * L (π k⁻¹ (φ p)) ∂dk

variable [BorelSpace K] [CompactSpace K] [IsTopologicalGroup K]
  [IsFiniteMeasure dk] [dk.IsMulRightInvariant] [FiniteDimensional ℂ W]
  {V : Type} [AddCommGroup V] [Module ℂ V] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}

include he in
theorem PolynomialMotion.compact_types (hc : Continuous χ)
    (hβ : algebraMap (Poly W) (Pol ι) = pullback β α)
    (hfix : ∀ k (u : Coordinate W), r.op k (creation u) = creation u)
    (hn : r.Rotates W)
    (hm : ∀ i k p, d i (r.op k p) = r.op k (d i p))
    (hD : ∀ N : Submodule ℂ (Pol ι), InvariantUnder d N → ∀ u : Coordinate W,
      ∃ R : Tail ι, ∀ p ∈ N, R.op (creation u) p ∈ N) :
    CompactTypes dk φ π d := by
  have : IsScalarTower ℂ (Poly W) (Pol ι) := by
    constructor
    intro c p x
    rw [Algebra.smul_def c p, mul_smul]
    exact (of_pullback β α hβ).scalar_smul c _
  intro κ hκ hf
  obtain ⟨S, hS, a, hs, ht⟩ := r.twisted dk φ π χ hc he hκ hf
  exact ⟨r.atKernel a, r.noetherian a hs hβ hfix hn hm hD, ht⟩

end BMSZ.Analysis.SectionTen.Moment.Fock
