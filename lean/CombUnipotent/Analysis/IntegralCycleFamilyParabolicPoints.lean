import CombUnipotent.Analysis.IntegralCycleFamilyParabolicSymbols

/-! # Recovering the full graded support from complex matrix points -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Weak
open MvPolynomial

variable {V M ι : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  [Fintype ι] (b : Basis ι ℂ (Module.End ℂ V))
  (A : Coordinate V →ₗ[ℂ] Module.End ℂ M)
  (ha : ∀ a (x : M), X (R := ℂ) a • x = A a x)
  [Module.Finite (Poly V) M]

include b ha

theorem matrix_of_zero {z : ι → ℂ}
    (hz : z ∈ zeroLocus ℂ ((Module.annihilator (Poly V) M).comap
      (rename (R := ℂ) b.coord).toRingHom)) :
    Moment.point (∑ i, z i • b i) ∈ Module.support (Poly V) M := by
  rw [Module.support_eq_zeroLocus,PrimeSpectrum.mem_zeroLocus]
  intro p hp
  apply RingHom.mem_ker.mpr
  rw [← expansion_eval]
  apply mem_zeroLocus_iff.mp hz
  exact Ideal.mem_comap.mpr (Module.mem_annihilator.mpr (fun x ↦
    (expansion_action b A ha p x).trans (Module.mem_annihilator.mp hp x)))

/-- Although the polynomial symbols are redundantly indexed, a
polynomial vanishing at the supported complex matrices belongs to the
radical of the full annihilator. -/
theorem vanishing_radical (p : Poly V)
    (hp : ∀ x, Moment.point x ∈ Module.support (Poly V) M → ev x p = 0) :
    p ∈ (Module.annihilator (Poly V) M).radical := by
  have hh : expansion b p ∈
      ((Module.annihilator (Poly V) M).comap (rename (R := ℂ) b.coord).toRingHom).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    rw [expansion_eval]
    exact hp _ (matrix_of_zero b A ha hz)
  obtain ⟨n,hn⟩ := hh
  refine ⟨n,Module.mem_annihilator.mpr (fun x ↦ ?_)⟩
  rw [← expansion_action b A ha,map_pow]
  exact Module.mem_annihilator.mp (Ideal.mem_comap.mp hn) x

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
