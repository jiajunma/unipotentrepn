import CombUnipotent.Analysis.IntegralCompactIntegrate

/-! # Polynomial extension of continuous finite translations across the compact form -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit OrbitFibre
variable {V G K : Type*} [AddCommGroup V] [Module ℂ V] [Group G] [Group K]
  {Q : ClassicalSpace V} {s : PolarOrbit.Cover G Q} {ρ : K →* G}
variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] (dk : Measure K) [IsFiniteMeasure dk]
  (c : RealMatrix s ρ) {f : K → ℂ}
variable [FiniteDimensional ℂ V] [dk.IsOpenPosMeasure] [dk.IsMulRightInvariant]

include dk c in
theorem scalar_extension (hf : Continuous f) (hd : FiniteKernel f)
    (he : ∀ k l, s.rep (ρ k) = s.rep (ρ l) → f k = f l) :
    ∃ q : G → ℂ, MatrixMap s q ∧ ∀ k, q (ρ k) = f k := by
  obtain ⟨p,hp⟩ := moment_kernel dk c hf hd he
  obtain ⟨r,hr⟩ := functional dk c hf
  let T (g : G) := eval (Infinitesimal.point (s.rep g).toLinearMap) p
  have ht : MatrixMap s T :=
    MatrixMap.polynomial _ (fun i ↦ MatrixMap.coord i) p
  refine ⟨_,ht.inv.translates.post r,fun l ↦ ?_⟩
  rw [hr _ (ht.inv.left _)]
  rw [← integral_mul_right_eq_self (μ := dk)
    (fun k ↦ T ((ρ l * (ρ k)⁻¹)⁻¹) * f k) l]
  simp only [map_mul,mul_inv_rev,mul_inv_cancel_left,inv_inv]
  exact (hp l).symm

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage
