import CombUnipotent.Howe.WeylVacuumMotion
import CombUnipotent.Analysis.IntegralFockWeylVacuum

/-!
# From the vacuum derivative to all Schwartz test functionals

Use creation operators to propagate the formula to the embedded
polynomials. The integral identity for every continuous linear
functional extends it to all Schwartz vectors.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Theory.GoodOscillator Theory.GoodIntegral.Generation FamilyBounds
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open scoped Matrix.Norms.Operator
variable {S A : ClassicalGroup}
variable (P : SchrödingerPair S A)
variable (B : Line P.model.basis) (hv : B.Derives (Analysis.Vacuum.vector P.dim))

include hv in
theorem realLine_dense : Dense {u | B.Derives u} := by
  obtain ⟨ι,_,α,β,R,φ,C,ho,_,hφd,h1,hφ⟩ := P.polynomial_model
  refine Dense.mono ?_ hφd
  rintro _ ⟨p,rfl⟩
  change B.Derives (φ p)
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show (MvPolynomial.C c : Pol ι) = c • (1 : Pol ι)
      by rw [← MvPolynomial.C_mul',mul_one],map_smul,h1]
    exact B.derives_smul _ hv _
  | add p q hp hq => rw [map_add]; exact B.derives_add _ _ hp hq
  | mul_X p i hp =>
    obtain ⟨y,_,h⟩ := R.coordinate (fun z ↦ ho ▸ LinearMap.mem_range_self β z)
      C.dual (LinearMap.ker_eq_bot.mpr C.injective) i
    rw [← h,hφ]
    exact B.translate rfl rfl _ _ hp

include hv in
theorem realLine_test (u : Analysis.Model P.dim) (L : Analysis.Model P.dim →L[ℂ] ℂ) :
    HasDerivAt (fun t ↦ L ((B.move t).op u)) (L (quad P.model.basis B.Z u)) 0 :=
  B.test (realLine_dense P B hv) u L

end BMSZ.Theory.Paper.Howe
