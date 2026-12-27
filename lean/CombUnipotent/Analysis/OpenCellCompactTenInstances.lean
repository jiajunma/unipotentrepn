import CombUnipotent.Analysis.OpenCellCompactTenGrowth

/-! # Native Haar and Lie group instances for the induction step -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup


theorem dk_left (R : ClassicalGroup) : R.dk.IsMulLeftInvariant := by
  have := R.dk_right
  have := R.dk_inv
  rw [← Measure.inv_eq_self R.dk]
  infer_instance

theorem locally (R : ClassicalGroup) : LocallyCompactSpace R.G := R.native.localG

theorem inv (R : ClassicalGroup) : R.dg.IsInvInvariant := R.native.inv R.dg

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
