import CombUnipotent.Theory.ParabolicTraceHalfDensity
import CombUnipotent.Theory.ParabolicTraceFull

/-! # One compact section for the positive form and the character integral -/

noncomputable section

namespace BMSZ.Theory.CharacterSpace.Parabolic
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology
open scoped Classical

variable {M G : Type} [Group M] [Group G]
  [TopologicalSpace M]
  [MeasurableSpace M]
  [TopologicalSpace G]
  [MeasurableSpace G]
  {p : Parabolic M G}

open InducedUnitary
namespace Factors
variable (d : Factors p)
variable [IsTopologicalGroup M] [T2Space M] [BorelSpace M]
  [LocallyCompactSpace M] [SecondCountableTopology M]
  [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
  [LocallyCompactSpace G] [SecondCountableTopology G]

variable [d.dm.IsMulRightInvariant] [d.dn.IsMulRightInvariant] (h : d.Scales)
variable {X : Action M} {Y : Action G}
variable (v : Normalized d.chart X Y)

include h in
theorem section_weight (a : d.P) (x : X.V) :
    v.W a x = (Real.sqrt (d.integration.δ a) : ℂ) • X.act (d.levi a) x := by
  have e : Function.Surjective d.pair := d.unique.2
  obtain ⟨⟨m,n⟩,rfl⟩ := e a
  rw [d.density_pair h,d.project]
  exact v.weighted m n x

/-- The factors in the normalized character integral also give the
integrand of the invariant Hermitian form on exactly the same sections. -/
def picture : Picture d.dk X Y where
  eval k := (v.ev k.val).toLinearMap
  joint := v.compactEval.joint
  separates := v.compactEval.separate
  κ g k := d.integration.κ (k.val*g)
  levi g k := d.levi (d.integration.q (k.val*g))
  j g k := Real.sqrt (d.integration.δ (d.integration.q (k.val*g)))
  translate g x k := by
    let b := k.val*g
    have e := v.cov (d.integration.q b) (d.integration.κ b).val x
    rw [d.integration.factor,d.section_weight h v] at e
    exact (v.right g k.val x).trans e
  jac g f hf := by
    simp only [Complex.normSq_ofReal,Real.mul_self_sqrt (d.integration.positive _).le]
    exact d.integration.jac g f hf

include h v in
theorem unitarizable (a : UnitaryLift.Unitarizable X) : UnitaryLift.Unitarizable Y := by
  let _ := d.compact
  exact (d.picture h v).unitarizable a

end Factors

end BMSZ.Theory.CharacterSpace.Parabolic
