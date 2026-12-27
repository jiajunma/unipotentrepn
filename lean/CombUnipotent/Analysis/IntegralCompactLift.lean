import CombUnipotent.Analysis.IntegralCompactAssignment
import CombUnipotent.Analysis.IntegralFockAxesResult

/-! # Computing a marked cycle for the completed smooth oscillator quotient -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open _root_.ILS BMSZ.Orbit BMSZ.Orbit.MYD BMSZ.ClassicalSpace.PolarOrbit
open InductionStep Symplectic
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open

variable {S : Stage} {I : Type} [Fintype I] {P : Paths S.V S.G I}
  {Z : Associated.{0} (Poly S.V) S.native.K MarkedCycle}

open Heisenberg QuotientDual Fock.Analytic

attribute [local instance] Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

variable {H X : Type} [Group H] [TopologicalSpace H] [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]
  [FirstCountableTopology X] {l : ℕ}
  (A : Heisenberg.Oscillator (S.G × H) l) (r : H →* (X →L[ℂ] X))

theorem lift_admits : Layers.Admits S.dk S.native.K.subtype (full A r) := by
  have hs (x : Lift A r) : Continuous fun k : S.native.K ↦ full A r (k.val)⁻¹ x :=
    full_strong r A continuous_subtypeVal.inv x
  have : IsClosed (differences A r : Set (CompletedTensor X (Model l))) :=
    StarExact.relations_closed (fun h ↦ CompletedTensor.map (r h) (Symplectic.source A h))
  have : T2Space (Lift A r) :=
    inferInstanceAs (T2Space (CompletedTensor X (Model l) ⧸ differences A r))
  exact ⟨inferInstance,inferInstance,this,hs,accepts_quotient
    (dk := S.dk) (Positive.Target.rel r (Symplectic.source A))
    (σ := full A r) (i := fun k : S.native.K ↦ k.val⁻¹) hs⟩

theorem lifted (h : S.cycles = stageCycles S P Z) (F : Layers S.V (Lift A r))
    (hF : Layers.Good P S.native.K.subtype (full A r) F)
    (hz : Z.valid hF.compact) : S.cycles.has (full A r) (Z.value hF.compact) :=
  (stage_read h _ _).mpr ⟨full_strong r A continuous_id,lift_admits A r,_,hF,hz,rfl⟩

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage
