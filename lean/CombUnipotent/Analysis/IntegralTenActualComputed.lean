import CombUnipotent.Analysis.IntegralTenActualSecond

/-! # All four associated cycles on the same stabilizer covers -/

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

variable {A U R : ClassicalGroup} {xs : DualPart} {s : Kind} {q : Signs}
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : A.G →* (X →L[ℂ] X)} {v : MarkedCycle}
  {μ : ℝ} {J : Pairing X Y}
  (F : ClassicalGroup.Family A U R s xs q) (k : Cases s xs)
  (Z : (F.d k).Integrals (F.γ k) π J μ)

def Classes (v : MarkedCycle) : Prop :=
  let w := MYD.formula s xs q k.val.1 (SectionTen.source v k.val.2)
  let z := secondMap s xs q k.val.1 w
  let ys := doubledOrbit s xs (q.1+q.2)
  let m := intermediate (F.d k) Z
  Realized (F.phase k).middle xs (Symplectic.full (F.d k).first ((F.γ k).twist π)) w ∧
    Realized (F.phase k).middle xs m w ∧
    Realized (F.phase k).target ys (Symplectic.full (F.d k).second m) z ∧
    Realized (F.phase k).target ys ((Symplectic.target (F.d k).second).onQuotient Z.I.left) z

/-- Keep the two actual integral quotients in the computation. The full
stabilizer formula holds for each entry before summing over the family. -/
theorem classes [ContinuousSMul ℂ X] (h : Setup s xs q) (hr : FixedReadings F)
    (ho : F.Outputs π J μ v) : Classes F k Z v := by
  have he := ((ho k).2 Z).2
  have hi := he.first
  have hu := he.second
  rw [hr.middle k] at hi
  rw [hr.target k] at hu
  have hdim := (test_data (q := q) h.part h.star_even (Submodule.zero_mem _) k.prop).1
  exact ⟨realized _ hi.full,realized _ hi.integral,
    second_classes (F.d k) (F.phase k) Z h (F.kind k) (F.signs k)
      hdim F.final hi.integral.2 hu⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
