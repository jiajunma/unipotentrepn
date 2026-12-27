import CombUnipotent.Analysis.IntegralCycleFamilyParabolicVariety

/-! # The separate support and coefficient inputs in Proposition 9.5 -/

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

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Diagrams A U R s xs q i) (u : Z.family.Coordinates k)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]

/-- The classical support inclusion for normalized parabolic induction,
Schmid--Vilonen on the open components, and Barbasch on the real cycles.
The support statement is made before choosing either filtration. -/
structure ParabolicCycles (π : A.G →* (X →L[ℂ] X)) (ρ : U.G →* (Y →L[ℂ] Y)) where
  source : real_source u
  target : real_target u
  L : Layers A.V X
  M : Layers U.V Y
  left : Layers.Good (A.native.paths (Z.phase k).source.finite) A.native.K.subtype π L
  right : Layers.Good (U.native.paths (Z.phase i).target.finite) U.native.K.subtype ρ M
  included : induction_inclusion u (Z.phase k).source (Z.phase i).target π ρ
  source_sv : ∀ j ∈ (orbitRanks A.space (DualPart.momentDescent xs (q.1+q.2))).points,
    RealClasses.encode source j = multiplicity
      (orbitRanks A.space (DualPart.momentDescent xs (q.1+q.2))) L.Gr j
  target_sv : ∀ j ∈ (orbitRanks U.space (doubledOrbit s xs (q.1+q.2))).points,
    RealClasses.encode target j = multiplicity
      (orbitRanks U.space (doubledOrbit s xs (q.1+q.2))) M.Gr j
  induced : ∃ a, at_support u source a ∧
    target = ∑ z ∈ source.support, source z • a z

variable {π : A.G →* (X →L[ℂ] X)} {ρ : U.G →* (Y →L[ℂ] Y)}

/-- Supply both support bounds from the preceding row and the actual
parabolic, including all boundary components. -/
def ParabolicCycles.realCycles (h : Setup s xs q) {v : MarkedCycle}
    (ha : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π v)
    (w : ParabolicCycles Z u π ρ) : RealCycles Z u π ρ :=
  RealCycles.of_comparison Z u w.source w.target
    ⟨w.L,w.left,rank_support (d := (Z.phase k).source) w.left
      (bounded_source _ ha w.left),w.source_sv⟩
    ⟨w.M,w.right,induced_support u h (Z.phase k).source (Z.phase i).target
      ha w.left w.right (support_of_induction u ha w.left w.right w.included),w.target_sv⟩ w.induced

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
