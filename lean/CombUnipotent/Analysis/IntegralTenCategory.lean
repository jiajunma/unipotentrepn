import CombUnipotent.Analysis.IntegralTenIntegrate
import CombUnipotent.Analysis.PositivePeterNative
import CombUnipotent.Analysis.IntegralFockBaire

/-! # The Casselman–Wallach and associated-cycle inputs at each stage -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly
variable {S A : Stage} {x : ℕ}
variable {X : Smooth A}

/-- Fixed data of the bounded category. The indices for the infinitesimal
generators, the compact group and the orbit points are the same for all
representations in this category. -/
structure Category (S : Stage) where
  J : Type
  [fintype : Fintype J]
  P : Paths S.V S.G J
  orbit : DualPart
  ranks : OrbitRanks S.V orbit
  primitive : Primitive S.cycles S.dirs S.native.K.subtype S.center.incl (S.center.character S.rows)
    S.ideal P ranks

attribute [instance] Category.fintype

namespace Category
variable (C : Category S)

abbrev i (_C : Category S) := S.native.K.subtype

theorem cont : Continuous C.i := continuous_subtypeVal

theorem separates (_C : Category S) :
    (OpenCell.Kernels.algebra (K := S.native.K)).SeparatesPoints := S.native.separates

end Category

namespace Theta
variable (T : Theta S X x)

/-- The full lift is a complete quotient before any cycle comparison. -/
theorem complete : @CompleteSpace T.space (IsTopologicalAddGroup.rightUniformSpace _) :=
  QuotientAddGroup.completeSpace_right _ (differences T.Ω T.input).toAddSubgroup

/-- A good filtration exhausts the compact finite vectors in countably
many finite-dimensional steps. Completeness gives finite multiplicities. -/
theorem filtered_finite {J : Type} [Fintype J] {P : Paths S.V S.G J}
    {F : Layers S.V T.space} (h : Layers.Good P S.native.K.subtype T.output F) :
    IrreducibleMultiplicity S.native.K.subtype T.output := by
  have : T2Space (CompletedTensor X.E (Model T.l) ⧸
      Target.rel T.input (Symplectic.source T.Ω)) := T.separated
  exact h.multiplicity T.complete

/-- Information about the full lift from the CW category and the
fundamental theorem of Howe. No irreducibility of the output is required. -/
structure Theory where
  central : T.Central
  cat : Category S
  filtration : Layers S.V T.space
  good : Layers.Good cat.P cat.i T.output filtration
  howe : Nontrivial X.E → Positive.Irreducible (fun g ↦ (T.input g).toLinearMap) →
    Genuine A.native.defining T.input → JointHowe T.Ω T.input

theorem Theory.finite {T : Theta S X x} (D : T.Theory) :
    IrreducibleMultiplicity D.cat.i T.output :=
  T.filtered_finite D.good

/-- Cycle identification for one and the same Haar integral. -/
structure Matching (b : Witness X) (Λ : T.Integral b) where
  m : Three
  full : S.cycles.has T.output m.full
  integral : S.cycles.has (T.quotient b Λ) m.integral
  equal : m.agree S.cycle
  visible : S.cycle ≠ 0

end Theta

end InductionStep

end BMSZ.Analysis.SectionTen
