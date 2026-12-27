import CombUnipotent.Analysis.IntegralTenSimultaneous
import CombUnipotent.Analysis.IntegralTenSchur

/-! # The two principal series in Proposition 7.5 -/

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
open Symplectic.Two ActualMargins
namespace ClassicalGroup

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly

/-- A representation and dual with the compact averaging data needed by (7.5). -/
structure Principal (R : ClassicalGroup) where
  X : Type
  [add : AddCommGroup X]
  [mod : Module ℂ X]
  [unif : UniformSpace X]
  [group : IsUniformAddGroup X]
  [sep : T2Space X]
  [comp : CompleteSpace X]
  [count : FirstCountableTopology X]
  [poly : PolynormableSpace ℂ X]
  Z : Type
  [zadd : AddCommGroup Z]
  [zmod : Module ℂ Z]
  [ztop : TopologicalSpace Z]
  τ : R.G →* (X →L[ℂ] X)
  ρ : R.G → Z →L[ℂ] Z
  Q : Pairing X Z
  compact : CompactSource R.dk R.native.K.subtype τ ρ Q

attribute [instance] Principal.add Principal.mod Principal.unif Principal.group Principal.sep
  Principal.comp Principal.count Principal.poly Principal.zadd Principal.zmod Principal.ztop

variable {R : ClassicalGroup}

theorem dk_compact (R : ClassicalGroup) : CompactSpace R.native.K := R.native.compact

theorem dk_count (R : ClassicalGroup) : SecondCountableTopology R.native.K :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

attribute [local instance] dk_compact dk_count

theorem dk_inv (R : ClassicalGroup) : R.dk.IsInvInvariant := by
  have := compact_right (Measure.haar (G := R.native.K))
  have := inversion (Measure.haar (G := R.native.K))
  unfold dk
  rwa [Measure.inv_eq_self]

theorem dk_right (R : ClassicalGroup) : R.dk.IsMulRightInvariant := by
  unfold dk
  infer_instance

theorem dk_finite (R : ClassicalGroup) : IsFiniteMeasure R.dk := by unfold dk; infer_instance

theorem dk_open (R : ClassicalGroup) : R.dk.IsOpenPosMeasure := by unfold dk; infer_instance

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {v : MarkedCycle}
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
variable [ContinuousSMul ℂ E]

namespace Family

variable (F : Family A U R s xs q)

/-- The two consequences needed from the principal series. -/
structure Induces (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V)
    (v : MarkedCycle) (L : Principal R) (Y : Principal U) : Prop where
  cell : Presents A.dg (coefficients π J) L.Q (L.τ ∘ F.j) (L.τ ∘ F.ι) Y.τ
  cycle : F.W.has Y.τ (InducedWeak s xs q v)

/-- A single choice of the cycle data which also identifies every
first quotient with the integral used to calculate its cycle. -/
def Combined (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) (v : MarkedCycle) :=
  ∃ a b, (∀ k, (F.entry k).Realized π J (a k.val)) ∧
    Doubling A.dg π J s xs q v a b

end Family

end ClassicalGroup

end InductionStep

end BMSZ.Analysis.SectionTen
