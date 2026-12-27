import CombUnipotent.Analysis.IntegralTenInfinitesimal
import CombUnipotent.Analysis.IntegralTenGenuine
import CombUnipotent.Analysis.PositiveSingle
import CombUnipotent.Analysis.PositiveGeometry

/-! # The classical groups and smooth representations in the induction -/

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

/-- Real group, its matrix quotient and its compact covering kernel. -/
structure ClassicalGroup where
  sig : Signature
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [tg : IsTopologicalGroup G]
  [sep : T2Space G]
  [count : SecondCountableTopology G]
  [meas : MeasurableSpace G]
  [borel : BorelSpace G]
  dg : Measure G
  [haar : dg.IsHaarMeasure]
  H : Type
  [hgroup : Group H]
  [htop : TopologicalSpace H]
  [htg : IsTopologicalGroup H]
  [hsep : T2Space H]
  [hmeas : MeasurableSpace H]
  [hborel : BorelSpace H]
  V : Type
  [vadd : AddCommGroup V]
  [vmod : Module ℂ V]
  [vfin : FiniteDimensional ℂ V]
  space : ClassicalSpace V
  matrix : space.MatrixModel H
  native : Native.Extension G matrix sig

attribute [instance] ClassicalGroup.group ClassicalGroup.top ClassicalGroup.tg
  ClassicalGroup.sep ClassicalGroup.count ClassicalGroup.meas ClassicalGroup.borel
  ClassicalGroup.haar ClassicalGroup.hgroup ClassicalGroup.htop ClassicalGroup.htg
  ClassicalGroup.hsep ClassicalGroup.hmeas ClassicalGroup.hborel ClassicalGroup.vadd
  ClassicalGroup.vmod ClassicalGroup.vfin

/-- A stage of (3.16). The partition is the dual partition, while
the associated-cycle theory is for the target orbit. -/
structure Stage extends ClassicalGroup where
  rows : DualPart
  positive : ∀ x ∈ rows, 0 < x
  sorted : rows.Pairwise (· ≥ ·)
  dimension : (sig.dim : ℝ) = (rows.sum : ℝ) + sig.kind.shift
  cycle : MarkedCycle
  cycles : Associated.{0} G
  R : Type
  [ring : Ring R]
  [alg : Algebra ℂ R]
  Z : Type
  dirs : Directions G R
  add : ∀ r u v, dirs.curve r (u + v) = dirs.curve r u * dirs.curve r v
  neg : ∀ r u, dirs.curve r (-u) = (dirs.curve r u)⁻¹
  center : Center sig Z R
  ideal : Set R

attribute [instance] Stage.ring Stage.alg

/-- The initial estimate is the compact estimate of order zero. -/
def Stage.order (S : Stage) : ℝ :=
  match S.rows with
  | [] => 0
  | _ :: xs => (xs.sum : ℝ) + S.sig.kind.dual.shift - S.sig.kind.nu S.sig.dim

structure Smooth (S : Stage) where
  E : Type
  [add : AddCommGroup E]
  [mod : Module ℂ E]
  [top : TopologicalSpace E]
  [group : IsTopologicalAddGroup E]
  [poly : PolynormableSpace ℂ E]
  [count : FirstCountableTopology E]
  [sep : T2Space E]
  π : S.G →* (E →L[ℂ] E)
  strong : ∀ x, Continuous fun g ↦ π g x
  d : S.R →ₐ[ℂ] Module.End ℂ E
  compat : Compatible S.dirs π d

attribute [instance] Smooth.add Smooth.mod Smooth.top Smooth.group Smooth.poly
  Smooth.count Smooth.sep

variable {S : Stage}

/-- The two-sided data passed to the next coefficient integral. -/
structure Witness (X : Smooth S) where
  U : Type
  [add : AddCommGroup U]
  [mod : Module ℂ U]
  [top : TopologicalSpace U]
  [group : IsTopologicalAddGroup U]
  pair : Pairing X.E U
  dual : S.G → U →L[ℂ] U
  paired : QuotientDual.Paired (fun g ↦ X.π g) dual pair
  conjugation : X.E →L⋆[ℂ] U
  dense : DenseRange conjugation
  form : UnitaryForm (fun g ↦ X.π g) (realize pair conjugation)
  bound : Bounded S.native.geometry S.sig.kind.mult S.order S.native.profile X.π pair

attribute [instance] Witness.add Witness.mod Witness.top Witness.group

/-- Simultaneous conclusions of Lemma 10.7 and Theorems 10.9 and 5.1. -/
structure Result (X : Smooth S) : Prop where
  nonzero : Nontrivial X.E
  simple : Positive.Irreducible (fun g ↦ (X.π g).toLinearMap)
  unitary : Nonempty (Witness X)
  genuine : Genuine S.native.defining X.π
  cycle : S.cycles.has X.π S.cycle
  visible : S.cycle ≠ 0
  central : Infinitesimal X.d S.center.incl (S.center.character S.rows)
  annihilator_eq : annihilator X.d = S.ideal
  /-- The next comparison of smooth matrix coefficients takes place on
  a complete space. The line and each full lift supply this property. -/
  complete : @CompleteSpace X.E (IsTopologicalAddGroup.rightUniformSpace _)

end InductionStep

end BMSZ.Analysis.SectionTen
