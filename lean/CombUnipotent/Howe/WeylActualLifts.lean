import CombUnipotent.Howe.WeylActualImages

/-!
# Lifting central operators in both directions

The two index sets may contain repetitions. Ask that they index
the specified full invariant centers. The conclusion concerns the
actual operators on every Schwartz vector, prior to any descent.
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
open Orbit.MYD _root_.ACResult Orbit.Levi
open Counting.Continuation BMSZ.Theory.Annihilator
open BMSZ.Howe BMSZ.Howe.CenterImage
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance] GoodOscillator.separates
open CenterTransfer
variable {B B' : Type} [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B']
  {D : Directions S.G B} {D' : Directions A.G B'}
  (v : Realization S D) (v' : Realization A D')
variable {Z Z' : Type} {C : Center S.sig Z B} {C' : Center A.sig Z' B'}
  (P : SchrödingerPair S A)

theorem lifts_of_images {R : Type} [Ring R] [Algebra ℂ R]
    (w : B →ₐ[ℂ] R) (w' : B' →ₐ[ℂ] R)
    (h : Set.range C.incl = (realInvariants v : Set B))
    (h' : Set.range C'.incl = (realInvariants v' : Set B'))
    (e : (realInvariants v).map w = (realInvariants v').map w') :
    Lifts C C' w w' := by
  intro z
  have hx : w (C.incl z) ∈ (realInvariants v').map w' := by
    rw [← e]
    exact ⟨_,(show C.incl z ∈ (realInvariants v : Set B) from h ▸ Set.mem_range_self z),rfl⟩
  obtain ⟨y,hy,he⟩ := hx
  obtain ⟨z',rfl⟩ := show y ∈ Set.range C'.incl from h'.symm ▸ hy
  exact ⟨z',he.symm⟩

theorem actual_lifts
    (h : Set.range C.incl = (realInvariants v : Set B))
    (h' : Set.range C'.incl = (realInvariants v' : Set B')) :
    Lifts C C' (v.action (weak_left P)) (v'.action (weak_right P)) ∧
    Lifts C' C (v'.action (weak_right P)) (v.action (weak_left P)) :=
  ⟨lifts_of_images v v' _ _ h h' (real_images v v' P),
    lifts_of_images v' v _ _ h' h (real_images v v' P).symm⟩

end BMSZ.Theory.Paper.Howe
