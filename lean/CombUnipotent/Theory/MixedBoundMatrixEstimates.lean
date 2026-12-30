import CombUnipotent.Theory.MixedBoundMatrixDimension

/-! # Two matrix inequalities suffice on a genuine smooth module -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open GoodOscillator Analysis.Polar.Lie Analysis.OpenCell.Compact
open ClassicalSpace.PolarOrbit.Infinitesimal
open MvPolynomial

variable {D : LocalData} [LocalAssumptions D] {S : Stage}
  (v : Realization S.toClassicalGroup S.dirs) (u : OrbitFrame S)
  (P : Central.Parameters D S) (Y : Smooth S) (L : Layers S.V Y.E)

/-- Only the lower half of the maximal-ideal orbit-dimension formula. -/
def MaximalDimension : Prop :=
  dimension S u.orbit ≤ 2 * (projectionDimension (variety v P.left) : ℤ)

/-- Compare the two actual support sets, with no reference to a target
dual orbit or to a maximal ideal. -/
def SupportDimension : Prop :=
  ∃ x ∈ Weak.matrices (A := S.toClassicalGroup) L,
    ∀ ys, HasColumns x ys →
      2 * (projectionDimension (variety v (Annihilator.ideal Y.d)) : ℤ) ≤ dimension S ys

omit [LocalAssumptions D] in
theorem lower_matrix : Lower u P ↔ MaximalDimension v u P := by
  constructor
  · exact fun h ↦ h _ (growth_at_dimension v P.left)
  intro h n hn
  have := (growth_by_dimension v P.left n).mp hn
  unfold MaximalDimension at h
  omega

theorem upper_matrix : Upper Y L ↔ SupportDimension v Y L := by
  constructor
  · rintro ⟨x,hx,n,hn,he⟩
    refine ⟨x,hx,fun ys hy ↦ ?_⟩
    have h := he ys hy
    have := (growth_by_dimension v _ n).mp hn
    omega
  rintro ⟨x,hx,h⟩
  exact ⟨x,hx,_,growth_at_dimension v _,h⟩

def Comparison : Prop :=
  ∀ Y : Smooth S, @CompleteSpace Y.E (IsTopologicalAddGroup.rightUniformSpace _) →
    Genuine S.native.defining Y.π → Nontrivial Y.E →
    Analysis.Positive.Irreducible (fun g ↦ (Y.π g).toLinearMap) →
    Infinitesimal Y.d S.center.incl (S.center.character S.rows) →
    ∀ L : Layers S.V Y.E, Layers.Good u.P S.native.K.subtype Y.π L → SupportDimension v Y L

omit [LocalAssumptions D] in
theorem estimates_matrix :
    Estimates u P ↔ MaximalDimension v u P ∧ Comparison v u := by
  refine ⟨fun h ↦ ⟨(lower_matrix v u P).mp h.lower,?_⟩,?_⟩
  · intro X hc hg ht hi hz F hf
    exact (upper_matrix v X F).mp (h.upper X hc hg ht hi hz F hf)
  rintro ⟨hl,hu⟩
  refine ⟨noetherian (PBW v),(lower_matrix v u P).mpr hl,?_⟩
  intro X hc hg ht hi hz F hf
  exact (upper_matrix v X F).mpr (hu X hc hg ht hi hz F hf)

end BMSZ.Theory.MixedBound
