import CombUnipotent.Analysis.IntegralCycleFamilyLowerHowe

/-! # Openness of the residual projection and visibility on the weak domain -/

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

namespace Lower

open StarExact
attribute [local instance] full_smul

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : ClassicalGroup.Family A U R s xs q} {I : Type} [Fintype I]
  (Z : F.Residue I)

/-- Openness in the residual sequence follows from the given surjection.
Each lower space is the actual closed oscillator quotient. -/
theorem open_projection {L : R.Sections}
    (p : L.X →L[ℂ] (∀ r, Z.space r))
    (hp : Function.Surjective p) : IsOpenMap p := by
  let : ∀ r, UniformSpace (Z.space r) := fun _ ↦ IsTopologicalAddGroup.rightUniformSpace _
  have : ∀ r, IsUniformAddGroup (Z.space r) := fun _ ↦ isUniformAddGroup_of_addCommGroup
  have : ∀ r, CompleteSpace (Z.space r) := fun r ↦
    QuotientAddGroup.completeSpace_right _ (relations (Symplectic.source (Z.d r).ambient)).toAddSubgroup
  have : ∀ r, T2Space (Z.space r) := by
    intro r
    have := relations_closed (Symplectic.source (Z.d r).ambient)
    exact inferInstanceAs (T2Space (Model (Z.n r) ⧸ relations (Symplectic.source (Z.d r).ambient)))
  have : BaireSpace (∀ r, Z.space r) := OpenCell.frechet_baire _
  exact OpenCell.open_of_surjective p hp

/-- Rank reading where the weak cycle is defined. -/
def Measured (a : U.CoverData) (xs : DualPart) (W : WeakAC.{0} U.G) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : U.G → X →L[ℂ] X} {w : SYD.Cycle}, W.has t w →
    ∀ L, Layers.Good (U.native.paths a.finite) U.native.K.subtype t L →
      (orbitRanks U.space xs).reads L.Gr w

theorem Measured.visible {a : U.CoverData} {W : WeakAC.{0} U.G} (h : Measured a xs W) :
    W.Visible (U.native.paths a.finite) U.native.K.subtype xs :=
  fun hw L g ↦ (orbitRanks U.space xs).visible L.Gr (h hw L g)

end Lower

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
