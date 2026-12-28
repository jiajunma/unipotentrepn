import CombUnipotent.Theory.GoodIntegralFullDirect
import CombUnipotent.Theory.GoodIntegralFullSupport
import CombUnipotent.Analysis.IntegralCycleFamilyWeakDiagrams

/-! # Richardson rank bounds from the direct Siegel decomposition -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.FullBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open ClassicalGroup StarExact StarExact.IntegralTests CompletedTensor Symplectic.Two
open Heisenberg.TensorIdentification
attribute [local instance] StarExact.full_smul
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i : Cases s xs} (Z : Weak.Diagrams A U R s xs q i)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {π : A.G →* (X →L[ℂ] X)} {L : Sections R} {Y : Sections U}

variable {w : MarkedCycle} (a : A.CoverData) (h : Setup s xs q)
  (hu : Layers.Admits A.dk A.native.K.subtype π)
  (hw : onOrbit a (DualPart.momentDescent xs (q.1+q.2)) π w)

include hu hw h in
theorem of_split (hi : SplitImage Z.family L) (hy : Image Z.family π L Y) :
    Controlled (Z.phase i).target (doubledOrbit s xs (q.1+q.2)) Y.τ := by
  have := Moment.separating (X := Y.X)
  obtain ⟨p,hp,he⟩ := assemble Z.family h hi hy
  obtain ⟨_,hv⟩ := direct_sum Z.family a h (tests_of_ambient _ Z.tests)
    (fixed_readings _ Z.readings) hu hw
  exact quotient _ _ hv p hp he

include hu hw h in
theorem of_direct {I : Type} {B : I → Sections R}
    (e : (∀ k, Z.family.space k) ≃L[ℂ] (∀ j, (B j).X))
    (he : ∀ g z, e (piAct Z.family.action g z) = piAct (fun j ↦ ⇑(B j).τ) g (e z))
    (j : I) (hy : Image Z.family π (B j) Y) :
    Controlled (Z.phase i).target (doubledOrbit s xs (q.1+q.2)) Y.τ :=
  of_split Z a h hu hw (coordinate _ e he j) hy

end BMSZ.Theory.GoodIntegral.FullBound
