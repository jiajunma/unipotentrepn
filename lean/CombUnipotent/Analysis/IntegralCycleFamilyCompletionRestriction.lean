import CombUnipotent.Analysis.IntegralCycleFamilyCompletion

/-! # Weak classes of closed invariant subspaces with prescribed compact finite vectors -/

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

open StarExact

variable {A : ClassicalGroup} (d : A.CoverData) (xs : DualPart)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {t : A.G → X →L[ℂ] X} {r : A.G →* (Y →L[ℂ] Y)}
  {a b : SYD.Cycle}

/-- Every action in the actual weak domain comes equipped with a good
filtration on its compact finite vectors. -/
theorem filtration (h : (actual d xs).has t a) :
    ∃ F, Layers.Good (A.native.paths d.finite) A.native.K.subtype t F := by
  obtain ⟨t,v,rfl,hv,_⟩ := h
  obtain ⟨F,hF,_⟩ := hv.2.2
  exact ⟨F,hF⟩

/-- A closed invariant subspace inherits the analytic domain conditions
from the ambient action. Compact finite vectors identify its marked
class with the source, even if the source has a finer topology. -/
theorem restriction [IsTopologicalAddGroup Y]
    (hx : (actual d xs).has t a) (hy : (actual d xs).has r b)
    {S : Submodule ℂ Y} (hc : IsClosed (S : Set Y))
    (hs : ∀ g y, y ∈ S → r g y ∈ S)
    {p : X →L[ℂ] S} (hp : Function.Injective p)
    (he : ∀ g x, p (t g x) = restricted r S hs g (p x))
    (hfin : ∀ y, FiniteOrbit A.native.K.subtype (restricted r S hs) y → y ∈ Set.range p) :
    (actual d xs).has (restricted r S hs) a := by
  obtain ⟨u,v,rfl,hv,rfl⟩ := hx
  obtain ⟨r',w,hr,hw,_⟩ := hy
  have hr' : r' = r := MonoidHom.ext (congrFun hr)
  subst r'
  have := hw.2.1.poly
  obtain ⟨_,hF,_⟩ := hw.2.2
  obtain ⟨B,_⟩ := hF.differential
  have hS := hw.2.1.subspace S hc hs
  refine ⟨restricted r S hs,v,rfl,⟨?_,computes hv.2 hS (B.subspace hc hs) hp he hfin⟩,rfl⟩
  intro x
  exact (hw.1 x.val).subtype_mk fun g ↦ hs g _ x.prop

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
