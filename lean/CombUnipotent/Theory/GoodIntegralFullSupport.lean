import CombUnipotent.Analysis.IntegralCycleFamilyParabolicSupport
import CombUnipotent.Analysis.IntegralCycleFamilyWeakActual

/-! # The required matrix rank bound passes to any equivariant quotient -/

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

variable {U : ClassicalGroup} (a : U.CoverData) (ys : DualPart)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]

/-- A filtration on the actual quotient and the estimate on all its
matrix points. No coefficients on the open part are assigned. -/
def Controlled (r : U.G → Y →L[ℂ] Y) : Prop :=
  ∃ N : Layers U.V Y,
    Layers.Good (U.native.paths a.finite) U.native.K.subtype r N ∧
      ∀ T ∈ Weak.matrices (A := U) N, Below T ys

variable [IsTopologicalAddGroup Y] [SeparatingDual ℂ Y]
  {t : U.G → X →L[ℂ] X} {r : U.G → Y →L[ℂ] Y}

theorem quotient {v : SYD.Cycle} (h : (Weak.actual a ys).has t v)
    (p : X →L[ℂ] Y) (hp : Function.Surjective p) (he : ∀ g x, p (t g x) = r g (p x)) :
    Controlled a ys r := by
  obtain ⟨π,w,rfl,hw,_⟩ := h
  have := hw.2.1.group
  have := hw.2.1.dual
  obtain ⟨M,f,_⟩ := hw.2.2
  obtain ⟨N,g,q,hq⟩ := f.image hw.2.1.strong hw.2.1.average p hp he
  exact ⟨N,g,fun T hT ↦ Weak.bounded_source a hw f T
    (Module.support_subset_of_surjective q hq hT)⟩

theorem Controlled.on_good {π : U.G →* (Y →L[ℂ] Y)} (h : Controlled a ys π)
    {N : Layers U.V Y}
    (g : Layers.Good (U.native.paths a.finite) U.native.K.subtype π N) :
    Module.support (Poly U.V) N.Gr ⊆
      PrimeSpectrum.zeroLocus (output U.space ys : Set (Poly U.V)) := by
  obtain ⟨M,f,b⟩ := h
  exact Weak.rank_support (d := a) g (fun T hT ↦ b T (Weak.support_le g f hT))

end BMSZ.Theory.GoodIntegral.FullBound
