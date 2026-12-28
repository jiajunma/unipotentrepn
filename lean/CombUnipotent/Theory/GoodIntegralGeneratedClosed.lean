import CombUnipotent.Theory.GoodIntegralGeneratedRelations
import CombUnipotent.Theory.GoodIntegralResidualClosed

/-! # Good filtrations with the closed image as kernel -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Generation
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

open SquareRoot FullBound

open GoodOscillator
open ClassicalGroup StarExact
variable {U : ClassicalGroup} {a : U.CoverData} {ys : DualPart}
  {X Z : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  [IsTopologicalAddGroup Z] [SeparatingDual ℂ Z]
  {t : U.G → X →L[ℂ] X} {Y : Sections U} {r : U.G →* (Z →L[ℂ] Z)}
  {v : SYD.Cycle}

theorem from_closed (hX : (Weak.actual a ys).has t v)
    (hy : GoodOscillator.WeakAction (S := U) Y.τ)
    (C : Y.Dual) (hZ : Controlled a ys r)
    (j : X →L[ℂ] Y.X) (hj : ∀ g x, j (t g x) = Y.τ g (j x))
    (q : Y.X →L[ℂ] Z) (hq : Function.Surjective q)
    (he : ∀ g y, q (Y.τ g y) = r g (q y))
    (hz : ∀ y, q y = 0 ↔ y ∈ closure (Set.range j)) :
    ∃ G, Layers.Good (U.native.paths a.finite) U.native.K.subtype Y.τ G := by
  obtain ⟨π,w,rfl,hw,_⟩ := hX
  have := hw.2.1.group
  have := hw.2.1.dual
  obtain ⟨M,f,_⟩ := hw.2.2
  have hY := Weak.compact_admits (A := U) hy.orbit
  have := hY.dual
  obtain ⟨N,hN,_⟩ := hZ
  refine good (derivative a hy) (relations a hy) ?_
  refine extension f hN (derivative a hy) hw.2.1.strong hw.2.1.average
    hY.strong hY.average j hj q hq he ?_
  intro y hy hf
  let := C.add
  let := C.mod
  let := C.top
  have hc : Continuous fun k ↦ Y.τ (U.native.K.subtype k) y := by
    simpa only [Function.comp_def,map_inv,inv_inv] using
      (C.compact.inverse y).comp continuous_inv
  exact reproduced_mem_range C.compact.paired C.compact.finite hw.2.1.average
    C.compact.weak hj ((hz y).mp hy)
    (reproduced_inverse (finite_reproduced U.dk U.native.K.subtype Y.τ y hc hf))

end BMSZ.Theory.GoodIntegral.Generation
