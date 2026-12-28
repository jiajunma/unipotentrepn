import CombUnipotent.Theory.GoodIntegralResidualBound
import CombUnipotent.Theory.GoodIntegralFullNatural
import CombUnipotent.Theory.GoodIntegralInducedWeak

/-! # All natural characters on a residual row -/

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Residual
open FullBound
open Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

open Analysis.OpenCell.Induction.Packing Analysis.OpenCell.Kernel
open Analysis.OpenCell Analysis.Positive

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
  rowUniform conjugateUniform rowGroup

variable {A : Stage} {UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {i : Cases s xs} (Z : Weak.Diagrams A.toClassicalGroup UG RG s xs q i)
  {X : Smooth A}

variable {Z} {k : Cases s xs} {u : Z.family.Coordinates k}
    {ψ : u.frame.native.large →* ℂ} {L : Sections RG} {Y : Sections UG}
open Analysis.SectionTen.Moment Orbit Orbit.MYD Analysis.Symplectic Analysis.Heisenberg
attribute [local instance] conjugateGroup

variable (P : Z.family.SiegelFactors)

set_option maxHeartbeats 2300000 in
/-- A good filtration of the small representation suffices.
No support bound on this filtration occurs among the inputs. -/
theorem natural
    (hsetup : Setup s xs q)
    (ht : A.cycle ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (a : A.toClassicalGroup.CoverData)
    (ha : (assignment a (DualPart.momentDescent xs (q.1+q.2))).has X.π A.cycle)
    (r : Result X) (b : Witness X) (htop : Bar.Sobolev b) (hexp : Bar.Exponentials A)
    (hg : RadialGrowth.Uniform (RadialGrowth.weight A.native.coord) X.π)
    (hβ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < A.order)
    (hu : Layers.Admits A.dk A.native.K.subtype X.π)
    (hw : onOrbit a (DualPart.momentDescent xs (q.1+q.2)) X.π A.cycle)
    (d : P.Decomposition) (hn : s = .Cstar)
    {χ : P.chart.frame.native.large →* ℂ} (hχ : P.chart.frame.native.Natural χ)
    (g : SmallSections Z X P.chart χ Y)
    {G : Layers UG.V Y.X}
    (hG : Layers.Good (UG.native.paths (Z.phase i).target.finite) UG.native.K.subtype Y.τ G) :
    Controlled (Z.phase i).target (doubledOrbit s xs (q.1+q.2)) Y.τ := by
  have h := P.all_single (by rw [hn]; decide) (by rw [hn]; decide) (SiegelFactors.first s) hχ
  subst χ
  obtain ⟨hL,hY,hp⟩ := on_chart hsetup ht a ha r b htop hexp hg hβ (P.natural _)
    (g.geometry (P.natural _) (P.normalized _) (fun {_} _ _ _ _ ↦ Unit) ())
  let := hL.add
  let := hL.mod
  let := hL.top
  cases d with
  | direct hs => exact False.elim (hs hn)
  | residual hs W _ f p _ hf hsurj hk he =>
    obtain ⟨_,hfull⟩ := FullBound.direct_sum Z.family a hsetup (tests_of_ambient _ Z.tests)
      (fixed_readings _ Z.readings) hu hw
    exact residual_bound W hsetup hs i ha hfull hf hsurj
      (Lower.open_projection W (L := P.series (SiegelFactors.first s)) p hsurj) hk he
      hY hp hG g.weak_action.orbit

end Residual

end BMSZ.Theory.GoodIntegral
