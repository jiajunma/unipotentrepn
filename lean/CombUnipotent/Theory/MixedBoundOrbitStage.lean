import CombUnipotent.Theory.GoodOscillatorChartDuflo
import CombUnipotent.Theory.MixedBoundOrbitCompact

/-! # Saturation and a single special orbit on the actual mixed and good rows -/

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

open GoodCoinvariant MixedParameter GoodSiegel.Data
variable {D : LocalData} {M : Models}
  {b : Catalog D M} {r : M.Registered} (m : GoodSiegel.Data b r)
  (k : Key) (t : AtGroup (model b k))

def lieAt :
    Realization (stage (enlarged b) k false).toClassicalGroup (stage (enlarged b) k false).dirs :=
  t.realization

include m in
theorem onGroup_of_orbits (h : OrbitBounds (stage (enlarged b) k false))
    (hb : ContainsDual (lieAt k t) (frame (enlarged b) k false)
      (MixedParameter.point (enlarged b) k false (E := GoodCharacter.expanded (GoodPrimitive.expanded D))))
    (hs : CompactSaturation (lieAt k t) (frame (enlarged b) k false)) :
    MixedParameter.OnGroup (enlarged b) k :=
  onGroup k m (from_compact (lieAt k t) _ _ h hb hs)

variable (i : Parameter) (g : AtGroup (b.realForm i))

def goodLie : Realization (b.stage i).toClassicalGroup (b.stage i).dirs :=
  g.realization

theorem good_of_orbits (h : OrbitBounds (b.stage i))
    (hb : ContainsDual (goodLie i g) (goodFrame b i)
      (b.point i (E := D)))
    (hs : CompactSaturation (goodLie i g) (goodFrame b i)) :
    OrbitFrame.BoundedBK (b.stage i) :=
  catalog b i (from_compact (goodLie i g) _ _ h hb hs)

end BMSZ.Theory.MixedBound
