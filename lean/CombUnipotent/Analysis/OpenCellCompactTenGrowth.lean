import CombUnipotent.Analysis.OpenCellCompactTenGenuine
import CombUnipotent.Analysis.SharpEmbedding

/-! # Native radial inputs to the open orbit in the doubling family -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two OpenCell Compact Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {v : MarkedCycle}

namespace Family
variable (F : Family A U R s xs q) (k : Cases s xs)
  {X Y : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
  [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y]
  {S' : A.G → Pairing X Y}

include k in
theorem section_embed (x : A.G) : R.native.coord (F.j x) =
    ActualExtension.embed (F.d k).signature.rank (A.native.coord x) := by
  rw [← F.left k]
  exact Sharp.coord_embed (F.d k) x

/-- The spherical estimate is stated on the single ambient group, independently
of the two embedded Cartan ranks and Haar Jacobians. -/
structure AmbientBound (W : View R.dk S') (s : Kind) (j : A.G →* R.G) where
  σ : Coord R.sig.rank → R.native.K → ℂ
  profile : ∀ g, spherical R.dk (W.ρ g) = spherical R.dk (σ (R.native.coord (j g)))
  estimate : ExpBound (growth R.sig.kind.alpha R.sig.kind.beta (R.sig.kind.nu R.sig.dim)
    (exponent R.sig.kind R.sig.dim (Diagonal.Forms.parameter s))) (fun t ↦ spherical R.dk (σ t))
  measurable : Measurable (Function.uncurry W.ρ)
  move : Measurable (fun z : A.G × R.native.K ↦ (W.action z.1).move z.2)

variable {W : View R.dk S'}

def openGrowth (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (a : AmbientBound W s F.j) :
    GrowthInput A.dg R.dk W A.sig U.sig R.sig (kappa s xs.sum (q.1+q.2))
      (Diagonal.Forms.parameter s) where
  ambient := (F.d k).signature
  dimension := (F.split h hv k).target
  J := _
  Ξ := A.native.profile
  Ξ' := R.native.profile
  T := (A.native.haar A.dg).cartan
  coord := A.continuous.measurable
  density := A.sig.restrictedDensity (A.native.haar A.dg).subset (A.native.haar A.dg).pos
  source := A.native.hc
  large := R.native.hc
  sectionAt := a.σ
  embedding g := (a.profile g).trans (congrArg (fun t ↦ spherical R.dk (a.σ t))
    (F.section_embed k g))
  wal := a.estimate
  measurable := a.measurable
  move := a.move

end Family

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
