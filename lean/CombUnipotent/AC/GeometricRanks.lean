import CombUnipotent.AC.MixedIndexPairs
import CombUnipotent.AC.ExactProjection
import CombUnipotent.AC.TargetSymbols
import CombUnipotent.Homogeneous.LiftRank

/-! # The orbit ranks used by the finite-list argument

Read the actual dual-cover cycle. The counting argument only evaluates this
function on finite-length pairs in the bounded block. The zero extension away
from finite length places no condition on other pairs.
-/

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} {s : Cover G Q} [FiniteDimensional ℂ V]

/-- The class computed from a chosen compatible filtration on the finite-length locus. -/
def pairSymbol (hs : ClassicalCover s) (xs : DualPart) (M : Pair s) :
    Classes (orbitBundles (dualCover s) xs) :=
  if hl : M.action.FiniteLength then
    (Classical.choice (HC.filtration_nonempty hl)).targetCycle hs xs
  else 0

/-- Read a natural number from the complex coordinate on actual bundle classes.
Only its restriction to the image of the natural numbers is used. -/
def rankNumber (z : ℂ) : ℕ := Function.invFun (fun n : ℕ => (n : ℂ)) z

/-- The multiplicity of the actual top orbit in the cycle of the pair. -/
def geometricRank (hs : ClassicalCover s) (xs : DualPart) (M : Pair s)
    (x : (orbitRanks Q xs).points) : ℕ :=
  rankNumber (orbitRank (dualCover s) x (pairSymbol hs xs M))

/-- The canonical quotient as a projection of pairs. -/
def Pair.drop (M : Pair s) (U : M.action.Parts) :
    HC.Projection M.action (M.factor U).action :=
  ⟨U.val.mkQ, HC.projection U.prop, U.val.mkQ_surjective⟩

/-- Retain the full compact action on the kernel of this projection. -/
def Pair.dropKernel (M : Pair s) (U : M.action.Parts) : M.action.Parts :=
  ⟨(M.drop U).p.ker, (M.drop U).respects.ker⟩

end BMSZ.AC.PacketDescent
