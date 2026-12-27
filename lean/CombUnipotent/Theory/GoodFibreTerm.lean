import CombUnipotent.Theory.GoodFibreLine

/-! # A single nonzero contribution to the reduced sum -/

noncomputable section

namespace BMSZ.Theory.GoodFibre
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalSpace ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodOrigin
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

attribute [local instance] GoodOrigin.tower

variable {S : Stage} {Y : Smooth S} (u : InductionStep.Line Y) (hd : S.sig.dim ≤ 1)
  {ys : DualPart} (hc : HasColumns (0 : Module.End ℂ S.V) ys)

include u hd hc

theorem term (i : (Cycle.orbitRanks S.space ys).points) :
    (index S.toClassicalGroup ys).term (SquareRoot.root S.space S.sig.kind)
      (compatible S.toClassicalGroup Y.E) i = generator (unsigned S) := by
  refine Cycle.Indexed.source_line (index S.toClassicalGroup ys)
    (χ := SquareRoot.root S.space S.sig.kind) i (kind _) ?_ (typed S) ?_ ?_
  · rw [zero hc]
    exact fits hd
  · rw [zero hc]
    exact reading S
  · rw [zero hc]
    exact line u

theorem sum :
    ((index S.toClassicalGroup ys).reduced (shared_normal _)).value
      (compatible S.toClassicalGroup Y.E) = generator (unsigned S) := by
  change ∑ i, (index S.toClassicalGroup ys).term (SquareRoot.root S.space S.sig.kind)
      (compatible S.toClassicalGroup Y.E) i = _
  rw [Finset.sum_eq_single (representative hd hc)]
  · exact term u hd hc _
  · exact fun i _ h ↦ (h (unique hd hc i)).elim
  · simp

end BMSZ.Theory.GoodFibre
