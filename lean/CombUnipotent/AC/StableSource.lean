import CombUnipotent.AC.MomentClosure
import CombUnipotent.AC.OrbitMatrices
import CombUnipotent.AC.FiniteTwists
import CombUnipotent.AC.TranslateUnion

/-! # The stable source ideal in the full moment comparison -/

namespace BMSZ.AC.IdealTransfer
open BMSZ BMSZ.AC BMSZ.Analysis.SectionTen.Moment
open BMSZ.ClassicalSpace
open BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Counting.Continuation BMSZ.Theory.Annihilator BMSZ.AC.Symbols
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing
set_option maxHeartbeats 800000

/-- The full isometry intersection keeps the prescribed source orbit bound. -/
theorem stable_variety {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (J : TwoSidedIdeal (algebra Q))
    {ys : DualPart} (h : (AV.enveloping (matrixLie Q)).variety J ⊆
      tracePoint Q '' shapeClosure Q ys) :
  (AV.enveloping (matrixLie Q)).variety (⨅ g : Q.isometryGroup, Isometry.translate g J) ⊆
        tracePoint Q '' shapeClosure Q ys := by
  rw [Isometry.variety_iInf (AV.enveloping (matrixLie Q))
    (fun g : Q.isometryGroup => Isometry.translate g J)
    (Isometry.finite_conjugates Q J)]
  apply Set.iUnion_subset
  intro g
  rw [Isometry.variety_translate g J]
  exact (Set.image_mono (f := Isometry.dual g) h).trans
    (ClassicalOrbit.closure_stable (ys := ys) g)

end BMSZ.AC.IdealTransfer
