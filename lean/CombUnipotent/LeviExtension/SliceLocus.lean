import CombUnipotent.LeviExtension.LayerSupportIdeal
import CombUnipotent.Orbit.Eigenflag.RegularChart
import CombUnipotent.Orbit.Eigenflag.BoundedRankVelocity

/-! # The reduced signed central locus in coordinates centered at an orbit point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag BMSZ.Analysis.SectionTen.Moment
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Translate the reduced special support by the chosen signed orbit point. -/
def signedLocus (C : ClassicalSpace V) (T : End ℂ V) (ys : DualPart) : Set (C.g × ℂ) :=
  { y | T + y.1.val ∈ C.p ∧ Below (T + y.1.val) ys ∧ y.2 = 0 }

end BMSZ.Theory.LeviExtension.Effective
