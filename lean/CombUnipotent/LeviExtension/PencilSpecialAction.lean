import CombUnipotent.LeviExtension.PencilSpecialPair
import CombUnipotent.LeviExtension.IncidencePathPoint
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.LeviExtension.CenteredChartEval
import CombUnipotent.Analysis.IntegralThetaRegular
import CombUnipotent.Orbit.Eigenflag.CartanPolynomial

/-! # Transport the base incidence to its conjugate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.Analysis.SectionTen.Moment
open scoped Classical
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {xs : DualPart} {Z T : End ℂ V} {a : ℂ} {y : End ℂ (middle Q E)} {g : G}
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))

/-- Transport the base incidence to its conjugate. -/
theorem pencil_special_action (hy : y ∈ hE.adapted.space.p) (hb : Below y xs) :
    incidence Q xs (finrank ℂ E) (total hE s g a y) a (E.map (s.rep g).toLinearMap) := by
  have hinc : incidence Q xs (finrank ℂ E)
      (a • grading hE + middleLift hE y) a E :=
    pencil_special_pair hE (a := a) hy hb
  simpa only [total] using hinc.transport (s.compact g).1

end BMSZ.Theory.LeviExtension.Effective
