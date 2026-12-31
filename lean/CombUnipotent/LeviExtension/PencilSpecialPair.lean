import CombUnipotent.LeviExtension.PencilSpecialProjection
import CombUnipotent.LeviExtension.IncidencePathPoint
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.LeviExtension.CenteredChartEval
import CombUnipotent.Analysis.IntegralThetaRegular
import CombUnipotent.Orbit.Eigenflag.CartanPolynomial

/-! # The pencil candidate satisfies the untransported incidence statement -/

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

/-- The pencil candidate satisfies the untransported incidence statement. -/
theorem pencil_special_pair (hy : y ∈ hE.adapted.space.p) (hb : Below y xs) :
    incidence Q xs (finrank ℂ E) (a • grading hE + middleLift hE y) a E := by
  have hleft : a • grading hE + middleLift hE y ∈ Q.p :=
    Q.p.add_mem (Q.p.smul_mem a (grading_cartan hE)) (middle_cartan hE y hy)
  have ht : a • grading hE + middleLift hE y ∈ Q.g := hleft.1
  have htime : ∀ x ∈ E, (a • grading hE + middleLift hE y) x = a • x :=
    incidence_path_time hE a y
  have hi : ∀ x ∈ E, (a • grading hE + middleLift hE y) x ∈ E :=
    incidence_path_base htime
  have hmid : ∀ x : middle Q E, (a • grading hE + middleLift hE y) x = (y x : V) :=
    incidence_path_lift hE a y
  unfold incidence
  refine ⟨ht, hE.null, rfl, htime, ?_⟩
  exact pencil_special_projection hE ht hi hmid hb

end BMSZ.Theory.LeviExtension.Effective
