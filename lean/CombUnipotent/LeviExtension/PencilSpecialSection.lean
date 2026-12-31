import CombUnipotent.LeviExtension.PencilSpecialAction
import CombUnipotent.LeviExtension.IncidencePathPoint
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.LeviExtension.CenteredChartEval
import CombUnipotent.Analysis.IntegralThetaRegular
import CombUnipotent.Orbit.Eigenflag.CartanPolynomial

/-! # The shifted pencil point lies in the incidence image -/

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

/-- The shifted pencil point lies in the incidence image. -/
theorem pencil_special_section (ht : T ∈ Q.p) (hy : y ∈ hE.adapted.space.p) (hb : Below y xs) :
    ((⟨total hE s g a y, (total_cartan hE s g a hy).1⟩, a) + (-(⟨T, ht.1⟩, (0 : ℂ))) : Q.g × ℂ) ∈
      incidence_image Q T xs (finrank ℂ E) := by
  let w : Q.g × ℂ :=
    (⟨total hE s g a y, (total_cartan hE s g a hy).1⟩, a) +
      (-(⟨T, ht.1⟩, (0 : ℂ)))
  have hw1 : T + w.1.val = total hE s g a y := by
    dsimp [w]
    simp <;> abel
  have hw2 : w.2 = a := by
    dsimp [w]
    simp
  change ∃ P, incidence Q xs (finrank ℂ E) (T + w.1.val) w.2 P
  rw [hw1, hw2]
  exact ⟨_, pencil_special_action hE s (a := a) (g := g) hy hb⟩

end BMSZ.Theory.LeviExtension.Effective
