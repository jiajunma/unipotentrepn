import CombUnipotent.LeviExtension.IncidencePathPoint
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.LeviExtension.CenteredChartEval
import CombUnipotent.Analysis.IntegralThetaRegular
import CombUnipotent.Orbit.Eigenflag.CartanPolynomial

/-! # A fixed centred point makes the subtracted evaluations cancel -/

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

/-- A fixed centred point makes the subtracted evaluations cancel. -/
theorem pencil_special_fixed (ht : T ∈ Q.p) (hy : y ∈ hE.adapted.space.p) (f : MvPolynomial ι ℂ) :
    MvPolynomial.aeval (b (⟨total hE s g a y, (total_cartan hE s g a hy).1⟩, a))
      (centeredChartShift b (-(⟨T, ht.1⟩, (0 : ℂ))) (f - cartan_polynomial b f)) = 0 := by
  let z : Q.g × ℂ := (⟨total hE s g a y, (total_cartan hE s g a hy).1⟩, a)
  let u : Q.g × ℂ := -(⟨T, ht.1⟩, (0 : ℂ))
  let w : Q.g × ℂ := z + u
  have hwval : w.1.val = total hE s g a y - T := by
    change total hE s g a y + (-T) = total hE s g a y - T
    rw [sub_eq_add_neg]
  have hmem : w.1.val ∈ Q.p := by
    rw [hwval]
    exact Q.p.sub_mem (total_cartan hE s g a hy) ht
  have hbase : cartan_base Q w = w := (cartan_fixed_iff Q w).mpr hmem
  have hshift :
      MvPolynomial.aeval (b z)
          (centeredChartShift b u (f - cartan_polynomial b f)) =
        MvPolynomial.aeval (b w) (f - cartan_polynomial b f) := by
    have h := congrArg (fun φ => φ (f - cartan_polynomial b f))
      (centered_chart_eval b u z)
    simpa only [AlgHom.comp_apply] using h
  have hcart : MvPolynomial.aeval (b w) (cartan_polynomial b f) =
      MvPolynomial.aeval (b w) f := by
    rw [cartan_polynomial_eval b w f, hbase]
  change MvPolynomial.aeval (b z)
      (centeredChartShift b u (f - cartan_polynomial b f)) = 0
  rw [hshift, map_sub, hcart, sub_self]

end BMSZ.Theory.LeviExtension.Effective
