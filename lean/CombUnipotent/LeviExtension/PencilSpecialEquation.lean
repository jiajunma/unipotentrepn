import CombUnipotent.LeviExtension.PencilSpecialSection
import CombUnipotent.LeviExtension.IncidencePathPoint
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.LeviExtension.CenteredChartEval
import CombUnipotent.Analysis.IntegralThetaRegular
import CombUnipotent.Orbit.Eigenflag.CartanPolynomial

/-! # Evaluate the shifted polynomial by centred evaluation at an incidence point -/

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

/-- Evaluate the shifted polynomial by centred evaluation at an incidence point. -/
theorem pencil_special_equation (ht : T ∈ Q.p) (hy : y ∈ hE.adapted.space.p) (hb : Below y xs) {f : MvPolynomial ι ℂ} (hf : f ∈ image_equations T xs (finrank ℂ E) b) :
    MvPolynomial.aeval (b (⟨total hE s g a y, (total_cartan hE s g a hy).1⟩, a)) (centeredChartShift b (-(⟨T, ht.1⟩, (0 : ℂ))) f) = 0 := by
  let k := finrank ℂ E
  let c := total hE s g a y
  let P₀ := E.map (s.rep g).toLinearMap
  let z : Q.g × ℂ := (⟨total hE s g a y, (total_cartan hE s g a hy).1⟩, a)
  let u : Q.g × ℂ := -(⟨T, ht.1⟩, (0 : ℂ))
  have hinc := pencil_special_action hE s (a := a) (g := g) hy hb
  have hcoord₁ : T + (z + u).1.val = c := by
    change T + (c + -T) = c
    abel
  have hcoord₂ : (z + u).2 = a := by
    change a + -(0 : ℂ) = a
    simp
  have hinc' : incidence Q xs k (T + (z + u).1.val) (z + u).2 P₀ := by
    rw [hcoord₁, hcoord₂]
    exact hinc
  have hw : z + u ∈ incidence_image Q T xs k := by
    change ∃ P, incidence Q xs k (T + (z + u).1.val) (z + u).2 P
    exact ⟨P₀, hinc'⟩
  have heval : MvPolynomial.aeval (b (z + u)) f = 0 :=
    mem_image_equations.mp hf (z + u) hw
  have heq :
      MvPolynomial.aeval (b z) (centeredChartShift b u f) =
        MvPolynomial.aeval (b (z + u)) f := by
    have h := congrArg (fun F => F f) (centered_chart_eval b u z)
    simpa using h
  change MvPolynomial.aeval (b z) (centeredChartShift b u f) = 0
  rw [heq, heval]

end BMSZ.Theory.LeviExtension.Effective
