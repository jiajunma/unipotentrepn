import CombUnipotent.LeviExtension.LayerSupportIdeal
import CombUnipotent.LeviExtension.CenteredChartEval
import CombUnipotent.LeviExtension.CenteredChartInverse
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.CentralLocus
import CombUnipotent.Orbit.Eigenflag.CartanEquations
import CombUnipotent.Orbit.Eigenflag.ConeVertex

/-! # Membership in the support ideal is vanishing on the specified locus -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.Analysis.SectionTen.Moment
open BMSZ.AC LaurentPolynomial
open scoped Classical TensorProduct
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {T : End ℂ V} {xs ys : DualPart} {o : Bool} {k : ℕ}
    {x : MvPolynomial ι ℂ →ₐ[ℂ] ℂ}

theorem layer_support_kernel (f : MvPolynomial ι ℂ) :
    f ∈ layerSupportIdeal b ys ↔ ∀ y : Q.g × ℂ,
      y.1.val ∈ Q.p → Below y.1.val ys → y.2 = 0 → MvPolynomial.aeval (b y) f = 0 := by
  rw [layerSupportIdeal, Ideal.mem_iInf]
  constructor
  · intro h y hyP hyBelow hyZero
    exact h ⟨y, hyP, hyBelow, hyZero⟩
  · intro h z
    exact h z.val z.2.1 z.2.2.1 z.2.2.2

end BMSZ.Theory.LeviExtension.Effective
