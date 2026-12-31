import CombUnipotent.LeviExtension.CovariantLatticeRegular
import CombUnipotent.Orbit.Eigenflag.CentralLocus

/-! # The reduced central orbit bound in unshifted pencil coordinates -/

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

/-- The reduced central orbit bound in unshifted pencil coordinates -/
def layerSupportIdeal (ys : DualPart) : Ideal (MvPolynomial ι ℂ) :=
  ⨅ y : {y : Q.g × ℂ // y.1.val ∈ Q.p ∧ Below y.1.val ys ∧ y.2 = 0},
    RingHom.ker (MvPolynomial.aeval (b y.val)).toRingHom

end BMSZ.Theory.LeviExtension.Effective
