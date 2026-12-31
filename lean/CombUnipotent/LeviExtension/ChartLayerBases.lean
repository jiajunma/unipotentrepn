import CombUnipotent.LeviExtension.ChartParameterFormula
import CombUnipotent.LeviExtension.FibreLayerFamily
import CombUnipotent.Orbit.Eigenflag.OrbitAxes
import CombUnipotent.LeviExtension.ChartLayerLattice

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

open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized

/-- The completed global special layers have bases of the indicated ranks.
The algebra structures come from the centered polynomial coordinates and
from the orbit section, respectively. -/
def completedLayerBases (M : Type) [AddCommGroup M] [Module (MvPolynomial ι ℂ) M]
    (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ)) (T : End ℂ V) (ht : T ∈ Q.p) (xs : DualPart)
    (k : ℕ) (I : Ideal (MvPolynomial ι ℂ)) (n r : ℕ)
    (g : MvPowerSeries (Option (Fin r)) ℂ →ₐ[ℂ] image_completion T xs k b)
    (d : ℕ → ℕ) : Prop :=
  let B := image_completion T xs k b
  let δ := (image_class T xs k b).comp (centeredChartShift b (⟨T, ht.1⟩, 0))
  let η := g.toRingHom.comp (orbit_section (Fin r)).toRingHom
  letI : Algebra (MvPolynomial ι ℂ) B := δ.toRingHom.toAlgebra
  letI : Module (MvPolynomial ι ℂ) B := Algebra.toModule
  letI : Algebra (MvPowerSeries (Fin r) ℂ) B := η.toAlgebra
  ∀ i < n, Nonempty (Basis (Fin (d i)) (MvPowerSeries (Fin r) ℂ)
    (B ⊗[MvPolynomial ι ℂ] (Layer (QuotSMulTop
      (matrixChartPolynomial b (matrixChartEntry Q.g none)) M) I i)))

end BMSZ.Theory.LeviExtension.Effective
