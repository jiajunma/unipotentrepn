import CombUnipotent.LeviExtension.PuncturedEquationShift
import CombUnipotent.LeviExtension.PuncturedEquationFixed
import CombUnipotent.LeviExtension.LayerSupportPower
import CombUnipotent.Orbit.Eigenflag.TopMiddle
import CombUnipotent.Orbit.PrimitiveType
import CombUnipotent.Orbit.Doubling

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.Analysis.SectionTen.Moment
open BMSZ.AC LaurentPolynomial
open scoped Classical TensorProduct
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open scoped Pointwise
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} {hE : Isotropic Q E} {s : Cover G Q}
    {N : Type} [AddCommGroup N] [Module (Poly (middle Q E)) N]
    {ι : Type} [Fintype ι] [DecidableEq ι] {b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ)}
    {T : End ℂ V} {xs : DualPart} {ξ : Kind} {j : ℕ} {o : Bool}

/-- Doubled columns give the paired insertion with the actual plane dimension. -/
theorem uniform_columns
    (h : Good ξ xs j)
    (hp : Partition (orthogonal ξ) xs)
    (hn : 2 ≤ xs.sum)
    (hk : finrank ℂ ↥E = kappa ξ xs.sum j)
    (hc : HasColumns T (doubledOrbit ξ xs j)) :
    HasColumns T (glInduce (orthogonal ξ.dual) (momentDescent xs j) [finrank ℂ E]) := by
  rw [hk]
  exact top_columns (h.descent hp) (h.kappa_pos hp.sorted hn) (h.kappa_ge hp.sorted) hc

end BMSZ.Theory.LeviExtension.Effective
