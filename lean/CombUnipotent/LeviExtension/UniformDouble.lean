import CombUnipotent.LeviExtension.PuncturedEquationShift
import CombUnipotent.LeviExtension.PuncturedEquationFixed
import CombUnipotent.LeviExtension.LayerSupportPower
import CombUnipotent.Orbit.Eigenflag.TopMiddle
import CombUnipotent.Orbit.PrimitiveType
import CombUnipotent.Orbit.Doubling
import CombUnipotent.LeviExtension.UniformKernel
import CombUnipotent.LeviExtension.UniformColumns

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

/-- The bound on a doubled layer needs no extra assumption on the insertion shape. -/
theorem uniform_double
    (h : Good ξ xs j)
    (hp : Partition (orthogonal ξ) xs)
    (hn : 2 ≤ xs.sum)
    (hk : finrank ℂ ↥E = kappa ξ xs.sum j)
    (hr : RowType Q ξ.dual 0)
    (hc : HasColumns T (doubledOrbit ξ xs j))
    (ht : T ∈ Q.p)
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hb : output hE.adapted.space (momentDescent xs j) ≤ Module.annihilator (Poly (middle Q E)) N) :
    ∃ n : ℕ, layerSupportIdeal b (glInduce (orthogonal ξ.dual) (momentDescent xs j) [finrank ℂ E]) ^ n ≤ RingHom.ker (laurentCartanAction hE s N Q.g b hs (fun _ h ↦ h.1)).toRingHom ⊔ Ideal.span {matrixChartPolynomial b (matrixChartEntry Q.g none)} := by
  exact uniform_kernel (s := s) (b := b) ht hs hb (h.descent hp) hr.sign
    (uniform_columns h hp hn hk hc)

end BMSZ.Theory.LeviExtension.Effective
