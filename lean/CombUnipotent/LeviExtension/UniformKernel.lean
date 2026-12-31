import CombUnipotent.LeviExtension.PuncturedEquationShift
import CombUnipotent.LeviExtension.PuncturedEquationFixed
import CombUnipotent.LeviExtension.LayerSupportPower
import CombUnipotent.Orbit.Eigenflag.TopMiddle
import CombUnipotent.Orbit.PrimitiveType
import CombUnipotent.Orbit.Doubling
import CombUnipotent.LeviExtension.UniformImage
import CombUnipotent.LeviExtension.UniformFixed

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

/-- One nilpotence bound in the Laurent kernel applies before a polynomial lattice is chosen. -/
theorem uniform_kernel
    (ht : T ∈ Q.p)
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hb : output hE.adapted.space xs ≤ Module.annihilator (Poly (middle Q E)) N)
    (hp : Partition o xs)
    (he : Q.ε = if o then 1 else -1)
    (hc : HasColumns T (glInduce o xs [finrank ℂ E])) :
    ∃ n : ℕ, layerSupportIdeal b (glInduce o xs [finrank ℂ E]) ^ n ≤ RingHom.ker (laurentCartanAction hE s N Q.g b hs (fun _ h ↦ h.1)).toRingHom ⊔ Ideal.span {matrixChartPolynomial b (matrixChartEntry Q.g none)} := by
  exact layer_support_power (b := b) (ht := ht)
    (J := RingHom.ker (laurentCartanAction hE s N Q.g b hs (fun _ h ↦ h.1)).toRingHom)
    hp he hc (uniform_image (s := s) (b := b) ht hs hb)
    (uniform_fixed (s := s) (b := b) ht hs hb)

end BMSZ.Theory.LeviExtension.Effective
