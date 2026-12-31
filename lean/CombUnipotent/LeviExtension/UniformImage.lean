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

/-- The shifted image equations lie in the original Laurent kernel. -/
theorem uniform_image
    (ht : T ∈ Q.p)
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hb : output hE.adapted.space xs ≤ Module.annihilator (Poly (middle Q E)) N) :
    ∀ f : MvPolynomial ι ℂ,
      centeredChartShift b (⟨T, ht.1⟩, 0) f ∈ image_equations T xs (finrank ℂ E) b →
        f ∈ RingHom.ker (laurentCartanAction hE s N Q.g b hs (fun _ h ↦ h.1)).toRingHom := by
  intro f hf
  rw [RingHom.mem_ker]
  exact punctured_equation_shift (hE := hE) (s := s) (N := N) (b := b) (hx := hs) ht hb hf

end BMSZ.Theory.LeviExtension.Effective
