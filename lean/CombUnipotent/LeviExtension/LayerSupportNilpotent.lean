import CombUnipotent.LeviExtension.LayerSupportPower
import CombUnipotent.LeviExtension.LatticeTensorFormula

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
    (ht : T ∈ Q.p)
    {B M : Type} [CommRing B] [Algebra (MvPolynomial ι ℂ) B]
    [AddCommGroup M] [Module (MvPolynomial ι ℂ) M]
open scoped Pointwise

set_option maxHeartbeats 1200000 in

/-- A uniform nilpotence exponent on the actual special fibre after base change. -/
theorem layer_support_nilpotent
    (hp : Partition o xs)
    (he : Q.ε = if o then 1 else -1)
    (hc : HasColumns T (glInduce o xs [k]))
    (hi : ∀ f : MvPolynomial ι ℂ,
      centeredChartShift b (⟨T, ht.1⟩, (0 : ℂ)) f ∈ image_equations T xs k b → f ∈ Module.annihilator (MvPolynomial ι ℂ) M)
    (hf : ∀ i : ι,
      (centeredChartShift b (-(⟨T, ht.1⟩, (0 : ℂ))) (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i))) ∈ Module.annihilator (MvPolynomial ι ℂ) M) :
    ∃ n : ℕ,
      (Ideal.map (algebraMap (MvPolynomial ι ℂ) B)
        (layerSupportIdeal b (glInduce o xs [k]))) ^ n •
        (⊤ : Submodule B ((B ⊗[MvPolynomial ι ℂ] M) ⧸
          ((algebraMap (MvPolynomial ι ℂ) B (matrixChartPolynomial b (matrixChartEntry Q.g none))) •
            (⊤ : Submodule B (B ⊗[MvPolynomial ι ℂ] M))))) = ⊥ := by
  obtain ⟨n, hn⟩ := layer_support_power (b := b) (ht := ht)
    (J := Module.annihilator (MvPolynomial ι ℂ) M) hp he hc hi hf
  exact ⟨n, lattice_tensor_formula (B := B) (M := M) hn⟩

end BMSZ.Theory.LeviExtension.Effective
