import CombUnipotent.Orbit.Eigenflag.CartanEquations
import CombUnipotent.Orbit.Eigenflag.CompletedLine

/-! # The Cartan equations lie in the kernel exactly when their images under q vanish -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open BMSZ BMSZ.Orbit ClassicalSpace Levi MvPolynomial AdicCompletion

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} (T : Module.End ℂ V) (xs : DualPart) (k : ℕ)
    {ι : Type} [Fintype ι] (b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (q : MvPolynomial ι ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- The Cartan equations lie in the kernel exactly when their images under q vanish. -/
theorem image_series_restriction (p : image_completion T xs k b →ₐ[ℂ] MvPowerSeries Unit ℂ) (hp : ∀ f : MvPolynomial ι ℂ, p (image_class T xs k b f) = q f) : cartan_equations T xs k b ≤ RingHom.ker p.toRingHom ↔ ∀ i : ι, q (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i)) = 0 := by
  have hspan :
      cartan_equations T xs k b =
        Ideal.span (Set.range fun i : ι ↦
          image_class T xs k b
            (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i))) := rfl
  have hgen (i : ι) :
      image_class T xs k b
          (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i)) ∈
        RingHom.ker p.toRingHom ↔
      q (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i)) = 0 := by
    change p (image_class T xs k b
      (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i))) = 0 ↔ _
    rw [hp]
  rw [hspan]
  constructor
  · intro h i
    apply (hgen i).mp
    apply h
    exact Ideal.subset_span (Set.mem_range_self i)
  · intro h
    rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    exact (hgen i).mpr (h i)

end BMSZ.Theory.LeviExtension.Effective
