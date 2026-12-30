import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Fraction conclusions multiply by adding exponents and multiplying polynomials -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- Fraction conclusions multiply by adding exponents and multiplying polynomials. -/
theorem total_denominator_mul (z w : G → S) (hz : ∃ n : ℕ, ∃ p : MvPolynomial (Option (Dual ℂ X)) ℂ, z * ((fun _ : G ↦ c) : G → S) ^ n = (MvPolynomial.aeval (totalCoefficient u c d) p).val) (hw : ∃ m : ℕ, ∃ q : MvPolynomial (Option (Dual ℂ X)) ℂ, w * ((fun _ : G ↦ c) : G → S) ^ m = (MvPolynomial.aeval (totalCoefficient u c d) q).val) : ∃ n : ℕ, ∃ p : MvPolynomial (Option (Dual ℂ X)) ℂ, (z * w) * ((fun _ : G ↦ c) : G → S) ^ n = (MvPolynomial.aeval (totalCoefficient u c d) p).val := by
  rcases hz with ⟨n, p, hp⟩
  rcases hw with ⟨m, q, hq⟩
  refine ⟨n + m, p * q, ?_⟩
  calc
    (z * w) * (fun _ : G ↦ c) ^ (n + m) =
        (z * (fun _ : G ↦ c) ^ n) * (w * (fun _ : G ↦ c) ^ m) := by
      rw [pow_add, mul_mul_mul_comm]
    _ = (MvPolynomial.aeval (totalCoefficient u c d) p).val *
        (MvPolynomial.aeval (totalCoefficient u c d) q).val := by
      rw [hp, hq]
    _ = (MvPolynomial.aeval (totalCoefficient u c d) (p * q)).val := by
      simp only [map_mul, Subalgebra.coe_mul]

end BMSZ.Theory.LeviExtension.Effective
