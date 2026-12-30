import CombUnipotent.LeviExtension.TotalCoordinateParameter
import CombUnipotent.LeviExtension.TotalCoefficient

/-! # Denominator exponents add for a sum of fractions -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S X : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S)

/-- Denominator exponents add for a sum of fractions. -/
theorem total_denominator_add
    (z w : G → S)
    (hz : ∃ n : ℕ, ∃ p : MvPolynomial (Option (Dual ℂ X)) ℂ,
      z * (fun _ : G ↦ c) ^ n =
        (MvPolynomial.aeval (totalCoefficient u c d) p).val)
    (hw : ∃ m : ℕ, ∃ q : MvPolynomial (Option (Dual ℂ X)) ℂ,
      w * (fun _ : G ↦ c) ^ m =
        (MvPolynomial.aeval (totalCoefficient u c d) q).val) :
    ∃ n : ℕ, ∃ p : MvPolynomial (Option (Dual ℂ X)) ℂ,
      (z + w) * (fun _ : G ↦ c) ^ n =
        (MvPolynomial.aeval (totalCoefficient u c d) p).val := by
  rcases hz with ⟨n, p, hzp⟩
  rcases hw with ⟨m, q, hwq⟩
  refine ⟨n + m, p * MvPolynomial.X (none : Option (Dual ℂ X)) ^ m +
    q * MvPolynomial.X (none : Option (Dual ℂ X)) ^ n, ?_⟩
  have hT :
      ((MvPolynomial.aeval (totalCoefficient u c d))
          (MvPolynomial.X (none : Option (Dual ℂ X)) :
            MvPolynomial (Option (Dual ℂ X)) ℂ)).val =
        (fun _ : G ↦ c) :=
    total_coordinate_parameter u c d
  calc
    (z + w) * (fun _ : G ↦ c) ^ (n + m) =
        (z * (fun _ : G ↦ c) ^ n) * (fun _ : G ↦ c) ^ m +
          (w * (fun _ : G ↦ c) ^ m) * (fun _ : G ↦ c) ^ n := by
      rw [pow_add, add_mul]
      ac_rfl
    _ = ((MvPolynomial.aeval (totalCoefficient u c d)) p).val *
          (fun _ : G ↦ c) ^ m +
        ((MvPolynomial.aeval (totalCoefficient u c d)) q).val *
          (fun _ : G ↦ c) ^ n := by
      rw [hzp, hwq]
    _ = ((MvPolynomial.aeval (totalCoefficient u c d))
          (p * MvPolynomial.X (none : Option (Dual ℂ X)) ^ m +
            q * MvPolynomial.X (none : Option (Dual ℂ X)) ^ n)).val := by
      simp only [map_add, map_mul, map_pow, Subalgebra.coe_add,
        Subalgebra.coe_mul, Subalgebra.coe_pow, hT]

end BMSZ.Theory.LeviExtension.Effective
