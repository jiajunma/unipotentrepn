import CombUnipotent.Analysis.IntegralMarkWitness

/-! # A square-root scalar scales x to the prescribed quadratic value -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    [FiniteDimensional ℂ V] {T : End ℂ V} {a : ℂ}

/-- A square-root scalar scales x to the prescribed quadratic value. -/
theorem pencil_short_scaling (x : V) (hx : T x = 0) (hs : Q.S x = a • x) (hb : Q.B x x ≠ 0) (c : ℂ) :
    ∃ y : V, T y = 0 ∧ Q.S y = a • y ∧ Q.B y y = c := by
  obtain ⟨b, hsq⟩ := IsAlgClosed.exists_pow_nat_eq (c / Q.B x x) (show 0 < 2 by decide)
  refine ⟨b • x, ?_, ?_, ?_⟩
  · calc
      T (b • x) = b • T x := map_smul T b x
      _ = 0 := by rw [hx, smul_zero]
  · calc
      Q.S (b • x) = b • Q.S x := map_smul Q.S b x
      _ = b • (a • x) := by rw [hs]
      _ = a • (b • x) := smul_comm b a x
  · calc
      Q.B (b • x) (b • x) = (b * b) * Q.B x x := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      _ = (c / Q.B x x) * Q.B x x := by rw [← pow_two b, hsq]
      _ = c := div_mul_cancel₀ c hb

end BMSZ.Theory.LeviExtension.Effective
