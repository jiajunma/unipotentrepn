import CombUnipotent.LeviExtension.LaurentSymbolConjugate
import CombUnipotent.LeviExtension.LaurentTotalEvaluate

/-! # Extended Laurent symbol evaluation intertwines T with its A,B-shift formula -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {F M : Type} [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]

/-- Extended Laurent symbol evaluation intertwines T with its A,B-shift formula. -/
theorem laurent_extended_symbol_value
    (e : M ≃ₗ[ℂ] (ℤ →₀ F)) (T : End ℂ M) (A : End ℂ F) (B : End ℂ F)
    (c : Ω)
    (h : ∀ (i : ℤ) (f : F), T (e.symm (Finsupp.single i f)) =
      e.symm (Finsupp.single (i + 1) (A f)) + e.symm (Finsupp.single i (B f)))
    (hc : c ≠ 0) :
    ∀ x : Ω ⊗[ℂ] M,
      ((laurentSectionValue (Ω ⊗[ℂ] F) c).comp
        (laurentSectionExtension Ω e).toLinearMap) (T.baseChange Ω x) =
      c • A.baseChange Ω
        (((laurentSectionValue (Ω ⊗[ℂ] F) c).comp
          (laurentSectionExtension Ω e).toLinearMap) x) +
        B.baseChange Ω
          (((laurentSectionValue (Ω ⊗[ℂ] F) c).comp
            (laurentSectionExtension Ω e).toLinearMap) x) := by
  intro x
  have hconj := laurent_symbol_conjugate (Ω := Ω) e T A B h x
  have heval := laurent_total_evaluate (U := Ω ⊗[ℂ] F) c
    (A.baseChange Ω) (B.baseChange Ω) hc (laurentSectionExtension Ω e x)
  change laurentSectionValue (Ω ⊗[ℂ] F) c
      (laurentSectionExtension Ω e (T.baseChange Ω x)) =
    c • A.baseChange Ω
        (laurentSectionValue (Ω ⊗[ℂ] F) c (laurentSectionExtension Ω e x)) +
      B.baseChange Ω
        (laurentSectionValue (Ω ⊗[ℂ] F) c (laurentSectionExtension Ω e x))
  rw [hconj]
  exact heval

end BMSZ.Theory.LeviExtension.Effective
