import CombUnipotent.LeviExtension.GraphScalarTensor
import CombUnipotent.LeviExtension.GraphScalarEvaluation
import CombUnipotent.LeviExtension.EntryTensorEquivalence

/-! # Scalar restrictions are preserved by the character evaluation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {R A B C F Ω ι : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Field F] [Field Ω] [Algebra R B] [Algebra R F] [Algebra A B] [Algebra A C]
    [Algebra F Ω]

/-- Scalar restrictions are preserved by the character evaluation. -/
theorem graph_scalar_restriction
    (e : F ⊗[R] B ≃ₐ[F] (ι → F)) (i : ι) (ψ : C →+* F)
    (hψ : ∀ a : A, ψ (algebraMap A C a) = e (1 ⊗ₜ[R] algebraMap A B a) i)
    (a : A) (r : R) (h : algebraMap A B a = algebraMap R B r) :
    ψ (algebraMap A C a) = algebraMap R F r := by
  rw [hψ a, h, graph_scalar_tensor (B := B) (F := F) r,
    graph_scalar_evaluation e i (algebraMap R F r)]

end BMSZ.Theory.LeviExtension.Effective
