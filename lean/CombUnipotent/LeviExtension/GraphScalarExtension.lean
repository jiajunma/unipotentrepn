import CombUnipotent.LeviExtension.GraphScalarRestriction
import CombUnipotent.LeviExtension.EntryTensorEquivalence

/-! # Apply the field inclusion to scalar restriction -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {R A B C F Ω ι : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Field F] [Field Ω] [Algebra R B] [Algebra R F] [Algebra A B] [Algebra A C]
    [Algebra F Ω]

/-- Apply the field inclusion to scalar restriction. -/
theorem graph_scalar_extension (e : F ⊗[R] B ≃ₐ[F] (ι → F)) (i : ι) (ψ : C →+* F)
    (hψ : ∀ a : A, ψ (algebraMap A C a) = e (1 ⊗ₜ[R] algebraMap A B a) i)
    (a : A) (r : R) (h : algebraMap A B a = algebraMap R B r) :
    algebraMap F Ω (ψ (algebraMap A C a)) = algebraMap F Ω (algebraMap R F r) := by exact congrArg (algebraMap F Ω) (graph_scalar_restriction e i ψ hψ a r h)

end BMSZ.Theory.LeviExtension.Effective
