import CombUnipotent.LeviExtension.EntryTensorEquivalence

/-! # Evaluation of a scalar pure tensor under the equivalence gives its scalar value -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {R A B C F Ω ι : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Field F] [Field Ω] [Algebra R B] [Algebra R F] [Algebra A B] [Algebra A C]
    [Algebra F Ω]

/-- Evaluation of a scalar pure tensor under the equivalence gives its scalar value. -/
theorem graph_scalar_evaluation (e : F ⊗[R] B ≃ₐ[F] (ι → F)) (i : ι) (t : F) :
    e (t ⊗ₜ[R] (1 : B)) i = t := by
  simpa only [Algebra.TensorProduct.algebraMap_apply, Pi.algebraMap_apply, Algebra.algebraMap_self_apply] using congrFun (e.commutes t) i

end BMSZ.Theory.LeviExtension.Effective
