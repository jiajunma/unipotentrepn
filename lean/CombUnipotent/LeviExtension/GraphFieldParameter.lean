import CombUnipotent.LeviExtension.GraphScalarExtension
import CombUnipotent.LeviExtension.EntryTensorEquivalence

/-! # The character value is the nonzero base value algebraMap R F r -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {R A B C F Ω ι : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Field F] [Field Ω] [Algebra R B] [Algebra R F] [Algebra A B] [Algebra A C]
    [Algebra F Ω]

/-- The character value is the nonzero base value algebraMap R F r. -/
theorem graph_field_parameter
    (e : F ⊗[R] B ≃ₐ[F] (ι → F)) (i : ι) (ψ : C →+* F)
    (hψ : ∀ a : A, ψ (algebraMap A C a) = e (1 ⊗ₜ[R] algebraMap A B a) i)
    (a : A) (r : R) (h : algebraMap A B a = algebraMap R B r)
    (hr : algebraMap R F r ≠ 0) :
    algebraMap F Ω (ψ (algebraMap A C a)) ≠ 0 := by
  rw [graph_scalar_extension (Ω := Ω) e i ψ hψ a r h]
  exact (map_ne_zero (algebraMap F Ω)).2 hr

end BMSZ.Theory.LeviExtension.Effective
