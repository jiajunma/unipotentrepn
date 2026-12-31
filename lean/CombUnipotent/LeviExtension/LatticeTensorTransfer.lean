import CombUnipotent.LeviExtension.CartanLayerLength
import CombUnipotent.LeviExtension.LatticeTensorScalar
import CombUnipotent.LeviExtension.LatticeTensorQuotient
import CombUnipotent.LeviExtension.LatticeTensorParameter

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Pointwise
variable {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M]
    [Algebra A B] [Module A M]

/-- Transfer the two summands of the special support relation. -/
theorem lattice_tensor_transfer (t : A) :
    Module.annihilator A M ⊔ Ideal.span {t} ≤
      Ideal.comap (algebraMap A B)
        (Module.annihilator B ((B ⊗[A] M) ⧸ ((algebraMap A B t) • (⊤ : Submodule B (B ⊗[A] M))))) := by
  apply sup_le
  · intro a ha
    change algebraMap A B a ∈ Module.annihilator B _
    exact lattice_tensor_quotient _ (lattice_tensor_scalar (M := M) a ha)
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    change algebraMap A B t ∈ Module.annihilator B _
    exact lattice_tensor_parameter (U := B ⊗[A] M) (algebraMap A B t)

end BMSZ.Theory.LeviExtension.Effective
