import CombUnipotent.LeviExtension.ActionExtensionApply
import CombUnipotent.LeviExtension.MiddleFibreRelations
import CombUnipotent.LeviExtension.MiddleEntryOperator
import CombUnipotent.LeviExtension.MiddleEntryValue
import CombUnipotent.LeviExtension.EntryTensorRelations
import CombUnipotent.LeviExtension.ActionExtension

/-! # The two relation spans coincide -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open Analysis.SectionTen.Moment

variable {W Ω : Type} [AddCommGroup W] [Module ℂ W]
    [Field Ω] [Algebra ℂ Ω] (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly W) N] [IsScalarTower ℂ (Poly W) N]

/-- The two relation spans coincide. -/
theorem middle_tensor_relations (y : Ω ⊗[ℂ] End ℂ W) :
    letI : Algebra (Poly W) Ω :=
      (MvPolynomial.aeval (fun b : Coordinate W ↦ read b y)).toRingHom.toAlgebra
    middleFibreRelations N y =
      entryTensorRelations Ω (Poly W) N (MvPolynomial.X : Coordinate W → Poly W) := by
  letI : Algebra (Poly W) Ω :=
    (MvPolynomial.aeval (fun b : Coordinate W ↦ read b y)).toRingHom.toAlgebra
  have hscalar (b : Coordinate W) :
      algebraMap (Poly W) Ω (MvPolynomial.X b) = read b y := by
    change MvPolynomial.aeval (fun c : Coordinate W ↦ read c y)
      (MvPolynomial.X b) = read b y
    rw [MvPolynomial.aeval_X]
  unfold middleFibreRelations entryTensorRelations middleEntryValue
  simp only [hscalar] <;> rfl

end BMSZ.Theory.LeviExtension.Effective
