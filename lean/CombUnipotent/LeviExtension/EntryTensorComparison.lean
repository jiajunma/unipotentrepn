import CombUnipotent.LeviExtension.EntryPolynomialAction
import CombUnipotent.LeviExtension.EntryPolynomialPoint
import CombUnipotent.LeviExtension.EntryTensorRelations
import CombUnipotent.LeviExtension.PointRelations
import CombUnipotent.LeviExtension.ActionExtensionModule
import CombUnipotent.LeviExtension.EffectivePullback
import CombUnipotent.LeviExtension.ActionExtensionApply

/-! # The two relation spans have identical generators -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω : Type) [Field Ω] [Algebra ℂ Ω] {R : Type} [CommRing R] [Algebra ℂ R]
    {B : Subalgebra ℂ R} (M : Type) [AddCommGroup M] [Module ℂ M] [Module B M]
    [IsScalarTower ℂ B M] {ι : Type}

/-- The two relation spans have identical generators. -/
theorem entry_tensor_comparison (b : ι → B) (z : ι → Ω) :
    letI : Module (MvPolynomial ι ℂ) M :=
      Module.compHom M (MvPolynomial.aeval b).toRingHom
    letI : IsScalarTower ℂ (MvPolynomial ι ℂ) M :=
      pullback_tower (MvPolynomial.aeval b) M
    letI : Algebra (MvPolynomial ι ℂ) Ω :=
      (MvPolynomial.aeval z).toRingHom.toAlgebra
    letI : Module B (Ω ⊗[ℂ] M) := actionExtensionModule Ω B M
    pointRelations (Ω ⊗[ℂ] M) b z =
      entryTensorRelations Ω (MvPolynomial ι ℂ) M MvPolynomial.X := by
  letI : Module (MvPolynomial ι ℂ) M :=
    Module.compHom M (MvPolynomial.aeval b).toRingHom
  letI : IsScalarTower ℂ (MvPolynomial ι ℂ) M :=
    pullback_tower (MvPolynomial.aeval b) M
  letI : Algebra (MvPolynomial ι ℂ) Ω :=
    (MvPolynomial.aeval z).toRingHom.toAlgebra
  letI : Module B (Ω ⊗[ℂ] M) := actionExtensionModule Ω B M
  change pointRelations (Ω ⊗[ℂ] M) b z =
    entryTensorRelations Ω (MvPolynomial ι ℂ) M MvPolynomial.X
  unfold pointRelations entryTensorRelations
  apply congrArg (Submodule.span Ω)
  apply congrArg Set.range
  funext p
  rcases p with ⟨i, w⟩
  have hact :
      actionExtension Ω (MvPolynomial ι ℂ) M (MvPolynomial.X i) w =
        actionExtension Ω B M (b i) w := by
    exact entry_polynomial_action Ω M b i w
  have hpoint :
      algebraMap (MvPolynomial ι ℂ) Ω (MvPolynomial.X i) = z i := by
    exact entry_polynomial_point Ω z i
  rw [hact, hpoint]
  rfl

end BMSZ.Theory.LeviExtension.Effective
