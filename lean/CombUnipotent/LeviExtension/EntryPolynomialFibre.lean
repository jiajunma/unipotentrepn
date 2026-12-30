import CombUnipotent.LeviExtension.EntryTensorEquivalence
import CombUnipotent.LeviExtension.EntryTensorComparison
import CombUnipotent.LeviExtension.EntryPolynomialTower
import CombUnipotent.LeviExtension.EntryTensorRelations
import CombUnipotent.LeviExtension.PointRelations
import CombUnipotent.LeviExtension.ActionExtensionModule
import CombUnipotent.LeviExtension.EffectivePullback
import CombUnipotent.LeviExtension.ActionExtensionApply

/-! # Polynomial evaluation identifies the fibre relations -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable (Ω : Type) [Field Ω] [Algebra ℂ Ω] {R : Type} [CommRing R] [Algebra ℂ R]
    {B : Subalgebra ℂ R} (M : Type) [AddCommGroup M] [Module ℂ M] [Module B M]
    [IsScalarTower ℂ B M] {ι : Type}

/-- Polynomial evaluation identifies the fibre relations. -/
theorem entry_polynomial_fibre (b : ι → B) (z : ι → Ω) :
    let P := MvPolynomial ι ℂ
    let E := Ω ⊗[ℂ] M
    letI : Module B E := actionExtensionModule Ω B M
    letI : Module P M := Module.compHom M (MvPolynomial.aeval b).toRingHom
    letI : IsScalarTower ℂ P M := pullback_tower (MvPolynomial.aeval b) M
    letI : Algebra P Ω := (MvPolynomial.aeval z).toRingHom.toAlgebra
    letI : IsScalarTower ℂ P Ω := pullback_tower (MvPolynomial.aeval z) Ω
    let D := pointRelations E b z
    let D' := entryTensorRelations Ω P M (MvPolynomial.X : ι → P)
    ∃ e : (E ⧸ D) ≃ₗ[Ω] (Ω ⊗[P] M), ∀ (a : Ω) (m : M), e (D.mkQ (a ⊗ₜ[ℂ] m)) = a ⊗ₜ[P] m := by
  dsimp only
  letI : Module B (Ω ⊗[ℂ] M) := actionExtensionModule Ω B M
  letI : Module (MvPolynomial ι ℂ) M :=
    Module.compHom M (MvPolynomial.aeval b).toRingHom
  letI : IsScalarTower ℂ (MvPolynomial ι ℂ) M :=
    pullback_tower (MvPolynomial.aeval b) M
  letI : Algebra (MvPolynomial ι ℂ) Ω :=
    (MvPolynomial.aeval z).toRingHom.toAlgebra
  letI : IsScalarTower ℂ (MvPolynomial ι ℂ) Ω :=
    pullback_tower (MvPolynomial.aeval z) Ω
  have hD : pointRelations (Ω ⊗[ℂ] M) b z =
      entryTensorRelations Ω (MvPolynomial ι ℂ) M
        (MvPolynomial.X : ι → MvPolynomial ι ℂ) := by
    exact entry_tensor_comparison Ω M b z
  rw [hD]
  have hgen : Algebra.adjoin ℂ
      (Set.range (MvPolynomial.X : ι → MvPolynomial ι ℂ)) = ⊤ :=
    MvPolynomial.adjoin_range_X
  exact entry_tensor_equivalence Ω (MvPolynomial ι ℂ) M
    (MvPolynomial.X : ι → MvPolynomial ι ℂ) hgen

end BMSZ.Theory.LeviExtension.Effective
