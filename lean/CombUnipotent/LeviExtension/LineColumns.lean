import CombUnipotent.LeviExtension.LineEvaluation

/-! # Local coefficients of projected compact columns -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}
open Columns CompactLift
namespace LocalEvaluation

variable [Module Scalars X] [IsScalarTower ℂ Scalars X]
  {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
  (E : LocalEvaluation M Y) {A : Submodule Plane Y}

variable {ι : Type} [Fintype ι]

/-- The constant local vectors in a block, in its chosen shifted basis. -/
def column (b : (ι → Plane) →ₗ[Plane] Y) (i : ι) : X :=
  E.e (b (Pi.basisFun Plane ι i))

omit [IsScalarTower ℂ Scalars X] in
theorem block_value (b : (ι → Plane) →ₗ[Plane] Y) (p : ι → Plane) :
    E.e (b p) = ∑ i, coeffMap (atFibre (p i)) • E.column b i := by
  conv_lhs => rw [← (Pi.basisFun Plane ι).sum_repr p]
  simp only [map_sum,map_smul,Pi.basisFun_repr,E.coeff,column]

theorem projected (hk : Stable E.ρ A) (hd : Preserves E.D A)
    (π : Y →ₗ[Plane] (ι → Plane)) (b : (ι → Plane) →ₗ[Plane] Y)
    (hb : ∀ y, b (π y) ∈ translates E.ρ y) (y : Y) (hy : y ∈ A) :
    (∑ i, coeffMap (atFibre (π y i)) • E.column b i) ∈ (E.lattice hk hd).A := by
  rw [← E.block_value]
  exact E.mem_image (projection_stable hk _ hb y hy)

end LocalEvaluation
end BMSZ.Theory.LeviExtension
