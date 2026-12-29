import CombUnipotent.Analytic.MatrixGrading
import Mathlib.Algebra.Lie.Classical
import Mathlib.Topology.Algebra.Group.Matrix

/-! # The traceless Lie algebra and the scalar coordinate -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

/-- A Lie subalgebra has the norm induced from the ambient space. -/
@[instance_reducible]
def restrictedComplexLie {L : Type*} [ComplexLie L] (S : LieSubalgebra ℂ L) :
    ComplexLie S :=
  letI : NormedAddCommGroup S := inferInstanceAs (NormedAddCommGroup S.toSubmodule)
  letI : NormedSpace ℂ S := inferInstanceAs (NormedSpace ℂ S.toSubmodule)
  { (inferInstance : NormedAddCommGroup S),
    (inferInstance : LieRing S),
    (inferInstance : NormedSpace ℂ S),
    (inferInstance : LieAlgebra ℂ S) with }

attribute [local instance] restrictedComplexLie

/-- The Lie algebra of the determinant-one group, with its inherited bracket. -/
abbrev SpecialLie (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  ↥(LieAlgebra.SpecialLinear.sl ι ℂ)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inclusion as matrices, also used to compare the two adjoint actions. -/
def specialIncl : SpecialLie ι →ₗ[ℂ] Matrix ι ι ℂ :=
  (LieAlgebra.SpecialLinear.sl ι ℂ).incl.toLinearMap

/-- The scalar coefficient in the decomposition of a matrix in positive size. -/
def scalarPart : Matrix ι ι ℂ →ₗ[ℂ] ℂ :=
  (Fintype.card ι : ℂ)⁻¹ • Matrix.traceLinearMap ι ℂ ℂ

/-- Projection away from the scalars, still regarded as a matrix. -/
def traceFree : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  LinearMap.id - scalarPart.smulRight 1

end BMSZ.Counting.Analytic
