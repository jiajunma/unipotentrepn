import CombUnipotent.Theory.InductionCartanMatch
import CombUnipotent.Continuation.Join

/-! # Counting Lemma 9.4 on the standard coherent families -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Counting.Continuation Module
open scoped TensorProduct

namespace Langlands

/-- The two induction rules on Langlands standard parameters.
The last field is the definition (6.26) on the indicated standard
families. No identity on basal families or on irreducibles occurs here. -/
structure Standards (P : WallProduct) where
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  I : Type
  J : Type
  T : Type
  linear : Basis I ℂ V
  good : Basis J ℂ P.good.V
  small : I → P.bad.V
  target : T → P.whole.V
  matchAt : I → J → Comparison T
  inclusion : ∀ i j, P.inc (small i ⊗ₜ[ℂ] good j) = target (matchAt i j).joinedLabel

attribute [instance] Standards.add Standards.mod

namespace Standards
variable {P : WallProduct} (s : Standards P)

/-- Normalized induction to the pure bad-parity factor. -/
def first : s.V →ₗ[ℂ] P.bad.V := s.linear.constr ℂ s.small

/-- Direct induction uses the parameter read on the original Levi. -/
def direct : (s.V ⊗[ℂ] P.good.V) →ₗ[ℂ] P.whole.V :=
  (s.linear.tensorProduct s.good).constr ℂ fun ij ↦
    s.target (s.matchAt ij.1 ij.2).directLabel

theorem first_std (i : s.I) : s.first (s.linear i) = s.small i :=
  s.linear.constr_basis ℂ s.small i

theorem direct_std (i : s.I) (j : s.J) :
    s.direct (s.linear i ⊗ₜ[ℂ] s.good j) = s.target (s.matchAt i j).directLabel := by
  rw [← Basis.tensorProduct_apply,direct,Basis.constr_basis]

theorem lemma_9_4 :
    s.direct = P.inc.toLinearMap.comp (TensorProduct.map s.first LinearMap.id) := by
  apply (s.linear.tensorProduct s.good).ext
  rintro ⟨i,j⟩
  rw [Basis.tensorProduct_apply,s.direct_std,LinearMap.comp_apply,TensorProduct.map_tmul,
    s.first_std,LinearMap.id_apply,(s.matchAt i j).equal]
  exact (s.inclusion i j).symm

theorem tmul (x : s.V) (y : P.good.V) :
    s.direct (x ⊗ₜ[ℂ] y) = P.inc (s.first x ⊗ₜ[ℂ] y) := by
  rw [s.lemma_9_4,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply]
  rfl

end Standards

end Langlands

end BMSZ.Theory
