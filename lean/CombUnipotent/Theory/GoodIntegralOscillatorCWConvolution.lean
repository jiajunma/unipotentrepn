import CombUnipotent.Theory.GoodIntegralOscillatorCWTrace
import CombUnipotent.Theory.WavefrontColumnTestSpace

/-! # The genuine finite-rank test operators on the ambient group -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open WavefrontRow.Incidence.Germs.Column
variable {φ ψ : R.G → ℂ}

structure Operator (A : Theory.Action R.G) (φ : R.G → ℂ) where
  op : A.V →L[ℂ] A.V
  finite : FiniteDimensional ℂ op.range
  integrable : ∀ x (L : A.V →L[ℂ] ℂ),
    Integrable (fun g ↦ φ g * L (A.act g x)) R.dg
  value : ∀ x (L : A.V →L[ℂ] ℂ), L (op x) = ∫ g, φ g * L (A.act g x) ∂R.dg

namespace Operator

def zero (A : Theory.Action R.G) : Operator A 0 where
  op := 0
  finite := by
    change FiniteDimensional ℂ (LinearMap.range (0 : Module.End ℂ A.V))
    rw [LinearMap.range_zero]
    infer_instance
  integrable _ _ := by simp
  value _ _ := by simp

def add (T : Operator A φ) (U : Operator A ψ) : Operator A (φ + ψ) where
  op := T.op + U.op
  finite := by
    have := T.finite
    have := U.finite
    exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le
      T.op.toLinearMap U.op.toLinearMap)
  integrable x L := by
    simp only [Pi.add_apply,add_mul]
    exact (T.integrable x L).add (U.integrable x L)
  value x L := by
    change L (T.op x + U.op x) = _
    simp only [map_add,T.value,U.value,Pi.add_apply,add_mul]
    rw [integral_add (T.integrable x L) (U.integrable x L)]

def scale (z : ℂ) (T : Operator A φ) : Operator A (z • φ) where
  op := z • T.op
  finite := by
    have := T.finite
    exact Submodule.finiteDimensional_of_le (FiniteTrace.range_smul z T.op.toLinearMap)
  integrable x L := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact (T.integrable x L).const_mul z
  value x L := by
    change L (z • T.op x) = _
    simp only [map_smul,smul_eq_mul,T.value,
      Pi.smul_apply,mul_assoc,integral_const_mul]

theorem intertwines (T : Operator A φ) (U : Operator B φ) (hb : Object R B)
    (f : A.V →L[ℂ] B.V) (e : A.Intertwines B f) (x : A.V) : f (T.op x) = U.op (f x) := by
  have := hb.dual
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  change L.comp f (T.op x) = _
  rw [T.value,U.value]
  unfold Theory.Action.Intertwines at e
  simp only [ContinuousLinearMap.comp_apply,e]

theorem unique (T U : Operator A φ) (ha : Object R A) : T.op = U.op :=
  ContinuousLinearMap.ext (T.intertwines U ha (ContinuousLinearMap.id ℂ _) (fun _ _ ↦ rfl))

end Operator

def tests (R : ClassicalGroup) : Submodule ℂ (R.G → ℂ) where
  carrier := {φ | φ ∈ testFunctions R.G ∧ ∀ A, Object R A → Nonempty (Operator A φ)}
  zero_mem' := ⟨(testFunctions _).zero_mem,fun A _ ↦ ⟨Operator.zero A⟩⟩
  add_mem' := fun hf hg ↦ ⟨(testFunctions _).add_mem hf.1 hg.1,
    fun A ha ↦ ⟨(hf.2 A ha).some.add (hg.2 A ha).some⟩⟩
  smul_mem' := fun z _ hf ↦ ⟨(testFunctions _).smul_mem z hf.1,
    fun A ha ↦ ⟨Operator.scale z (hf.2 A ha).some⟩⟩

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
