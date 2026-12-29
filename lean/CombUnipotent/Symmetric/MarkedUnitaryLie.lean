import CombUnipotent.Symmetric.MarkedStableIntersection
import CombUnipotent.Symmetric.MarkedFormAdjoint
import CombUnipotent.CountingProof.StandardGroups
import Mathlib.Algebra.Lie.OfAssociative

/-! # The real Lie algebra of the unitary group in any signature -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Complexification

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (X : UnitaryData V)

def unitaryConjugation : Conjugation (End ℂ V) where
  op := -adjoint X
  sq := by
    intro a
    change -(adjoint X (-(adjoint X a))) = a
    rw [map_neg, neg_neg]
    exact adj_square X a
  bracket := by
    intro a b
    change -(adjoint X ⁅a, b⁆) = ⁅-adj X a, -adj X b⁆
    rw [Ring.lie_def, Ring.lie_def, map_sub, neg_sub, neg_mul_neg, neg_mul_neg]
    exact congrArg₂ (· - ·) (adj_mul X b a) (adj_mul X a b)

def unitaryLie : LieSubalgebra ℝ (End ℂ V) := (unitaryConjugation X).fixed

theorem unitary_isForm : IsForm (unitaryLie X) := (unitaryConjugation X).isForm

theorem mem_unitaryLie (a : End ℂ V) :
    a ∈ unitaryLie X ↔ ∀ x y, X.form.B (a x) y + X.form.B x (a y) = 0 := by
  change -adj X a = a ↔ _
  rw [neg_eq_iff_eq_neg]
  constructor
  · intro he x y
    rw [← adj_apply X a, he, LinearMap.neg_apply]
    change X.form.left y (a x) + X.form.left y (-(a x)) = 0
    rw [map_neg, add_neg_cancel]
  · intro h
    apply adj_ext X
    intro x y
    rw [adj_apply, LinearMap.neg_apply]
    change X.form.B x (a y) = X.form.left y (-(a x))
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_right (h x y)

theorem unitary_conj_mem (g : X.group) {a : End ℂ V} (ha : a ∈ unitaryLie X) :
    g.val.conj a ∈ unitaryLie X := by
  rw [mem_unitaryLie] at ha ⊢
  intro x y
  obtain ⟨u, rfl⟩ := g.val.surjective x
  obtain ⟨v, rfl⟩ := g.val.surjective y
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply, g.val.symm_apply_apply,
    g.val.symm_apply_apply, g.property, g.property]
  exact ha u v

end BMSZ.Counting.Symmetric.Marked.Cartan
