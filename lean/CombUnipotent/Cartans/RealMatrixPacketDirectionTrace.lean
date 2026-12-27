import CombUnipotent.Cartans.RealMatrixPacketDirectionFull

/-! # The signed fixed-parameter sum from matrix root directions -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

variable {G : Type} [Group G] (T : OrbitTable G) (D : T.Chambers)

open Finset

def signedFixed (w : T.ambient) : ℂ :=
  let _ := Fintype.ofFinite T.Space
  ∑ x : T.Space, if T.shift w x = x then (-1 : ℂ) ^ T.turns D w x else 0

theorem signed_fixed (w : T.ambient) :
    T.standardModule.character w = T.signedFixed D w := by
  let _ := Fintype.ofFinite T.Space
  change LinearMap.trace ℂ T.SumSpace (T.standardModule w) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ T.sumBasis,Matrix.trace]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, T.exact_action, map_smul, smul_apply,
    smul_eq_mul,Basis.repr_self,Finsupp.single_apply,T.turns_scalar]
  by_cases h : T.shift w x = x
  · rw [ite_eq_left h.symm,ite_eq_left h,h,mul_assoc,T.mark_sq,mul_one]
  · rw [ite_eq_right (Ne.symm h),ite_eq_right h,mul_zero]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem standard_iff_fixed (ρ : Representation ℂ G V) :
    T.Standard ρ ↔ ∀ g, ρ.character g = T.signedFixed D (T.incl g) := by
  apply forall_congr'
  intro g
  rw [← T.signed_fixed, T.standardModule_character]

theorem decomposition_iff_fixed [FiniteDimensional ℂ V]
    (σ : Representation ℂ T.ambient V) :
    T.InducedDecomposition σ ↔ ∀ w, σ.character w = T.signedFixed D w := by
  rw [InducedDecomposition, ← CrossAction.char_iff, funext_iff]
  exact forall_congr' fun w ↦ by rw [T.signed_fixed D]

end BMSZ.Counting.Cartans.OrbitTable
