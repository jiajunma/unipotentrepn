import CombUnipotent.Symmetric.MarkedRealNilpotent
import Mathlib.Tactic.Module

/-!
# Real Lie subalgebras fixed by a conjugation

The two projections use the same formulas as
`ClassicalSpace.centralizerL_split` in `Howe.ComplexSpan`.
Here the ambient algebra may be any complex Lie algebra with a real action.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Complexification Complex
open scoped ComplexConjugate

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

structure Conjugation (L : Type*) [LieRing L] [LieAlgebra ℂ L] where
  op : L →ₗ⋆[ℂ] L
  sq : Function.Involutive op
  bracket : ∀ a b, op ⁅a, b⁆ = ⁅op a, op b⁆

namespace Conjugation

variable (σ : Conjugation L)

def first (a : L) : L := (2 : ℂ)⁻¹ • (a + σ.op a)

def second (a : L) : L := (2 : ℂ)⁻¹ • I • (σ.op a - a)

theorem first_fixed (a : L) : σ.op (σ.first a) = σ.first a := by
  rw [first, map_smulₛₗ, map_inv₀, map_ofNat, map_add, σ.sq, add_comm]

theorem second_fixed (a : L) : σ.op (σ.second a) = σ.second a := by
  rw [second, map_smulₛₗ, map_inv₀, map_ofNat, map_smulₛₗ, conj_I, map_sub,
    σ.sq, neg_smul, ← smul_neg, neg_sub]

theorem decompose (a : L) : σ.first a + I • σ.second a = a := by
  rw [first, second, smul_comm I (2 : ℂ)⁻¹, smul_smul I I, I_mul_I]
  module

variable [LieAlgebra ℝ L] [IsScalarTower ℝ ℂ L]

def fixed : LieSubalgebra ℝ L where
  carrier := {a | σ.op a = a}
  zero_mem' := map_zero _
  add_mem' := by
    intro a b (ha : σ.op a = a) (hb : σ.op b = b)
    exact (map_add σ.op a b).trans (congrArg₂ (· + ·) ha hb)
  smul_mem' := by
    intro c a (ha : σ.op a = a)
    have e : c • a = (c : ℂ) • a := (IsScalarTower.algebraMap_smul ℂ c a).symm
    change σ.op (c • a) = c • a
    rw [e, map_smulₛₗ, conj_ofReal, ha]
  lie_mem' := by
    intro a b (ha : σ.op a = a) (hb : σ.op b = b)
    exact (σ.bracket a b).trans (congrArg₂ (⁅·, ·⁆) ha hb)

theorem mem_fixed (a : L) : a ∈ σ.fixed ↔ σ.op a = a := Iff.rfl

theorem op_mix (x y : σ.fixed) : σ.op (mix x y) = x.val - I • y.val := by
  rw [mix, map_add, map_smulₛₗ, conj_I, neg_smul, (σ.mem_fixed _).mp x.property,
    (σ.mem_fixed _).mp y.property, sub_eq_add_neg]

theorem first_mix (x y : σ.fixed) : σ.first (mix x y) = x.val := by
  rw [first, σ.op_mix, mix]
  module

theorem isForm : IsForm σ.fixed := by
  constructor
  · rintro ⟨x, y⟩ ⟨u, v⟩ (e : mix x y = mix u v)
    have ex : x = u := Subtype.ext (by rw [← σ.first_mix x y, ← σ.first_mix u v, e])
    subst u
    have ey : y.val = v.val :=
      smul_right_injective _ I_ne_zero (add_left_cancel e)
    exact Prod.ext rfl (Subtype.ext ey)
  · intro a
    exact ⟨(⟨_, σ.first_fixed a⟩, ⟨_, σ.second_fixed a⟩), σ.decompose a⟩

end Conjugation
end BMSZ.Counting.Symmetric.Marked.Cartan
