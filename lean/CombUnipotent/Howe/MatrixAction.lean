import CombUnipotent.Howe.Products
import CombUnipotent.Howe.CompactPolar
import CombUnipotent.Howe.MatrixInner

/-!
# Quadratic generation for representations of the compact matrix algebra

The input is a real-linear multiplicative action preserving adjoints.
The polar and measure hypotheses are consequences of the classical
space structure. The compact invariants use the entire compact group.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module BMSZ.Howe.Fischer
open scoped InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure MatrixAction (C : ClassicalSpace V) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] where
  op : C.compactMatrices →ₗ[ℝ] End ℂ E
  one : op C.compactIdentity = 1
  mul : ∀ a b, op (matrixProd a b) = op a * op b
  adj : ∀ a x y, ⟪op a x, y⟫_ℂ = ⟪x, op (matrixStar a) y⟫_ℂ

namespace MatrixAction
variable (D : C.MatrixAction E)

def image := Set.range fun k : C.compactGroup ↦ D.op (compactElement k)

theorem dense_polar [TopologicalSpace C.compactMatrices]
    [IsTopologicalAddGroup C.compactMatrices] [ContinuousSMul ℝ C.compactMatrices] :
    Dense (polarLocus D.op D.image) := by
  refine C.compact_injective_dense.mono ?_
  intro a ha
  obtain ⟨k, r, hr, e⟩ := compact_polar_factor a.prop ha
  let b : C.compactMatrices := ⟨r, hr⟩
  have h : a = matrixProd (compactElement k) (matrixProd (matrixStar b) b) :=
    Subtype.ext e
  refine ⟨D.op (compactElement k), Set.mem_range_self k, D.op (matrixProd (matrixStar b) b),
    D.op b, ?_, ?_⟩
  · intro z
    rw [h, D.mul, mul_apply_eq_comp]
  intro u v
  rw [D.mul, mul_apply_eq_comp, ← D.adj]

theorem invariants [FiniteDimensional ℂ E] :
    (∀ n : ℕ, fixed D.image (2*n) = (fixed D.image 2) ^ n) ∧
      ∀ d : ℕ, Odd d → fixed D.image d = ⊥ := by
  have : FiniteDimensional ℝ (End ℂ V) := FiniteDimensional.trans ℝ ℂ (End ℂ V)
  let _ : NormedAddCommGroup C.compactMatrices := C.matrixInner.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ C.compactMatrices := InnerProductSpace.ofCore C.matrixInner.toCore
  have rot : Rotations D.op D.image := by
    rintro _ ⟨k, rfl⟩
    let u : C.compactMatrices ≃ₗᵢ[ℝ] C.compactMatrices :=
      { C.rightCompact k with
        norm_map' := fun a ↦ by
          rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner a]
          exact congrArg Real.sqrt (C.matrixPair_right k a a) }
    refine ⟨u, fun a z ↦ ?_⟩
    change D.op (matrixProd a (compactElement k)) z = _
    rw [D.mul, mul_apply_eq_comp]
  exact ⟨quadratic_exact D.op rot D.dense_polar D.one,
    fun _ h ↦ odd_fixed D.op rot D.dense_polar D.one h⟩

end MatrixAction
end BMSZ.ClassicalSpace
