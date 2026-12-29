import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Cartan coordinates for a real matrix Lie algebra -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open LinearMap Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}

/-- The trace pairing on a real Lie subspace. -/
def realTrace (L : Submodule ℝ (Module.End ℂ V)) : L →ₗ[ℝ] L →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y ↦ (trace ℂ V (X.val * Y.val)).re)
    (fun X Y Z ↦ by simp [add_mul])
    (fun t X Y ↦ by
      simp only [Submodule.coe_smul_of_tower,smul_mul_assoc,LinearMap.map_smul_of_tower,
        Complex.real_smul,Complex.re_ofReal_mul,smul_eq_mul])
    (fun X Y Z ↦ by simp [mul_add])
    (fun t X Y ↦ by
      simp only [Submodule.coe_smul_of_tower,mul_smul_comm,LinearMap.map_smul_of_tower,
        Complex.real_smul,Complex.re_ofReal_mul,smul_eq_mul])

omit [FiniteDimensional ℂ V] in
theorem realTrace_symm (L : Submodule ℝ (Module.End ℂ V)) (X Y : L) :
    realTrace L X Y = realTrace L Y X :=
  congrArg Complex.re (trace_mul_comm ℂ X.val Y.val)

/-- The true entries label compact axes. Orthogonality and normalization
use the real part of the trace of a product in the defining module. -/
structure Frame (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (n : ℕ) where
  lie : Submodule ℝ (Module.End ℂ V)
  bracket : ∀ X Y : lie, X.val * Y.val - Y.val * X.val ∈ lie
  a : Module.Basis (Fin n) ℝ lie
  compact : Fin n → Bool
  gram : ∀ i j, realTrace lie (a i) (a j) =
    if i = j then (if compact i then -1 else 1) else 0

namespace Frame

variable (c : Frame V n)

def bracketReal (X Y : c.lie) : c.lie :=
  ⟨X.val * Y.val - Y.val * X.val, c.bracket X Y⟩

def sign (i : Fin n) : ℝ := if c.compact i then -1 else 1

theorem sign_square (i : Fin n) : c.sign i * c.sign i = 1 := by
  unfold sign
  split <;> simp

def flip : c.lie →ₗ[ℝ] c.lie := c.a.constr ℝ (fun i ↦ c.sign i • c.a i)

def axisDual (i : Fin n) : c.lie := c.flip (c.a i)

theorem flip_axis (i : Fin n) : c.flip (c.a i) = c.sign i • c.a i := by
  simp [flip]

theorem flip_sq (X : c.lie) : c.flip (c.flip X) = X := by
  have h : c.flip.comp c.flip = LinearMap.id := by
    apply c.a.ext
    intro i
    simp only [comp_apply,flip_axis,map_smul,smul_smul,sign_square,one_smul,id_apply]
  exact DFunLike.congr_fun h X

theorem biorthogonal (i j : Fin n) :
    realTrace c.lie (c.axisDual i) (c.a j) = if i = j then 1 else 0 := by
  rw [axisDual,flip_axis,map_smul,LinearMap.smul_apply,smul_eq_mul,c.gram]
  split
  · exact c.sign_square i
  exact mul_zero _

end Frame

end BMSZ.Analysis.OpenCell.Reductive
