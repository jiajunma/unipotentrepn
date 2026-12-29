import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.Abel

/-! # Complexifying a Lie subalgebra inside a real form

The ambient complex Lie algebra is fixed. The comparison only needs the
uniqueness and existence of real and imaginary parts in the chosen real form.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan.Complexification

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra ℝ L]
  {R : LieSubalgebra ℝ L}

def mix (x y : R) : L := x.val + Complex.I • y.val

def IsForm (R : LieSubalgebra ℝ L) : Prop :=
  Function.Bijective (fun p : R × R ↦ mix p.1 p.2)

theorem IsForm.parts (h : IsForm R) (z : L) : ∃ x y : R, mix x y = z := by
  obtain ⟨⟨x, y⟩, e⟩ := h.2 z
  exact ⟨x, y, e⟩

theorem IsForm.unique (h : IsForm R) {x y u v : R}
    (e : mix x y = mix u v) : x = u ∧ y = v :=
  Prod.mk.inj (h.1 (a₁ := (x, y)) (a₂ := (u, v)) e)

theorem mix_real (x : R) : mix x 0 = x.val := by
  change x.val + Complex.I • (0 : L) = x.val
  rw [smul_zero, add_zero]

theorem mix_add (x y u v : R) :
    mix x y + mix u v = mix (x + u) (y + v) := by
  change x.val + Complex.I • y.val + (u.val + Complex.I • v.val) =
    x.val + u.val + Complex.I • (y.val + v.val)
  rw [smul_add, add_add_add_comm]

theorem mix_lie (x y u v : R) :
    ⁅mix x y, mix u v⁆ = mix (⁅x, u⁆ - ⁅y, v⁆) (⁅x, v⁆ + ⁅y, u⁆) := by
  change ⁅x.val + Complex.I • y.val, u.val + Complex.I • v.val⁆ =
    ⁅x.val, u.val⁆ - ⁅y.val, v.val⁆ + Complex.I • (⁅x.val, v.val⁆ + ⁅y.val, u.val⁆)
  simp only [add_lie, lie_add, smul_lie, lie_smul, smul_smul, Complex.I_mul_I,
    neg_one_smul, smul_add]
  abel

variable [IsScalarTower ℝ ℂ L]

theorem mix_smul (c : ℂ) (x y : R) :
    c • mix x y = mix (c.re • x - c.im • y) (c.im • x + c.re • y) := by
  have hr (a : ℝ) (v : L) : a • v = (a : ℂ) • v :=
    (IsScalarTower.algebraMap_smul ℂ a v).symm
  change c • (x.val + Complex.I • y.val) = c.re • x.val - c.im • y.val +
    Complex.I • (c.im • x.val + c.re • y.val)
  conv_lhs => rw [← Complex.re_add_im c, add_smul]
  simp only [hr, smul_add, smul_smul, mul_assoc, Complex.I_mul_I, mul_neg,
    mul_one, neg_smul, mul_comm Complex.I]
  abel

/-- The subalgebra A + i A in the ambient complex Lie algebra. -/
def complexify (A : LieSubalgebra ℝ R) : LieSubalgebra ℂ L where
  carrier := {z | ∃ x y : R, x ∈ A ∧ y ∈ A ∧ mix x y = z}
  zero_mem' := ⟨0, 0, A.zero_mem, A.zero_mem, mix_real 0⟩
  add_mem' := by
    rintro _ _ ⟨x, y, hx, hy, rfl⟩ ⟨u, v, hu, hv, rfl⟩
    exact ⟨_, _, A.add_mem hx hu, A.add_mem hy hv, (mix_add x y u v).symm⟩
  smul_mem' := by
    rintro c _ ⟨x, y, hx, hy, rfl⟩
    exact ⟨_, _, A.sub_mem (A.smul_mem _ hx) (A.smul_mem _ hy),
      A.add_mem (A.smul_mem _ hx) (A.smul_mem _ hy), (mix_smul c x y).symm⟩
  lie_mem' := by
    rintro _ _ ⟨x, y, hx, hy, rfl⟩ ⟨u, v, hu, hv, rfl⟩
    exact ⟨_, _, A.sub_mem (A.lie_mem hx hu) (A.lie_mem hy hv),
      A.add_mem (A.lie_mem hx hv) (A.lie_mem hy hu), (mix_lie x y u v).symm⟩

variable (A : LieSubalgebra ℝ R)

theorem mix_mem {x y : R} (hx : x ∈ A) (hy : y ∈ A) : mix x y ∈ complexify A :=
  ⟨x, y, hx, hy, rfl⟩

theorem mem_iff (h : IsForm R) (x y : R) :
    mix x y ∈ complexify A ↔ x ∈ A ∧ y ∈ A := by
  refine ⟨?_, fun p ↦ mix_mem A p.1 p.2⟩
  rintro ⟨u, v, hu, hv, e⟩
  obtain ⟨rfl, rfl⟩ := h.unique e
  exact ⟨hu, hv⟩

theorem real_intersection (h : IsForm R) (x : R) :
    x.val ∈ complexify A ↔ x ∈ A := by
  rw [← mix_real x, mem_iff A h, and_iff_left A.zero_mem]

theorem injective (h : IsForm R) :
    Function.Injective (complexify (R := R)) := by
  intro A B e
  ext x
  rw [← real_intersection A h, ← real_intersection B h, e]

end BMSZ.Counting.Symmetric.Marked.Cartan.Complexification
