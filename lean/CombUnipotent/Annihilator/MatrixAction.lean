import CombUnipotent.Annihilator.VermaEnd

/-! # Matrices acting on the finite direct sum of a differentiated module -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall BMSZ.Theory BMSZ.Theory.Annihilator TypeAPacket Module
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {M N : Fibre R} {χ : Character R}

namespace Arrays

variable (M : Fibre R) {n : Type} [Fintype n] [DecidableEq n]

def apply (A : Matrix n n R) : Module.End ℂ (n → M.V) where
  toFun x i := ∑ j, M.d (A i j) (x j)
  map_add' x y := by ext i; simp [Finset.sum_add_distrib]
  map_smul' t x := by ext i; simp [Finset.smul_sum]

omit [DecidableEq n] in
theorem entry (A : Matrix n n R) (x : n → M.V) (i : n) :
    apply M A x i = ∑ j, M.d (A i j) (x j) := rfl

/-- All matrices act on the same space as the image of the coproduct. -/
def action : Matrix n n R →ₐ[ℂ] Module.End ℂ (n → M.V) where
  toFun := apply M
  map_zero' := by apply LinearMap.ext; intro x; funext i; simp [entry]
  map_add' A B := by apply LinearMap.ext; intro x; funext i; simp [entry,Finset.sum_add_distrib]
  map_one' := by
    apply LinearMap.ext; intro x; funext i
    rw [entry,Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [h.symm]
    · simp
  map_mul' A B := by
    apply LinearMap.ext; intro x; funext i
    simp only [mul_apply_eq_comp,entry,Matrix.mul_apply,map_sum,LinearMap.sum_apply,
      map_mul]
    rw [Finset.sum_comm]
  commutes' t := by
    apply LinearMap.ext; intro x; funext i
    rw [entry,Finset.sum_eq_single i]
    · simp [Algebra.algebraMap_eq_smul_one]
    · intro j _ h
      simp [Algebra.algebraMap_eq_smul_one,h.symm]
    · simp

theorem act (A : Matrix n n R) (x : n → M.V) (i : n) :
    action M A x i = ∑ j, M.d (A i j) (x j) := rfl

theorem single (i j : n) (a : R) (x : n → M.V) :
    action M (Matrix.single i j a) x = Pi.single i (M.d a (x j)) := by
  funext k
  rw [act,Finset.sum_eq_single j]
  · by_cases h : k = i
    · subst k
      simp
    simp [h,Ne.symm h]
  · intro y _ h
    simp [h.symm]
  · simp

theorem kernel (A : Matrix n n R) : action M A = 0 ↔ ∀ i j, A i j ∈ M.ann := by
  constructor
  · intro h i j
    apply mem.mpr
    intro x
    have e := act M A (Pi.single j x) i
    rw [h] at e
    simpa [Pi.single_apply,apply_ite] using e.symm
  intro h
  apply LinearMap.ext; intro x; funext i
  rw [act]
  exact Finset.sum_eq_zero fun j _ ↦ mem.mp (h i j) _

variable {M} {Δ : R →ₐ[ℂ] Matrix n n R}

theorem transfer (h : M.ann ≤ N.ann) {A B : Matrix n n R} (e : action M A = action M B) :
    action N A = action N B := by
  rw [← sub_eq_zero,← map_sub,kernel] at e ⊢
  exact fun i j ↦ h (e i j)

abbrev tensor (Δ : R →ₐ[ℂ] Matrix n n R) (M : Fibre R) : Fibre R where
  V := n → M.V
  d := (action M).comp Δ

def realization (Δ : R →ₐ[ℂ] Matrix n n R) (M : Fibre R) :
    Fibre.Tensor Δ M (tensor Δ M) where
  e := LinearEquiv.refl _ _
  action _ _ _ := rfl

theorem on_tensor {Y : Fibre R} (t : Fibre.Tensor Δ M Y) (u : R) (x : Y.V) :
    t.e (Y.d u x) = action M (Δ u) (t.e x) :=
  funext (t.action u x)

end Arrays

end BMSZ.Counting.Continuation.AV
