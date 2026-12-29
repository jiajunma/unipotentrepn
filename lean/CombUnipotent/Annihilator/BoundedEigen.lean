import CombUnipotent.Annihilator.IterDegree
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Weight lowering on a finite space of operators -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.IterDegree
open Module
open scoped Classical

variable {A V : Type} [AddCommGroup V] [Module ℂ V]

/-- Reverse multiplication corresponds to the order of successive brackets. -/
def successive (f : A → End ℂ V) : List A → End ℂ V
  | [] => 1
  | a::l => successive f l * f a

def bracket (H : End ℂ V) : End ℂ (End ℂ V) :=
  LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H

theorem Leibniz (H x y : End ℂ V) :
    bracket H (x*y) = bracket H x * y + x * bracket H y := by
  change H*(x*y)-(x*y)*H = (H*x-x*H)*y + x*(H*y-y*H)
  rw [sub_mul,mul_sub,mul_assoc,mul_assoc,mul_assoc]
  abel

variable (f : A → End ℂ V) (H : End ℂ V) (μ : A → ℂ)

theorem weight (h : ∀ a, bracket H (f a) = μ a • f a)
    (s : ∀ a, (μ a).re ≤ -1) (l : List A) :
    ∃ z : ℂ, bracket H (successive f l) = z • successive f l ∧ z.re ≤ -(l.length : ℝ) := by
  induction l with
  | nil =>
    refine ⟨0,?_,by simp⟩
    change H*1 - 1*H = (0:ℂ) • (1 : End ℂ V)
    rw [mul_one,one_mul,sub_self,zero_smul]
  | cons a l ih =>
    obtain ⟨z,hz,le⟩ := ih
    refine ⟨z + μ a,?_,?_⟩
    · rw [successive,Leibniz,hz,h,smul_mul_assoc,mul_smul_comm,add_smul]
    rw [Complex.add_re,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [s a]

/-- A real bound on the eigenvalues suffices, even with no semisimplicity
hypothesis. This applies to arbitrary sequences of the generators. -/
theorem bounded [FiniteDimensional ℂ V]
    (h : ∀ a, bracket H (f a) = μ a • f a) (s : ∀ a, (μ a).re ≤ -1) :
    ∃ c : ℕ, ∀ l : List A, c < l.length → successive f l = 0 := by
  obtain ⟨b,hb⟩ := ((bracket H).finite_hasEigenvalue.image Complex.re).bddBelow
  obtain ⟨c,hc⟩ := exists_nat_gt (-b)
  refine ⟨c,fun l hl ↦ ?_⟩
  by_contra e
  obtain ⟨z,hz,he⟩ := weight f H μ h s l
  have hv : (bracket H).HasEigenvalue z :=
    End.hasEigenvalue_of_hasEigenvector (x := successive f l)
      ⟨End.mem_eigenspace_iff.mpr hz,e⟩
  have hle : b ≤ z.re := hb ⟨z,hv,rfl⟩
  have hp : (c : ℝ) < (l.length : ℝ) := by exact_mod_cast hl
  linarith

end BMSZ.Counting.Continuation.AV.IterDegree
