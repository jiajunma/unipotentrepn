import CombUnipotent.Cartans.RealParameterSteps

/-! # Root vectors and the lattice of the adjoint coset in (3.7) -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent.Signed
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

variable {I : Type} {s : Analysis.Kind}

def valid (s : Analysis.Kind) : ((I × I × Bool) ⊕ I) → Prop
  | .inl (i,j,_) => i ≠ j
  | .inr _ => ¬ (s = .D ∨ s = .Dstar)

/-- Both orientations of a root hyperplane may occur. -/
abbrev Root (s : Analysis.Kind) (I : Type) := {a : (I × I × Bool) ⊕ I // valid s a}

def axis (i : I) : I → ℤ := Pi.single i 1

def difference (i j : I) (p : Bool) := if p then axis i + axis j else axis i - axis j

def vector (a : Root s I) : I → ℤ :=
  match a.val with
  | .inl (i,j,p) => difference i j p
  | .inr i => if s = .B then axis i else axis i + axis i

def rootSpan (s : Analysis.Kind) (I : Type) : Submodule ℤ (I → ℤ) :=
  Submodule.span ℤ (Set.range (vector (s := s)))

def root (a : Root s I) : rootSpan s I :=
  ⟨vector a, Submodule.subset_span ⟨a,rfl⟩⟩

theorem difference_mem (s : Analysis.Kind) {i j : I} (h : i ≠ j) (p : Bool) :
    difference i j p ∈ rootSpan s I :=
  (root (s := s) ⟨.inl (i,j,p),h⟩).property

theorem diff_mem (s : Analysis.Kind) (i j : I) : axis i - axis j ∈ rootSpan s I := by
  by_cases h : i = j
  · rw [h, sub_self]
    exact Submodule.zero_mem _
  · exact difference_mem s h false

theorem axis_mem (i : I) : axis i ∈ rootSpan .B I :=
  (root (s := .B) ⟨.inr i,by simp [valid]⟩).property

def wide (s : Analysis.Kind) (I : Type) : Prop :=
  (s = .D ∨ s = .Dstar) → Nontrivial I

theorem twice_mem (h : wide s I) (i : I) : axis i + axis i ∈ rootSpan s I := by
  by_cases he : s = .D ∨ s = .Dstar
  · let := h he
    obtain ⟨j,hj⟩ := exists_ne i
    have hh := (rootSpan s I).add_mem (difference_mem s hj.symm true) (diff_mem s i j)
    change axis i + axis j + (axis i - axis j) ∈ _ at hh
    rwa [sub_eq_add_neg,add_add_add_comm, add_neg_cancel, add_zero] at hh
  · by_cases hb : s = .B
    · subst s
      exact (rootSpan .B I).add_mem (axis_mem i) (axis_mem i)
    · have hh := (root (s := s) ⟨.inr i,he⟩).property
      simpa [root,vector,hb] using hh

theorem empty_span (hd : s = .D ∨ s = .Dstar) [Subsingleton I] :
    rootSpan s I = ⊥ := by
  have he : IsEmpty (Root s I) := by
    constructor
    rintro ⟨⟨i,j,p⟩|i,ha⟩
    · exact ha (Subsingleton.elim _ _)
    · exact ha hd
  simp [rootSpan]

variable [Fintype I]

def total (x : I → ℤ) := ∑ i, x i

theorem total_axis (i : I) : total (axis i) = 1 := by
  simp [total, axis, Pi.single_apply]

theorem total_add (x y : I → ℤ) : total (x+y) = total x + total y := by
  simp [total, sum_add_distrib]

theorem total_sub (x y : I → ℤ) : total (x-y) = total x - total y := by
  simp [total, sum_sub_distrib]

theorem even_of_mem (h : s ≠ .B) {x : I → ℤ} (hx : x ∈ rootSpan s I) :
    Even (total x) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨⟨⟨i,j,p⟩|i,_⟩,rfl⟩
    · cases p <;> norm_num [vector,difference,total_add,total_sub,total_axis]
    · norm_num [vector,h,total_add,total_axis]
  | zero => simp [total]
  | add x y _ _ hx hy => rw [total_add]; exact hx.add hy
  | smul c x _ hx =>
    simp only [total,Pi.smul_apply,smul_eq_mul,← mul_sum]
    exact hx.mul_left c

end BMSZ.Counting.RealTorus.Coherent.Signed
