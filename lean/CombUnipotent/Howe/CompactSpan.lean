import CombUnipotent.Howe.CompactPolar
import CombUnipotent.Howe.CompactShift

/-!
# Real linear span of the full compact matrix group

Reflect in an entire eigenspace of a positive Gram operator. These
involutions belong to the compact group even if it is disconnected.
They express the spectral projections, hence the positive polar factor,
as real linear combinations of compact matrices. A scalar shift removes
the invertibility condition.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (C : ClassicalSpace V)

def compactSpan : Submodule ℝ (End ℂ V) :=
  Submodule.span ℝ (Set.range fun k : C.compactGroup ↦ k.val.toLinearMap)

variable {C} {T a : End ℂ V}

theorem compact_in_span (k : C.compactGroup) : k.val.toLinearMap ∈ C.compactSpan :=
  Submodule.subset_span (Set.mem_range_self k)

theorem compact_mul_span (k : C.compactGroup) (ha : a ∈ C.compactSpan) :
    k.val.toLinearMap * a ∈ C.compactSpan := by
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨g, rfl⟩ := h
    exact compact_in_span (k * g)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ h g => rw [mul_add]; exact Submodule.add_mem _ h g
  | smul t a _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ t h

namespace MatrixSpectrum
variable (s : C.MatrixSpectrum T)

theorem signs_in_span (u : ℝ → ℝ) (hu : ∀ t, u t * u t = 1) :
    s.calcOp u ∈ C.compactSpan := by
  let p := s.calcOp u
  have h : p * p = 1 := by
    rw [show p = s.calcOp u from rfl, s.calcOp_mul]
    refine s.b.ext fun i ↦ ?_
    rw [s.calcOp_apply, hu, Complex.ofReal_one, one_smul, one_apply_eq_self]
  have hi : Function.Involutive p := fun x ↦ congrArg (fun f : End ℂ V ↦ f x) h
  let e := LinearEquiv.ofBijective p hi.bijective
  have he : e ∈ C.compactGroup := by
    refine (C.compact_unitary_iff e).mpr ⟨s.calcOp_mem u, fun x y ↦ ?_⟩
    exact (s.calcOp_symmetric u x (p y)).trans (congrArg (C.h x) (hi y))
  exact compact_in_span ⟨e, he⟩

theorem projector_in_span (t : ℝ) :
    s.calcOp (fun r ↦ if r = t then 1 else 0) ∈ C.compactSpan := by
  let u : ℝ → ℝ := fun r ↦ if r = t then 1 else -1
  have hu := s.signs_in_span u (fun x ↦ by unfold u; split <;> norm_num)
  have h₁ : (1 : End ℂ V) ∈ C.compactSpan := compact_in_span (1 : C.compactGroup)
  have he : s.calcOp (fun r ↦ if r = t then 1 else 0) =
      (2 : ℝ)⁻¹ • (1 + s.calcOp u) := by
    refine s.b.ext fun i ↦ ?_
    rw [s.calcOp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      s.calcOp_apply, one_apply_eq_self]
    by_cases ht : s.d i = t
    · simp only [u, ht, ite_true, Complex.ofReal_one, one_smul]
      rw [← two_smul ℝ, inv_smul_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
    simp [u, ht]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ h₁ hu)

theorem calcOp_in_span (f : ℝ → ℝ) : s.calcOp f ∈ C.compactSpan := by
  let I := Finset.univ.image s.d
  have he : s.calcOp f =
      ∑ t ∈ I, f t • s.calcOp (fun r ↦ if r = t then 1 else 0) := by
    refine s.b.ext fun i ↦ ?_
    have hi : s.d i ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [s.calcOp_apply, LinearMap.sum_apply, Finset.sum_eq_single_of_mem (s.d i) hi]
    · rw [LinearMap.smul_apply, s.calcOp_apply]
      simp
    intro t _ ht
    simp [s.calcOp_apply, Ne.symm ht]
  rw [he]
  exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (s.projector_in_span t)

end MatrixSpectrum

variable [FiniteDimensional ℂ V] (C)

theorem compact_linear_span : C.compactSpan = C.compactMatrices := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨k, rfl⟩
    exact compact_in_matrices k
  intro a ha
  obtain ⟨t, ht⟩ := (dense_regular_shifts a).nonempty
  have h : a - t • (1 : End ℂ V) ∈ C.compactMatrices :=
    C.compactMatrices.sub_mem ha (C.compactMatrices.smul_mem _ C.compactMatrices_one)
  obtain ⟨s⟩ := gram_spectrum h ht
  obtain ⟨k, hk⟩ := s.polar h ht
  have hb : a - t • (1 : End ℂ V) ∈ C.compactSpan :=
    hk.symm ▸ compact_mul_span k (s.calcOp_in_span Real.sqrt)
  have h₁ : (1 : End ℂ V) ∈ C.compactSpan := compact_in_span (1 : C.compactGroup)
  simpa only [sub_add_cancel] using C.compactSpan.add_mem hb (C.compactSpan.smul_mem t h₁)

end BMSZ.ClassicalSpace
