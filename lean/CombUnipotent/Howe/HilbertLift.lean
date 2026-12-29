import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective

/-!
# Approximating the Hilbert image of an open quotient

Take the quotient Hilbert norm by subtracting the orthogonal projection
onto the closure of the image of the kernel. Every vector has exact
lifts whose Hilbert images are arbitrarily close to this value. The
kernel image itself need not be closed.
-/

noncomputable section
namespace BMSZ.Howe
open Topology

variable {E Y H : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem hilbert_lift (q : E →L[ℂ] Y) (hs : Function.Surjective q) (ho : IsOpenMap q)
    (T : E →L[ℂ] H) : ∃ Q : Y →L[ℂ] H, ∀ y (ε : ℝ), 0 < ε →
      ∃ x, q x = y ∧ ‖T x - Q y‖ ≤ ε := by
  let N := q.ker.map T.toLinearMap
  let K := N.topologicalClosure
  have : CompleteSpace K := N.isClosed_topologicalClosure.isComplete.completeSpace_coe
  let R := T - K.starProjection.comp T
  obtain ⟨s,hs'⟩ := q.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have hq (y) : q (s y) = y := DFunLike.congr_fun hs' y
  have hr (x) : R (s (q x)) = R x := by
    rw [← sub_eq_zero,← map_sub]
    let v := s (q x) - x
    have hv : v ∈ q.ker := by
      change q (s (q x) - x) = 0
      rw [map_sub,hq,sub_self]
    have ht : T v ∈ K := N.le_topologicalClosure ⟨v,hv,rfl⟩
    exact sub_eq_zero.mpr (Submodule.starProjection_eq_self_iff.mpr ht).symm
  have hc : Continuous (R.toLinearMap.comp s) :=
    (ho.isQuotientMap q.continuous hs).continuous_iff.mpr (R.continuous.congr fun x ↦ (hr x).symm)
  let Q : Y →L[ℂ] H := ⟨R.toLinearMap.comp s,hc⟩
  refine ⟨Q,fun y ε hε ↦ ?_⟩
  have he : K.starProjection (T (s y)) ∈ closure (N : Set H) :=
    K.starProjection_apply_mem _
  obtain ⟨_,⟨z,hz,rfl⟩,h⟩ := Metric.mem_closure_iff.mp he ε hε
  refine ⟨s y - z,by rw [map_sub,hq,show q z = 0 from hz,sub_zero],?_⟩
  change ‖T (s y - z) - (T (s y) - K.starProjection (T (s y)))‖ ≤ ε
  rw [map_sub,sub_sub_sub_cancel_left,← dist_eq_norm]
  exact h.le

end BMSZ.Howe
