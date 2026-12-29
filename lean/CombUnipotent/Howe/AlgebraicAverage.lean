import CombUnipotent.Howe.AlgebraicIntegral
import CombUnipotent.Analysis.ThetaFactorTensor

/-!
# Uniform finite rank on algebraic compact modules

The finite-dimensional right translation space of a kernel tests all
orbit averages. Its image bound is independent of the starting vector.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra

open Module LinearMap MeasureTheory Moment.Fock QuotientDual StarExact
open scoped Classical

variable {K X Y : Type} [Group K] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
  [Module ℂ Y] {r : K →* Module.End ℂ X}
variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {dk : Measure K} [IsFiniteMeasure dk]

variable [dk.IsMulRightInvariant] [dk.IsInvInvariant]
  (hr : weakContinuous r) (ho : ∀ x, FiniteDimensional ℂ (orbit r x)) (hf : FiniteTypes r)

include hr ho hf in
theorem finite_orbit_averages {κ : K → ℂ} (hκ : Continuous κ) (hk : FiniteKernel κ) :
    ∃ S : Submodule ℂ X, FiniteDimensional ℂ S ∧ ∀ x,
      ∃ y ∈ S, y ∈ orbit r x ∧ ∀ l : Dual ℂ X, l y = ∫ k, κ k * l (r k x) ∂dk := by
  let f := fun k ↦ κ k⁻¹
  let W := OpenCell.Kernels.span f
  have : FiniteDimensional ℂ W := inverse_kernel hk
  have h₀ : f ∈ W := Submodule.subset_span ⟨1,funext fun k ↦ congrArg f (mul_one k)⟩
  have hw (a : W) : Continuous a.val := by
    obtain ⟨a,ha⟩ := a
    induction ha using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u,rfl⟩ := h
      exact (hκ.comp continuous_inv).comp (continuous_id.mul continuous_const)
    | zero => exact continuous_const
    | add _ _ _ _ h g => exact h.add g
    | smul c _ _ h => exact continuous_const.smul h
  have ht (t : K) (a) (ha : a ∈ W) : rightShift K t a ∈ W := by
    change (fun k ↦ a (k*t)) ∈ W
    induction ha using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u,rfl⟩ := h
      exact Submodule.subset_span ⟨t*u,funext fun k ↦ congrArg f (mul_assoc k t u).symm⟩
    | zero => exact W.zero_mem
    | add _ _ _ _ h g => exact W.add_mem h g
    | smul c _ _ h => exact W.smul_mem c h
  obtain ⟨S,hS,hs⟩ := hf (restrictAction (rightShift K) W ht)
  refine ⟨S,hS,fun x ↦ ?_⟩
  have := ho x
  obtain ⟨T,hT,hv⟩ := orbit_intertwiner (dk := dk) hr x W hw ht
  let w : W := ⟨f,h₀⟩
  refine ⟨T w,hs T hT w,(hv w).1,fun l ↦ ?_⟩
  rw [(hv w).2,← integral_inv_eq_self (fun k ↦ κ k * l (r k x)) dk]

namespace Factor

variable {N M : Submodule ℂ X} (F : Factor N M Y) (h : ∀ k, Respects N M (r k))

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
include hr in
theorem weak : weakContinuous (F.induced r h) :=
  fun y l ↦ hr (F.j y) (l.comp F.q)

omit [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
include ho in
theorem locally_finite (y : Y) : FiniteDimensional ℂ (orbit (F.induced r h) y) := by
  let W := orbit r (F.j y)
  have : FiniteDimensional ℂ W := ho _
  apply Submodule.finiteDimensional_of_le (S₂ := W.map F.q)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact ⟨_,mem_orbit _ k _,rfl⟩

omit [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem derived {p : ℝ → K} {D : Module.End ℂ X} (hd : velocity r p D) :
    velocity (F.induced r h) p (F.op D) :=
  fun y l ↦ hd (F.j y) (l.comp F.q)

include hr ho hf in
theorem finite_tests (dk : Measure K) [IsFiniteMeasure dk]
    [dk.IsOpenPosMeasure] [dk.IsInvInvariant] [dk.IsMulRightInvariant] :
    FiniteTypes (F.induced r h) := by
  intro W _ _ _ τ
  obtain ⟨κ,hκ,ht,he⟩ := type_kernel dk τ
  obtain ⟨S,hs,hS⟩ := finite_orbit_averages (dk := dk) hr ho hf hκ ht
  refine ⟨S.map F.q,inferInstance,fun f h' w ↦ ?_⟩
  obtain ⟨x,hx,_,h₁⟩ := hS (F.j (f w))
  refine ⟨x,hx,dual_ext fun l ↦ ?_⟩
  have h₂ := he (l.comp f) w (by
    simp only [LinearMap.comp_apply,h']
    exact F.weak hr h _ _)
  simp only [LinearMap.comp_apply,h'] at h₂
  exact (h₁ (l.comp F.q)).trans h₂.symm

end Factor
end BMSZ.Analysis.SectionTen.HarishChandra
