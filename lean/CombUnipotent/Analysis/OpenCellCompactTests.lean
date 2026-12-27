import CombUnipotent.Analysis.OpenCellCompactLimit

/-! # A scalar test for both implications of (7.18) -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
variable {E F U V X Y : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {P : Pairing (CompletedTensor E X) (CompletedTensor U Y)}
  {A : Pairing (CompletedTensor E F) (CompletedTensor U V)}
  {a : F →L[ℂ] X} {b : V →L[ℂ] Y}

/-- The scalar test sequence depends only on the second factor being cut. -/
def Approximate (P : Pairing (CompletedTensor E X) (CompletedTensor U Y))
    (b : V →L[ℂ] Y) : Prop :=
  ∃ (p : Seminorm ℂ E) (q : Seminorm ℂ X), Continuous p ∧ Continuous q ∧
    ∀ y v, ∃ (w : ℕ → V) (c : ℝ), 0 ≤ c ∧
      (∀ n x f, ‖P (pureTensor x f) (pureTensor y (b (w n)))‖ ≤ p x * q f * c) ∧
      ∀ x f, Tendsto (fun n ↦ P (pureTensor x f) (pureTensor y (b (w n)))) atTop
        (𝓝 (P (pureTensor x f) (pureTensor y v)))

theorem Approximate.kernel (h : Approximate P b)
    (hc : Continuous (fun z : CompletedTensor E X × CompletedTensor U Y ↦ P z.1 z.2))
    (z : CompletedTensor E X) (hz : ∀ w, P z (CompletedTensor.map
      (ContinuousLinearMap.id ℂ U) b w) = 0) (w) : P z w = 0 := by
  obtain ⟨p,q,hp,hq,h⟩ := h
  refine CompletedTensor.induct (P := fun x ↦ P z x = 0) w
    (isClosed_eq (hc.comp (continuous_const.prodMk continuous_id)) continuous_const) ?_
    (fun u v hu hv ↦ by rw [map_add,hu,hv,add_zero])
  intro y v
  obtain ⟨f,c,hc',hu,ht⟩ := h y v
  let L (v : Y) : CompletedTensor E X →L[ℂ] ℂ :=
    ⟨P.flip (pureTensor y v), hc.comp (continuous_id.prodMk continuous_const)⟩
  have he := tensor_limit hp hq (fun n ↦ L (b (f n))) (L v) hc' hu ht z
  have he' (n) : L (b (f n)) z = 0 := by
    have hh := hz (pureTensor y (f n))
    rw [CompletedTensor.map_pure,ContinuousLinearMap.id_apply] at hh
    exact hh
  simp only [he'] at he
  exact tendsto_nhds_unique he tendsto_const_nhds

theorem tests (hl : Approximate P b) (hr : Approximate P.flip a)
    (hc : Continuous (fun z : CompletedTensor E X × CompletedTensor U Y ↦ P z.1 z.2))
    (ha : Continuous (fun z : CompletedTensor E F × CompletedTensor U V ↦ A z.1 z.2))
    (he : ∀ x f y v, P (pureTensor x (a f)) (pureTensor y (b v)) =
      A (pureTensor x f) (pureTensor y v)) :
    Tests A P
      (CompletedTensor.map (ContinuousLinearMap.id ℂ E) a).toLinearMap
      (CompletedTensor.map (ContinuousLinearMap.id ℂ U) b).toLinearMap := by
  refine ⟨?_,hl.kernel hc,hr.kernel (hc.comp continuous_swap)⟩
  let i := CompletedTensor.map (ContinuousLinearMap.id ℂ E) a
  let j := CompletedTensor.map (ContinuousLinearMap.id ℂ U) b
  let R := ((P.comp i.toLinearMap).flip.comp j.toLinearMap).flip
  have eq : R = A := by
    apply tensor_ext R A (hc.comp (i.continuous.prodMap j.continuous)) ha
    intro x f y v
    change P (i (pureTensor x f)) (j (pureTensor y v)) = _
    simp only [i,j,CompletedTensor.map_pure,ContinuousLinearMap.id_apply,he]
  exact fun z w ↦ congrArg (fun T ↦ T z w) eq

end Compact
end BMSZ.Analysis.OpenCell
