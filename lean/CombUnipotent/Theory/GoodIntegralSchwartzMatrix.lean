import CombUnipotent.Theory.GoodIntegralSchwartzWord
import CombUnipotent.Theory.GoodIntegralProduct

/-! # Uniform matrix derivatives with a compact parameter -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Schwartz

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Type} [TopologicalSpace K] [CompactSpace K]
  {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {B : G →* A} {a : E → K → G}

omit [CompactSpace K] in
theorem Word.inverse (ha : Word a) : Word (fun x k ↦ (a x k)⁻¹) := by
  induction ha with
  | compact b hb => exact .compact _ hb.inv
  | line d hd l =>
    exact .line (fun t ↦ (d t)⁻¹) ⟨hd.cont.inv,by rw [hd.zero,inv_one],
      fun s t ↦ by rw [add_comm,hd.add,mul_inv_rev]⟩ l
  | mul _ _ ih jh =>
    simp only [mul_inv_rev]
    exact jh.mul ih

omit [IsTopologicalGroup G] in
theorem Word.matrix (ha : Word a) (hB : Continuous B) :
    ∃ m : E → C(K,A), ContDiff ℝ ∞ m ∧ ∀ x k, m x k = B (a x k) := by
  induction ha with
  | compact b hb => exact ⟨fun _ ↦ ⟨_,hB.comp hb⟩,contDiff_const,fun _ _ ↦ rfl⟩
  | line d hd l =>
    exact ⟨_,(ContinuousLinearMap.const ℝ K).contDiff.comp
      ((line_regular hB hd).comp l.contDiff),fun _ _ ↦ rfl⟩
  | mul _ _ ih jh =>
    obtain ⟨m,hm,em⟩ := ih
    obtain ⟨n,hn,en⟩ := jh
    exact ⟨_,hm.mul hn,fun x k ↦ by
      change m x k * n x k = _
      rw [em,en,map_mul]⟩

end Schwartz

end BMSZ.Theory.GoodIntegral.Directional
