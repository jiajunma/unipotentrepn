import CombUnipotent.Analysis.NativeRallisSourceMajorant
import CombUnipotent.Analysis.NativeRallisSourceGraph

/-! # A prescribed continuous seminorm and a central algebraic operator -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open Polar.Lie Theory.GoodOscillator Theory.GoodIntegral.Generation
open _root_.BMSZ.Analysis.Positive

variable {A : ClassicalGroup} {d : A.CoverData}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E]
  {π : A.G →* (E →L[ℂ] E)}

open Polynomial

theorem central_norm (a : CasselmanWallach d π) (T : Module.End ℂ E)
    (hc : Continuous T) (ht : ∀ g, Commute T (π g).toLinearMap)
    (p : Seminorm ℂ E) (hp : Continuous p) :
    ∃ q : Seminorm ℂ E, Continuous q ∧ HasForm q ∧ ExactCost π q ∧
      (∀ x, q x = 0 → x = 0) ∧ (∃ C : ℝ, 0 < C ∧ ∀ x, p x ≤ C * q x) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ x, q (T x) ≤ K * q x := by
  obtain ⟨r,hr,⟨m,hb⟩,hi,C,hC,hl⟩ := majorant a p hp
  obtain ⟨P,hP,hz⟩ := central_polynomial a hc ht
  have hdeg : 0 < (P * X).natDegree := by
    rw [natDegree_mul_X hP.ne_zero]
    exact Nat.succ_pos _
  obtain ⟨q,hq,hf,hle,hs,hK⟩ := graph_norm r.p r.cont hr hc (hP.mul monic_X) hdeg
    (by rw [map_mul,hz,zero_mul])
  refine ⟨q,hq,hf,⟨m,?_⟩,fun x hx ↦ hi _ (le_antisymm ((hle x).trans_eq hx)
    (apply_nonneg _ _)),⟨C,hC,fun x ↦ (hl x).trans (mul_le_mul_of_nonneg_left (hle x) hC.le)⟩,hK⟩
  intro g x
  have hn := one_pos.trans_le (factor_one g)
  apply le_of_sq_le_sq _ (mul_nonneg (pow_nonneg hn.le _) (apply_nonneg _ _))
  rw [mul_pow,hs,hs,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he : (T^i.val) (π g x) = π g ((T^i.val) x) :=
    LinearMap.congr_fun ((ht g).pow_left i.val).eq x
  rw [he,← mul_pow]
  exact pow_le_pow_left₀ (apply_nonneg _ _) (hb _ _) _

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
