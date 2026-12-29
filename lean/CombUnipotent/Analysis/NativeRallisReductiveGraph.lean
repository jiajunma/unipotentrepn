import CombUnipotent.Analysis.NativeRallisReductiveMajorant
import CombUnipotent.Analysis.NativeRallisSourceGraph

/-! # Hilbert majorants with bounded action of a commuting endomorphism -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Compact Filter Topology
open ClassicalGroup.RallisRange.SourceNorms
open BMSZ.Analysis.Positive MeasureTheory StarExact
open Polynomial
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c} {K : Subgroup G} {d : Geometry M K}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)}
  [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace K]
  [LocallyCompactSpace G] [FiniteDimensional ℝ R]

theorem central_norm (a : CW d π) (T : Module.End ℂ E)
    (hc : Continuous T) (ht : ∀ g, Commute T (π g).toLinearMap)
    (p : Seminorm ℂ E) (hp : Continuous p) :
    ∃ q : Seminorm ℂ E, Continuous q ∧ HasForm q ∧ ExactCost d π q ∧
      (∀ x, q x = 0 → x = 0) ∧ (∃ C : ℝ, 0 < C ∧ ∀ x, p x ≤ C * q x) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ x, q (T x) ≤ K * q x := by
  obtain ⟨r,hr,⟨m,hb⟩,hi,C,hC,hl⟩ := majorant a p hp
  obtain ⟨P,hP,hz⟩ := a.central_polynomial hc ht
  have hdeg : 0 < (P * X).natDegree := by
    rw [natDegree_mul_X hP.ne_zero]
    exact Nat.succ_pos _
  obtain ⟨q,hq,hf,hle,hs,hK⟩ := graph_norm r.p r.cont hr hc (hP.mul monic_X) hdeg
    (by rw [map_mul,hz,zero_mul])
  refine ⟨q,hq,hf,⟨m,?_⟩,fun x hx ↦ hi _ (le_antisymm ((hle x).trans_eq hx)
    (apply_nonneg _ _)),⟨C,hC,fun x ↦ (hl x).trans (mul_le_mul_of_nonneg_left (hle x) hC.le)⟩,hK⟩
  intro g x
  have hn := d.radius.pos g
  apply le_of_sq_le_sq _ (mul_nonneg (pow_nonneg hn.le _) (apply_nonneg _ _))
  rw [mul_pow,hs,hs,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he : (T^i.val) (π g x) = π g ((T^i.val) x) :=
    LinearMap.congr_fun ((ht g).pow_left i.val).eq x
  rw [he,← mul_pow]
  exact pow_le_pow_left₀ (apply_nonneg _ _) (hb _ _) _

end BMSZ.Analysis.OpenCell.Reductive
