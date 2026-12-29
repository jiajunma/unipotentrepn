import CombUnipotent.Analysis.NativeRallisReductiveCasimir
import CombUnipotent.Analysis.NativeRallisReductiveGraph
import CombUnipotent.Analysis.NativeRallisSourceCompletion

/-! # A Hilbert realization controlling the contragredient pairing -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Compact Filter Topology
open ClassicalGroup.RallisRange.SourceNorms
open BMSZ.Analysis.Positive MeasureTheory StarExact
open Closure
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
  {H : Type} [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H]
  {σ : G →* (H →L[ℂ] H)}
  {B : Pairing E H}
  {D : Fin n → E →L[ℂ] E}

theorem placement (a : PairedCW d π σ B)
    (hd : ∀ i, Generates π (M.chart.d i) (D i)) :
    ∃ (Q : Type) (_ : NormedAddCommGroup Q) (_ : InnerProductSpace ℂ Q) (_ : CompleteSpace Q)
      (j : E →L[ℂ] Q), Function.Injective j ∧ DenseRange j ∧ ExactCost d π (normA j) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x, normA j (casimir c D x) ≤ K * normA j x) ∧
      ∃ p : Seminorm ℂ H, Continuous p ∧ ∀ x y, ‖B x y‖ ≤ ‖j x‖ * p y := by
  have := Moment.separating (X := E)
  obtain ⟨p,q,hp,hq,hb⟩ := OpenCell.Frechet.pairing_seminorms a.pairing.continuous
  obtain ⟨r,hr,hf,he,hi,⟨C,hC,hl⟩,hT⟩ := central_norm a.left (casimir c D)
    (casimir_continuous) (casimir_commutes a.left.strong hd) p hp
  obtain ⟨Q,n,i,c,j,hj,hdense,rfl⟩ := realize_norm hf hr hi
  let b : NNReal := ⟨C,hC.le⟩
  refine ⟨Q,n,i,c,j,hj,hdense,he,hT,b • q,continuous_const.mul hq,fun x y ↦ ?_⟩
  apply (hb x y).trans
  apply (mul_le_mul_of_nonneg_right (hl x) (apply_nonneg _ _)).trans
  change C * ‖j x‖ * q y ≤ ‖j x‖ * (C * q y)
  exact le_of_eq (by ring)

end BMSZ.Analysis.OpenCell.Reductive
