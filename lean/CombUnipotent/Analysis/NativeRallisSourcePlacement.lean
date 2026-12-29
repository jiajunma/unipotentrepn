import CombUnipotent.Analysis.NativeRallisSourceCompletion
import CombUnipotent.Analysis.NativeRallisSourceReady

/-! # A dense source realization controlling the given contragredient pairing -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open _root_.BMSZ.Analysis.Positive OpenCell.Closure
open Polar.Lie Theory.GoodOscillator
variable {A : ClassicalGroup} {d : A.CoverData}
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
  [PolynormableSpace ℂ H] [SeparatingDual ℂ E]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)}
  {B : Pairing E H}

theorem placement (a : Contragredient d π σ B)
    (u : CartanAxes A.space A.sig) (w : WeakAction (S := A) π) :
    ∃ (Q : Type) (_ : NormedAddCommGroup Q) (_ : InnerProductSpace ℂ Q) (_ : CompleteSpace Q)
      (j : E →L[ℂ] Q), Function.Injective j ∧ DenseRange j ∧ ExactCost π (normA j) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x, normA j (casimir d u w x) ≤ K * normA j x) ∧
      ∃ p : Seminorm ℂ H, Continuous p ∧ ∀ x y, ‖B x y‖ ≤ ‖j x‖ * p y := by
  obtain ⟨p,q,hp,hq,hb⟩ := OpenCell.Frechet.pairing_seminorms a.pairing.continuous
  obtain ⟨r,hr,hf,he,hi,⟨C,hC,hl⟩,hT⟩ := central_norm a.left (casimir d u w)
    (casimir_continuous _ _ _) (casimir_commutes _ _ _) p hp
  obtain ⟨Q,n,i,c,j,hj,hd,rfl⟩ := realize_norm hf hr hi
  let b : NNReal := ⟨C,hC.le⟩
  refine ⟨Q,n,i,c,j,hj,hd,he,hT,b • q,continuous_const.mul hq,fun x y ↦ ?_⟩
  apply (hb x y).trans
  apply (mul_le_mul_of_nonneg_right (hl x) (apply_nonneg _ _)).trans
  change C * ‖j x‖ * q y ≤ ‖j x‖ * (C * q y)
  exact le_of_eq (by ring)

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
