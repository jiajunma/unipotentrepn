import CombUnipotent.Analysis.NativeRallisSource
import CombUnipotent.Analysis.NativeRallisSourceTopology
import CombUnipotent.Analysis.NativeRallisSourceDensity

/-! # The two compact smooth topologies on a paired realization -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open Polar.Lie Theory.GoodOscillator Theory.GoodIntegral.Generation
open _root_.BMSZ.Analysis.Positive OpenCell.Closure
open scoped InnerProductSpace

variable {A : ClassicalGroup} {d : A.CoverData}
  {E H Q : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)}
  {B : Pairing E H} {j : E →L[ℂ] Q} {v : H →L⋆[ℂ] Q}
  (hp : ∀ x y, B x y = ⟪v y,j x⟫_ℂ) (hd : DenseRange j)

open Theory.GoodIntegral.Directional Symplectic
variable
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
  [PolynormableSpace ℂ H] [T2Space H] [FirstCountableTopology H] [CompleteSpace H]
  [SeparatingDual ℂ E] [SeparatingDual ℂ H]

include hp hd in
theorem of_realization (a : Contragredient d π σ B) (hπ : Genuine A.native.defining π)
    (u : CartanAxes A.space A.sig) (w : WeakAction (S := A) π)
    (hj : Function.Injective j) (h : ExactCost π (normA j))
    (hT : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, normA j (casimir d u w x) ≤ K * normA j x) :
    Nonempty (SmoothPair A π σ B) := by
  have hv := dual_injective hp a.pairing.right
  have hE (x) (hx : normA j x = 0) : x = 0 :=
    hj ((norm_eq_zero.mp (show ‖j x‖ = 0 from hx)).trans (map_zero j).symm)
  have hH (y) (hy : normD v y = 0) : y = 0 :=
    hv ((norm_eq_zero.mp (show ‖v y‖ = 0 from hy)).trans (map_zero v).symm)
  have hg := local_of_exact d h
  have z := a.right.toSmoothModerate.weakAction
  refine ⟨{
    genuine := hπ
    paired := a.pairing
    strong := a.left.strong
    dualStrong := a.right.strong
    moderate := a.left.growth
    dualModerate := a.right.growth
    admissible := a.right.admissible
    weak := weak_on a.left.toSmoothModerate
    dualWeak := weak_on a.right.toSmoothModerate
    Q := Q
    j := j
    v := v
    form := hp
    injective := hj
    dualInjective := hv
    dense := hd
    dualDense := dual_dense hp hd a h
    isometry := h.isometry
    smooth := compact_topology d u w a.left (h.controlled j.continuous.norm)
      (normA_form j) hE hg hT
    dualSmooth := compact_topology d u z a.right (dual_controlled hp hd a.pairing h)
      (normD_form v) hH (dual_growth hp hd a.pairing hg) ?_ }⟩
  obtain ⟨K,hK,hb⟩ := hT
  exact ⟨K,hK,dual_casimir hp hd u w z a.pairing hK hb⟩

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
