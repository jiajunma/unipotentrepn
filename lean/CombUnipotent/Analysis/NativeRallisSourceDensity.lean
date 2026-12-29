import CombUnipotent.Analysis.OpenCellClosureDense
import CombUnipotent.Analysis.NativeAdmissible
import CombUnipotent.Analysis.NativeRallisSourceIsometry

/-! # Density of the second realization by compact matching -/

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

attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

include hp in
omit [IsUniformAddGroup E] [IsUniformAddGroup H] in
theorem dual_injective (hb : ∀ y, (∀ x, B x y = 0) → y = 0) : Function.Injective v := by
  apply (injective_iff_map_eq_zero v).mpr
  intro y hy
  apply hb
  intro x
  rw [hp,hy,inner_zero_left]

variable
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E]

include hp hd in
theorem dual_dense (a : Contragredient d π σ B) (h : ExactCost π (normA j)) :
    DenseRange v := by
  let : Module ℝ E := Module.compHom E (algebraMap ℝ ℂ)
  let : IsScalarTower ℝ ℂ E := IsScalarTower.restrictScalars ℝ ℂ E
  let : LocallyConvexSpace ℝ E :=
    (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  have hm := metric_pair hp hd h
  have ht := hm.dense_matched (flip_pair a.pairing) a.right.admissible
    (fun x ↦ (a.left.strong x).comp continuous_subtypeVal)
    (fun x ↦ (a.left.strong x).comp continuous_subtypeVal.inv)
    A.native.separates (fun x ↦ by rw [map_one,inv_one,map_one]; rfl)
  intro z
  refine hd.induction_on (p := fun z ↦ z ∈ closure (Set.range v)) z isClosed_closure ?_
  intro x
  refine closure_minimal (s := (matched j v : Set E))
    (t := j ⁻¹' closure (Set.range v)) ?_ (isClosed_closure.preimage j.continuous) (ht x)
  rintro w ⟨y,hy⟩
  exact subset_closure ⟨y,hy⟩

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
