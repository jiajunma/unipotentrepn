import CombUnipotent.Analysis.OpenCellCompactJetTransfer

/-! # Right differential operators on the induced representation -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Closure Induction
namespace Derivative
variable {G H Y E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Induction.Model H Y F W χ ρ}
  [MeasurableSpace G] {μ : Measure G} [MeasurableMul G] [μ.IsMulLeftInvariant]
  [SigmaFinite μ] [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W]
  [ContinuousSMul ℂ F] [FirstCountableTopology W] [IsUniformAddGroup E]
  {P : Set (ℝ → H)} {n : ℕ} {A : F →L[ℂ] F} {B : W →L[ℂ] W}

local instance : IsUniformAddGroup (fixed M.δ) := .comap (fixed M.δ).toAddSubgroup.subtype

def elementary (x : E) : F →L[ℂ] CompletedTensor E F where
  toFun f := pureTensor x f
  map_add' f g := by simp only [pureTensor,map_add,Completion.coe_add]
  map_smul' c f := by simp only [pureTensor,map_smul,Completion.coe_smul, RingHom.id_apply]
  cont := continuous_pureTensor.comp (continuous_const.prodMk continuous_id)

omit [IsUniformAddGroup E] [ContinuousSMul ℂ F] [FirstCountableTopology W] in
theorem matched_pure (d : Extension μ M) (h : Matched M A B) (x : E) (f : F) :
    (d.map (pureTensor x (A f))).val = B (d.map (pureTensor x f)).val := by
  apply (d.bound.represents _).unique
  have ht := (d.bound.represents (pureTensor x f)).map B
  change Frechet.Represents μ _ (B (d.bound.average (pureTensor x f)))
  simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,d.pure,h.commute,h.pure]
    using ht

theorem matched_operator (d : Extension μ M) (hs : Function.Surjective d.map)
    (hw : WeakOn M.target P) (h : Matched M A B) (ha : Order (generators M.L P) n A) :
    ∃ T, Order (generators M.target P) n T ∧ ∀ w : fixed M.δ, (T w).val = B w.val := by
  have : FirstCountableTopology (fixed M.δ) :=
    TopologicalSpace.firstCountableTopology_induced _ W Subtype.val
  have : CompleteSpace (fixed M.δ) := fixed_closed.isComplete.completeSpace_coe
  obtain ⟨T,hT,he⟩ := ha.transfer hw (fun x ↦ d.map.comp (elementary x))
    (fun x g y ↦ by
      change d.map (pureTensor x (M.L g y)) = M.target g (d.map (pureTensor x y))
      rw [← M.source_pure,d.equivariant])
  have hh : ((fixed M.δ).subtypeL.comp T).comp d.map =
      B.comp ((fixed M.δ).subtypeL.comp d.map) := by
    apply CompletedTensor.ext
    intro x f
    change (T (d.map (pureTensor x f))).val = _
    have eq : d.map (pureTensor x (A f)) = T (d.map (pureTensor x f)) := he x f
    rw [← eq]
    exact matched_pure d h x f
  refine ⟨T,hT,fun w ↦ ?_⟩
  obtain ⟨z,rfl⟩ := hs w
  exact congrArg (fun C : CompletedTensor E F →L[ℂ] W ↦ C z) hh


end Derivative

end Compact
end BMSZ.Analysis.OpenCell
