import CombUnipotent.Analysis.NativeRallisIterates

/-!
# Moderate growth and the topology of the second quotients

The uniformity here induces the existing quotient topology. The strong and
moderate estimates use only the corrected ordinary margin on the second lift.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact StarExact.IntegralTests MeasureTheory QuotientDual Topology
open Symplectic Heisenberg Symplectic.Two ActualMargins
open scoped Classical
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient
  StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [ContinuousSMul ℂ E]

namespace Family
variable (F : Family A U R s xs q) (Z : F.Iterates π J μ) (i : Cases s xs)

abbrev OutputSpace := _ ⧸ (Z i).I.left.form.ker

abbrev outUniform : UniformSpace (F.OutputSpace Z i) :=
  IsTopologicalAddGroup.rightUniformSpace _

attribute [local instance] outUniform

omit [IsTopologicalAddGroup V] [PolynormableSpace ℂ E] [FirstCountableTopology E] in
theorem outGroup : IsUniformAddGroup (F.OutputSpace Z i) :=
  isUniformAddGroup_of_addCommGroup

omit [IsTopologicalAddGroup V] in
theorem outComplete : CompleteSpace (F.OutputSpace Z i) :=
  QuotientAddGroup.completeSpace_right _ (Z i).I.left.form.ker.toAddSubgroup

omit [IsTopologicalAddGroup V] [PolynormableSpace ℂ E] [FirstCountableTopology E] in
theorem output_strong (x : F.OutputSpace Z i) : Continuous fun g ↦ F.output Z i g x :=
  weighted_strong ((F.χ i).val.comp F.ι) ((F.χ i).cont.comp F.cont)
    ((Symplectic.target (F.d i).second).onQuotient (Z i).I.left)
    (integral_strong _ _) x

omit [IsTopologicalAddGroup V] [PolynormableSpace ℂ E] [FirstCountableTopology E] in
theorem output_growth (h : Setup s xs q)
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ) :
    Moderate (RadialGrowth.weight U.native.coord) (F.output Z i) := by
  have M := Margins.of_split (F.split h (Submodule.zero_mem _) i) hμ
  have g := RadialGrowth.on_integral (Z i).I.left (F.d i).data.last M.last
  exact RadialGrowth.twist g ((F.χ i).val.comp F.ι) (fun _ ↦ (F.χ i).unit _)

omit [IsTopologicalAddGroup V] [PolynormableSpace ℂ E] [FirstCountableTopology E] in
theorem sum_growth (h : Setup s xs q)
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ) :
    Moderate (RadialGrowth.weight U.native.coord) (piAct (F.output Z)) :=
  RadialGrowth.sum (RadialGrowth.weight_one _) (fun j ↦ F.output_growth Z j h hμ)

end Family

/-- Schwartz generation is required only for closed invariant subspaces
of the prescribed target of normalized induction. -/
def Sections.Generated (Y : Sections U) : Prop :=
  ∀ (S : Submodule ℂ Y.X), IsClosed (S : Set Y.X) →
    ∀ h : ∀ g y, y ∈ S → Y.τ g y ∈ S, SchwartzGenerated U.dg
      (RadialGrowth.weight U.native.coord) U.native.K.subtype (restricted Y.τ S h)

namespace Family

omit [IsTopologicalAddGroup V] in
theorem closed_target (F : Family A U R s xs q) (Z : F.Iterates π J μ)
    (h : Setup s xs q) (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
    {Y : Sections U} (D : Y.Dual) (hg : Y.Generated) :
    ClosedImages (piAct (F.output Z)) Y.τ := by
  let : ∀ i, UniformSpace (F.OutputSpace Z i) := F.outUniform Z
  let : ∀ i, IsUniformAddGroup (F.OutputSpace Z i) := F.outGroup Z
  let : ∀ i, CompleteSpace (F.OutputSpace Z i) := F.outComplete Z
  let : ∀ i, FirstCountableTopology (F.OutputSpace Z i) :=
    fun i ↦ first_quotient (Z i).I.left.form.ker
  let : ∀ i, PolynormableSpace ℂ (F.OutputSpace Z i) :=
    fun i ↦ polynormable_quotient (Z i).I.left.form.ker
  have := U.σfinite
  exact closed_images_of_moderate continuous_subtypeVal (Y.principal D).compact
    (fun x ↦ continuous_pi fun i ↦ F.output_strong Z i (x i)) (F.sum_growth Z h hμ) hg

end Family
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
