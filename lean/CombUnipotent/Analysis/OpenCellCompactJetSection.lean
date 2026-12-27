import CombUnipotent.Analysis.OpenCellCompactJetTopology

/-! # Controlling all ambient matrix tests by compact right derivatives -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Closure Derivative
open Induction Induction.Packing Kernel
variable {G H E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Induction.Model H H F W χ ρ}

variable {U D : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {S : Type*} [Group S] {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {ι : G →* H} {η : S →* H} {I₀ X₀ : Type*} [TopologicalSpace X₀]
  {Z : Type} [TopologicalSpace H] [TopologicalSpace S] [MeasurableSpace S]
  [FiniteDimensional ℝ D] {ds : Measure S} {θ : S → ℂ}
  {X Y₀ I : Type*} [TopologicalSpace X] [TopologicalSpace Y₀]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [Group X]

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {J₀ : Type*} {q : J₀ → T → H} {κ : X →* H}

variable {L : Type*} [AddCommGroup L] [Module ℂ L] [UniformSpace L]

variable {Z₀ : Type*} [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀]
  [FiniteDimensional ℝ Z₀]
  {Q₀ : Gram.Parabolic ι η κ} {Y : Gram.Witt Q₀ A B Z₀}
  {K : Picture M X} {pr : H → Y₀} {P : Bundle pr I V}

local instance : IsUniformAddGroup (fixed M.δ) := .comap (fixed M.δ).toAddSubgroup.subtype
variable [TopologicalSpace G] {P₀ : Set (ℝ → X)} {P₁ : Set (ℝ → H)} {P₂ : Set (ℝ → G)}

variable [IsTopologicalGroup H] [CompactSpace X]
variable [FiniteDimensional ℝ U] [CompactSpace X₀] [MeasurableSpace G] {μ : Measure G}
  [MeasurableMul G] [μ.IsMulLeftInvariant] [SigmaFinite μ]
  [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W]
  [ContinuousSMul ℂ F] [FirstCountableTopology W] [IsUniformAddGroup E]
  [T2Space E] [CompleteSpace E] [FirstCountableTopology E]

namespace MatrixData
variable (R : MatrixData K Y ds θ q P L I₀ X₀ Z)

/-- Only the scalar, pre-induction side of each testing operator has to be
identified as a right differential operator. -/
def Differential (P₁ : Set (ℝ → H)) : Prop :=
  ∀ i, ∃ n, Order (generators M.L P₁) n (R.tests i).L

include R

set_option maxHeartbeats 1200000 in
theorem jets (d : Extension μ M) (hs : Function.Surjective d.map)
    (hA : IsProperMap (graph A)) (hB : Continuous (graph B))
    (hi : Continuous ι) (hk : Continuous κ) (hη : IsProperMap η)
    (hχ : ∀ g, χ g * χ g = 1)
    (C : Frame ι η κ P₀ P₁ P₂)
    (hρ : WeakOn ρ P₂) (hw : WeakOn M.target P₁)
    (hw' : WeakOn (M.target.comp κ) P₀)
    (ht : R.Differential P₁) : Jets (K.ev 1) (M.target.comp κ) P₀ := by
  have : FirstCountableTopology (fixed M.δ) :=
    TopologicalSpace.firstCountableTopology_induced _ W Subtype.val
  have : CompleteSpace (fixed M.δ) := fixed_closed.isComplete.completeSpace_coe
  have hc : Change (M.target.comp κ) P₀ (generators (M.target.comp κ) P₀) :=
    C.compact.change hw'
  have h := (C.conjugate.change hw).first hc C.zero (R.vertical C hχ hρ)
  apply Derivative.topology ((fixed M.δ).subtype.withSeminorms_induced R.topology)
  intro i
  let J := R.tests i
  obtain ⟨n,hJ⟩ := ht i
  obtain ⟨T,hT,hR⟩ := matched_operator d hs hw J.matched hJ
  obtain ⟨r,B₁,hr,hB₁,he⟩ := R.compact_bound hA hB hi hk hη hχ
    (isCompact_range (R.support i)) J.hp
  apply (h.all hT _ hr).mono hB₁
  intro w t hu hx _
  change J.test w.val ≤ B₁*t
  have hb : BddAbove (Set.range fun x ↦ J.p.comp
      ((M.fib.ev (J.base x)).comp J.R).toLinearMap) := by
    rw [Seminorm.bddAbove_range_iff]
    intro v
    exact (isCompact_range (J.hp.comp (J.ev (J.R v)))).bddAbove
  rw [MatrixTest.test,Seminorm.iSup_apply hb]
  apply Real.iSup_le _ (mul_nonneg hB₁ hu)
  intro x
  change J.p (M.fib.ev (J.base x) (J.R w.val)) ≤ _
  rw [← hR]
  exact he _ _ hu hx _ (Set.mem_range_self x)

end MatrixData

end Compact
end BMSZ.Analysis.OpenCell
