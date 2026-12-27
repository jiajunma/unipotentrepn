import CombUnipotent.Analysis.OpenCellCompactPrescribe

/-! # Characterizing the image as the entire smooth induced space -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction Induction.Packing Kernel
open scoped InnerProductSpace
variable {G H S : Type*} [Group G] [Group H] [Group S]
  [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  [T2Space G] [T2Space H]
  {η : S →* H} {ι : G →* H} {θ : S → ℂ}
  {I X : Type*} {V : Type} [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {pr : H → X} {P : Bundle pr I V}
variable {E F W : Type*}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Induction.Model H H F W χ ρ}
  {ev : H → F →L[ℂ] ℂ}
variable [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G} [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
  [MeasurableMul G] [μ.IsMulLeftInvariant] [SigmaFinite μ] [IsUniformAddGroup E]
  [T2Space W] [CompleteSpace W] [PolynormableSpace ℂ W]

/-- The transformation laws of the normalized induced representation
and weak smoothness in the quotient charts. -/
structure InducedSection (M : Induction.Model H H F W χ ρ) (P : Bundle pr I V)
    (η : S →* H) (θ : S → ℂ) (u : H → E) : Prop where
  smooth : ∀ i (L : E →L[ℂ] ℂ), ContDiff ℝ ∞ (fun x ↦ L (u (P.lift i x)))
  character : ∀ s y, θ s • u (η s⁻¹ * y) = u y
  equivariant : ∀ g y, (χ g • ρ g) (u (M.a g y)) = u y

structure Saturated (d : Extension μ M) (P : Bundle pr I V) (η : S →* H)
    (θ : S → ℂ) : Prop where
  sections : ∀ w : fixed M.δ, InducedSection M P η θ (fun y ↦ M.fib.ev y w.val)
  full : ∀ u : H → E, InducedSection M P η θ u → Realized d u

variable {d : Extension μ M}
  [T2Space E] [PolynormableSpace ℂ F] [FirstCountableTopology E] [FirstCountableTopology F]
  [FirstCountableTopology W]

omit [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [T2Space G] [IsTopologicalGroup G]
  [T2Space X] [FiniteDimensional ℝ V] [T2Space E] [IsFiniteMeasureOnCompacts μ]
  [μ.IsOpenPosMeasure] [OpensMeasurableSpace G] in
theorem Saturated.open_surjective (h : Saturated d P η θ) :
    IsOpenMap d.map ∧ Function.Surjective d.map := by
  suffices hs : Function.Surjective d.map from ⟨d.open_of_onto hs,hs⟩
  intro w
  obtain ⟨z,hz⟩ := h.full _ (h.sections w)
  exact ⟨z,Subtype.ext (M.fib.separate _ _ hz)⟩

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]

omit [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [T2Space G] [IsTopologicalGroup G]
  [T2Space X] [FiniteDimensional ℝ V] [T2Space E] [IsFiniteMeasureOnCompacts μ]
  [μ.IsOpenPosMeasure] [OpensMeasurableSpace G] [PolynormableSpace ℂ F]
  [FirstCountableTopology E] [FirstCountableTopology F] [FirstCountableTopology W]
  [IsUniformAddGroup E] [FiniteDimensional ℝ T] [CompactSpace K] in
theorem Saturated.flag (h : Saturated d P η θ) (R : Picture M K)
    (z : H → T) (hz : ∀ i, ContDiff ℝ ∞ (z ∘ P.lift i))
    (hs : ∀ s y, z (η s⁻¹ * y) = z y) (hg : ∀ g y, z (M.a g y) = z y) :
    FlagSection R (z ∘ R.base) := by
  intro w b hb _
  let u := fun y ↦ M.fib.ev y w.val
  let f := fun y ↦ (b (z y) : ℂ) • u y
  have hu : InducedSection M P η θ u := h.sections w
  have hf : InducedSection M P η θ f := by
    constructor
    · intro i L
      simp only [f,map_smul,smul_eq_mul]
      exact (Complex.ofRealCLM.contDiff.comp (hb.comp (hz i))).mul (hu.smooth i L)
    · intro s y
      simp only [f,hs]
      rw [smul_comm,hu.character]
    · intro g y
      simp only [f,hg,map_smul,hu.equivariant]
  obtain ⟨v,hv⟩ := h.full f hf
  exact ⟨d.map v, fun k ↦ hv (R.base k)⟩
end Compact
end BMSZ.Analysis.OpenCell
