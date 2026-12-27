import CombUnipotent.Analysis.OpenCellCompactCharacterControl

/-! # Target section data before matching the normalized scalar characters -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction Induction.Packing Kernel Closure Derivative
variable {G H E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Induction.Model H H F W χ ρ}

variable {U D : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {S : Type*} [Group S] {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {ι : G →* H} {η : S →* H} {I₀ X₀ : Type*} [TopologicalSpace X₀] [CompactSpace X₀]
  {Z : Type} [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace S]
  [IsTopologicalGroup S] [MeasurableSpace S] [OpensMeasurableSpace S] [MeasurableMul S]
  [FiniteDimensional ℝ D] {ds : Measure S} [ds.IsMulLeftInvariant]
  [IsFiniteMeasureOnCompacts ds] [SFinite ds] {θ : S → ℂ}

variable [MeasurableSpace G] {μ : Measure G} [MeasurableMul G] [μ.IsMulLeftInvariant]
  [SigmaFinite μ] [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W] [T2Space E]
  [IsUniformAddGroup E] [PolynormableSpace ℂ F] [CompleteSpace F] [CompleteSpace E]
  [FirstCountableTopology E] [FirstCountableTopology F] [FirstCountableTopology W]
  [TopologicalSpace G] [T2Space G] [OpensMeasurableSpace G] [SecondCountableTopology G]
  [IsTopologicalGroup G]
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
  {X Y₀ I : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y₀] [T2Space Y₀]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

variable [Group X] [IsTopologicalGroup X] [ds.IsOpenPosMeasure] [T2Space H]
  [FiniteDimensional ℝ U]

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {J₀ : Type*} {q : J₀ → T → H} {κ : X →* H}

variable {L : Type*} [AddCommGroup L] [Module ℂ L] [UniformSpace L] [IsUniformAddGroup L]
  [ContinuousSMul ℂ L] [CompleteSpace L] [FirstCountableTopology L] [T2Space F]

variable {Z₀ : Type*} [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀]
  [FiniteDimensional ℝ Z₀]

variable [WeaklyLocallyCompactSpace S] [SigmaCompactSpace S]
  {Q₀ : Gram.Parabolic ι η κ} {Y : Gram.Witt Q₀ A B Z₀}
  {K : Picture M X} {pr : H → Y₀} {P : Bundle pr I V}

/-- Smooth sections in the chosen charts, before bounding the source action. -/
structure GeometricSections (K : Picture M X) (Y : Gram.Witt Q₀ A B Z₀)
    (ds : Measure S) (θ : S → ℂ) (q : J₀ → T → H) (P : Bundle pr I V)
    (L I₀ X₀ : Type*) (Z : Type) [AddCommGroup L] [Module ℂ L] [UniformSpace L]
    [TopologicalSpace X₀] where
  source : Source L B η ds θ q M.value
  cosets : Cosets P η θ
  charts : SmoothCharts P B q
  left : ∀ g y, M.a g y = ι g⁻¹ * y
  right : ∀ h y, M.b h y = y * h
  base : ∀ k, K.base k = κ k
  tests : I₀ → MatrixTest M X₀ Z
  support : ∀ i, Continuous (tests i).base
  topology : WithSeminorms (fun i ↦ (tests i).test)
  smooth : ∀ (w : fixed M.δ) i (L : E →L[ℂ] ℂ),
    ContDiff ℝ ∞ (fun x ↦ L (M.fib.ev (P.lift i x) w.val))
  equivariance : ∀ (w : fixed M.δ) s y,
    θ s • M.fib.ev (η s⁻¹ * y) w.val = M.fib.ev y w.val

namespace GeometricSections
variable (R : GeometricSections K Y ds θ q P L I₀ X₀ Z)

def Differential (P₁ : Set (ℝ → H)) : Prop :=
  ∀ i, ∃ n, Order (generators M.L P₁) n (R.tests i).L

end GeometricSections

/-- Sections together with the matrix estimate used in the open orbit integral. -/
structure TargetSections (K : Picture M X) (Y : Gram.Witt Q₀ A B Z₀)
    (ds : Measure S) (θ : S → ℂ) (q : J₀ → T → H) (P : Bundle pr I V)
    (L I₀ X₀ : Type*) (Z : Type) [AddCommGroup L] [Module ℂ L] [UniformSpace L]
    [TopologicalSpace X₀] extends GeometricSections K Y ds θ q P L I₀ X₀ Z where
  moderate : Moderate A ρ

namespace TargetSections
variable (R : TargetSections K Y ds θ q P L I₀ X₀ Z)

def Differential (P₁ : Set (ℝ → H)) : Prop :=
  ∀ i, ∃ n, Order (generators M.L P₁) n (R.tests i).L

def matrix {d : ℝ} (h : Diagonal.Forms.Controlled Y θ χ ρ d) :
    MatrixData K Y ds θ q P L I₀ X₀ Z :=
  ⟨R.source,R.cosets,R.charts,h.character,d,h.modulus,h.compatible,R.moderate,
    R.left,R.right,R.base,R.tests,R.support,R.topology,R.smooth,R.equivariance⟩

end TargetSections
end Compact
end BMSZ.Analysis.OpenCell
