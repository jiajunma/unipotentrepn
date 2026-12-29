import CombUnipotent.Analysis.NativeRallisBlockLift
import CombUnipotent.Analysis.NativeRallisBlockJet

/-! # The compact-open topology for vector sections -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional.OnBlocks

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.BlockRow Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind}
  {F : BlockRow A U R s}
  (u : F.Coordinates)

open Analysis.OpenCell.Kernel Analysis.Positive
open scoped InnerProductSpace ContDiff
attribute [local instance] dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv BlockPlane.locally_small BlockPlane.locally_large

variable {E V W : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [T2Space V] [CompleteSpace V]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [PolynormableSpace ℂ W] [FirstCountableTopology W] [T2Space W] [CompleteSpace W]
  {ρ : A.G → E →L[ℂ] E} {M : Induction.Model U.G U.G V W 1 ρ}
  {K : Picture M U.native.K} {ds : Measure u.frame.native.W.small} [ds.IsHaarMeasure]
  {θ : u.frame.native.W.small → ℂ}
  {I J₀ I₀ X₀ Y₀ T : Type}
  [TopologicalSpace X₀] [CompactSpace X₀] [TopologicalSpace Y₀] [T2Space Y₀]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {r₀ : J₀ → T → U.G}
  {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  {pr : U.G → Y₀} {C : Bundle pr I V₀}
  {F₀ : Type} [AddCommGroup F₀] [Module ℂ F₀] [UniformSpace F₀] [IsUniformAddGroup F₀]
  [ContinuousSMul ℂ F₀] [CompleteSpace F₀] [FirstCountableTopology F₀]

/-- Only scalarized vector section values occur in the definition of the
seminorms. In particular, an infinitesimal action on sections is not assumed. -/
structure CompactOpenSections (K : Picture M U.native.K) (ds : Measure u.frame.native.W.small)
    (θ : u.frame.native.W.small → ℂ) (r₀ : J₀ → T → U.G) (C : Bundle pr I V₀)
    (F₀ I₀ X₀ : Type) [AddCommGroup F₀] [Module ℂ F₀] [UniformSpace F₀]
    [TopologicalSpace X₀] where
  source : Packing.Source F₀ (NativeCoordinates.action u.second.e)
    u.frame.native.W.small.subtype ds θ r₀ M.value
  cosets : Cosets C u.frame.native.W.small.subtype θ
  charts : SmoothCharts C (NativeCoordinates.action u.second.e) r₀
  left : ∀ g y, M.a g y = u.frame.embedding g⁻¹ * y
  right : ∀ h y, M.b h y = y * h
  base : ∀ k, K.base k = U.native.K.subtype k
  profiles : Profile.SmoothSection M
  probes : I₀ → Probe M X₀
  topology : WithSeminorms (fun i ↦ profiles.norm (probes i))
  equivariance : ∀ (w : fixed M.δ) s y,
    θ s • M.fib.ev (u.frame.native.W.small.subtype s⁻¹ * y) w.val = M.fib.ev y w.val

namespace CompactOpenSections
variable {u} (P : CompactOpenSections u K ds θ r₀ C F₀ I₀ X₀)

def jet : JetSections u K ds θ r₀ C F₀ I₀ X₀ where
  source := P.source
  cosets := P.cosets
  charts := P.charts
  left := P.left
  right := P.right
  base := P.base
  derivative := P.profiles.derivative P.probes P.right P.topology
  probes := P.probes
  topology := by
    simp only [← P.profiles.equal _ P.right]
    exact P.topology
  smooth := fun w ↦ profile_lift u P.profiles P.cosets P.charts w.val
  equivariance := P.equivariance

omit [T2Space W] [T2Space Y₀] in
theorem standard (hc : ScalarBound u θ)
    (h : Schwartz.Full (size (NativeCoordinates.action u.second.e)) P.source.sample) :
    ∃ R' : GeometricSections K u.frame.native.Y ds θ r₀ C F₀ I₀ X₀ Unit,
      R'.source = P.source ∧ R'.Differential {d | Direction d} ∧
      Translations R'.source.sample := by
  obtain ⟨R',hR,hD⟩ := P.jet.standard hc h.translations
  exact ⟨R',hR,hD,by rw [hR]; exact h.translations⟩

end CompactOpenSections
end Directional.OnBlocks

end BMSZ.Theory.GoodIntegral
