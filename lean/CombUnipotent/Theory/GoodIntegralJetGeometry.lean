import CombUnipotent.Theory.GoodIntegralJetBound

/-! # A section model with the compact-open smooth topology -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

open Analysis.OpenCell.Kernel Analysis.Positive
open scoped InnerProductSpace ContDiff
attribute [local instance] dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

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

/-- Use the compact-open topology of the directional derivatives.
No operators on the scalar section space occur in this definition. -/
structure JetSections (K : Picture M U.native.K) (ds : Measure u.frame.native.W.small)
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
  derivative : VectorDerivatives M
  probes : I₀ → Probe M X₀
  topology : WithSeminorms (fun i ↦ (probes i).norm derivative)
  smooth : ∀ (w : fixed M.δ) i (L : E →L[ℂ] ℂ),
    ContDiff ℝ ∞ (fun x ↦ L (M.fib.ev (C.lift i x) w.val))
  equivariance : ∀ (w : fixed M.δ) s y,
    θ s • M.fib.ev (u.frame.native.W.small.subtype s⁻¹ * y) w.val = M.fib.ev y w.val

namespace JetSections
variable {u} (P : JetSections u K ds θ r₀ C F₀ I₀ X₀)

omit [T2Space W] [CompactSpace X₀] [T2Space Y₀] in
theorem standard (hc : ScalarBound u θ) (h : Translations P.source.sample) :
    ∃ R' : GeometricSections K u.frame.native.Y ds θ r₀ C F₀ I₀ X₀ Unit,
      R'.source = P.source ∧ R'.Differential {d | Direction d} := by
  let : SecondCountableTopology u.frame.native.W.small :=
    inferInstanceAs (SecondCountableTopology (u.frame.native.W.small : Set U.G))
  have hw := averaged P.source M.L (fun g y z ↦ by rw [M.rightF,P.right]) h
  have he : IsProperMap u.frame.native.W.small.subtype :=
    u.frame.native.closed.isProperMap_subtypeVal
  obtain ⟨ev,hv⟩ := P.source.points (model_proper u) he hc.2 hc.1
  choose J hJ ht ho using fun i ↦ (P.probes i).realize P.derivative hw ev hv
  have hs : ∀ i, Continuous (J i).base := fun i ↦ (hJ i).symm ▸ (P.probes i).continuous
  have hp : WithSeminorms (fun i ↦ (J i).test) := by
    simp only [ht]
    exact P.topology
  refine ⟨⟨P.source,P.cosets,P.charts,P.left,P.right,P.base,J,hs,hp,P.smooth,P.equivariance⟩,
    rfl,fun i ↦ ⟨_,ho i⟩⟩

end JetSections
end Directional

end BMSZ.Theory.GoodIntegral
