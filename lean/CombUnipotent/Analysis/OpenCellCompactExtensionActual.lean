import CombUnipotent.Analysis.OpenCellCompactExtensionModel

/-! # Scalar extension from Schwartz induction to the full smooth compact picture -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing Kernel
variable {G H S X J : Type*} [Group G] [Group H] [Group S] [Group X] [Group J]
  {m : G →* H} {η : S →* H} {j : X →* H} {a : G →* J} {b : H →* J}
  {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Gram.Parabolic m η j} {Y : Gram.Witt Q A B Z}
  {T : J →* ((U × D) →L[ℝ] (U × D))} {P : Subgroup J}
  {L : Type*} [Group L] {i₁ : L →* G} {j₁ : L →* X}
namespace Extension
variable {K : Type*} [Group K] {i : K →* J} {c : P →* ℂ}
variable [TopologicalSpace K] [CompactSpace K] [TopologicalSpace J] [IsTopologicalGroup J]
  [TopologicalSpace G] [TopologicalSpace X] [CompactSpace X] [TopologicalSpace H]
  [IsTopologicalGroup H] [IsTopologicalGroup G]
  {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace K]
  {p : J → Ω} {δ : J → ℝ≥0} {dk : Measure K}
variable [TopologicalSpace S] [IsTopologicalGroup S] [MeasurableSpace S]
  [OpensMeasurableSpace S] [MeasurableMul S] [FirstCountableTopology H]
  {ds : Measure S} [ds.IsMulLeftInvariant] [SFinite ds] [IsFiniteMeasureOnCompacts ds]
  {θ : S → ℂ} {F : Type*} {Y₀ : Set (ℝ → K)}
variable [IsTopologicalGroup K] [T2Space K] [BaireSpace J] [T2Space J] [SigmaCompactSpace P]
  [T2Space G] [T2Space H] [WeaklyLocallyCompactSpace S] [SigmaCompactSpace S]
  [SecondCountableTopology H]
  {E V W : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [FirstCountableTopology F] [CompleteSpace F] [ContinuousSMul ℂ F] [T2Space F]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [FirstCountableTopology V] [CompleteSpace V] [ContinuousSMul ℂ V]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {l : V →L[ℂ] C(K,ℂ)} {f' : V → H → ℂ}
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Induction.Model H H F W χ ρ}
  {Q₀ : Picture M X}
  {I J₀ I₀ X₀ Y₁ U' : Type*}
  [TopologicalSpace X₀] [CompactSpace X₀] [TopologicalSpace Y₁] [T2Space Y₁]
  [NormedAddCommGroup U'] [NormedSpace ℝ U'] {r₀ : J₀ → U' → H}
  {V₀ Z₁ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  {pr : H → Y₁} {C : Bundle pr I V₀}
  {F₀ : Type*} [AddCommGroup F₀] [Module ℂ F₀] [UniformSpace F₀] [IsUniformAddGroup F₀]
  [ContinuousSMul ℂ F₀] [CompleteSpace F₀] [FirstCountableTopology F₀]

omit [T2Space G] [CompactSpace X₀] in
theorem extend {I₁ : Type*}
    (R : MatrixData Q₀ Y ds θ r₀ C F₀ I₀ X₀ Z₁)
    (hY : Stabilizers Y i₁ j₁)
    (hk : ∀ g, (∀ u, A g u = u) → ∃ s, m g = η s)
    (hA : IsProperMap (graph A)) (hB : IsProperMap (graph B))
    (hη : Continuous η) (hf : IsCompact (η.ker : Set S))
    (hm : Continuous m) (hj : Continuous j) (hpr : Continuous pr)
    (R₀ : OrbitModel P p i δ dk) (M₀ : Diagonal Y P T a b)
    (D₁ : Diagonal.Forms Y T I₁) (he : D₁.Extends) (hb : Continuous b) (hT : Continuous T)
    (L₁ : Values P i b l f') (hl : Function.Injective L₁.value) (h₁ : ∀ t : P, L₁.scalar t = c t)
    (hθ : ∀ s, L₁.scalar (b (η s)) = θ s)
    (L₀ : Splitting b c T B) (h : Derived B M.value) (hD : ∀ d ∈ Y₀, Direction d)
    (hZ : ∀ d ∈ Y₀, ∃ X₀, HasDerivAt (fun t ↦ T (i (d t))) X₀ 0)
    {d : ℝ} (hc : ∀ t : P, ‖c t‖ = |(planeEnd Y T t).det| ^ d) (hc' : Continuous c)
    (hs : FullScalar l (P.comap i) (fun s ↦ c ⟨i s.val,s.prop⟩) (Extension.smooth Y₀)) :
    ∃ T : F →L[ℂ] V, (∀ x z, L₁.value (T x) z = extendsByZero b c (M.value x) z) ∧
      ∀ x h, f' (T x) h = M.value x h := by
  have := Packing.locallyCompact hB
  have hi := Gram.proper_middle Y.blocks hA hB.continuous hm
  have hr := Gram.proper_small R.cosets hpr hη hf
  have hp := Y.polynomial R.modulus
  have ha := frame R₀ M₀ L₀ h hD hZ D₁ he hB hi hj hb hT hc hc' hr hp
    R.character R.source.induced
  obtain ⟨ev,hev⟩ := R.source.points hB hr hp R.character
  refine ha.actual R₀ L₁ hl h₁ hs hev ?_ (fun x ↦ Set.mem_range_self _)
  intro x
  obtain ⟨u,_,_,e⟩ := R.source.induced x
  rw [funext e]
  apply covariance (M₀.stabilizer hY hk) _ u
  intro s
  rw [← h₁]
  exact hθ _

end Extension
end Compact
end BMSZ.Analysis.OpenCell
