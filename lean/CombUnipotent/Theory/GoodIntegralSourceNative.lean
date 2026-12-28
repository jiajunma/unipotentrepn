import CombUnipotent.Theory.GoodIntegralSourceTopology

/-! # Local scalar realizations and weak bundle sections for the Witt subgroup -/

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
  (Z : Packing.Source F₀ (NativeCoordinates.action u.second.e)
    u.frame.native.W.small.subtype ds θ r₀ M.value)

omit [PolynormableSpace ℂ V] [FirstCountableTopology V] [T2Space V] [CompleteSpace V]
  [PolynormableSpace ℂ W] [FirstCountableTopology W] [T2Space W] [CompleteSpace W]
  [IsUniformAddGroup F₀] [ContinuousSMul ℂ F₀] [FirstCountableTopology F₀]
  [CompleteSpace F₀] [T2Space E] in
theorem Localizes.profiles (h : Localizes M) (hc : ScalarBound u θ)
    (hs : Schwartz.Full (size (NativeCoordinates.action u.second.e)) Z.sample) :
    Profile.SmoothSection M := by
  let : SecondCountableTopology u.frame.native.W.small :=
    inferInstanceAs (SecondCountableTopology (u.frame.native.W.small : Set U.G))
  have he : IsProperMap u.frame.native.W.small.subtype :=
    u.frame.native.closed.isProperMap_subtypeVal
  exact smooth_section (h.smooth (scalar_smooth Z hs (model_proper u) he hc.2 hc.1))

omit [PolynormableSpace ℂ W] [FirstCountableTopology W] [T2Space W] [CompleteSpace W] in
theorem bundle_iff_local [FiniteDimensional ℝ V₀] (hpr : Continuous pr)
    (Q : Cosets C u.frame.native.W.small.subtype θ)
    (D : SmoothCharts C (NativeCoordinates.action u.second.e) r₀) (hc : ScalarBound u θ)
    (hs : Schwartz.Full (size (NativeCoordinates.action u.second.e)) Z.sample) :
    BundleSections M C ↔ Localizes M := by
  let : SecondCountableTopology u.frame.native.W.small :=
    inferInstanceAs (SecondCountableTopology (u.frame.native.W.small : Set U.G))
  have he : IsProperMap u.frame.native.W.small.subtype :=
    u.frame.native.closed.isProperMap_subtypeVal
  constructor
  · intro h
    obtain ⟨ev,hv⟩ := Z.points (model_proper u) he hc.2 hc.1
    exact h.localizes hpr hv ((Z.compactImage hv).contains Q D (model_proper u) he)
  · intro h w l
    refine ⟨fun x y hxy ↦ ?_,fun i ↦ (h.profiles u Z hc hs).lift u Q D w i l⟩
    obtain ⟨s,rfl⟩ := (Q.quotient x y).mp hxy
    have hn := Q.normalized s⁻¹ y
    have hx := h.equivariant Z Q w s⁻¹ y
    rw [inv_inv] at hn hx
    have hv := congrArg l hx
    rw [map_smul,smul_eq_mul] at hv
    simp only [← hv]
    rw [← mul_assoc,mul_comm _ (θ s⁻¹),hn,one_mul]

end Directional

end BMSZ.Theory.GoodIntegral
