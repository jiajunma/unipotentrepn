import CombUnipotent.LeviExtension.CompactModelExtension
import CombUnipotent.LeviExtension.CompactModelIntertwines
import CombUnipotent.LeviExtension.CompactModelSamples
import CombUnipotent.Analysis.NativeRallisGeneral
import CombUnipotent.Theory.GoodIntegralInducedGlobal
import CombUnipotent.Theory.GoodIntegralInducedFixed

/-! # Compact restriction on the normalized descent rows -/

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
  {u : F.Coordinates k}

open Analysis.OpenCell.Kernel Analysis.Positive
open scoped InnerProductSpace ContDiff
attribute [local instance] dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {E V W : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [T2Space V] [CompleteSpace V]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [PolynormableSpace ℂ W] [FirstCountableTopology W] [T2Space W] [CompleteSpace W]
  {ρ : A.G →* (E →L[ℂ] E)} {M : Induction.Model U.G U.G V W 1 ρ}
  {K : Picture M U.native.K} {ds : Measure u.frame.native.W.small} [ds.IsHaarMeasure]
  {θ : u.frame.native.W.small → ℂ}
  {I J₀ I₀ X₀ Y₀ T : Type}
  [TopologicalSpace X₀] [CompactSpace X₀] [TopologicalSpace Y₀]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {r₀ : J₀ → T → U.G}
  {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  {pr : U.G → Y₀} {C : Bundle pr I V₀}
  {F₀ : Type} [AddCommGroup F₀] [Module ℂ F₀] [UniformSpace F₀] [IsUniformAddGroup F₀]
  [ContinuousSMul ℂ F₀] [CompleteSpace F₀] [FirstCountableTopology F₀]

open LeviExtension Analysis.StarExact.Decay HarishChandra
open WavefrontRow.Incidence.Germs

set_option maxHeartbeats 5200000 in
/-- Both evaluation and the compact action are computed in the given
section space, including at rank zero. -/
theorem CompactOpenSections.realization (P : CompactOpenSections u K ds θ r₀ C F₀ I₀ X₀)
    (hs : Schwartz.Full (size (NativeCoordinates.action u.second.e)) P.source.sample)
    (hc : ScalarBound u θ) (h₁ : θ 1 = 1)
    (hρ : ∀ v, Continuous fun g ↦ ρ g v)
    (hm : Induction.Moderate (NativeCoordinates.action u.first.e) ρ)
    (hx : Column.Admissible A.native.K (WavefrontRow.Incidence.Germs.action ρ)) :
    ∃ e : finiteSpace U.native.K.subtype M.target ≃ₗ[ℂ]
          chartInvariants U.native.K u.frame.embedding u.frame.native.W.small.subtype
            θ ρ A.native.K,
      (∀ (x : finiteSpace U.native.K.subtype M.target) k,
        sectionTensor U.native.K (WavefrontRow.Incidence.Germs.action ρ)
          A.native.K.subtype (e x).val k = K.ev k x.val) ∧
      ∀ (x : finiteSpace U.native.K.subtype M.target) (k l : U.native.K),
        sectionTensor U.native.K (WavefrontRow.Incidence.Germs.action ρ)
          A.native.K.subtype (e ⟨M.target k x.val,compact_stable k x.val x.prop⟩).val l =
        sectionTensor U.native.K (WavefrontRow.Incidence.Germs.action ρ)
          A.native.K.subtype (e x).val (l*k) := by
  let p := u.frame.native
  let a := p.splitCoordinates
  let : SecondCountableTopology p.W.small :=
    inferInstanceAs (SecondCountableTopology (p.W.small : Set U.G))
  have hj := a.middle p.space p.form
  have hY := a.stabilizers p.hflag
  obtain ⟨ha,hi,_⟩ := a.continuous p.space hj p.diagonal p.form hY
  obtain ⟨hA,hB⟩ := p.forms.heights p.space hj p.form p.diagonal a.image hY
    u.C₃.cont ha F.cont continuous_subtypeVal (u.C₂.finite (F.phase k).target).isCompact
  have he : IsProperMap p.W.small.subtype := p.closed.isProperMap_subtypeVal
  obtain ⟨S,_,_,_⟩ := P.standard hc hs
  obtain ⟨d⟩ := chart_extension (μ := A.dg) S hA hB he hi hc.1 hc.2 hρ hm
  obtain ⟨v,hv,⟨c⟩⟩ := Schwartz.small_chart u
  have ho := P.profiles.orbit P.probes P.right P.topology hv c u.C₂.cont
  have hR := (VectorDerivatives.target (S := U) _ P.jet.derivative ho).orbit
  have hι := Gram.proper_middle p.Y.blocks hA hB.continuous hi
  exact chart_intertwines K d U.dk (compactTests_native (F.phase k).target) P.left P.right
    P.base P.equivariance (fun x ↦ (hR x).comp continuous_subtypeVal) hρ hc.1 h₁
    (chartArgument_proper p.Y.blocks hB continuous_subtypeVal hι he)
    (fun l ↦ u.frame.core.compact_middle (u.frame.acts l) l.prop) hx
    (chart_scalar_samples P.source hs hv c hB)

end Directional
end BMSZ.Theory.GoodIntegral
