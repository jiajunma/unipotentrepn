import CombUnipotent.Analysis.NativeRallisCellNative
import CombUnipotent.Analysis.NativeRallisCellSchwartz

/-! # The Schwartz quotient and both tests on the same induced chart -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Directional.OnBlocks
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.BlockRow Diagonal.Forms Analysis.RootDensity
open Analysis.OpenCell.Kernel Analysis.Positive MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv BlockPlane.locally_small BlockPlane.locally_large

variable {AG UG RG : ClassicalGroup} {s : Kind}
  {Z : BlockRow AG UG RG s}
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]

open Symplectic QuotientDual StarExact StarExact.IntegralTests
variable {u : Z.Coordinates} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections RG} {Y : Sections UG}
namespace SiegelCharacter

variable {ν : ℝ} (c : SiegelCharacter u ψ ν)
  {π : AG.G →* (E →L[ℂ] E)} {σ : AG.G →* (H →L[ℂ] H)} {B : Pairing E H}
  (r : SmoothPair AG π σ B)
  {μ : ℝ} {κ : ℕ} (hm : NativePlane.maximal RG)
  (hdim : UG.sig.dim = AG.sig.dim + 2*κ)
  (hb : Bounded AG.native.geometry AG.sig.kind.mult μ AG.native.profile π B)
  (hμ : 2*|ν| - κ - AG.sig.kind.mult < μ)

variable {F W V D : Type}
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  {M : Induction.Model UG.G UG.G F W 1 (c.diagonal.twist π)}
  {N : Induction.Model UG.G UG.G V D 1 (c.diagonal.twist σ)}
  {K : Picture M UG.native.K} {K' : Picture N UG.native.K}
  [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W]
  [PolynormableSpace ℂ D] [CompleteSpace D] [T2Space D]
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [T2Space F] [CompleteSpace F]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [T2Space V] [CompleteSpace V]
  [FirstCountableTopology W] [FirstCountableTopology D]
  {I J₀ I₀ X₀ Y₀ T₀ : Type}
  [TopologicalSpace X₀] [CompactSpace X₀] [TopologicalSpace Y₀] [T2Space Y₀]
  [NormedAddCommGroup T₀] [NormedSpace ℝ T₀] {r₀ : J₀ → T₀ → UG.G}
  {V₀ : Type} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
  [FiniteDimensional ℝ V₀] [MeasurableSpace V₀] [BorelSpace V₀]
  {pr : UG.G → Y₀} {C C' : Bundle pr I V₀}
  {F₀ : Type} [AddCommGroup F₀] [Module ℂ F₀] [UniformSpace F₀] [IsUniformAddGroup F₀]
  [ContinuousSMul ℂ F₀] [CompleteSpace F₀] [FirstCountableTopology F₀]
  {ds : Measure u.frame.native.W.small} [ds.IsHaarMeasure]

include r hm hdim hb hμ in
set_option maxHeartbeats 5600000 in
theorem compact_compare
    (P : CompactOpenSections u K ds
      (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) r₀ C F₀ I₀ X₀)
    (P' : CompactOpenSections u K' ds
      (targetScalar fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹) r₀ C' F₀ I₀ X₀)
    (hpr : Continuous pr)
    (hσ : Schwartz.Full (size (NativeCoordinates.action u.second.e)) P.source.sample)
    (hπ : Schwartz.Full (size (NativeCoordinates.action u.second.e)) P'.source.sample) :
    ∃ (P P' : Sections UG) (v : P.X → UG.G → ℂ) (v' : P'.X → UG.G → ℂ),
      SchwartzSeries u (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) P v ∧
      SchwartzSeries u (targetScalar fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹)
        P' v' ∧
      ∀ {L L'} (S : ScalarSection u ψ L) (T : ScalarSection u (reciprocal ψ) L'),
        ∃ (a : P.X →L[ℂ] L.X) (b : P'.X →L[ℂ] L'.X),
          Function.Injective a ∧ Function.Injective b ∧
          (∀ x z, (scalarValues S).value (a x) z =
            Extension.extendsByZero Z.ι (u.frame.native.char ψ) (v x) z) ∧
          (∀ y z, (scalarValues T).value (b y) z =
            Extension.extendsByZero Z.ι (u.frame.native.char (reciprocal ψ)) (v' y) z) ∧
          (∀ h x, a (P.τ h x) = L.τ (Z.ι h) (a x)) ∧
          (∀ h y, b (P'.τ h y) = L'.τ (Z.ι h) (b y)) ∧
          ∃ p q t, ∃ I : MatrixIntegral AG.dg (coefficients π B)
            (OpenCell.Compact.pull a b (Shift.coefficients (dk := RG.dk) S.compact T.compact L.τ Z.j)) p q t,
            (∃ e : StarExact.Star I.form ≃L[ℂ] (Sections.induced UG M.δ M.target).X, ∀ g z,
              e (I.form.ker.mkQ (CompletedTensor.map (ContinuousLinearMap.id ℂ E) (P.τ g) z)) =
                M.target g (e (I.form.ker.mkQ z))) ∧
            ∀ {p' q' t'} (J : MatrixIntegral AG.dg (coefficients π B)
              (Shift.coefficients (dk := RG.dk) S.compact T.compact L.τ Z.j) p' q' t'),
              StarExact.Tests I.form J.form
                (CompletedTensor.map (ContinuousLinearMap.id ℂ E) a).toLinearMap
                (CompletedTensor.map (ContinuousLinearMap.id ℂ H) b).toLinearMap := by
  obtain ⟨a,b⟩ := c.bounds
  obtain ⟨V₁,_,hT₁,h₁⟩ := P.standard a hσ
  obtain ⟨V₂,_,hT₂,h₂⟩ := P'.standard b hπ
  let R := TargetSections.mk (TwistedModel.geometry V₁) (NativeCoordinates.in_matrix u.first r.moderate)
  let R' := TargetSections.mk (TwistedModel.geometry V₂) (NativeCoordinates.in_matrix u.first r.dualModerate)
  have wk := InfinitesimalAction.weak
    (averaged V₁.source _ (fun g y z ↦ by rw [Induction.Model.rightF,V₁.right]) h₁)
  have wk' := InfinitesimalAction.weak
    (averaged V₂.source _ (fun g y z ↦ by rw [Induction.Model.rightF,V₂.right]) h₂)
  let U : Sections UG := ⟨F,M.L⟩
  let U' : Sections UG := ⟨V,N.L⟩
  have hU : SchwartzSeries u _ U M.value := .average P.source hσ
    (fun h f y ↦ by change M.value (M.L h f) y = _; rw [M.rightF,P.right])
  have hU' : SchwartzSeries u _ U' N.value := .average P'.source hπ
    (fun h f y ↦ by change N.value (N.L h f) y = _; rw [N.rightF,P'.right])
  refine ⟨U,U',M.value,N.value,hU,hU',?_⟩
  intro L L' S T
  obtain ⟨l,l',e,e',hl,hl',t,t',⟨D⟩⟩ :=
    c.cell_forms r hm hdim hb hμ S T R R' hpr hT₁ hT₂ wk wk'
  have il := hU.injective_extension l (fun x y ↦ atGroup S (Z.ι y) x) hl
  have il' := hU'.injective_extension l' (fun x y ↦ atGroup T (Z.ι y) x) hl'
  obtain ⟨p,q,t₀,⟨I⟩⟩ := D.data.integrals.2
  obtain ⟨φ,_,hφ⟩ := D.lemma_7_6 I
  exact ⟨l,l',il,il',e,e',t,t',p,q,t₀,I,⟨φ,hφ⟩,fun J ↦ D.data.tests I J D.left D.right⟩

end SiegelCharacter
end BMSZ.Theory.GoodIntegral.Directional.OnBlocks
