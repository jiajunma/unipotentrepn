import CombUnipotent.LeviExtension.CompactModelChartImage
import CombUnipotent.LeviExtension.CompactModelImageEquality
import CombUnipotent.LeviExtension.CompactModelPure

/-! # Frobenius reciprocity on each type in the fixed-vector model -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open Analysis Analysis.OpenCell Analysis.OpenCell.Induction
open MeasureTheory UniformSpace
open scoped Classical

variable {G H S E F W : Type} [Group G] [Group H] [Group S]
    [TopologicalSpace H] {K : Subgroup H}
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace ℂ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
    [T2Space W] [CompleteSpace W] [PolynormableSpace ℂ W]
    {π : G →* (E →L[ℂ] E)} {M : Induction.Model H H F W 1 π}
    [MeasurableSpace G] {μ : Measure G} [MeasurableMul G] [μ.IsMulLeftInvariant]
    [SigmaFinite μ] [MeasurableSpace S] {ds : Measure S} {η : S →* H} {θ : S → ℂ}

open WavefrontRow.Incidence.Germs WavefrontRow.Incidence.Germs.Column
variable [FirstCountableTopology W] [T2Space E] [IsTopologicalGroup H]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K]
    [TopologicalSpace G] [T2Space G] [BorelSpace G] [SecondCountableTopology G]
    [TopologicalSpace S] [T2Space S] [BorelSpace S] [SecondCountableTopology S]
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    [SigmaFinite ds] [IsLocallyFiniteMeasure ds] [ds.IsOpenPosMeasure]
    {ι : G →* H} {L : Subgroup G}

set_option maxHeartbeats 1500000 in
/-- Compact projection and finite-dimensional separation on a
normalized chart. The only scalar realization needed is the original
small parabolic average on compactly supported tests. -/
theorem chart_on_type
    (P : Picture M K) (d : Induction.Extension μ M)
    (dk : Measure K) [IsFiniteMeasure dk] [dk.IsMulLeftInvariant] [dk.IsOpenPosMeasure]
    (h : compactTests H)
    (hl : ∀ g y, M.a g y = ι g⁻¹ * y)
    (hr : ∀ h y, M.b h y = y * h)
    (hb : ∀ k, P.base k = (k : H))
    (hs : ∀ (w : fixed M.δ) s y,
      θ s • M.fib.ev (η s⁻¹ * y) w.val = M.fib.ev y w.val)
    (hR : ∀ w, Continuous fun k : K ↦ M.target k w)
    (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hθ : Continuous θ) (hθ₁ : θ 1 = 1)
    (hq : IsProperMap (chartArgument K.subtype ι η))
    (hi : ∀ l : L, ι l ∈ K)
    (hx : Admissible L (action π))
    (ha : ∀ b : testFunctions H, ∃ f : F,
      ∀ y, M.value f y = ∫ s, θ s * b.val (y⁻¹ * η s) ∂ds)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : K →* Module.End ℂ V) (ht : continuousTest T) :
    typeImage (M.target.comp K.subtype) T (P.ev 1) = chartWeights K.subtype ι η θ π T := by
  let : IsUniformAddGroup (fixed M.δ) := .comap (fixed M.δ).toAddSubgroup.subtype
  let : CompleteSpace (fixed M.δ) := fixed_closed.isComplete.completeSpace_coe
  let : FirstCountableTopology (fixed M.δ) :=
    Topology.IsInducing.subtypeVal.firstCountableTopology
  let : SeparatingDual ℂ E := SectionTen.Moment.separating
  apply typeImage_eq (dk := dk) (dg := μ) (ds := ds) h hR ht hπ hθ hθ₁ hq
    (fun l ↦ ⟨⟨ι l,hi l⟩,rfl⟩) hx (chart_covariant_at_one P hl hr hb hs)
  intro b
  obtain ⟨f,hf⟩ := ha b
  refine ⟨pureChart d f,fun k v l ↦ ?_⟩
  change l (P.ev 1 (M.target k (pureChart d f v))) = _
  rw [chart_translate P hr hb,one_mul]
  exact pureChart_pair P d ι hl hb hf k v l

end BMSZ.Theory.LeviExtension
