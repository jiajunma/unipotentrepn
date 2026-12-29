import CombUnipotent.LeviExtension.CompactModelSections
import CombUnipotent.Analysis.NativeAscending

/-! # The action on the compact tensor realization -/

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

open Analysis.StarExact.Decay WavefrontRow.Incidence.Germs

open SectionTen.HarishChandra

set_option maxHeartbeats 1800000 in
/-- Restriction, with both evaluation and right translation formulas.
The isomorphism applies to every compact type at once. -/
theorem chart_intertwines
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
      ∀ y, M.value f y = ∫ s, θ s * b.val (y⁻¹ * η s) ∂ds) :
    ∃ e : finiteSpace K.subtype M.target ≃ₗ[ℂ] chartInvariants K ι η θ π L,
      (∀ (x : finiteSpace K.subtype M.target) k, sectionTensor K (action π) L.subtype (e x).val k = P.ev k x.val) ∧
      ∀ (x : finiteSpace K.subtype M.target) (k l : K), sectionTensor K (action π) L.subtype
        (e ⟨M.target k x.val,compact_stable k x.val x.prop⟩).val l =
          sectionTensor K (action π) L.subtype (e x).val (l*k) := by
  let e := chart_sections P d dk h hl hr hb hs hR hπ hθ hθ₁ hq hi hx ha
  have a (x : finiteSpace K.subtype M.target) (k : K) :
      sectionTensor K (action π) L.subtype (e x).val k = P.ev k x.val :=
    chart_sections_apply P d dk h hl hr hb hs hR hπ hθ hθ₁ hq hi hx ha x k
  refine ⟨e,a,fun x k l ↦ ?_⟩
  rw [a,a]
  exact chart_translate P hr hb x.val l k

end BMSZ.Theory.LeviExtension
