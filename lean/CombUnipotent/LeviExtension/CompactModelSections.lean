import CombUnipotent.LeviExtension.CompactModelTensorChart
import CombUnipotent.LeviExtension.CompactModelOnType

/-! # The compact-finite tensor realization of an actual open chart -/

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

/-- A restriction isomorphism with the actual pointwise formula.
This intermediate form does not depend on any choice of Haar measure. -/
def chartRepresentativeEquiv (P : Picture M K)
    (a : ∀ f, f ∈ chartModule K.subtype ι η θ π ↔
      ∃ w : finiteSpace K.subtype M.target, chartRestriction P w.val = f) :
    finiteSpace K.subtype M.target ≃ₗ[ℂ] chartModule K.subtype ι η θ π := by
  let r := ((chartRestriction P).comp (finiteSpace K.subtype M.target).subtype).codRestrict
    (chartModule K.subtype ι η θ π) (fun w ↦ (a _).mpr ⟨w,rfl⟩)
  apply LinearEquiv.ofBijective r
  constructor
  · exact fun _ _ e ↦ Subtype.ext (chartRestriction_injective P (congrArg Subtype.val e))
  · intro f
    obtain ⟨w,e⟩ := (a f.val).mp f.prop
    exact ⟨w,Subtype.ext e⟩

set_option maxHeartbeats 1600000 in
/-- Compact restriction on the actual fixed-vector space, with both
Levi factors and the common kernel accounted for. -/
def chart_sections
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
    finiteSpace K.subtype M.target ≃ₗ[ℂ] chartInvariants K ι η θ π L := by
  let : SeparatingDual ℂ E := SectionTen.Moment.separating
  have a := chartModule_iff P hl hr hb hs
    (fun T ht ↦ chart_on_type P d dk h hl hr hb hs hR hπ hθ hθ₁ hq hi hx ha T ht)
  exact (chartRepresentativeEquiv P a).trans
    (LinearEquiv.ofBijective _ (chartTensor_bijective hθ₁ hi)).symm

section
variable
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

set_option maxHeartbeats 1200000 in
theorem chart_sections_apply (w : finiteSpace K.subtype M.target) (k : K) :
    sectionTensor K (action π) L.subtype
      (chart_sections P d dk h hl hr hb hs hR hπ hθ hθ₁ hq hi hx ha w).val k = P.ev k w.val := by
  let : SeparatingDual ℂ E := SectionTen.Moment.separating
  have a := chartModule_iff P hl hr hb hs
    (fun T ht ↦ chart_on_type P d dk h hl hr hb hs hR hπ hθ hθ₁ hq hi hx ha T ht)
  let t := LinearEquiv.ofBijective (chartTensor K ι η θ π L)
    (chartTensor_bijective hθ₁ hi)
  exact congrArg (fun f : chartModule K.subtype ι η θ π ↦ f.val k)
    (t.apply_symm_apply (chartRepresentativeEquiv P a w))

set_option maxHeartbeats 1200000 in
theorem chart_sections_inverse (t : chartInvariants K ι η θ π L) (k : K) :
    P.ev k ((chart_sections P d dk h hl hr hb hs hR hπ hθ hθ₁ hq hi hx ha).symm t).val =
      sectionTensor K (action π) L.subtype t.val k := by
  let a := chart_sections P d dk h hl hr hb hs hR hπ hθ hθ₁ hq hi hx ha
  have e := chart_sections_apply P d dk h hl hr hb hs hR hπ hθ hθ₁ hq hi hx ha (a.symm t) k
  change sectionTensor K (action π) L.subtype (a (a.symm t)).val k = _ at e
  rw [a.apply_symm_apply] at e
  exact e.symm

end

end BMSZ.Theory.LeviExtension
